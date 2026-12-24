import Proof.Keccak.Top
import Proof.Routine.Sound
/-! # Pieces of code that are applied by their contracts, with their summaries -/
namespace PQ.Keccak
open Isa Isa.Core Isa.X86 Isa.Sym

kernelize PQ.Keccak.check

def extend (F : Calls) (id : Nat) (fn : Fn) : Calls := ⟨fun f => if f = id then fn.eval F else F.fn f, fun _ _ => True⟩

/-- No assertion, and calls of functions below id only. -/
def below (id : Nat) (l : List Stmt) : Bool := l.all fun | .assert _ => false | .app f .. => Nat.blt f id | _ => true

theorem eval_extend {F id g} {fn : Fn} (h : below id fn.body = true) (x : List W) : fn.eval (extend F id g) x = fn.eval F x := by
  have : ∀ (l : List Stmt) v, below id l = true → l.foldl (Stmt.exec (extend F id g).fn) v = l.foldl (Stmt.exec F.fn) v := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons s r ih =>
      intro v h
      simp only [below, List.all_cons, Bool.and_eq_true] at h
      rw [List.foldl_cons, List.foldl_cons, ih _ h.2]
      congr 1
      cases s <;> try rfl
      simp only [Nat.blt_eq] at h
      simp only [Stmt.exec, extend, if_neg (Nat.ne_of_lt h.1)]
  simp only [Fn.eval, Fn.nodes, this _ _ h]

theorem pre_below {F : Calls} {id} {fn : Fn} (hF : ∀ f x, F.pre f x) (h : below id fn.body = true) (x) : fn.Pre F x := fun s hs => by
  have := List.all_eq_true.1 h s hs
  cases s <;> first | trivial | exact hF _ _ | cases this

structure Library (p : Program) (n : Nat) (F : Calls) (T : List (Nat × Summary)) (us : List Use) : Prop where
  valid : ∀ env, Loaded env p → ∀ u ∈ us, u.Valid env p F
  table : Table F T
  pre : ∀ f x, F.pre f x
  ids : (∀ u ∈ us, u.f < n) ∧ ∀ e ∈ T, e.1 < n

theorem Library.nil {p} : Library p 0 noCalls [] [] := ⟨fun _ _ => uses_nil, fun _ h => (nomatch h), fun _ _ => trivial, by simp⟩

theorem Library.holds {p n F T us j c fn S hs} (_ : Library p n F T us) (L : Table F T) (ok : Sym.check p j = some (c, fn))
    (h : check.k T S fn hs = true) : S.Holds (fn.eval F) := check_sound (check_wf ok) L (check.k_eq ▸ h)

theorem Library.add {p n F T us j c fn S hs k} (L : Library p n F T us) (ok : Sym.check p j = some (c, fn)) (hu : j.uses = [])
    (hb : below n fn.body = true) (h : check.k T S fn hs = true) :
    Library p (n + 1) (extend F n fn) ((n, S) :: T) (⟨n, c, fn.nIn, k⟩ :: us) := by
  have old : ∀ env, Loaded env p → ∀ u ∈ us, u.Valid env p (extend F n fn) := fun env hl u hu => by
    refine (L.valid env hl u hu).mono (fun _ _ => L.pre _ _) fun x _ => ?_
    simp only [extend, if_neg (Nat.ne_of_lt (L.ids.1 u hu))]
  refine ⟨fun env hl u h => ?_, fun e he => ?_, fun _ _ => trivial, fun u h => ?_, fun e h => ?_⟩
  · rcases List.mem_cons.1 h with rfl | h
    · exact check_use hl ok (hu ▸ uses_nil) (fun x => by rw [eval_extend hb]; simp [extend])
        fun x _ => pre_below (fun _ _ => trivial) hb x
    · exact old env hl u h
  · rcases List.mem_cons.1 he with rfl | he
    · simpa only [extend, if_true] using L.holds L.table ok h
    · simpa only [extend, if_neg (Nat.ne_of_lt (L.ids.2 e he))] using L.table e he
  · rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (L.ids.1 u h)
  · rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (L.ids.2 e h)

/-- What N.routine asks for: the results are the wanted terms in the input words. -/
theorem Library.claim {p n F T us j c fn hs prog fixed outs} {g : Sig} {want : List Out} (L : Library p n F T us)
    (ok : Sym.check p j = some (c, fn)) (hb : below n fn.body = true)
    (h : check.k T ⟨prog, inputs fixed g.size, outs⟩ fn hs = true) (ho : ordered prog 0 = true)
    (he : outs.map (outOf (terms prog 0 .nil)) = want.map some) (hl : fn.outs.length = want.length)
    (x : List W) (hf : ∀ e ∈ fixed, x.getD e.1 0 = e.2) :
    fn.Pre F x ∧ fn.eval F x = want.map (·.eval ((g.words x).getD · 0)) :=
  ⟨pre_below L.pre hb x, top_sound (L.holds L.table ok h) ho he x _
    (fun i hi => by simp [Sig.words, List.getD_eq_getElem?_getD, hi]) hf (by simp [Fn.eval, hl])⟩

end PQ.Keccak
