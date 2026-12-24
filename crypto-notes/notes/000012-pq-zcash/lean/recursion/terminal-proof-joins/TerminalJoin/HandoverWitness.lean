import LedgerRules.RecursiveSteps
import TerminalJoin.HeaderCollision
/-! What short_stamp and short_paid ask to be handed over can be met without either exception: any valid derivation of a root can be handed over under a header with that root. -/
set_option autoImplicit false
namespace CompiledCircuits.FrameRows
open Leaf TowerField List LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness
variable {I : Inst} {P : LedgerRules.ChainCircuits.Par} {Hs : Hist} {sg lk rr : W4 → W4 → Bool} {d : Nat} {alg : U}
theorem valid_append : ∀ {u v : List (StStep W4)}, RecursiveSoundness.valid I.o P Hs sg d alg lk rr u → RecursiveSoundness.valid I.o P Hs sg d alg lk rr v → RecursiveSoundness.valid I.o P Hs sg d alg lk rr (u ++ v)
  | [], _, _, h => h
  | s :: u, v, k, h => by
    simp only [RecursiveSoundness.valid, cons_append, Bool.and_eq_true] at k ⊢
    refine ⟨?_, valid_append k.2 h⟩
    have m : ∀ z, (u.map (·.root I.o)).contains z = true → ((u ++ v).map (·.root I.o)).contains z = true := fun z => by simp only [contains_iff_mem, map_append, mem_append]; exact .inl
    obtain (_ | _ | _) | w | _ | _ | _ | _ := s <;> try exact k.1
    · simp only [StStep.ok, Step.ok, Bool.and_eq_true, all_eq_true] at k ⊢; exact ⟨fun r z => m _ (k.1.1 r z), k.1.2⟩
    · simp only [StStep.ok, Bool.and_eq_true] at k ⊢; refine ⟨?_, k.1.2⟩; have := k.1.1; split at this <;> simp only [*, if_true, if_false, Bool.false_eq_true]
      exact Bool.and_eq_true_iff.2 ⟨m _ (Bool.and_eq_true_iff.1 this).1, (Bool.and_eq_true_iff.1 this).2⟩
    all_goals simp only [StStep.ok, Bool.and_eq_true] at k ⊢; first | exact ⟨m _ k.1.1, k.1.2⟩ | exact ⟨⟨m _ k.1.1.1, k.1.1.2⟩, k.1.2⟩
theorem handover {st : List (StStep W4)} (v : RecursiveSoundness.valid I.o P Hs sg d alg lk rr st) {r} (m : r ∈ st.map (·.root I.o)) {n} (s : 128 < n ∧ n ≤ 256) (ka kt t0 t1 z : Dg) :
    ∃ (hd : Nat → K) (x : O2), GoodFrame I P Hs sg lk rr d alg ka x ∧ (Pin kt t0 t1 x.1 ∧ ∀ a ∈ heads2 [x], Sized a.1) ∧ Links [x.1] ∧ kh (fV realC) 0 n hd ka = d4 x.1.2 169 ∧ decW (d4 hd 6) = r ∧ x.2.2 = st ∧
      ¬ Collide ka ((n, hd) :: heads2 [x]) ∧ d4 (x.1.σ 0) 308 = z := by
  let hd : Nat → K := fun i => if 308 ≤ i then z.l.getD (i - 308) 0 else (encW r).l.getD (if i < 10 then i - 6 else i - 300) 0
  let y := kh (fV realC) 0 n hd ka
  let x : Ob := (⟨.empty, 0, ⟨n, [], true, false, 0, 0, 0, ka, kt, t0, t1⟩, ⟨#[], [], [], [(0, 1300), (0, 1301), (0, 1302), (0, 1303)]⟩, ⟨fun i => [(1000 + i, 1)], id, fun _ _ => []⟩, fun _ => [], true⟩,
    fun j => if 1000 ≤ j then hd (j - 1000) else y.l.getD (j - 169) 0)
  have e : x.σ 0 = hd := funext fun i => by simp [x, Ob.σ, ev]
  have h : heads2 [(x, [], st)] = [(n, hd)] := by rw [← e]; rfl
  have q : decW (encW r) = r := I.real.de r
  refine ⟨hd, (x, [], st), ⟨⟨?_, .inl (e ▸ rfl), e ▸ rfl⟩, fun us u _ => ⟨valid_append v u, ?_⟩, rfl⟩, ⟨⟨rfl, rfl, rfl⟩, h ▸ forall_mem_singleton.2 (.inr s)⟩, ⟨fun _ => nofun, trivial⟩, rfl, q, rfl, ?_, e ▸ rfl⟩
  · rw [e, kx, if_neg (show ¬ n ≤ 16 by omega)]; rfl
  · rw [e, map_append]; exact mem_append_left _ (q ▸ m)
  · rw [h]; rintro ⟨a, u, b, v, w, -⟩; simp only [mem_cons, not_mem_nil, or_false, or_self] at u v; exact w (u ▸ v ▸ rfl)
#print axioms handover
end CompiledCircuits.FrameRows
