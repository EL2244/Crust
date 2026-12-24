import NistP.Small.X86.Met
import NistP.Small.X86.Joint
import NistP.Small.X86.Program
/-! # The runs that call routines run, and their premises can be met -/
namespace NistP.Small.X86.Routine
open Isa Isa.Core Isa.X86 Isa.Sym NistP.SmallBase Met
variable {C : Curve} {X : Format C.p} {F : Field} {D : Dump} {p : Program} {i v : ℕ}

/-- From a state that meets the premises, with any words x in tables, inputs and memory, run i returns, and what it leaves in rax and at out keeps the promise. -/
def Wrote [Routines] (p : Program) (C : Curve) (X : Format C.p) (F : Field) (D : Dump) (i : ℕ) : Prop := ∀ x r u, let g := call p F (D.run i)
  ∃ n s tr z, Isa.Core.run (envAt p) n u (stateAt p g x r) = some (s, tr) ∧ s.rip = x.getD g.nArg 0 ∧ s.reg 0 = z.getD 0 0 ∧
    (∀ o < g.out, s.mem (addr spot (p.data.length + 6) o) = byteOf [z.getD (o / 8 + 1) 0] (o % 8)) ∧ Promise C D X i x z

def fine (p : Program) (F : Field) (D : Dump) (i : ℕ) : Bool := let g := call p F (D.run i)
  moderate p g && (!g.secret || g.memOut.isEmpty && D.constants.length ≤ fieldAt)

theorem shown {env β x z s} {g : Call} {c : Contract} (o : g.opens sysV p.data.length c)
    (d : ∀ e ∈ (g.outs sysV p.data.length).zipIdx, Place.Is env β (c.all p) x z s (e.1, .out e.2)) :
    s.reg 0 = z.getD 0 0 ∧ ∀ o < g.out, s.mem (addr β (p.data.length + 6) o) = byteOf [z.getD (o / 8 + 1) 0] (o % 8) := by
  refine ⟨d (.reg 0, 0) (.head _), fun j hj => ?_⟩
  have lt : j / 8 < cellsOf g.out := by unfold cellsOf; omega
  obtain ⟨w, e, q⟩ := d (.cell (p.data.length + 6) (j / 8), j / 8 + 1) (List.mem_zipIdx_iff_getElem?.2 (by
    simp only [Call.outs, List.cons_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact lt), List.getElem?_map, List.getElem?_range lt]; rfl))
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  have m : (⟨p.data.length + 6, 0, g.out, true⟩ : Region) ∈ c.all p := List.mem_append_right _ (by
    rw [o.1.1.1.2]; exact List.mem_filter.2 ⟨.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), decide_eq_true (by dsimp only; omega)⟩)
  have := q _ m (j % 8) (Nat.mod_lt _ (by decide)) ⟨rfl, Nat.zero_le _, by rw [Nat.div_add_mod]; exact hj⟩
  rw [Nat.div_add_mod] at this
  exact this.trans (congrArg (byteOf [·] (j % 8)) e)

theorem Wrote.of [Routines] (k : fine p F (D.paced v) i) (h : Keeps (envAt p) p C X F (D.paced v) i) : Wrote p C X F (D.paced v) i := by
  have cs : ((D.paced v).run i).consts = (D.paced v).constants.zipIdx.map (·.swap) := by rw [Dump.run_paced]
  generalize D.paced v = D at *
  intro x r u g
  simp only [fine, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, decide_eq_true_eq] at k
  obtain ⟨md, k⟩ := k
  unfold Keeps at h; split at h <;> rename_i se
  · obtain ⟨no, len⟩ := k.resolve_left fun q => Bool.noConfusion (se.symm.trans q)
    obtain ⟨c, o, h⟩ := h.two no (by
      intro k m
      obtain ⟨e, m1, rfl⟩ := List.mem_map.1 m
      have m1 := (List.mem_filter.1 m1).1
      rw [cs] at m1
      obtain ⟨a, m2, rfl⟩ := List.mem_map.1 m1
      exact lt_of_lt_of_le (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m2)).1 len)
    obtain ⟨-, L, -, P⟩ := premises md o x r
    obtain ⟨n, s, -, tr, a, -, b, -, -, ⟨z, c', d⟩, -⟩ := h spot x x _ _ u u (L _) (L _) P P rfl rfl fun _ _ => rfl
    exact ⟨n, s, tr, z, a, b, (shown o d).1, (shown o d).2, c'⟩
  · obtain ⟨c, V, o, t⟩ := h
    obtain ⟨-, -, L, P⟩ := premises md o x r
    obtain ⟨n, s, tr, z, a, q, c', -⟩ := V spot x _ u L P trivial
    simp only [Call.returns, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at t
    have d := shown o fun e m => q.places _ (lookup_mem (t.2 e m))
    exact ⟨n, s, tr, z, a, by have := q.rip; rwa [t.1.1.1.1.2] at this, d.1, d.2, c'⟩

/-- The programs on keys and nonces are the four marked secret, the multiplications that the set changes call routines, and the word CHOICE lies among the constants. -/
def Marked (D : Dump) : Prop := (List.range 19).filter (fun i => (D.run i).secret) = [0, 1, 2, 12] ∧ (∀ i ∈ D.own, i ∈ [0, 1, 2, 18] → routed (D.run i)) ∧ D.constants[169]? = some D.choice
instance : Decidable (Marked D) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## Words that hold a key, a nonce, a digest, a point and a factor -/

def given (C : Params) (one : List ℕ) : List (ℕ × List ℕ) := [(0, one), (1, one), (12, [1]), (16, [C.gx]), (17, [C.gy])]
def limbs (x : ℕ) : List W := (List.range 9).map fun j => .ofNat 64 (x / 2 ^ (64 * j))
def held (C : Curve) (D : Dump) (i : ℕ) : List W :=
  (if i = 0 then [] else limbs 1 ++ if i = 1 then limbs C.gx ++ limbs C.gy else []) ++ .replicate (D.run i).tables 0 ++ Joint.packed C ++ Joint.packed C
def fit (C : Curve) (D : Dump) (i : ℕ) : Bool := (D.run i).given.all fun
  | .data c pos h => h < 100 && c == 0 && ((given C.toParams (values (Joint.one C))).lookup h).getD [] == [number (words (held C D i) pos)]
  | .bytes pos h first count => h < 2 && Joint.fields ((held C D i).getD pos 0).toNat ((List.range count).map fun j => (8, ((values (Joint.one C)).map ([·])).getD (first + j) []))
  | _ => false

/-- Words hold inputs as run i is given them, and these meet the premise of its promise. -/
def Held [Routines] (C : Curve) (D : Dump) (X : Format C.p) (i : ℕ) : Prop := ∃ x ι, (∀ g ∈ (D.run i).given, g.Holds X ι x) ∧ Meets C D.consts ι i

theorem Held.of [Routines] {R} (ok : D.Ok C R) (few : ∀ i < 4, (D.comb i).shape.count < 50) (hi : i = 0 ∨ i = 2 ∨ i = 1 ∧ D.has 3) (h : fit C D i) : Held C D X i := by
  obtain ⟨t, -, T⟩ := has_comb (ok.of false) few (i := 1) (by decide)
  have lo : (Joint.one C).length = C.bytes := length_beBytes ..
  have := C.n_prime.one_lt
  let l := given C.toParams (values (Joint.one C))
  refine ⟨held C D i, inputs t l 0 0, fun g m => ?_, fun q => ?_⟩
  · have := List.all_eq_true.1 h g m
    cases g with
    | data c pos k =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      obtain ⟨⟨a, rfl⟩, b⟩ := this
      simp only [Given.Holds, inputs, a, ite_true]
      exact b
    | bytes pos k first count =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      have e : inputs t l 0 0 k = values (Joint.one C) := by
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        all_goals rfl
      simp only [Given.Holds, e]
      exact Joint.fields_sound this.2
    | elem | num => cases this
  rcases hi with rfl | rfl | ⟨rfl, k⟩
  · have := q [] (Joint.one C) rfl lo (T _ _ _ nofun nofun); split at this <;> simp [refusal] at this
  · have := q [] (Joint.one C) (Joint.one C) 1 rfl rfl rfl lo lo (by omega) (T _ _ _ nofun nofun); split at this <;> simp [refusal] at this
  · have := q [] (Joint.one C) C.G rfl lo C.G_ne_zero (by
      rw [Offered, ite_eq_left (show D.consts.times = true from k)]
      exact ⟨⟨C.gx, C.gy, rfl, rfl, C.gx_lt, C.gy_lt, C.G_isAff⟩, 1, rfl, one_pos, C.p_prime.one_lt⟩)
    split at this <;> simp [refusal] at this

end NistP.Small.X86.Routine
