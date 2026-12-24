import LedgerRules.LabelExperiment
import Mathlib.Data.Set.Finite.Lattice
/-! A finite universe exists; which collisions are left when Coll fails. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Law
open LedgerRules.Criterion Classical
def subl : Term → List Term | .cons x r => .cons x r :: (subl x ++ subl r) | .h g x => .h g x :: subl x | t => [t]
theorem self_subl (x) : x ∈ subl x := by cases x <;> exact .head _
theorem args_subl : ∀ x : Term, x.args ⊆ subl x := by
  intro x; induction x with
  | cons x r _ q => exact List.cons_subset.2 ⟨.tail _ (List.mem_append_left _ (self_subl x)), fun _ m => .tail _ (List.mem_append_right _ (q m))⟩
  | nil => exact nofun
  | _ => exact fun _ m => List.mem_singleton.1 m ▸ self_subl _
theorem subl_tr : ∀ x y, y ∈ subl x → subl y ⊆ subl x := by
  intro x; induction x with
  | cons x r p q =>
    intro y m; rcases List.mem_cons.1 m with rfl | m; exact fun _ => id
    exact fun _ u => .tail _ (List.mem_append.2 ((List.mem_append.1 m).imp (p y · u) (q y · u)))
  | h g x p => intro y m; rcases List.mem_cons.1 m with rfl | m; exact fun _ => id; exact fun _ u => .tail _ (p y m u)
  | _ => intro y m; cases List.mem_singleton.1 m; exact fun _ => id
theorem Sub.subl {T x} (h : Sub T x) : ∃ y, T y ∧ x ∈ subl y := by
  induction h with
  | base p => exact ⟨_, p, self_subl _⟩
  | arg _ q i => obtain ⟨y, a, b⟩ := i; exact ⟨y, a, subl_tr _ _ b (.tail _ (args_subl _ q))⟩
variable {W G A : Type} [DecidableEq W] [Inhabited W] {a : Nat} (X : Exp W A)
namespace Exp
/-- the class is closed under prefixes along the strategy -/
def Pre : Prop := ∀ l k t p t0 p0, X.grun l (k + 1) t p → X.run l k t0 p0 → p0.good X.mde X.P = true
def Size (c : Term → W) (n M N : Nat) : Prop := ∀ l, Coded c l → ∀ k ≤ n, ∀ t p, X.grun l k t p → ∀ F : Finset Term, (∀ x ∈ F, X.tch t x) →
  F.card ≤ N ∧ ((∀ x ∈ F, cst x = false) → F.card ≤ M)
variable {X} (ok : X.Ok) (pre : X.Pre) {c l : Term → W}
include ok pre
theorem vis_fin [Fintype W] : ∀ k, {x | ∃ l t p, Coded c l ∧ X.grun l k t p ∧ x ∈ t.vis}.Finite
  | 0 => Set.finite_empty.subset fun x ⟨_, _, _, _, r, m⟩ => by cases r.1.2.1; cases m
  | k + 1 => by
    have ih := vis_fin k; generalize hV : {x | ∃ l t p, Coded c l ∧ X.grun l k t p ∧ x ∈ t.vis} = V at ih
    have := ih.to_subtype
    refine (Set.finite_iUnion (f := fun v : V → W => {x | ∃ l t p, Coded c l ∧ X.grun l (k + 1) t p ∧ (fun y : V => l y) = v ∧ x ∈ t.vis}) fun v => ?_).subset
      fun x ⟨l, t, p, a, b, m⟩ => Set.mem_iUnion.2 ⟨_, l, t, p, a, b, rfl, m⟩
    rcases Set.eq_empty_or_nonempty {x | ∃ l t p, Coded c l ∧ X.grun l (k + 1) t p ∧ (fun y : V => l y) = v ∧ x ∈ t.vis} with e | ⟨_, l', t', p', a', b', e', _⟩
    · rw [e]; exact Set.finite_empty
    refine (List.finite_toSet t'.vis).subset fun x ⟨l, t, p, a, b, e, m⟩ => ?_
    obtain ⟨t0, p0, r0, _⟩ := run_pre b.1
    obtain ⟨_, _, _, _, u, s⟩ := adapt ok a a' r0 b fun y my => congrFun (e'.trans e.symm) ⟨y, hV ▸ ⟨l, t0, p0, a, ⟨r0, pre _ _ _ _ _ _ b r0⟩, my⟩⟩
    exact (run_uniq ok.wire u.1 b'.1).1 ▸ s m
/-- every large enough finite universe fits -/
theorem fit_ex [Fintype W] {n M N} (sm : {x | X.Sm x}.Finite) (sz : X.Size c n M N) : ∃ U0 : Finset Term, ∀ U, U0 ⊆ U → X.Fit c U n M N := by
  have f := (((Set.finite_le_nat n).biUnion fun k _ => vis_fin (c := c) ok pre k).union sm).biUnion fun y _ => List.finite_toSet (subl y)
  refine ⟨f.toFinset, fun U s l k j lj t p r => ⟨fun x h => s (f.mem_toFinset.2 ?_), (sz l k j lj t p r _ fun x m => (Finset.mem_filter.1 m).2).1,
    (sz l k j lj t p r _ fun x m => (Finset.mem_filter.1 m).2.1).2 fun x m => (Finset.mem_filter.1 m).2.2⟩⟩
  obtain ⟨y, u, v⟩ := h.subl
  exact Set.mem_biUnion (u.imp (fun m => Set.mem_biUnion (show j ∈ {i | i ≤ n} from lj) ⟨l, t, p, k, r, m⟩) id) v
omit pre in
theorem tch_or {t x} (h : X.tch t x) : Sub (· ∈ t.vis) x ∨ X.Sm x := by
  induction h with
  | base p => exact p.imp_left .base
  | arg _ q i => exact .inl (i.elim (·.arg q) fun s => by cases ok.sm _ s)
theorem first {x} (k : cst x = false) : ∀ {n t p}, X.grun l n t p → X.tch t x → ∃ j < n, ∃ t0 p0 t1 p1, X.run l j t0 p0 ∧ X.grun l (j + 1) t1 p1 ∧ ¬ X.tch t0 x ∧ X.tch t1 x
  | 0, _, _, r, h => by
    cases r.1.2.1; rcases tch_or ok h with h | h
    · obtain ⟨_, m, _⟩ := h.subl; cases m
    · rw [ok.sm _ h] at k; cases k
  | n + 1, t, p, r, h => by
    obtain ⟨t0, p0, r0, _⟩ := run_pre r.1
    by_cases q : X.tch t0 x
    · obtain ⟨j, lt, z⟩ := first k ⟨r0, pre _ _ _ _ _ _ r r0⟩ q; exact ⟨j, by omega, z⟩
    · exact ⟨n, by omega, t0, p0, t, p, r0, r, q, h⟩
omit ok pre in
variable (X) in
/-- fixed before the run, or touched at a step before which no word seen had its label -/
def Early (l : Term → W) (n : Nat) (y : Term) : Prop := X.Sm y ∨ ∃ j < n, ∃ t0 p0 t1 p1, X.run l j t0 p0 ∧ X.grun l (j + 1) t1 p1 ∧ X.tch t1 y ∧ l y ∉ t0.vis.map l
/-- Without Coll, a word that is no constant shares its label only with a constant chosen after it was read. -/
theorem apart {n t p x y} (r : X.grun l n t p) (nc : ¬ X.Coll n l) (hx : X.tch t x) (hy : X.tch t y) (k : cst x = false) (e : l x = l y)
    (ey : cst y = true → X.Early l n y) : x = y := by
  refine byContradiction fun ne => nc ?_
  obtain ⟨i, li, t0, p0, t1, p1, r0, r1, a1, a2⟩ := first ok pre k r hx
  have at_i : X.tch t1 y → X.Coll n l := fun h => ⟨x, y, ⟨i, li, t0, p0, t1, p1, r0, r1, a2, h, fun m => a1 (.base (.inl m)), k, ne⟩, e⟩
  cases ky : cst y
  · obtain ⟨j, lj, s0, q0, s1, q1, u0, u1, b1, b2⟩ := first ok pre ky r hy
    rcases Nat.le_total j i with h | h
    · exact at_i (tch_mono (vis_mono ok u1.1 (by omega) r1.1) b2)
    · exact ⟨y, x, ⟨j, lj, s0, q0, s1, q1, u0, u1, b2, tch_mono (vis_mono ok r1.1 (by omega) u1.1) a2, fun m => b1 (.base (.inl m)), ky, Ne.symm ne⟩, e.symm⟩
  · obtain s | ⟨j, lj, s0, q0, s1, q1, u0, u1, b1, b2⟩ := ey ky
    · exact at_i (.base (.inr s))
    rcases Nat.le_total j i with h | h
    · exact at_i (tch_mono (vis_mono ok u1.1 (by omega) r1.1) b1)
    · exact ⟨x, y, ⟨j, lj, s0, q0, s1, q1, u0, u1, tch_mono (vis_mono ok r1.1 (by omega) u1.1) a2, b1, fun m => b2 (e ▸ List.mem_map_of_mem m), k, ne⟩, e⟩
end Exp
end LedgerRules.Law
#print axioms LedgerRules.Law.Exp.fit_ex
#print axioms LedgerRules.Law.Exp.apart
