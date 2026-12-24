import LedgerRules.GameFreeEnd
/-! Stamps at the level of facts: merge, unmerge, lift. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {D : List (Call W)}
/-- merge and unmerge: a pack whose entries come from packs ks asks only for their facts -/
theorem facts_sub {k : Pack W} {ks : List (Pack W)} (h : k ⊆ ks.flatten) : k.facts o P ⊆ ks.flatMap (Pack.facts o P) := fun _ m =>
  let ⟨y, a, b⟩ := mem_flatMap.1 m; let ⟨p, c, d⟩ := mem_flatten.1 (h a); mem_flatMap.2 ⟨p, c, mem_flatMap.2 ⟨y, d, b⟩⟩
theorem merge_sub {X} {a : Arch W X} {ks k st} (h : agg o P a .merge ks = some (k, st)) : k = ks.flatten := by
  simp only [agg, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.1.symm
theorem cut_sub {X} {a : Arch W X} {k0 ks k st} (h : agg o P a .cut (k0 :: ks) = some (k, st)) : k <+ k0 := by
  cases h; exact filter_sublist
/-- and a pack that keeps an entry asks for all its facts -/
theorem facts_sup {k : Pack W} {y} (h : y ∈ k) : y.1.facts o P y.2.2 ⊆ k.facts o P := fun _ m => mem_flatMap.2 ⟨y, h, m⟩
/-- lift: a fact true at an anchor of the chain through any lifts is true, unlifted, at an anchor of the chain at or below it -/
theorem lift_sound (c : Cx o P D) {vs as x ls w s} {n : Nat} {an : Anc W} (A : Ancs o P Hs vs as) (aD : ancsC o P as ⊆ D) (e : as[n]? = some an)
    (q : x.anc = an.word o P) (lc : liftC o ls ⊆ D) (ac : ancC o w.e w.rt w.hr w.sp ∈ D) (r : R o P Hs Au (.v x) (.v ls w) = some s) :
    ∃ m ≤ n, ∃ am : Anc W, as[m]? = some am ∧ R o P Hs Au (.v { x with anc := am.word o P }) (.v [] w) = some s := by
  simp only [R, Option.bind_eq_some_iff] at r
  obtain ⟨a, u, r⟩ := r
  have ok := (Bool.and_eq_true_iff.1 (Option.ite_none_right_eq_some.1 r).1).2
  obtain ⟨m, l, am, e', rfl⟩ := unlift_sound c.ok c.nc A aD (c.nz ⟨_, ac, (V_ok c.ok.on ok).1.trans (ancOf_eq c.ok ..)⟩) lc e (q ▸ u)
  exact ⟨m, l, am, e', r⟩
end LedgerRules.Safe
