import Seed.Proof.PhaseFamily
import Seed.Witness.PhaseBatch
/-! # An honest batch goes on with the dealt values -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Seed.Witness Core Classical Finset Common
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {z : w.Draws} {σ : w.State} [hk : Fact (∀ r i j s s', w.Opens r i j s s')]
  {n : w.τ.Name} {j : F}

abbrev toGo : List Step := [.join, .join, .deal, .state, .spread, .gather]
theorem valuesN_zero (v : V) : valuesN z n 0 v = ∑ i ∈ w.act n, i ^ (w.base.place (w.act n) v).2 *
    z.values (runN n) i (w.seed n i) (w.base.place (w.act n) v).1 := by
  refine sum_congr rfl fun i hi => ?_
  rw [sharesN, on_pos _ hi]
  simp only [Option.map_some, Option.getD_some, tshare, sharing]
  rw [Uq.through_node (show (0 : F) ∈ nodes w.plan (w.frameR (runN n)) false i from mem_insert_self _ _), if_pos rfl]
  rfl
/-- All sign go, and j follows: the secret holds the dealt values. -/
theorem goes_true (hl : w.Live) (h : Ready n σ) (hs0 : σ.secret = none) (hT : w.base.T ≤ #(w.act n)) (hj : j ∈ w.act n)
    (hp : #(n.2 ∪ σ.exposed) ≤ f) (ho : ∀ i ∉ w.act n, (σ.mem i).values = none) :
    ∃ τ, τ.secret = some (some (valuesN z n 0)) ∧ Runs (host true z)
      (chain n toGo (fun _ => none) fun P => .ask (.round j (give .decide P j)) fun _ => .ret ()) σ ((), τ) := by
  obtain ⟨τ₀, la, hs, po, -, kp, go⟩ := leads_decide (z := z) (α := Unit) hl true h
  obtain ⟨f1, h1⟩ := hs.2 j hj
  obtain ⟨M, e1, q1⟩ := goes_digits hl hT h1
  have e2 := (out_eq (z := z) hs.1 f1 (give .decide (on n (pDecide z n (some (squaresN z n)))) j)).trans
    ((congrArg _ (filtered_give (σ := τ₀) (fun i u e => by
      by_cases hi : i ∈ w.act n
      · obtain rfl := Option.some.inj ((on_pos _ hi).symm.trans e)
        exact ⟨rfl, .inr (po i hi)⟩
      · cases (on_neg _ hi).symm.trans e) τ₀ (List.Subset.refl _) rfl)).trans e1)
  have lv := low_values (z := z) hl h.2.2.1
  have th : Through τ₀ M (valuesN z n) := ⟨lv, fun i y hy _ => by
    by_cases hi : i ∈ w.act n
    · exact Option.some.inj (hy.symm.trans ((hs.2 i hi).2.values (by decide)))
    · rw [la.mem i hi, ho i hi] at hy; cases hy⟩
  have fam : family τ₀ M = valuesN z n := by
    refine th.family_eq (J := w.act n) sdiff_subset (by have := hl.card h.2.2.1; omega) fun i hi => ?_
    have q := (hs.2 i hi).2
    exact ⟨by rw [q.values (by decide)]; rfl, (q.counted (by decide)).trans (q1.counted (by decide)).symm⟩
  refine ⟨_, ?_, go [] _ _ (Runs.ask (Runs.ret _ () _))⟩
  refine (secret_record _ _).trans ?_
  rw [before, e2]
  dsimp only
  rw [if_pos ⟨q1.went.2 le_rfl, (kp (by decide)).trans hs0⟩, goOn,
    if_neg (by rw [q1.out, la.same.2.2.1]; exact not_lt.2 hp), if_pos rfl, fam]
end Seed.Phase.Game
