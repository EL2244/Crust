import RobustTools.Proof.BatchAcrossIdeal
/-! The middle world of the wider engine, with the bad events paid. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
variable {y₀ : G.Entry} {X : G.Profile} {M : G.Program → G.Matching}

theorem mean_runInner_tape (mode : Bool) {α : Type} (q : Plays G α) (φ : Tape G → ℝ≥0∞) :
    mean (runInner X M mode q) (fun r => φ r.2.2) = mean (unif (Omega G)) fun ω =>
      mean (lawWith (tape X) (q.serve (vault X M mode) (Vault.first ω)) Tape.first) fun r => φ r.2 := by
  simp only [runInner, mean_bind]
  refine congrArg _ (funext fun ω => ?_)
  rw [mean_lawWith_serve]; rfl

section
variable (ok : G.Ok) (hX : X.Ok M) {α : Type} (q : Plays G α)
include ok hX

theorem slipped_inner : mean (runInner X M true q)
      (fun r => ind (¬ r.2.2.bad ∧ r.2.2.Has X fun P W v => ∃ c ∈ X.rowed, Slipped P W v c)) ≤
    mean (runInner X M true q) fun r => r.2.2.chains * .ofReal X.perCall := by
  rw [mean_runInner_tape true q fun s => ind (¬ s.bad ∧ s.Has X fun P W v => ∃ c ∈ X.rowed, Slipped P W v c),
    mean_runInner_tape true q fun s => s.chains * .ofReal X.perCall]
  exact mean_mono _ fun ω _ => chainLuck ok hX _

theorem forged_inner : mean (runInner X M true q) (fun r => ind (¬ r.2.2.bad ∧ r.2.2.Has X fun P W v => ∃ j, Forged P W v j)) ≤
    mean (runInner X M true q) fun r => r.2.2.links * .ofReal X.perCall := by
  by_cases h : ∃ x y, X.parse x = some y ∧ y.prog.Linked
  · rw [mean_runInner_tape true q fun s => ind (¬ s.bad ∧ s.Has X fun P W v => ∃ j, Forged P W v j),
      mean_runInner_tape true q fun s => s.links * .ofReal X.perCall]
    refine mean_mono _ fun ω _ => (linkLuck ok hX _).trans (mean_mono _ fun r _ => ?_)
    gcongr; exact two_le_perCall hX h
  · refine mean_mono _ fun r _ => (ind_neg ?_).le.trans zero_le
    rintro ⟨-, t, x, y, rid, car, v, -, -, hc, -, -, j, hj, -⟩
    exact h ⟨x, y, parse_of_carries hc, j, hj⟩

theorem early_inner : mean (runInner X M true q) (fun r => ind (r.2.1.early ∧ ¬ r.2.1.foul)) ≤
    mean (runInner X M true q) fun r => r.2.2.coins * .ofReal X.perCall := by
  by_cases h : ∃ x y, X.parse x = some y ∧ y.prog.Linked
  · refine (earlyCoin ok hX _).trans (mean_mono _ fun r _ => ?_)
    gcongr
    refine le_trans ?_ (two_le_perCall hX h)
    gcongr; exact one_le_two
  · exact mean_mono _ fun r hr => (ind_neg fun e => h (linked_of_coin _ r hr e.2 (.inl e.1))).le.trans zero_le

theorem lucky_inner {link : ℕ} (hl : link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) (B : ℕ) :
    mean (runInner X M true q) (fun r => ind (¬ r.2.1.foul ∧ ¬ r.2.1.early ∧ (CoinLucky r.2 false ∨ CoinLucky r.2 true) ∧
      #{rid | (r.2.1.F.records rid).isSome} ≤ B)) ≤ link * B * .ofReal G.perLink := by
  rcases hl with rfl | hl
  · rw [Nat.cast_one, one_mul]; exact coinLuck ok hX _ B
  · refine mean_le _ fun r hr => (ind_neg fun e => ?_).le.trans zero_le
    obtain ⟨x, y, hy, l⟩ := linked_of_coin _ r hr e.1 (.inr e.2.2.1)
    exact hl x y hy l

omit ok in
theorem clash_le_inner (C S : ℕ) : mean (runInner X M true q) (fun r => ind (r.2.2.bad ∧
      r.2.2.names + r.2.2.chains + r.2.2.links + r.2.2.coins ≤ C ∧ r.2.2.drawn ≤ S)) ≤
    3 * ((1 + X.width) * C + S : ℕ) ^ 2 / Fintype.card G.Dg := by
  rw [mean_runInner_tape true q fun s => ind (s.bad ∧ s.names + s.chains + s.links + s.coins ≤ C ∧ s.drawn ≤ S)]
  exact mean_le _ fun ω _ => clash hX _ _ _

/-- A program over the helper, with the bad events paid. -/
theorem inner_le {link : ℕ} (hl : link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) {C S B : ℕ}
    (counts : ∀ r ∈ (runInner X M true q).support, r.2.2.names + r.2.2.chains + r.2.2.links + r.2.2.coins ≤ C ∧ r.2.2.drawn ≤ S ∧
      #{rid | (r.2.1.F.records rid).isSome} ≤ B)
    (fair : ∀ r ∈ (runInner X M true q).support, ¬ r.2.2.bad → ¬ r.2.1.foul) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (runInner X M true q) (fun r => if Bad X r.2 then 1 else g r.1) ≤ mean (runInner X M false q) (fun r => g r.1) +
      (3 * ((1 + X.width) * C + S : ℕ) ^ 2 / Fintype.card G.Dg + C * .ofReal X.perCall + link * B * .ofReal G.perLink) := by
  have three : mean (runInner X M true q) (fun r => r.2.2.chains * .ofReal X.perCall) +
      mean (runInner X M true q) (fun r => r.2.2.links * .ofReal X.perCall) +
      mean (runInner X M true q) (fun r => r.2.2.coins * .ofReal X.perCall) ≤ C * .ofReal X.perCall := by
    rw [← mean_add, ← mean_add]
    refine mean_le _ fun r hr => ?_
    rw [← add_mul, ← add_mul]
    have := (counts r hr).1
    gcongr
    exact_mod_cast (by omega : r.2.2.chains + r.2.2.links + r.2.2.coins ≤ C)
  refine le_trans ?_ (add_le_add (swap ok hX q hg) (add_le_add (add_le_add (clash_le_inner hX q C S)
    ((add_le_add (add_le_add (slipped_inner ok hX q) (forged_inner ok hX q)) (early_inner ok hX q)).trans three))
    (lucky_inner ok hX q hl B)))
  simp only [← mean_add]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨c₁, c₂, c₃⟩ := counts r hr
  by_cases b : r.2.2.bad
  · refine le_trans (b := 1) (by split_ifs; exacts [le_rfl, hg _]) ?_
    exact le_add_left (le_add_right (le_add_right (ind_pos ⟨b, c₁, c₂⟩).ge))
  have f := fair r hr b
  split_ifs with hb
  · rcases hb with h | h | h | h | h
    · exact absurd h b
    · exact le_add_left (le_add_right (le_add_left (le_add_right (le_add_right (ind_pos ⟨b, h⟩).ge))))
    · exact le_add_left (le_add_right (le_add_left (le_add_right (le_add_left (ind_pos ⟨b, h⟩).ge))))
    · exact le_add_left (le_add_right (le_add_left (le_add_left (ind_pos ⟨h, f⟩).ge)))
    · by_cases e : r.2.1.early
      · exact le_add_left (le_add_right (le_add_left (le_add_left (ind_pos ⟨e, f⟩).ge)))
      · exact le_add_left (le_add_left (ind_pos ⟨f, e, h.2.2, c₃⟩).ge)
  · rw [ind_pos f, one_mul]; exact le_self_add
end

/-- A run in a middle world is a run of the served caller over the helper. -/
theorem runMidP_map (mode : Bool) {α : Type} (p : Prog (Plus G) Plus.Ans α) :
    (runMidP y₀ X M mode p).map (fun r => (r.1, r.2.2)) =
      runInner X M mode (Prod.fst <$> p.serve (plusMid y₀ X M) (Sim₀, .start)) := ext_mean fun φ => by
  simp only [runMidP, runInner, mean_bind, mean_map]
  refine congrArg _ (funext fun ω => ?_)
  rw [mean_lawWith_map, mean_lawWith_serve]; rfl

theorem midP_le (sure : Sure X M) {link : ℕ} (hl : link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) {α : Type}
    (p : Prog (Plus G) Plus.Ans α) (C S B : ℕ)
    (counts : ∀ r ∈ (runMidP y₀ X M true p).support,
      r.2.2.2.names + r.2.2.2.chains + r.2.2.2.links + r.2.2.2.coins ≤ C ∧ r.2.2.2.drawn ≤ S ∧
      #{rid | (r.2.2.1.F.records rid).isSome} ≤ B)
    (fair : ∀ r ∈ (runMidP y₀ X M true p).support, ¬ r.2.2.2.bad → ¬ r.2.2.1.foul) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (runMidP y₀ X M true p) (fun r => if Bad X r.2.2 then 1 else g r.1) ≤ mean (runIdeal y₀ X M p) (fun r => g r.1) +
      (3 * ((1 + X.width) * C + S : ℕ) ^ 2 / Fintype.card G.Dg + C * .ofReal X.perCall + link * B * .ofReal G.perLink) := by
  have k := inner_le sure.ok sure.profile (Prod.fst <$> p.serve (plusMid y₀ X M) (Sim₀, .start)) hl (C := C) (S := S) (B := B)
    (fun r hr => by
      rw [← runMidP_map] at hr
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact counts w hw)
    (fun r hr => by
      rw [← runMidP_map] at hr
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact fair w hw) hg
  rw [← runMidP_map, ← runMidP_map, mean_map, mean_map] at k
  rw [← toIdealP sure.profile]
  exact k

end RobustTools.Proof.Batch
