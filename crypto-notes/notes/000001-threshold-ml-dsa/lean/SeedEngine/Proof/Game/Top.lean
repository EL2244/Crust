import SeedEngine.Proof.Game.ToIdeal
import SeedEngine.Proof.Game.ToMid
import SeedEngine.Proof.Game.NoFoul
import SeedEngine.Proof.Game.Swap
import SeedEngine.Proof.Game.Clash
import SeedEngine.Proof.Game.ChainLuck
import SeedEngine.Proof.Game.LinkLuck
import SeedEngine.Proof.Game.CoinLuck
import SeedEngine.Proof.Game.Counts
import Common.Tools.StatDist
/-! Theorem 1 from the hops. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- A run in a middle world is a run of the served environment over the helper. -/
theorem mean_runMid (mode : Bool) {α : Type} (A : Prog G.Call (Call.Ans G) α) (φ : α × Vault G × Tape G → ℝ≥0∞) :
    mean (runMid X M mode A) (fun r => φ (r.1, r.2.2)) =
      mean (runInner X M mode (Prod.fst <$> A.serve (front₀ X M) Sim₀)) φ := by
  simp only [runMid, runInner, mean_bind]
  refine congrArg _ (funext fun ω => ?_)
  rw [mean_lawWith_map, mean_lawWith_serve]; rfl

/-- For each value of the hidden streams it is a run on the tape. -/
theorem mean_runMid_tape (mode : Bool) {α : Type} (A : Prog G.Call (Call.Ans G) α) (φ : Tape G → ℝ≥0∞) :
    mean (runMid X M mode A) (fun r => φ r.2.2.2) = mean (unif (Omega G)) fun ω =>
      mean (lawWith (tape X) ((A.serve (front₀ X M) Sim₀).serve (vault X M mode) (Vault.first ω)) Tape.first) fun r => φ r.2 := by
  simp only [runMid, mean_bind]
  refine congrArg _ (funext fun ω => ?_)
  rw [mean_lawWith_serve]
  exact (mean_lawWith_serve (inner X M mode) (front₀ X M) A Sim₀ (Vault.first ω, Tape.first) fun r => φ r.2.2).symm

theorem perCall_nonneg : 0 ≤ X.perCall := by unfold Profile.perCall; positivity

theorem perLink_nonneg : 0 ≤ G.perLink := by unfold perLink; positivity

theorem residues_mem (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] : 0 < residues Λ ∧ residues Λ ≤ Fintype.card Λ := by
  have hs : Surjective (IsLocalRing.residue Λ) := IsLocalRing.residue_surjective
  have : Finite (IsLocalRing.ResidueField Λ) := Finite.of_surjective _ hs
  exact ⟨Nat.card_pos, by rw [← Nat.card_eq_fintype_card]; exact Nat.card_le_card_of_surjective _ hs⟩

theorem two_div_le {a b : ℕ} {s : ℝ} (pos : 0 < a) (le : a ≤ b) (h : 1 / (a : ℝ) ≤ s) : (2 : ℝ≥0∞) / b ≤ .ofReal (14 * s) := by
  have pos' : (0 : ℝ) < b := by exact_mod_cast pos.trans_le le
  have le' : 1 / (b : ℝ) ≤ 1 / (a : ℝ) := one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast le)
  have : (2 : ℝ≥0∞) / b = .ofReal (2 / b) := by
    rw [ENNReal.ofReal_div_of_pos pos', ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [this]
  refine ENNReal.ofReal_le_ofReal ?_
  have p : 0 ≤ 1 / (b : ℝ) := by positivity
  rw [div_eq_mul_one_div]
  linarith

/-- If a program has a link, a call of a tree costs no more than a call of the chain. -/
theorem two_le_perCall (hX : X.Ok M) (h : ∃ x y, X.parse x = some y ∧ y.prog.Linked) :
    (2 : ℝ≥0∞) / Fintype.card G.K.Λ ≤ .ofReal X.perCall := by
  obtain ⟨x, y, hy, hl⟩ := h
  have two : Ring3.two ∈ X.rowed := ((hX.good x y hy).1.shape.link hl).2.2.1
  have one : 1 / (residues (G.ring .two).Λ : ℝ) ≤ ∑ c ∈ X.rowed, 1 / (residues (G.ring c).Λ : ℝ) :=
    single_le_sum (f := fun c => 1 / (residues (G.ring c).Λ : ℝ)) (fun _ _ => one_div_nonneg.2 (Nat.cast_nonneg _)) two
  have e : residues (G.ring .two).Λ = residues G.K.Λ := rfl
  rw [e] at one
  rw [Profile.perCall]
  exact two_div_le (residues_mem G.K.Λ).1 (residues_mem G.K.Λ).2 one

theorem parse_of_carries {T : Tb G} {t x y rid car} (h : Carries X T t x y rid car) : X.parse x = some y := by
  cases h; assumption

section
variable (ok : G.Ok) (hX : X.Ok M) {α : Type} (A : Prog G.Call (Call.Ans G) α)
include ok hX

theorem slipped_le : mean (runMid X M true A)
      (fun r => ind (¬ r.2.2.2.bad ∧ r.2.2.2.Has X fun P W v => ∃ c ∈ X.rowed, Slipped P W v c)) ≤
    mean (runMid X M true A) fun r => r.2.2.2.chains * .ofReal X.perCall := by
  rw [mean_runMid_tape true A fun s => ind (¬ s.bad ∧ s.Has X fun P W v => ∃ c ∈ X.rowed, Slipped P W v c),
    mean_runMid_tape true A fun s => s.chains * .ofReal X.perCall]
  exact mean_mono _ fun ω _ => chainLuck ok hX _

theorem forged_le : mean (runMid X M true A) (fun r => ind (¬ r.2.2.2.bad ∧ r.2.2.2.Has X fun P W v => ∃ j, Forged P W v j)) ≤
    mean (runMid X M true A) fun r => r.2.2.2.links * .ofReal X.perCall := by
  by_cases h : ∃ x y, X.parse x = some y ∧ y.prog.Linked
  · rw [mean_runMid_tape true A fun s => ind (¬ s.bad ∧ s.Has X fun P W v => ∃ j, Forged P W v j),
      mean_runMid_tape true A fun s => s.links * .ofReal X.perCall]
    refine mean_mono _ fun ω _ => (linkLuck ok hX _).trans (mean_mono _ fun r _ => ?_)
    gcongr; exact two_le_perCall hX h
  · refine mean_mono _ fun r _ => (ind_neg ?_).le.trans zero_le
    rintro ⟨-, t, x, y, rid, car, v, -, -, hc, -, -, j, hj, -⟩
    exact h ⟨x, y, parse_of_carries hc, j, hj⟩

theorem early_le : mean (runMid X M true A) (fun r => ind (r.2.2.1.early ∧ ¬ r.2.2.1.foul)) ≤
    mean (runMid X M true A) fun r => r.2.2.2.coins * .ofReal X.perCall := by
  rw [mean_runMid true A fun r => ind (r.2.1.early ∧ ¬ r.2.1.foul),
    mean_runMid true A fun r => r.2.2.coins * .ofReal X.perCall]
  by_cases h : ∃ x y, X.parse x = some y ∧ y.prog.Linked
  · refine (earlyCoin ok hX _).trans (mean_mono _ fun r _ => ?_)
    gcongr
    refine le_trans ?_ (two_le_perCall hX h)
    gcongr; exact one_le_two
  · exact mean_mono _ fun r hr => (ind_neg fun e => h (linked_of_coin _ r hr e.2 (.inl e.1))).le.trans zero_le

theorem lucky_le {link : ℕ} (hl : link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) (B : ℕ) :
    mean (runMid X M true A) (fun r => ind (¬ r.2.2.1.foul ∧ ¬ r.2.2.1.early ∧ (CoinLucky r.2.2 false ∨ CoinLucky r.2.2 true) ∧
      #{rid | (r.2.2.1.F.records rid).isSome} ≤ B)) ≤ link * B * .ofReal G.perLink := by
  rw [mean_runMid true A fun r => ind (¬ r.2.1.foul ∧ ¬ r.2.1.early ∧ (CoinLucky r.2 false ∨ CoinLucky r.2 true) ∧
      #{rid | (r.2.1.F.records rid).isSome} ≤ B)]
  rcases hl with rfl | hl
  · rw [Nat.cast_one, one_mul]; exact coinLuck ok hX _ B
  · refine mean_le _ fun r hr => (ind_neg fun e => ?_).le.trans zero_le
    obtain ⟨x, y, hy, l⟩ := linked_of_coin _ r hr e.1 (.inr e.2.2.1)
    exact hl x y hy l

omit ok in
theorem clash_le (N : Counts) : mean (runMid X M true A) (fun r => ind (r.2.2.2.bad ∧
      r.2.2.2.names + r.2.2.2.chains + r.2.2.2.links + r.2.2.2.coins ≤ N.calls G ∧ r.2.2.2.drawn ≤ N.salts)) ≤
    3 * (N.all X : ℝ≥0∞) ^ 2 / Fintype.card G.Dg := by
  rw [mean_runMid_tape true A fun s => ind (s.bad ∧ s.names + s.chains + s.links + s.coins ≤ N.calls G ∧ s.drawn ≤ N.salts)]
  exact mean_le _ fun ω _ => clash hX _ _ _

theorem fair_le {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (runMid X M true A) (fun r => ind (¬ r.2.2.1.foul) * g r.1) ≤ mean ((ideal X M).law A) g := by
  rw [mean_runMid true A fun r => ind (¬ r.2.1.foul) * g r.1, ← toIdeal hX, mean_runMid false A fun r => g r.1]
  exact swap ok hX _ hg

/-- The middle game, with the bad events paid. -/
theorem mid_le {link : ℕ} (hl : link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) {N : Counts} (hN : N.Bound A)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    mean (runMid X M true A) (fun r => if Bad X r.2.2 then 1 else g r.1) ≤ mean ((ideal X M).law A) g +
      (3 * (N.all X : ℝ≥0∞) ^ 2 / Fintype.card G.Dg + N.calls G * .ofReal X.perCall + link * N.names * .ofReal G.perLink) := by
  have three : mean (runMid X M true A) (fun r => r.2.2.2.chains * .ofReal X.perCall) +
      mean (runMid X M true A) (fun r => r.2.2.2.links * .ofReal X.perCall) +
      mean (runMid X M true A) (fun r => r.2.2.2.coins * .ofReal X.perCall) ≤ N.calls G * .ofReal X.perCall := by
    rw [← mean_add, ← mean_add]
    refine mean_le _ fun r hr => ?_
    rw [← add_mul, ← add_mul]
    have := (counts hX A hN r hr).1
    gcongr
    exact_mod_cast (by omega : r.2.2.2.chains + r.2.2.2.links + r.2.2.2.coins ≤ N.calls G)
  refine le_trans ?_ (add_le_add (fair_le ok hX A hg) (add_le_add (add_le_add (clash_le hX A N)
    ((add_le_add (add_le_add (slipped_le ok hX A) (forged_le ok hX A)) (early_le ok hX A)).trans three))
    (lucky_le ok hX A hl N.names)))
  simp only [← mean_add]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨c₁, c₂, c₃⟩ := counts hX A hN r hr
  by_cases b : r.2.2.2.bad
  · refine le_trans (b := 1) (by split_ifs; exacts [le_rfl, hg _]) ?_
    exact le_add_left (le_add_right (le_add_right (ind_pos ⟨b, c₁, c₂⟩).ge))
  have f := noFoul ok hX A r hr b
  split_ifs with hb
  · rcases hb with h | h | h | h | h
    · exact absurd h b
    · exact le_add_left (le_add_right (le_add_left (le_add_right (le_add_right (ind_pos ⟨b, h⟩).ge))))
    · exact le_add_left (le_add_right (le_add_left (le_add_right (le_add_left (ind_pos ⟨b, h⟩).ge))))
    · exact le_add_left (le_add_right (le_add_left (le_add_left (ind_pos ⟨h, f⟩).ge)))
    · by_cases e : r.2.2.1.early
      · exact le_add_left (le_add_right (le_add_left (le_add_left (ind_pos ⟨e, f⟩).ge)))
      · exact le_add_left (le_add_left (ind_pos ⟨f, e, h.2.2, c₃⟩).ge)
  · rw [ind_pos f, one_mul]; exact le_self_add
end

theorem bound_nonneg (N : Counts) (k link : ℕ) : 0 ≤ bound X N k link := by
  have := perCall_nonneg (X := X); have := perLink_nonneg (G := G)
  unfold bound; positivity

theorem ofReal_bound (N : Counts) {k : ℕ} (hk : 1 ≤ k) (link : ℕ) : ENNReal.ofReal (bound X N k link) =
    3 * (N.all X : ℝ≥0∞) ^ 2 / Fintype.card G.Dg + N.tests * (1 / Fintype.card G.Mac + 1 / k) + N.calls G * .ofReal X.perCall +
      link * N.names * .ofReal G.perLink := by
  have := perCall_nonneg (X := X); have := perLink_nonneg (G := G)
  have d : (0 : ℝ) < Fintype.card G.Dg := by exact_mod_cast Fintype.card_pos
  have m : (0 : ℝ) < Fintype.card G.Mac := by exact_mod_cast Fintype.card_pos
  have k' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold bound
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos d, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos m,
    ENNReal.ofReal_div_of_pos k', ENNReal.ofReal_pow (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]

theorem realizes : Realizes := by
  intro G _ ok X M hX k link hk hk' hl α A N hN
  refine (statDist_le_iff (bound_nonneg N k link)).2 (excess_le_of_means fun g hg => ?_)
  rw [ofReal_bound N hk]
  refine (toMid ok hX hk hk' A hN.2.2.2.1 hg).trans ((add_le_add (mid_le ok hX A hl hN hg) le_rfl).trans (le_of_eq ?_))
  ring

end SeedEngine.Proof.Game
