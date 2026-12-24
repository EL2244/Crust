import SeedEngine.Specified.Main
/-! # From the set-up to any world near the plain engine, and figures for the layer -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Proof
open Classical Finset Common
open SeedEngine.Setting (Counts bound real hiddenKeys)
open SeedEngine.Specified
open SeedEngine.Setup.Setting (Serves idealWith hiddenSets)

variable {E : SeedEngine.Setting} [E.Chosen] {Y : Hashing E} {K : Streaming Y}

theorem share_pos {X : E.Profile} {η : ℝ} (h : Suffices X η) : 0 ≤ η := by
  obtain ⟨short, a, -⟩ := h
  have pos : (0 : ℝ) < Fintype.card E.Tail := by exact_mod_cast Fintype.card_pos
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans a) pos

theorem price_eq (X : E.Profile) (z : Sizes) (N : Counts) (p m : ℕ) :
    price Y X z N p m = bound X { N with hashes := N.hashes + p + N.steps } z.k z.link + 2 * layerCost Y z N p m +
      E.readCost { N with hashes := N.hashes + p + N.steps } m z.δ z.apart + N.salts * (p + N.salts) / Fintype.card Y.Fresh := by
  simp only [price, layerCost]; ring

/-- On the ideal step of the set-up, the run lies near any world W that lies near the plain engine. -/
theorem near_world {P : SeedEngine.Setup.Setting} (T : Serves E K.short P) (X : E.Profile) (hX : X.Shaped) (I : Intake E)
    (F : P.Dg → K.short.Fn) {B : Type} {RB : B → Type} (opens : B → Option (P.Id × P.H × P.Terms)) (V : P.Simulator B RB) (z : Sizes)
    (reads : K.long.Reads X z.δ z.apart) (timed : K.Timed X z.δ z.apart) (enough : Suffices X z.η)
    (most : ∀ l, (K.reach l).keys ≤ z.most) (within : E.corrupt ⊆ E.plus.1) (W : Env E.Call (SeedEngine.Setting.Call.Ans E))
    {A : Joint K P B RB Prop} {N : Counts} {p m : ℕ} (hN : SeedEngine.Specified.Counted A N p m)
    (near : ∀ D : Prog E.Call (SeedEngine.Setting.Call.Ans E) Prop, Counts.Bound { N with hashes := N.hashes + p + N.steps } D →
      statDist ((real X).law D) (W.law D) ≤ bound X { N with hashes := N.hashes + p + N.steps } z.k z.link) :
    (idealWith opens V).Pr (above T X I F A) ≤ |setTerms T X I F opens V {E.plus} A| + price Y X z N p m +
      (behind X I {E.plus} (Classical.arbitrary _) W (beneath T F opens V A) True).toReal := by
  have a := SeedEngine.Keyed.eachKey _ _ _ _ _ (fun z : P.Dg × K.short.Label => K.short.Ans z.2) Y.oracle (fun k z => F z.1 k z.2)
    (fun z => K.short.keyOf z.2) ∅ (hiddenSets {E.plus}) (revealed T X I F opens V {E.plus} A) (empty_subset _)
  rw [Env.Pr, ← Proof.Join.above_mixed T X I F opens V (C := {E.plus}) (fun U hU => mem_singleton.1 hU ▸ within), ← Env.Pr] at a
  have c : setTerms T X I F opens V {E.plus} A = _ := (sum_congr (by ext; simp) fun _ _ => rfl).trans a.symm
  unfold Env.Pr at c ⊢
  rw [Proof.Join.mixed_keyed T X I F (Classical.arbitrary _)] at c
  have keeps := Proof.Join.keeps_beneath T F opens V hN
  have b := (abs_apply_sub_le _ _ True).trans (toPlain E Y K X hX {E.plus} z reads timed enough most (mem_singleton_self _) I
    (Classical.arbitrary _) _ _ N p m keeps)
  have d := (abs_apply_sub_le _ _ True).trans (show statDist (behind X I {E.plus} (Classical.arbitrary _) (real X) (beneath T F opens V A))
      (behind X I {E.plus} (Classical.arbitrary _) W (beneath T F opens V A)) ≤ _ from
    statDist_bind_right _ fun ω _ => statDist_bind_right _ fun g _ => near _ (layerKeeps E Y K X I _ _ ω g _ _ N p m keeps))
  have pos : 0 ≤ layerCost Y z N p m := by
    have := share_pos enough
    unfold layerCost; positivity
  have e := price_eq (Y := Y) X z N p m
  have := le_abs_self (setTerms T X I F opens V {E.plus} A)
  rw [abs_le] at b d
  linarith [b.2, d.2]

set_option exponentiation.threshold 512 in
/-- The terms beside the bound of the engine, at the sizes of the specification. -/
theorem small_terms {X : E.Profile} {z : Sizes} {N : Counts} {p m : ℕ} (digest : Fintype.card E.Dg = 2 ^ 512) (ha : z.apart ≤ 1)
    (most : z.most ≤ 3) (hη : z.η ≤ 1 / 2 ^ 260) (cap : Counts.Capped { N with hashes := N.hashes + p + N.steps } X) (hm : m ≤ 2 ^ 128)
    (hδ : E.perStep * m * z.δ ≤ 1 / 2 ^ 129) (fresh : Fintype.card Y.Fresh = 2 ^ 512) (first : Y.first.keys ≤ 2)
    (sets : Fintype.card E.Sets ≤ 2 ^ 31) :
    layerCost Y z N p m ≤ 1 / 2 ^ 131 ∧
    E.readCost { N with hashes := N.hashes + p + N.steps } m z.δ z.apart ≤ 1 / 2 ^ 129 + 1 / 2 ^ 200 ∧
    (N.salts : ℝ) * (p + N.salts) / Fintype.card Y.Fresh ≤ 1 / 2 ^ 200 ∧
    (((Y.first.keys + z.most * (2 ^ 16 * Fintype.card E.Sets)) * (p + N.steps) : ℕ) : ℝ) ^ 2 / Fintype.card E.Dg ≤ 1 / 2 ^ 150 := by
  have calls : N.hashes + p + N.steps + N.steps ≤ 2 ^ 128 :=
    le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _) cap.1
  have c : ((Counts.calls { N with hashes := N.hashes + p + N.steps } E : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.1
  have c₁ : (p : ℝ) ≤ 2 ^ 128 := by exact_mod_cast (by omega : p ≤ 2 ^ 128)
  have c₂ : (N.salts : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.2.2.2.1
  have c₃ : ((N.hashes + p + N.steps : ℕ) : ℝ) + N.steps + m ≤ 2 ^ 129 := by
    exact_mod_cast (by omega : N.hashes + p + N.steps + N.steps + m ≤ 2 ^ 129)
  have c₄ : (z.apart : ℝ) ≤ 1 := by exact_mod_cast ha
  have c₅ : (z.most : ℝ) ≤ 3 := by exact_mod_cast most
  have c₆ : (Y.first.keys : ℝ) ≤ 2 := by exact_mod_cast first
  have c₇ : (Fintype.card E.Sets : ℝ) ≤ 2 ^ 31 := by exact_mod_cast sets
  have c₈ : (((Y.first.keys + z.most * (2 ^ 16 * Fintype.card E.Sets)) * (p + N.steps) : ℕ) : ℝ) ≤ (2 + 3 * (2 ^ 16 * 2 ^ 31)) * 2 ^ 128 := by
    exact_mod_cast Nat.mul_le_mul (Nat.add_le_add first (Nat.mul_le_mul most (Nat.mul_le_mul_left _ sets))) (by omega : p + N.steps ≤ 2 ^ 128)
  unfold layerCost SeedEngine.Setting.readCost
  dsimp only
  rw [digest, fresh, Nat.cast_pow 2 512, Nat.cast_ofNat]
  generalize ((Counts.calls { N with hashes := N.hashes + p + N.steps } E : ℕ)) = n at c ⊢
  generalize ((Y.first.keys + z.most * (2 ^ 16 * Fintype.card E.Sets)) * (p + N.steps) : ℕ) = v at c₈ ⊢
  have d₁ : z.apart * (n : ℝ) ^ 2 / 2 ^ 512 ≤ 1 * (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
  have d₂ : (n : ℝ) * z.η ≤ 2 ^ 128 * (1 / 2 ^ 260) := (mul_le_mul_of_nonneg_left hη (by positivity)).trans (by gcongr)
  have d₃ : (N.salts : ℝ) * (p + N.salts) / 2 ^ 512 ≤ 2 ^ 128 * (2 ^ 128 + 2 ^ 128) / 2 ^ 512 := by gcongr
  have d₄ : 3 * ((1 + Y.first.keys + 3 * z.most * Fintype.card E.Sets : ℝ) *
      (((N.hashes + p + N.steps : ℕ) : ℝ) + N.steps + m)) ^ 2 / 2 ^ 512 ≤
      3 * ((1 + 2 + 3 * 3 * 2 ^ 31) * 2 ^ 129) ^ 2 / 2 ^ 512 := by gcongr
  have d₅ : (v : ℝ) ^ 2 / 2 ^ 512 ≤ ((2 + 3 * (2 ^ 16 * 2 ^ 31)) * 2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
  refine ⟨(add_le_add d₂ d₄).trans (by norm_num), add_le_add hδ (d₁.trans (by norm_num)), d₃.trans (by norm_num), d₅.trans (by norm_num)⟩
end ExactSeeds.Joined.Specified.Proof
