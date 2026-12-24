import FiniteOracleProbability

/-! The last layer's nonce chain, with oracles indexed by names. -/
open Finset BigOperators Function
namespace Chain
open FiniteOracles
set_option linter.unusedSectionVars false

section Level
variable {St Y Z C : Type} [Fintype St] [DecidableEq St] [Fintype Y] [AddCommGroup Y] [Fintype Z]
  [DecidableEq Z] [Nonempty Z] [Fintype C] [Nonempty C] (e : St ≃ Y × Z) (S : Finset St)

def pre (G : Z → Y) (s : St) (z : Z) : St := e.symm ((e s).1 - G z, z)
noncomputable def mult (G : Z → Y) (s : St) : ℝ := ∑ z, χ (pre e G s z ∈ S)
noncomputable def nz (z : Z) : ℝ := ∑ y, χ (e.symm (y, z) ∈ S)

lemma nz_nonneg (z) : 0 ≤ nz e S z := sum_nonneg fun _ _ => χ_nonneg _
lemma sum_nz : ∑ z, nz e S z = S.card := by
  rw [← sum_χ S, ← e.symm.sum_comp, Fintype.sum_prod_type_right]; rfl

lemma sum_mult (G : Z → Y) : ∑ s, mult e S G s = Fintype.card Z * S.card := by
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right, ← sum_nz e]
  simp only [mult, pre, Equiv.apply_symm_apply, sum_const, card_univ, nsmul_eq_mul]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun z _ => (Equiv.subRight (G z)).sum_comp fun y => χ (e.symm (y, z) ∈ S)

lemma flip_le (G : Z → Y) (s : St) (B : Z → C → Prop) {ε : ℝ}
    (hB : ∀ z, pre e G s z ∈ S → 𝔼 c, χ (B z c) ≤ ε) :
    𝔼 a : Z × C, χ (pre e G s a.1 ∈ S ∧ B a.1 a.2) ≤ ε / Fintype.card Z * mult e S G s := by
  rw [← univ_product_univ, expect_product, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, mult,
    mul_sum]
  gcongr with z
  simp only [χ_and, ← mul_expect]
  by_cases h : pre e G s z ∈ S
  · simpa [χ_pos h] using hB z h
  · simp [χ_neg h]

lemma tail (G : Z → Y) {x b : ℝ} (hx : 0 < x) (hb : x ≤ b) (hS : S.card ≤ x) :
    𝔼 H : St → Z × C, χ (b ≤ ∑ s, χ (pre e G s (H s).1 ∈ S)) ≤
      Real.exp (-((b - x) ^ 2 / (b + x))) := by
  refine chernoff (fun s (a : Z × C) => pre e G s a.1 ∈ S) hx hb (le_trans ?_ hS)
  have h := fun s => flip_le (C := C) e S G s (fun _ _ => True) (ε := 1) (by simp [χ])
  simp only [and_true] at h
  refine (sum_le_sum fun s _ => h s).trans (le_of_eq ?_)
  rw [← mul_sum, sum_mult]; field_simp

/-- ordered colliding pairs at s -/
noncomputable def col (G : Z → Y) (s : St) : ℝ :=
  ∑ z, ∑ z', χ (z ≠ z') * (χ (pre e G s z ∈ S) * χ (pre e G s z' ∈ S))

lemma col_nonneg (G s) : 0 ≤ col e S G s := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
  mul_nonneg (χ_nonneg _) (mul_nonneg (χ_nonneg _) (χ_nonneg _))

lemma mult_le (G : Z → Y) (s : St) : mult e S G s ≤ 1 + col e S G s / 2 := by
  have h : col e S G s = mult e S G s * mult e S G s - mult e S G s := by
    unfold col mult
    rw [sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [eq_sub_iff_add_eq, ← sum_erase_add _ _ (mem_univ z), ← sum_erase_add _ _ (mem_univ z),
      χ_neg (p := z ≠ z) (by simp), ← χ_and, and_self, zero_mul, add_zero]
    congr 1
    exact sum_congr rfl fun z' h => by rw [χ_pos (mem_erase.1 h).1.symm, one_mul]
  have : mult e S G s = (univ.filter fun z => pre e G s z ∈ S).card := by
    rw [← sum_χ]; simp [mult]
  rw [h, this]
  generalize (univ.filter fun z => pre e G s z ∈ S).card = m
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m <;> norm_num
  · have : (2 : ℝ) ≤ m := by exact_mod_cast h
    nlinarith

lemma ex_col : 𝔼 G : Z → Y, ∑ s, col e S G s ≤ Fintype.card Z * (S.card : ℝ) ^ 2 / Fintype.card Y := by
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have one : ∀ s z (G : Z → Y), 𝔼 a, χ (pre e (update G z a) s z ∈ S) ≤ nz e S z / Fintype.card Y :=
    fun s z G => by
      rw [Fintype.expect_eq_sum_div_card]
      simp only [pre, update_self]
      exact le_of_eq (congrArg (· / _)
        ((Equiv.subLeft (e s).1).sum_comp fun y => χ (e.symm (y, z) ∈ S)))
  have two : ∀ s z z', 𝔼 G : Z → Y, χ (z ≠ z') * (χ (pre e G s z ∈ S) * χ (pre e G s z' ∈ S)) ≤
      nz e S z / Fintype.card Y * (nz e S z' / Fintype.card Y) := fun s z z' => by
    have := nz_nonneg e S z
    have := nz_nonneg e S z'
    by_cases h : z ≠ z'
    · simp only [χ_pos h, one_mul]
      refine (touch (fun G : Z → Y => G z') (fun G a => update G z' a) (by simp) (by simp) _
        (fun G a => by simp only [pre, update_of_ne h]) _ _ fun G _ => one s z' G).trans ?_
      rw [← expect_mul]
      gcongr
      rw [resample (fun G : Z → Y => G z) (fun G a => update G z a) (by simp) (by simp)]
      exact expect_le univ_nonempty fun G _ => one s z G
    · simp only [χ_neg h, zero_mul, Fintype.expect_const]; positivity
  simp only [col, expect_sum_comm]
  refine (sum_le_sum fun s _ => sum_le_sum fun z _ => sum_le_sum fun z' _ => two s z z').trans
    (le_of_eq ?_)
  simp only [← mul_sum, ← sum_mul, ← sum_div, sum_nz, sum_const, card_univ, Fintype.card_congr e,
    Fintype.card_prod, nsmul_eq_mul]
  push_cast; field_simp
end Level

variable {N St C : Type} [Fintype N] [DecidableEq N] [Fintype St] [DecidableEq St] [Fintype C]
  [Nonempty C] {Y Z : N → Type} [∀ τ, Fintype (Y τ)] [∀ τ, AddCommGroup (Y τ)]
  [∀ τ, Fintype (Z τ)] [∀ τ, DecidableEq (Z τ)] [∀ τ, Nonempty (Z τ)]

/-- names τ form a forest under par, with level lvl; round τ parses a state as (y, z) -/
structure Sys (N St : Type) (Y Z : N → Type) where
  par : N → Option N
  lvl : N → ℕ
  hl : ∀ τ, (par τ).elim 0 (lvl · + 1) = lvl τ
  e : ∀ τ, St ≃ Y τ × Z τ
  st0 : St

/-- the oracles G(τ,.), H(τ,.) -/
abbrev Or (N St C : Type) (Y Z : N → Type) := ∀ τ, (Z τ → Y τ) × (St → Z τ × C)

variable (P : Sys N St Y Z)
def back (ω : Or N St C Y Z) (τ : N) (s : St) : St := pre (P.e τ) (ω τ).1 s ((ω τ).2 s).1

/-- the verifier's backward run from state s at name o ends in st0 and reads challenges cs -/
inductive Valid (ω : Or N St C Y Z) : Option N → St → List C → Prop
  | root : Valid ω none P.st0 []
  | step {τ s cs} : Valid ω (P.par τ) (back P ω τ s) cs → Valid ω (some τ) s (((ω τ).2 s).2 :: cs)

/-- completeness of one round -/
theorem forward {ω : Or N St C Y Z} {τ y z cs ν c} (h : Valid P ω (P.par τ) ((P.e τ).symm (y, z)) cs)
    (hH : (ω τ).2 ((P.e τ).symm (y + (ω τ).1 z, ν)) = (z, c)) :
    Valid P ω (some τ) ((P.e τ).symm (y + (ω τ).1 z, ν)) (c :: cs) := by
  have := Valid.step (s := (P.e τ).symm (y + (ω τ).1 z, ν)) (cs := cs) (τ := τ) (ω := ω) (P := P)
    (by simpa [back, pre, hH] using h)
  rwa [hH] at this

variable {P}
lemma Valid.uniq {ω : Or N St C Y Z} {o s cs} (h : Valid P ω o s cs) :
    ∀ {cs'}, Valid P ω o s cs' → cs = cs' := by
  induction h with
  | root => intro _ h; cases h; rfl
  | step _ ih => intro _ h; cases h with | step h => rw [ih h]

lemma Valid.loc {ω ω' : Or N St C Y Z} {n} (hω : ∀ σ, P.lvl σ < n → ω σ = ω' σ) {o s cs}
    (h : Valid P ω o s cs) (ho : o.elim 0 (P.lvl · + 1) ≤ n) : Valid P ω' o s cs := by
  induction h with
  | root => exact .root
  | @step τ s cs _ ih =>
    have e := hω τ ho
    have := ih (by rw [P.hl]; exact le_of_lt ho)
    rw [e]
    exact .step (by simpa only [back, e] using this)

lemma valid_upd (ω : Or N St C Y Z) (τ a s cs) :
    Valid P (update ω τ a) (P.par τ) s cs ↔ Valid P ω (P.par τ) s cs := by
  have h : ∀ σ, P.lvl σ < P.lvl τ → update ω τ a σ = ω σ := fun σ h =>
    update_of_ne (by rintro rfl; omega) _ _
  exact ⟨fun v => v.loc h (P.hl τ).le, fun v => v.loc (fun σ l => (h σ l).symm) (P.hl τ).le⟩

variable (P)
open Classical in
/-- S ω o: the valid states at name o, queried or not -/
noncomputable def S (ω : Or N St C Y Z) (o : Option N) : Finset St :=
  univ.filter fun s => ∃ cs, Valid P ω o s cs

lemma mem_S {ω : Or N St C Y Z} {o s} : s ∈ S P ω o ↔ ∃ cs, Valid P ω o s cs := by simp [S]
lemma S_upd (ω : Or N St C Y Z) (τ a) : S P (update ω τ a) (P.par τ) = S P ω (P.par τ) := by
  ext s; simp only [mem_S, valid_upd]
lemma S_some (ω : Or N St C Y Z) (τ) :
    ((S P ω (some τ)).card : ℝ) = ∑ s, χ (back P ω τ s ∈ S P ω (P.par τ)) := by
  rw [← sum_χ]
  refine sum_congr rfl fun s _ => congrArg χ (propext ?_)
  simp only [mem_S]
  exact ⟨fun ⟨_, h⟩ => by cases h with | step h => exact ⟨_, h⟩, fun ⟨_, h⟩ => ⟨_, .step h⟩⟩
lemma S_none (ω : Or N St C Y Z) : (S P ω none).card ≤ 1 :=
  card_le_one.2 fun a ha b hb => by
    obtain ⟨_, h⟩ := (mem_S P).1 ha
    obtain ⟨_, h'⟩ := (mem_S P).1 hb
    cases h; cases h'; rfl

/-- the H-query (τ,s) is valid and its challenge is bad for its unique history -/
def Flip (Bad : N → List C → C → Prop) (ω : Or N St C Y Z) (τ : N) (s : St) : Prop :=
  ∃ cs, Valid P ω (P.par τ) (back P ω τ s) cs ∧ Bad τ cs ((ω τ).2 s).2

def setH (τ : N) (s : St) (ω : Or N St C Y Z) (a : Z τ × C) : Or N St C Y Z :=
  update ω τ ((ω τ).1, update (ω τ).2 s a)

/-- adversary: formed names and H-queries, each independent of its own answer -/
structure Adv (C : Type) where
  Fm : Or N St C Y Z → Finset N
  Qs : Or N St C Y Z → N → Finset St
  hF : ∀ ω τ a, τ ∈ Fm (update ω τ a) ↔ τ ∈ Fm ω
  hQ : ∀ ω τ s a, s ∈ Qs (setH τ s ω a) τ ↔ s ∈ Qs ω τ
  sub : ∀ ω τ, ∀ s ∈ Qs ω τ, τ ∈ Fm ω
  up : ∀ ω, ∀ τ ∈ Fm ω, ∀ σ, P.par τ = some σ → σ ∈ Fm ω

/-- **Nonce-chain theorem** (named oracles). η = max ε_i 2^-g_i, k ≥ 2^g X²/2^(u+1). -/
theorem nonce_chain (A : Adv P C) (Bad : N → List C → C → Prop) (ε : N → ℝ) (η k Λ B tF : ℝ) (X : ℕ → ℝ)
    (hε : ∀ τ cs, 𝔼 c, χ (Bad τ cs c) ≤ ε τ) (hη : ∀ τ, ε τ / Fintype.card (Z τ) ≤ η) (η0 : 0 ≤ η)
    (X0 : ∀ i, 1 ≤ X i) (X1 : ∀ i, X i ≤ X (i+1))
    (X2 : ∀ i, Λ ≤ (X (i+1) - X i) ^ 2 / (X (i+1) + X i))
    (hk : ∀ τ, Fintype.card (Z τ) * X (P.lvl τ) ^ 2 / Fintype.card (Y τ) / 2 ≤ k)
    (hB : ∀ ω, ∑ τ, ((A.Qs ω τ).card : ℝ) + k * (A.Fm ω).card ≤ B) (hF : ∀ ω, (A.Fm ω).card ≤ tF) :
    𝔼 ω, χ (∃ τ, ∃ s ∈ A.Qs ω τ, Flip P Bad ω τ s) ≤ η * B + tF * Real.exp (-Λ) := by
  let Sm (ω : Or N St C Y Z) (τ : N) : Prop := ((S P ω (P.par τ)).card : ℝ) ≤ X (P.lvl τ)
  have Su : ∀ ω τ a, Sm (update ω τ a) τ ↔ Sm ω τ := fun ω τ a => by simp only [Sm, S_upd]
  have nn : ∀ p q, 0 ≤ χ p * χ q := fun p q => mul_nonneg (χ_nonneg _) (χ_nonneg _)
  have pt : ∀ ω, χ (∃ τ, ∃ s ∈ A.Qs ω τ, Flip P Bad ω τ s) ≤
      ∑ τ, (∑ s, χ (s ∈ A.Qs ω τ ∧ Sm ω τ) * χ (Flip P Bad ω τ s) +
        χ (τ ∈ A.Fm ω ∧ Sm ω τ) * χ (X (P.lvl τ + 1) ≤ (S P ω (some τ)).card)) := fun ω => by
    have n1 : ∀ τ, 0 ≤ ∑ s, χ (s ∈ A.Qs ω τ ∧ Sm ω τ) * χ (Flip P Bad ω τ s) :=
      fun τ => sum_nonneg fun _ _ => nn _ _
    refine χ_le (sum_nonneg fun τ _ => add_nonneg (n1 τ) (nn _ _)) ?_
    rintro ⟨τ, s, hs, hf⟩
    by_cases hb : ∃ σ, (σ ∈ A.Fm ω ∧ Sm ω σ) ∧ X (P.lvl σ + 1) ≤ (S P ω (some σ)).card
    · obtain ⟨σ, a, b⟩ := hb
      refine le_trans ?_ (single_le_sum (fun τ _ => add_nonneg (n1 τ) (nn _ _)) (mem_univ σ))
      rw [χ_pos a, χ_pos b]; linarith [n1 σ]
    · have all : ∀ n σ, P.lvl σ = n → σ ∈ A.Fm ω → Sm ω σ := by
        intro n
        induction n using Nat.strong_induction_on with | _ n ih => ?_
        intro σ hn hσ
        have hl := P.hl σ
        unfold Sm
        rcases hp : P.par σ with _ | ρ
        · exact le_trans (by exact_mod_cast S_none P ω) (X0 _)
        · rw [hp] at hl
          have hl' : P.lvl ρ + 1 = P.lvl σ := hl
          have hρ := A.up ω σ hσ ρ hp
          rw [← hl']
          by_contra h
          exact hb ⟨ρ, ⟨hρ, ih _ (by omega) ρ rfl hρ⟩, (not_le.1 h).le⟩
      refine le_trans ?_ (single_le_sum (fun τ _ => add_nonneg (n1 τ) (nn _ _)) (mem_univ τ))
      refine le_trans ?_ (le_add_of_nonneg_right (nn _ _))
      refine le_trans ?_ (single_le_sum (fun s _ => nn _ _) (mem_univ s))
      rw [χ_pos ⟨hs, all _ τ rfl (A.sub ω τ s hs)⟩, χ_pos hf, one_mul]
  have tch := fun τ => touch (fun ω : Or N St C Y Z => ω τ) (fun ω a => update ω τ a) (by simp)
    (by simp) (fun ω => τ ∈ A.Fm ω ∧ Sm ω τ) fun ω a => by simp only [A.hF, Su]
  have t1 : ∀ τ, 𝔼 ω, χ (τ ∈ A.Fm ω ∧ Sm ω τ) * χ (X (P.lvl τ + 1) ≤ (S P ω (some τ)).card) ≤
      𝔼 ω, χ (τ ∈ A.Fm ω) * Real.exp (-Λ) := fun τ => by
    refine (tch τ _ (fun _ => Real.exp (-Λ)) fun ω h => ?_).trans (expect_le_expect fun ω _ => by
      gcongr; exact χ_mono And.left)
    simp only [S_some, S_upd, back, update_self]
    rw [← univ_product_univ, expect_product]
    exact expect_le univ_nonempty fun G _ => (tail _ _ G (by linarith [X0 (P.lvl τ)]) (X1 _) h.2).trans
      (Real.exp_le_exp.2 (neg_le_neg (X2 _)))
  have t2 : ∀ τ s, 𝔼 ω, χ (s ∈ A.Qs ω τ ∧ Sm ω τ) * χ (Flip P Bad ω τ s) ≤
      𝔼 ω, η * (χ (s ∈ A.Qs ω τ) + χ (τ ∈ A.Fm ω ∧ Sm ω τ) *
        (col (P.e τ) (S P ω (P.par τ)) (ω τ).1 s / 2)) := fun τ s => by
    refine (touch (fun ω : Or N St C Y Z => (ω τ).2 s) (setH τ s) (by simp [setH])
      (by simp [setH]) _ (fun ω a => and_congr (A.hQ _ _ _ _) (Su _ _ _)) _
      (fun ω => η * (1 + col (P.e τ) (S P ω (P.par τ)) (ω τ).1 s / 2)) fun ω _ => ?_).trans
      (expect_le_expect fun ω _ => ?_)
    · refine le_trans (expect_le_expect fun a _ => χ_mono ?_) ((flip_le (P.e τ) (S P ω (P.par τ))
        (ω τ).1 s (fun z c => ∃ cs, Valid P ω (P.par τ) (pre (P.e τ) (ω τ).1 s z) cs ∧ Bad τ cs c)
        (ε := ε τ) fun z hz => ?_).trans (mul_le_mul (hη τ) (mult_le _ _ _ _)
          (sum_nonneg fun _ _ => χ_nonneg _) η0))
      · simp only [Flip, setH, valid_upd, back, update_self]
        exact fun ⟨cs, h1, h2⟩ => ⟨(mem_S P).2 ⟨cs, h1⟩, cs, h1, h2⟩
      · obtain ⟨cs, h⟩ := (mem_S P).1 hz
        exact le_trans (expect_le_expect fun c _ => χ_mono fun ⟨_, h1, h2⟩ => h1.uniq h ▸ h2) (hε τ cs)
    · by_cases h : s ∈ A.Qs ω τ ∧ Sm ω τ
      · rw [χ_pos h, χ_pos h.1, χ_pos ⟨A.sub _ _ _ h.1, h.2⟩]; simp
      · rw [χ_neg h, zero_mul]
        exact mul_nonneg η0 (add_nonneg (χ_nonneg _) (mul_nonneg (χ_nonneg _)
          (div_nonneg (col_nonneg _ _ _ _) two_pos.le)))
  have t3 : ∀ τ, 𝔼 ω, χ (τ ∈ A.Fm ω ∧ Sm ω τ) *
      ((∑ s, col (P.e τ) (S P ω (P.par τ)) (ω τ).1 s) / 2) ≤ 𝔼 ω, χ (τ ∈ A.Fm ω) * k := fun τ => by
    have k0 : 0 ≤ k := le_trans (by positivity) (hk τ)
    refine (tch τ _ (fun _ => k) fun ω h => ?_).trans (expect_le_expect fun ω _ => by
      gcongr; exact χ_mono And.left)
    simp only [S_upd, update_self]
    rw [← univ_product_univ, expect_product]
    simp only [Fintype.expect_const, ← expect_div]
    refine le_trans ?_ (hk τ)
    gcongr
    refine (ex_col _ _).trans ?_
    gcongr
    exact h.2
  refine (expect_le_expect fun ω _ => pt ω).trans ?_
  have fin : ∀ τ, 𝔼 ω, (∑ s, χ (s ∈ A.Qs ω τ ∧ Sm ω τ) * χ (Flip P Bad ω τ s) +
        χ (τ ∈ A.Fm ω ∧ Sm ω τ) * χ (X (P.lvl τ + 1) ≤ (S P ω (some τ)).card)) ≤
      𝔼 ω, (η * ((A.Qs ω τ).card + χ (τ ∈ A.Fm ω) * k) + χ (τ ∈ A.Fm ω) * Real.exp (-Λ)) := fun τ => by
    rw [expect_add_distrib, expect_add_distrib, expect_sum_comm]
    refine add_le_add ((sum_le_sum fun s _ => t2 τ s).trans ?_) (t1 τ)
    rw [← expect_sum_comm]
    simp only [← mul_sum, sum_add_distrib, ← sum_div, sum_χ, ← mul_expect, expect_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (t3 τ)) η0
  rw [expect_sum_comm]
  refine (sum_le_sum fun τ _ => fin τ).trans ?_
  rw [← expect_sum_comm]
  refine expect_le univ_nonempty fun ω _ => ?_
  simp only [← mul_sum, sum_add_distrib, ← sum_mul, sum_χ]
  have := hB ω
  gcongr
  · linarith
  · exact hF ω

/-- population bound X_i = (4+8i)², failure e^-98 per formed name -/
theorem population_gap (i : ℕ) : (98 : ℝ) ≤ ((4 + 8 * ((i + 1 : ℕ) : ℝ)) ^ 2 - (4 + 8 * i) ^ 2) ^ 2 /
    ((4 + 8 * ((i + 1 : ℕ) : ℝ)) ^ 2 + (4 + 8 * i) ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ i := by positivity
  push_cast; nlinarith [mul_nonneg this this]

lemma exp_neg_98 : Real.exp (-98) ≤ 1 / 2 ^ 141 := by
  have h : Real.exp (-98) ≤ Real.exp (-(141 * Real.log 2)) :=
    Real.exp_le_exp.2 (by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith)
  refine h.trans (le_of_eq ?_)
  rw [Real.exp_neg, show (141 : ℝ) * Real.log 2 = Real.log (2 ^ 141) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity), one_div]

/-- an accepted chain that ends live contains a flip among the verifier's own queries -/
theorem flip_of_live (Bad : N → List C → C → Prop) (D : Option N → List C → Prop) (D0 : D none [])
    (hD : ∀ τ cs c, D (P.par τ) cs → ¬ Bad τ cs c → D (some τ) (c :: cs)) (ω : Or N St C Y Z)
    (V : N → St → Prop) (hV : ∀ τ s σ, V τ s → P.par τ = some σ → V σ (back P ω τ s))
    {o s cs} (h : Valid P ω o s cs) (ho : ∀ τ, o = some τ → V τ s) (hl : ¬ D o cs) :
    ∃ τ s, V τ s ∧ Flip P Bad ω τ s := by
  induction h with
  | root => exact absurd D0 hl
  | @step τ s cs h ih =>
    by_cases hb : Bad τ cs ((ω τ).2 s).2
    · exact ⟨τ, s, ho τ rfl, cs, h, hb⟩
    · exact ih (fun σ e => hV τ s σ (ho τ rfl) e) fun d => hl (hD _ _ _ d hb)

/-- queries: form τ, G(τ,z), H(τ,s) -/
abbrev Qu (N St : Type) (Z : N → Type) := Σ τ : N, Option (Z τ ⊕ St)
def An (C : Type) (Y : N → Type) : Qu N St Z → Type
  | ⟨_, none⟩ => Unit
  | ⟨τ, some (.inl _)⟩ => Y τ
  | ⟨τ, some (.inr _)⟩ => Z τ × C
def ans (ω : Or N St C Y Z) : ∀ q : Qu N St Z, An C Y q
  | ⟨_, none⟩ => ()
  | ⟨τ, some (.inl z)⟩ => (ω τ).1 z
  | ⟨τ, some (.inr s)⟩ => (ω τ).2 s

open Classical in
/-- every adaptive query algorithm that also touches the parent of each name it touches -/
noncomputable def ofDT (a : DT (Qu N St Z) (An C Y))
    (h : ∀ ω, ∀ q ∈ a.trace (ans ω), ∀ σ, P.par q.1 = some σ → ∃ q' ∈ a.trace (ans ω), q'.1 = σ) :
    Adv P C where
  Fm ω := univ.filter fun τ => ∃ q ∈ a.trace (ans ω), q.1 = τ
  Qs ω τ := univ.filter fun s => ∃ q ∈ a.trace (ans ω), q = ⟨τ, some (.inr s)⟩
  hF ω τ x := by
    simp only [mem_filter, mem_univ, true_and]
    refine DT.touch _ _ _ ?_ a
    rintro ⟨σ, _ | z | s⟩ hq <;> simp only [ans, update_of_ne hq] <;> rfl
  hQ ω τ s x := by
    simp only [mem_filter, mem_univ, true_and]
    refine DT.touch _ _ _ ?_ a
    rintro ⟨σ, o⟩ hq
    by_cases e : σ = τ
    · subst e
      rcases o with _ | z | s' <;> simp only [ans, setH, update_self]
      · rfl
      · rfl
      · exact update_of_ne (by rintro rfl; exact hq rfl) _ _
    · rcases o with _ | z | s' <;> simp only [ans, setH, update_of_ne e] <;> rfl
  sub ω τ s hs := by
    obtain ⟨q, h1, h2⟩ := (mem_filter.1 hs).2
    exact mem_filter.2 ⟨mem_univ _, q, h1, by rw [h2]⟩
  up ω τ hτ σ e := by
    obtain ⟨q, h1, rfl⟩ := (mem_filter.1 hτ).2
    exact mem_filter.2 ⟨mem_univ _, h ω q h1 σ e⟩

/-- **Nonce-chain theorem, concrete.** t queries in all (forming, G, H; verifier included), names are formed
together with their parents, R rounds (levels 0..R-1): Pr[flip] ≤ t η max(1,k) + t 2^-141,
where k ≥ |Z| X² / (2 |Y|) in every round and X = 64 R². -/
theorem nonce_chain_bound (a : DT (Qu N St Z) (An C Y)) (t R : ℕ)
    (ht : ∀ ω : Or N St C Y Z, (a.trace (ans ω)).length ≤ t)
    (h : ∀ ω : Or N St C Y Z, ∀ q ∈ a.trace (ans ω), ⟨q.1, none⟩ ∈ a.trace (ans ω) ∧
      ∀ σ, P.par q.1 = some σ → ⟨σ, none⟩ ∈ a.trace (ans ω))
    (Bad : N → List C → C → Prop) (ε : N → ℝ) (η k : ℝ)
    (hε : ∀ τ cs, 𝔼 c, χ (Bad τ cs c) ≤ ε τ) (hη : ∀ τ, ε τ / Fintype.card (Z τ) ≤ η) (η0 : 0 ≤ η)
    (hR : ∀ τ, P.lvl τ < R)
    (hk : ∀ τ, Fintype.card (Z τ) * (64 * R ^ 2 : ℝ) ^ 2 / Fintype.card (Y τ) / 2 ≤ k) :
    𝔼 ω, χ (∃ τ s, ⟨τ, some (.inr s)⟩ ∈ a.trace (ans ω) ∧ Flip P Bad ω τ s) ≤
      η * (max 1 k * t) + t / 2 ^ 141 := by
  classical
  let A := ofDT P a fun ω q hq σ e => ⟨_, (h ω q hq).2 σ e, rfl⟩
  have cnt : ∀ ω, ∑ τ, ((A.Qs ω τ).card : ℝ) + (A.Fm ω).card ≤ t := fun ω => by
    have e : ((a.trace (ans ω)).toFinset.card : ℝ) ≤ t := by
      exact_mod_cast (List.toFinset_card_le _).trans (ht ω)
    refine le_trans ?_ e
    simp only [← sum_χ, ← sum_add_distrib, Fintype.sum_sigma, Fintype.sum_option,
      Fintype.sum_sum_type]
    refine sum_le_sum fun τ _ => ?_
    rw [add_comm]
    refine add_le_add (χ_mono fun hτ => ?_) (le_trans (sum_le_sum fun s _ => χ_mono fun hs => ?_)
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => χ_nonneg _)))
    · obtain ⟨q, h1, rfl⟩ := (mem_filter.1 hτ).2
      exact List.mem_toFinset.2 (h ω q h1).1
    · obtain ⟨q, h1, rfl⟩ := (mem_filter.1 hs).2
      exact List.mem_toFinset.2 h1
  have q0 : ∀ ω, 0 ≤ ∑ τ, ((A.Qs ω τ).card : ℝ) := fun ω => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have last : η * (max 1 k * t) + t * Real.exp (-98) ≤ η * (max 1 k * t) + t / 2 ^ 141 := by
    have := mul_le_mul_of_nonneg_left exp_neg_98 (Nat.cast_nonneg (α := ℝ) t)
    rw [mul_one_div] at this; linarith
  refine le_trans (le_trans (expect_le_expect fun ω _ => χ_mono fun ⟨τ, s, h1, h2⟩ =>
    ⟨τ, s, mem_filter.2 ⟨mem_univ _, _, h1, rfl⟩, h2⟩)
    (nonce_chain P A Bad ε η k 98 _ t (fun i => (4 + 8 * i) ^ 2) hε hη η0 (fun i => ?_) (fun i => ?_) population_gap
      (fun τ => le_trans ?_ (hk τ)) (fun ω => ?_) fun ω => (le_add_of_nonneg_left (q0 ω)).trans (cnt ω))) last
  · have : (0 : ℝ) ≤ i := by positivity
    nlinarith
  · gcongr; omega
  · have h1 : ((P.lvl τ : ℝ) + 1) ≤ R := by exact_mod_cast hR τ
    have h2 : (0 : ℝ) ≤ P.lvl τ := by positivity
    have h3 : (4 + 8 * (P.lvl τ : ℝ)) ^ 2 ≤ 64 * R ^ 2 := by nlinarith
    gcongr
  · have h1 := le_max_left 1 k
    have h2 := le_max_right 1 k
    have h3 : (0 : ℝ) ≤ (A.Fm ω).card := Nat.cast_nonneg _
    have h4 := cnt ω
    have h5 := q0 ω
    generalize ((A.Fm ω).card : ℝ) = u at *
    generalize ∑ τ, ((A.Qs ω τ).card : ℝ) = w at *
    nlinarith

/-- **Soundness of the chain**: an accepted final state whose backward run V was queried is live
with at most the same probability. -/
theorem chain_sound (a : DT (Qu N St Z) (An C Y)) (t R : ℕ)
    (ht : ∀ ω : Or N St C Y Z, (a.trace (ans ω)).length ≤ t)
    (h : ∀ ω : Or N St C Y Z, ∀ q ∈ a.trace (ans ω), ⟨q.1, none⟩ ∈ a.trace (ans ω) ∧
      ∀ σ, P.par q.1 = some σ → ⟨σ, none⟩ ∈ a.trace (ans ω))
    (Bad : N → List C → C → Prop) (ε : N → ℝ) (η k : ℝ)
    (hε : ∀ τ cs, 𝔼 c, χ (Bad τ cs c) ≤ ε τ) (hη : ∀ τ, ε τ / Fintype.card (Z τ) ≤ η) (η0 : 0 ≤ η)
    (hR : ∀ τ, P.lvl τ < R)
    (hk : ∀ τ, Fintype.card (Z τ) * (64 * R ^ 2 : ℝ) ^ 2 / Fintype.card (Y τ) / 2 ≤ k)
    (D : Option N → List C → Prop) (D0 : D none [])
    (hD : ∀ τ cs c, D (P.par τ) cs → ¬ Bad τ cs c → D (some τ) (c :: cs)) :
    𝔼 ω, χ (∃ V : N → St → Prop, (∀ τ s, V τ s → ⟨τ, some (.inr s)⟩ ∈ a.trace (ans ω) ∧
        ∀ σ, P.par τ = some σ → V σ (back P ω τ s)) ∧
        ∃ τ s cs, V τ s ∧ Valid P ω (some τ) s cs ∧ ¬ D (some τ) cs) ≤
      η * (max 1 k * t) + t / 2 ^ 141 := by
  refine le_trans (expect_le_expect fun ω _ => χ_mono ?_) (nonce_chain_bound P a t R ht h Bad ε η k hε hη η0 hR hk)
  rintro ⟨V, hV, τ, s, cs, h1, h2, h3⟩
  obtain ⟨τ', s', a1, a2⟩ := flip_of_live P Bad D D0 hD ω V (fun τ s σ h e => (hV τ s h).2 σ e) h2
    (fun _ e => by cases e; exact h1) h3
  exact ⟨τ', s', (hV _ _ a1).1, a2⟩

/-- **Soundness of the chain at the lengths of Theorem 7.** At most 200 rounds, targets with at most G values and
at least 2^42 G² states (b ≥ 2g + 42 bits for G = 2^g): the error is t η + t 2^-141. -/
theorem chain_sound_short (a : DT (Qu N St Z) (An C Y)) (t G : ℕ)
    (ht : ∀ ω : Or N St C Y Z, (a.trace (ans ω)).length ≤ t)
    (h : ∀ ω : Or N St C Y Z, ∀ q ∈ a.trace (ans ω), ⟨q.1, none⟩ ∈ a.trace (ans ω) ∧
      ∀ σ, P.par q.1 = some σ → ⟨σ, none⟩ ∈ a.trace (ans ω))
    (Bad : N → List C → C → Prop) (ε : N → ℝ) (η : ℝ)
    (hε : ∀ τ cs, 𝔼 c, χ (Bad τ cs c) ≤ ε τ) (hη : ∀ τ, ε τ / Fintype.card (Z τ) ≤ η) (η0 : 0 ≤ η)
    (hR : ∀ τ, P.lvl τ < 200) (hG : ∀ τ, Fintype.card (Z τ) ≤ G) (hb : 2 ^ 42 * G ^ 2 ≤ Fintype.card St)
    (D : Option N → List C → Prop) (D0 : D none [])
    (hD : ∀ τ cs c, D (P.par τ) cs → ¬ Bad τ cs c → D (some τ) (c :: cs)) :
    𝔼 ω, χ (∃ V : N → St → Prop, (∀ τ s, V τ s → ⟨τ, some (.inr s)⟩ ∈ a.trace (ans ω) ∧
        ∀ σ, P.par τ = some σ → V σ (back P ω τ s)) ∧
        ∃ τ s cs, V τ s ∧ Valid P ω (some τ) s cs ∧ ¬ D (some τ) cs) ≤
      η * t + t / 2 ^ 141 := by
  have := chain_sound P a t 200 ht h Bad ε η 1 hε hη η0 hR (fun τ => ?_) D D0 hD
  · simpa using this
  have hY : (0 : ℝ) < Fintype.card (Y τ) := by exact_mod_cast Fintype.card_pos
  have hZ : (0 : ℝ) < Fintype.card (Z τ) := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card (Z τ) : ℝ) ≤ G := by exact_mod_cast hG τ
  have h2 : (2 : ℝ) ^ 42 * G ^ 2 ≤ Fintype.card (Y τ) * Fintype.card (Z τ) := by
    rw [Fintype.card_congr (P.e τ), Fintype.card_prod] at hb; exact_mod_cast hb
  have h3 : (2 : ℝ) ^ 42 * Fintype.card (Z τ) ≤ Fintype.card (Y τ) := by
    refine le_of_mul_le_mul_right ?_ hZ
    have : (Fintype.card (Z τ) : ℝ) * Fintype.card (Z τ) ≤ G ^ 2 := by nlinarith
    nlinarith
  rw [div_div, div_le_one (by positivity)]
  push_cast; nlinarith

/-- the honest attempt in a first round: form τ, ask for the mask, and try the nonce ν -/
def attempt (τ : N) (ν : Z τ) : DT (Qu N St Z) (An C Y) :=
  .ask ⟨τ, none⟩ fun _ => .ask ⟨τ, some (.inl (P.e τ P.st0).2)⟩ fun g : Y τ =>
    .ask ⟨τ, some (.inr ((P.e τ).symm ((P.e τ P.st0).1 + g, ν)))⟩ fun _ => .stop

/-- the attempt is an adversary of three queries in the sense of nonce_chain_bound -/
theorem attempt_ok (τ : N) (hτ : P.par τ = none) (ν : Z τ) (ω : Or N St C Y Z) :
    ((attempt P τ ν).trace (ans ω)).length ≤ 3 ∧ ∀ q ∈ (attempt P τ ν).trace (ans ω),
      ⟨q.1, none⟩ ∈ (attempt P τ ν).trace (ans ω) ∧
        ∀ σ, P.par q.1 = some σ → ⟨σ, none⟩ ∈ (attempt P τ ν).trace (ans ω) := by
  refine ⟨le_rfl, fun q hq => ?_⟩
  simp only [attempt, DT.trace, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
  rcases hq with rfl | rfl | rfl <;> exact ⟨.inl rfl, fun σ e => by rw [hτ] at e; cases e⟩

/-- **The first term is needed.** Three queries flip a first round with probability at least ε / |Z|, where ε is
the density of its bad set. -/
theorem attempt_flips (τ : N) (hτ : P.par τ = none) (ν : Z τ) (Bad : N → List C → C → Prop) :
    (𝔼 c, χ (Bad τ [] c)) / Fintype.card (Z τ) ≤
      𝔼 ω, χ (∃ τ' s, ⟨τ', some (.inr s)⟩ ∈ (attempt P τ ν).trace (ans ω) ∧ Flip P Bad ω τ' s) := by
  classical
  let st (ω : Or N St C Y Z) : St := (P.e τ).symm ((P.e τ P.st0).1 + (ω τ).1 (P.e τ P.st0).2, ν)
  have h1 : ∀ ω, χ (((ω τ).2 (st ω)).1 = (P.e τ P.st0).2 ∧ Bad τ [] ((ω τ).2 (st ω)).2) ≤
      χ (∃ τ' s, ⟨τ', some (.inr s)⟩ ∈ (attempt P τ ν).trace (ans ω) ∧ Flip P Bad ω τ' s) := fun ω =>
    χ_mono fun ⟨a, b⟩ => ⟨τ, st ω, by simp [attempt, DT.trace, ans, st], [], by
      have : back P ω τ (st ω) = P.st0 := by
        rw [back, a]; simp [pre, st]
      rw [this, hτ]; exact .root, b⟩
  refine le_trans (le_of_eq ?_) (expect_le_expect fun ω _ => h1 ω)
  rw [resample (fun ω : Or N St C Y Z => ω τ) (fun ω a => update ω τ a) (by simp) (by simp)]
  simp only [st, update_self, Fintype.expect_const]
  rw [← univ_product_univ, expect_product]
  have one : ∀ s : St, 𝔼 H : St → Z τ × C, χ ((H s).1 = (P.e τ P.st0).2 ∧ Bad τ [] (H s).2) =
      (𝔼 c, χ (Bad τ [] c)) / Fintype.card (Z τ) := fun s => by
    rw [resample (fun H : St → Z τ × C => H s) (fun H a => update H s a) (by simp) (by simp)]
    simp only [update_self, Fintype.expect_const]
    rw [← univ_product_univ, expect_product]
    simp only [χ_and, ← mul_expect, ← expect_mul]
    rw [Fintype.expect_eq_sum_div_card, sum_eq_single (P.e τ P.st0).2 (fun z _ h => χ_neg h) (by simp), χ_pos rfl]
    ring
  simp only [one, Fintype.expect_const]

/-- The adversary sees the whole answer of H: its next query may be any function of target and challenge. -/
theorem sees_answer (ω : Or N St C Y Z) (τ : N) (s : St) (f : Z τ × C → Qu N St Z) :
    (DT.ask (An := An C Y) ⟨τ, some (.inr s)⟩ fun a => .ask (f a) fun _ => .stop).trace (ans ω) =
      [⟨τ, some (.inr s)⟩, f ((ω τ).2 s)] := rfl
end Chain
#print axioms Chain.attempt_flips
#print axioms Chain.nonce_chain_bound
#print axioms Chain.nonce_chain
#print axioms Chain.population_gap
#print axioms Chain.forward
#print axioms Chain.flip_of_live
#print axioms Chain.ofDT
#print axioms Chain.chain_sound
#print axioms Chain.chain_sound_short
