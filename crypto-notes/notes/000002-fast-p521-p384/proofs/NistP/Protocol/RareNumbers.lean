import NistP.Protocol.UndecidedHalf
import NistP.Protocol.UndecidedKey
import NistP.Spec.P384
import NistP.Spec.P521

/-!
# From the relations of a chain to numbers

The side conditions of the counts are gathered in one decidable statement, to be evaluated for each routine.
-/
namespace NistP.Vartime
open Finset Curve Api
variable {C : Curve} {g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C} {γ : C.S} {c c₂ c' E F top b : ℕ}
  {T : Finset C.S} {dom : ℤ → ℤ → ℤ × ℤ × ℤ → Prop} {su : Hint → C.S → C.S → C.Point → C.Point → Setup C}

theorem odd_in_plainDom {l a b : ℕ} (ha : a ≤ l) (hb : b ≤ l) (k₀ k₁ : ℤ) (h₀ : k₀ % 2 = 1) (_ : k₁ % 2 = 1)
    (b₀ : |k₀| ≤ 2 ^ a) (b₁ : |k₁| ≤ 2 ^ b) : ∃ τ, plainDom l k₀ k₁ τ :=
  ⟨_, b₀.trans (pow_le_pow_right₀ one_le_two ha), b₁.trans (pow_le_pow_right₀ one_le_two hb), .inl h₀, rfl⟩

theorem odd_in_oddDom {l a b : ℕ} (ha : a ≤ l) (hb : b ≤ l) (k₀ k₁ : ℤ) (h₀ : k₀ % 2 = 1) (h₁ : k₁ % 2 = 1)
    (b₀ : |k₀| ≤ 2 ^ a) (b₁ : |k₁| ≤ 2 ^ b) : ∃ τ, oddDom l k₀ k₁ τ :=
  ⟨_, b₀.trans (pow_le_pow_right₀ one_le_two ha), b₁.trans (pow_le_pow_right₀ one_le_two hb), h₀, h₁,
    List.mem_cons_self⟩

/-- `t` bounds the number of refused scalars, `2^d` the number of digests. -/
def NearNumbers (p : Params) (c c₂ c' E F top t b w p₀ p₁ d k k' k'' : ℕ) : Prop :=
  let h := halfBits p
  let N := (top + 1) * ((2 * E + 1) ^ 2 * (2 * F + 1) ^ 2)
  (1 ≤ h ∧ 2 * h ≤ p.bits ∧ p.bits - h ≤ b ∧ h ≤ b ∧ 2 ^ d ≤ p.n) ∧
  (2 ^ (h - p₁) + E < 2 ^ h ∧ 2 ^ (h - p₁) + E + (2 ^ (p.bits - h - p₁) + E) * 2 ^ h < p.n) ∧
  (2 ^ (c₂ - p₁) + F < 2 ^ c ∧ 2 ^ (c₂ - p₁) + F + (2 ^ (c' - p₁) + F) * 2 ^ c < p.n) ∧
  (2 ^ (c₂ - p₀) + F < 2 ^ c ∧ 2 ^ (c₂ - p₀) + F + (2 ^ (c' - p₀) + F) * 2 ^ c < p.n) ∧
  (2 ^ b + E + 1 < p.n ∧ E * 2 ^ p₀ + 1 < p.n ∧ 2 * ((2 ^ b + 1) * (E + 1)) < p.n ∧ E * 2 ^ p₁ + 2 * E + 2 < 2 ^ w) ∧
  4 * (N + 2 * ((2 * (E * 2 ^ p₁) + 1) ^ 2 + t)) * 2 ^ k ≤ 2 ^ d ∧ 4 * (2 * (N + t)) * 2 ^ k ≤ p.n ∧
  4 * (2 * (2 * (N + t))) * 2 ^ (k' + 1) ≤ 2 ^ d ∧ 4 * (2 * (p.p - p.n)) * 2 ^ (k' + 1) ≤ p.n ∧
  4 * (nearCount c₂ c' E F p₀ top + t) * 2 ^ k'' ≤ p.n

instance (p c c₂ c' E F top t b w p₀ p₁ d k k' k'') :
    Decidable (NearNumbers p c c₂ c' E F top t b w p₀ p₁ d k k' k'') := by unfold NearNumbers; infer_instance

theorem NearRel'.rareFour_of (H : NearRel' (halfBits C.toParams) g γ c c₂ c' E F top T dom) (hγ : γ ≠ 0)
    (hg : IsSum4 (halfBits C.toParams) g) {fits : Hint → Prop} (fit : Fitted su fits dom)
    (ok : ∀ k₀ k₁ τ, dom k₀ k₁ τ → |k₀| ≤ 2 ^ b ∧ |k₁| ≤ 2 ^ b ∧ |τ.1| ≤ 1 ∧ |τ.2.1| ≤ 1 ∧
      ¬ (2 ∣ k₀ - τ.1 ∧ 2 ∣ k₁ - τ.2.1))
    (odd : ∀ k₀ k₁ : ℤ, k₀ % 2 = 1 → k₁ % 2 = 1 → |k₀| ≤ 2 ^ (C.bits - halfBits C.toParams) →
      |k₁| ≤ 2 ^ halfBits C.toParams → ∃ τ, dom k₀ k₁ τ)
    {t : ℕ} (hT : #T ≤ t) (w p₀ p₁ d : ℕ) {k k' k'' : ℕ}
    (hn : NearNumbers C.toParams c c₂ c' E F top t b w p₀ p₁ d k k' k'') {l : ℕ} (hl : d ≤ min (8 * l) C.bits) :
    RareFour g su fits w l (1 / 2 ^ k) (1 / 2 ^ k') (1 / 2 ^ k'') := by
  obtain ⟨⟨a1, a2, -, -, a5⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2, e3, e4⟩, f1, f2, f3, f4, f5⟩ := hn
  have hd := Nat.pow_le_pow_right two_pos hl
  have P := (H.prepared hγ a1 a2 odd p₁ b1 b2 c1 c2).mono (Nat.add_le_add_left hT _) le_rfl
  have K : SeldomKey _ g _ t _ := fun k₀ k₁ τ hτ =>
    let ⟨bad, h1, h2⟩ := H.seldomKey hγ ok p₁ e3 e4 c1 c2 k₀ k₁ τ hτ; ⟨bad, h1.trans hT, h2⟩
  have K := K.honest (fit.lowest w)
  have R := ((H.seldom4 hγ ok p₀ e1 e2 d1 d2).mono (fun _ _ _ => id) (Nat.add_le_add_left hT _)).honest fit
  exact ⟨rarePrepared hg P (f1.trans a5) (f1.trans hd), rareSchnorr hg K f2,
    rareEven hg K (f3.trans a5) (f3.trans hd) f4, rareSchnorr hg R f5⟩

theorem NearRel'.rareFour (H : NearRel' (halfBits C.toParams) g γ c c₂ c' E F top T (oddDom b)) (hγ : γ ≠ 0)
    (hg : IsSum4 (halfBits C.toParams) g) {t : ℕ} (hT : #T ≤ t) (w p₀ p₁ d : ℕ) {k k' k'' : ℕ}
    (hn : NearNumbers C.toParams c c₂ c' E F top t b w p₀ p₁ d k k' k'') {l : ℕ} (hl : d ≤ min (8 * l) C.bits) :
    RareFour g oddSetup (·.Fits b) w l (1 / 2 ^ k) (1 / 2 ^ k') (1 / 2 ^ k'') :=
  H.rareFour_of hγ hg (odd_fitted b) oddDom_ok (odd_in_oddDom hn.1.2.2.1 hn.1.2.2.2.1) hT w p₀ p₁ d hn hl

theorem Seldom2.rareTwo {f : C.S → C.S → C.Point → Fast C} {E N : ℕ} (H : Seldom2 f E N) (hf : IsSum2 f) (d : ℕ)
    {k l : ℕ} (h : 4 * (N + 2 * E) * 2 ^ k ≤ 2 ^ d ∧ 2 ^ d ≤ C.n) (hl : d ≤ min (8 * l) C.bits) :
    RareTwo f l (1 / 2 ^ k) :=
  Vartime.rareTwo hf H (h.1.trans h.2) (h.1.trans (Nat.pow_le_pow_right two_pos hl))

theorem digest384 {l : ℕ} (h : 48 ≤ l) : 383 ≤ min (8 * l) P384.bits := le_min (by omega) (by decide)

theorem digest521 {l : ℕ} (h : 64 ≤ l) : 512 ≤ min (8 * l) P521.bits := le_min (by omega) (by decide)

end NistP.Vartime
