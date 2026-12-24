import LowerBounds.Generic.Dispersed.Proof.Dispersal
/-! # Control: one corrupt party more than `f` -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.OneMore
open Classical Finset Function Common LowerBounds.Exact Dispersal

abbrev Byte := GaloisField 2 8
instance : Fintype Byte := Fintype.ofFinite _
theorem card_byte : Fintype.card Byte = 256 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]; norm_num
/-- A naming of the bytes that sends 0 to 0. -/
def naming : Byte ≃ Fin 256 :=
  (Fintype.equivFinOfCardEq card_byte).trans (Equiv.swap (Fintype.equivFinOfCardEq card_byte 0) 0)
/-- A scheme with no key, whose signer gives nothing and whose verifier accepts the bit 1. -/
def mark : Signer where
  Γ := ⟨Unit, Unit, Bool, pure ((), ()), fun _ _ => pure none, fun _ _ s => pure (s = true)⟩
  Coins := Key Byte
  rep _ msg := msg
  signMu _ _ _ := none
/-- One party, `T = 1`, `f = 0`, one sharing and no format. -/
def p1 : Params mark Byte where
  N := 1
  T := 1
  named := false
  byte := naming
  coins := Equiv.refl _
  encode _ := 0
  formed _ := True
  master _ _ := 0
  token _ _ := 0
  stream _ _ := 0
  f := 0
  gmax := 1
  formats := ∅
  noise _ _ := 0
  hash _ := []
  blank := ((), 0)
/-- An encryption whose ciphertext is empty, modulo 2, where an error of 1 excuses each value. -/
def e1 : p1.Enc where
  n := 1
  P := 2
  Pub := Unit
  Ct := Unit
  keygen := PMF.pure ((), fun _ => 1)
  enc := fun _ _ => PMF.pure ()
  eval := fun _ _ _ _ _ _ => 0
instance : Fact e1.P.Prime := ⟨Nat.prime_two⟩
def i0 : Fin p1.N := (0 : Fin 1)
def one : p1.Shares e1 := fun _ _ => 1
/-- The forger holds the one party, and hands in the bit 1 if its share is the key. -/
def all : p1.Forger e1 := ⟨univ, fun v => pure ([], decide (v.2.2 i0 = some one))⟩

theorem law_run (V d sk key sh) : law (run all V d sk key sh) = PMF.pure (sh i0 = one) := by
  have : run all V d sk key sh = pure ((decide (p1.held all.corrupt sh i0 = some one) = true ∧ True) ∧
      ¬ (p1.Signed all.corrupt [] [] ∧ (none : Option Bool) = some (decide (p1.held all.corrupt sh i0 = some one)))) := rfl
  rw [this, law_pure]
  have : i0 ∈ all.corrupt := mem_univ _
  simp [Wrap.held, this]

theorem wins : Env.closed.Pr (p1.game e1 all) = 1 := by
  have g := manyKeys p1.noise all.corrupt (fun _ => p1.withNoise e1 all) fun _ _ _ => rfl
  have e : Env.closed.Pr (p1.game e1 all) = _ := g
  rw [e, show all.corruptᶜ = ∅ from compl_univ, sum_empty, add_zero, pr_eq, mixed_eq]
  let kp : e1.Pub × (Fin e1.n → ZMod e1.P) := ((), fun _ => 1)
  have hk : e1.keygen = PMF.pure kp := rfl
  have hd : ∀ R, dealt p1 e1 kp.2 R i0 = one := fun R => by
    funext j l
    have : j.val = 0 := by have : j.val < 1 := j.2; omega
    show (1 : ZMod e1.P) * p1.alpha e1 i0 ^ (0 + j.val) + ∑ d : Fin 0, R j d l * p1.alpha e1 i0 ^ d.val = 1
    rw [this, Fin.sum_univ_zero]
    simp
  simp only [mean_law_bind, law_sample, hk, mean_pure, deal_eq, mean_map, law_run, hd, ind_pos, mean_const, ENNReal.toReal_one]

theorem no_loss : p1.dispersal e1 all ∅ 0 0 = 0 := by
  have c1 := cpa_eq all ∅ true
  have c0 := cpa_eq all ∅ false
  have : law (e1.cpaGame (p1.toCpaA e1) (p1.toCpaD e1 all ∅) true) True =
      law (e1.cpaGame (p1.toCpaA e1) (p1.toCpaD e1 all ∅) false) True := by rw [c1, c0]; rfl
  simp [Params.dispersal, FHE.cpa, this, show all.corruptᶜ = ∅ from compl_univ]

theorem under_one : Env.closed.Pr (p1.toWrap.game (p1.toOpener e1 all ∅)) < 1 := by
  rw [pr_eq, opener_eq]
  have : shape all ∅ (fun _ _ => p1.blank) = mean (unif (Fin p1.N → p1.Shares e1)) fun sh => ind (sh i0 = one) := by
    simp only [shape, opened_eq, mean_law_bind, law_sample, law_run, mean_pure, mean_const]
  rw [this, ← ENNReal.toReal_one, ENNReal.toReal_lt_toReal (mean_ind_ne_top _ _) ENNReal.one_ne_top]
  refine lt_of_le_of_ne (mean_ind_le_one _ _) fun h => ?_
  have s := mean_ind_add_not (unif (Fin p1.N → p1.Shares e1)) fun sh => sh i0 = one
  rw [h] at s
  have z := (mean_ind_eq_zero _ _).1 ((ENNReal.add_right_inj ENNReal.one_ne_top).1 (s.trans (add_zero 1).symm)) 0 (by simp)
  exact absurd (congrFun (congrFun (not_not.1 z) (0 : Fin 1)) (0 : Fin 1)) (show ¬ ((0 : ZMod 2) = 1) by decide)

/-- **Control.** If `f + 1` parties are corrupt, so that no set of `f` parties holds them all, the bound of G1 to G3 is false. -/
theorem fails : ¬ ∀ (S : Signer) (F : Type) [Field F] [Fintype F] (ρ : Params S F) (E : ρ.Enc) [Fact E.P.Prime]
    (B' Qs Qm : ℕ) (δ : ℝ) (B : ρ.Forger E) (D : Finset (Fin ρ.N)),
    (ρ.Sized ∧ ρ.N ≤ E.P ∧ ρ.CorrectOn E B' ∧ (D ⊆ B.corrupt ∧ #B.corrupt = ρ.f + 1) ∧ #D = ρ.f ∧ 0 ≤ δ ∧
      ∀ φ ∈ ρ.formats, φ.g ≤ ρ.gmax ∧ (φ.np * spread ρ.N ρ.f φ.g * φ.κ * B' : ℝ) ≤ δ * (2 * φ.Bsm + 1)) →
    ρ.Asks E B Qs Qm →
    Env.closed.Pr (ρ.game E B) ≤ Env.closed.Pr (ρ.toWrap.game (ρ.toOpener E B D)) + ρ.dispersal E B D Qs δ := by
  intro h
  have cor : p1.CorrectOn e1 1 := fun _ dk _ k _ key _ _ eta msg A s u _ _ => by
    generalize (if p1.bit (p1.circuit (k.2, key) eta (mark.rep k.1 msg) A) u then (s : ZMod e1.P) else 0) = x
    have : ∀ x : ZMod 2, ∃ e : ℤ, |e| ≤ (1 : ℕ) ∧ 0 = x + e := fun x =>
      ⟨x.val, by have := ZMod.val_lt x; rw [Nat.abs_cast]; omega, by revert x; decide⟩
    obtain ⟨e, he, eq⟩ := this x
    exact ⟨e, he, Eq.trans (sum_eq_zero fun l _ => zero_mul (dk l)) eq⟩
  have := h mark Byte p1 e1 1 0 0 0 all ∅ ⟨⟨le_rfl, by decide, by simp [p1, naming]⟩, by decide, cor,
    ⟨empty_subset _, rfl⟩, rfl, le_rfl, fun _ h => absurd h (notMem_empty _)⟩ fun _ => ⟨trivial, le_rfl⟩
  rw [wins, no_loss] at this
  linarith [under_one]

end LowerBounds.Generic.Dispersed.OneMore
