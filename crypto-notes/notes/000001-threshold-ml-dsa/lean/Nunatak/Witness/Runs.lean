import Nunatak.Proof.Rate.StockKey
import Nunatak.Witness.Signs
/-! # An honest run of the game signs under some hash, and never under another -/
noncomputable section
namespace Nunatak.Protocol.Witness
open Classical Function Common
open Finset hiding image
open scoped BigOperators

/-- Under the hash whose every byte is 0, for every matrix, short key, sharing and message, an honest run from the game's first
state signs with a positive chance, under each named rule at step 3. -/
theorem signs_in_game (expandA : Rho → Mat) (M : EtaMac) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (v : Holdings M) (msg : Bytes) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) :
    0 < signsFrom .allLowBits (fun _ _ => 0) expandA p a s piece ⟨[], [], [], []⟩ v msg ∧
      0 < signsFrom .specified (fun _ _ => 0) expandA p a s piece ⟨[], [], [], []⟩ v msg :=
  ⟨maySign _ _ expandA M p a s piece _ v msg (.inl rfl) h1 h2 hsum (whole_zero _ _),
    maySign _ _ expandA M p a s piece _ v msg (.inr rfl) h1 h2 hsum (whole_zero _ _)⟩

/-- Control: under the hash whose every byte is 255, an honest run never signs, whatever the rule at step 3 and the state. -/
theorem never_signs (R : EarlyRule) (expandA : Rho → Mat) (M : EtaMac) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (v : Holdings M) (msg : Bytes) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4)
    (hsum : ∑ p, piece p = (modq s.1, modq s.2)) : signsFrom R (fun _ _ => 255) expandA p a s piece st v msg = 0 := by
  rw [signsFrom_eq R _ expandA p a s piece st v msg h1 h2 hsum]
  have z (x : NoncePiece) (y : AttemptPiece) : ind (MeetsAt R (fun _ _ => 255) p a s piece v msg x y) = 0 :=
    ind_neg fun h => never_whole _ _ h.2
  simp only [z, mean_const, ENNReal.toReal_zero]

/-- Under the hash whose every byte is 0 and `t = 0`, every challenge is whole and calm. -/
theorem goodShare_zero (mu : Bytes) : goodShare (fun _ _ => 0) 0 mu = 1 := by
  have z : low (0 : Vec 6 Fq) = 0 := by funext k; rfl
  have e (w1 : Vec 6 (ZMod 16)) :
      ind (Whole (cOf (fun _ _ => 0) mu w1) ∧ CalmChallenge 0 (cOf (fun _ _ => 0) mu w1)) = 1 :=
    ind_pos ⟨whole_zero _ _, by unfold CalmChallenge; rw [z, scale_zero]; simp⟩
  simp only [goodShare_eq, e, mean_const, ENNReal.toReal_one]

/-- Under some matrix, the zero key and the hash whose every byte is 0, an honest run signs with chance at least `12/100`, and
100 runs in a row from the first state fail with chance at most `2^-18`. -/
theorem often : ∃ A : Mat, ∀ (R : EarlyRule) (expandA : Rho → Mat) (M : EtaMac) (p : Party) (rho : Rho)
    (piece : Party → ModPair) (msg : Bytes), R.Named → ∑ p, piece p = 0 →
    (∀ (st : State M) (v : Holdings M), 12 / 100 ≤ signsFrom R (fun _ _ => 0) expandA p (rho, A) 0 piece st v msg) ∧
    ∀ v : ℕ → Holdings M, 1 - 1 / 2 ^ 18 ≤ (World.plain (fun _ _ => 0) expandA).Pr (signed R (.plain (fun _ _ => 0) expandA)
      p (rho, A) 0 piece (honestRuns (.plain (fun _ _ => 0) expandA) msg 100 0 0 0 v) ⟨[], [], [], []⟩ msg) := by
  obtain ⟨A, -, hA⟩ := Finset.exists_le_of_expect_le univ_nonempty coarseSmall.2
  refine ⟨A, fun R E M p rho piece msg hR hsum => ?_⟩
  have h0 : size (0 : Pair).1 ≤ 4 ∧ size (0 : Pair).2 ≤ 4 := ⟨by simp [size], by simp [size]⟩
  have hs : ∑ p, piece p = (modq (0 : Pair).1, modq (0 : Pair).2) :=
    hsum.trans (Prod.ext (funext fun _ => by simp [modq]) (funext fun _ => by simp [modq]))
  have z : image A (0 : Pair) = 0 := by funext k; simp [image, Mat.app, modq, ringMul]
  have one (st : State M) (v : Holdings M) :
      12 / 100 ≤ signsFrom R (fun _ _ => 0) E p (rho, A) 0 piece st v msg := by
    have h := honestRate R (fun _ _ => 0) E M p (rho, A) 0 piece st v msg hR h0.1 h0.2 hs
    dsimp only at h
    rw [z, goodShare_zero] at h
    have : (1 : ℝ) / 2 ^ 188 ≤ 1 / 200 := by norm_num
    linarith
  refine ⟨one, fun v => le_trans ?_
    (repeats R (fun _ _ => 0) E M p (rho, A) 0 piece ⟨[], [], [], []⟩ v msg 100 (12 / 100) h0.1 h0.2 hs fun i => one _ _)⟩
  norm_num

/-- Under the hash whose every byte is 0, all challenges are whole. Under the hash whose every byte is 255, none is. -/
theorem wholeShare_ends (expandA : Rho → Mat) (msg : Key → Bytes) :
    wholeShare (fun _ _ => 0) expandA msg = 1 ∧ wholeShare (fun _ _ => 255) expandA msg = 0 := by
  unfold wholeShare
  dsimp only
  rw [pr_fixed, pr_fixed]
  simp only [fixedLaw_bind, fixedLaw_sample, fixedLaw_pure, mean_bind, mean_pure, ind_pos (whole_zero _ _),
    ind_neg (never_whole _ _), mean_const, ENNReal.toReal_one, ENNReal.toReal_zero, and_self]

theorem exists_ge {α : Type} [Fintype α] [Nonempty α] (f g : α → ℝ) (hf : ∀ a, f a = 1)
    (h : (1 - (7 / 8) ^ 1) * ((𝔼 a, f a) - 0.576) ≤ 𝔼 a, g a) : ∃ a, 0.053 ≤ g a := by
  rw [expect_congr rfl fun a _ => hf a, expect_const univ_nonempty] at h
  obtain ⟨a, -, ha⟩ := exists_le_of_le_expect univ_nonempty h
  exact ⟨a, le_trans (by norm_num) ha⟩

/-- Under the hash whose every byte is 0 and some function in place of ExpandA, one honest run after key generation signs with
chance at least `0.053`, over the seed and a key that key generation draws. -/
theorem stock_key_signs (R : EarlyRule) (M : EtaMac) (p : Party) (named : Key → Party → ModPair) (v : Key → ℕ → Holdings M)
    (msg : Rho → Vec 6 (Fin 1024) → Bytes) (hR : R.Named) :
    ∃ expandA, 0.053 ≤ signsInGame R (fun _ _ => 0) expandA p named v (fun k => msg k.1.1 (high k.2)) 1 :=
  exists_ge _ _ (fun E => (wholeShare_ends E _).1) (stockKeyRate R (fun _ _ => 0) M p named v msg 1 hR)
end Nunatak.Protocol.Witness
