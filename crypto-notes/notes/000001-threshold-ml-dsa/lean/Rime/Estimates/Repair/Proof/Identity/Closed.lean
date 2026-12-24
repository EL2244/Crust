import Rime.Estimates.Repair.Proof.Closed.All
import Rime.Estimates.Repair.Proof.Identity.Top
import Rime.Estimates.Repair.Statement.IdentityClosed
import Rime.Proof.Identity.Game.Closed
open Rime.Estimates.Bound Rime.Estimates.Repair.Closed Rime.Estimates.Repair.Reductions Rime.Estimates.Repair.Still.Identity Rime.Model
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Estimates.Repair.Identity
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
open Rime.Estimates.Repair.Reductions
open Rime.Estimates.Repair.Closed (size Capped Advantages side entry)
open Rime.Identity (hedged)
open Rime.Model.Identity (Rarely euf_le_one)
open Rime.Model.Closed (eps Size Lin lin_counted cnt pair)
theorem price_le {G : Setting} {v : Gains} {f : ℕ → ℕ → ℕ} {Q w N : ℕ} {δ x : ℝ} (S : Size Q) (L : Lin v f) (hi : G.W.qRun ≤ 2 ^ 64)
    (h : f 1 (Still.Keygen.calls G w N) ≤ Q) (δ0 : 0 ≤ δ) (x0 : 0 ≤ x) :
    Still.Identity.price G w v N δ x ≤ x + ((N + 4) * δ + (1 + G.W.qRun / 2 ^ 22) * eps Q) := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have i0 : 0 ≤ (G.W.qRun : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have a := Model.Closed.sq_le S hi
  have e : (f 1 (Still.Keygen.calls G w N) : ℝ) * (G.W.qRun / 2 ^ 512) ≤ G.W.qRun / 2 ^ 256 * eps Q := (cnt h 256 (Nat.cast_nonneg _)).2
  have p := (pair S h).2
  have d : 0 ≤ ((N : ℝ) + 4) * δ := by positivity
  simp only [Still.Identity.price, L.hideX, L.hideE, L.collide]
  push_cast
  refine (add_le_add le_rfl (Closed.flat (y := x + (N + 4) * δ + (1 + G.W.qRun / 2 ^ 24) * eps Q) ?_ ?_)).trans ?_
  · linarith only [a, e, p, i0, ε]
  · linarith only [x0, d, i0, ε]
  · linarith only [a, i0]
theorem one_le {G : Setting} {v : Gains} {f : ℕ → ℕ → ℕ} {Q w N : ℕ} {δ ε x y : ℝ} (lo : 2 ^ 86 ≤ Q) (L : Lin v f) (hi : G.W.qRun ≤ 2 ^ 64)
    (h : f 1 (Still.Keygen.calls G w (2 * (N + 2)) + 1 * ((8 * G.n + 16) * (N + 2))) ≤ Q) (δ0 : 0 ≤ δ) (x0 : 0 ≤ x) (e : eps Q ≤ ε)
    (y1 : y ≤ 1) (hy : y ≤ price G w v N δ x) : y ≤ x + ((2 * N + 8) * δ + (1 + G.W.qRun / 2 ^ 22) * ε) := by
  have k : (1 : ℝ) ≤ 1 + G.W.qRun / 2 ^ 22 := le_add_of_nonneg_right (by positivity)
  have m := mul_le_mul_of_nonneg_left e (zero_le_one.trans k)
  have d : 0 ≤ (2 * (N : ℝ) + 8) * δ := by positivity
  by_cases hQ : Q ≤ 2 ^ 256
  · have := price_le (w := w) (N := 2 * (N + 2)) ⟨lo, hQ⟩ (L.under id ((8 * G.n + 16) * (N + 2))) hi h δ0 x0
    push_cast at this
    unfold price at hy
    linarith only [hy, this, m]
  · have : (2 : ℝ) ^ 256 ≤ Q := by exact_mod_cast (not_le.1 hQ).le
    have : 1 ≤ eps Q := by unfold eps; linarith only [this]
    have := mul_le_mul k (this.trans e) zero_le_one (zero_le_one.trans k)
    linarith only [y1, x0, d, this]
variable [M : Caps]
theorem keys_le {G : Setting} {T : Signer G} {C' ld w N Q δ ε d f} {v : Gains} (fit : Keygen.Fit T C' ld w) (cap : G.W.qRun ≤ 2 ^ 64)
    (u : Rarely G.W.identity δ) (L : Lin v f) (lo : 2 ^ 86 ≤ Q)
    (hf : f 1 (Still.Keygen.calls G w (2 * (N + 2)) + 1 * ((8 * G.n + 16) * (N + 2))) ≤ Q) (e : eps Q ≤ ε)
    {B : Attacker T} (b : v.Bounds Call.isOra B) (n : Sends Call.isOra B N) (h : Hedged B) :
    ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run B)) +
      ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Whole.toEufOpen T).run ((Moves.moves 0 T).run ((Whole.toRec T).run B)))) ≤
    ∑ i, hedged G.W.identity (forger T i d B) + ∑ i, hedged G.W.identity (forgerHeads T i d B) +
      2 * G.n * ((2 * N + 8) * δ + (1 + G.W.qRun / 2 ^ 22) * ε) := by
  have ε0 : 0 ≤ ε := le_trans (by unfold eps; positivity) e
  have δ0 := u.1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * N + 8) * δ + (1 + G.W.qRun / 2 ^ 22) * ε := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have card : (Fintype.card (HonestParty G) : ℝ) ≤ G.n := by exact_mod_cast (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
  have sum {x y : HonestParty G → ℝ} (k : ∀ i, x i ≤ y i + c) : ∑ i, x i ≤ ∑ i, y i + G.n * c := by
    refine (sum_le_sum fun i _ => k i).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right card c0)
  have H := hops G T C' ld w B v N δ d fit b n h u
  have a := sum (y := fun i => hedged G.W.identity (forger T i d B)) fun i => hc ▸ one_le lo L cap hf δ0 ENNReal.toReal_nonneg e (euf_le_one _ _) (H i).1
  have a' := sum (y := fun i => hedged G.W.identity (forgerHeads T i d B)) fun i => hc ▸ one_le lo L cap hf δ0 ENNReal.toReal_nonneg e (euf_le_one _ _) (H i).2
  rw [← hc]
  linarith only [a, a']
variable {ρ : Row} {W : World ρ.n}
omit M in
theorem calls_le_size (hρ : ρ ∈ rows) (q N : ℕ) : (1 + 1) * q + (Still.Keygen.calls (Reductions.setting ρ W) (Rest.Share.work ρ) (2 * (N + 2)) +
    1 * ((8 * ρ.n + 16) * (N + 2)) + 1 * 0) ≤ Closed.size ρ q N := by
  let _ : Caps := ⟨0, 0, 0, 0, 0⟩
  obtain ⟨z, -⟩ := entry ρ hρ
  have wd : (Reductions.setting ρ W).width + 1 ≤ ρ.n + ρ.n.choose (ρ.t - 1) + 1 := Nat.succ_le_succ (Nat.add_le_add_left (parts_length (Reductions.setting ρ W)) _)
  have uu : Still.Keygen.work (Reductions.setting ρ W) (Rest.Share.work ρ) ≤ Closed.load ρ :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wd 2)) _
  have m : Still.Keygen.calls (Reductions.setting ρ W) (Rest.Share.work ρ) (2 * (N + 2)) ≤ 2 * (Closed.load ρ * (N + 4)) :=
    (Nat.mul_le_mul uu (show _ ≤ 2 * (N + 4) by omega)).trans (le_of_eq (by ring))
  have h₁ : 2 ^ 18 * (Closed.load ρ * (N + 4)) ≤ 2 ^ honestCalls ρ * (N + 4) := le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (N + 4) z.one)
  have h₀ : 2 ^ 37 * (N + 4) ≤ 2 ^ honestCalls ρ * (N + 4) := Nat.mul_le_mul_right (N + 4) z.low
  have k : (8 * ρ.n + 16) * (N + 2) ≤ 96 * (N + 2) := Nat.mul_le_mul_right _ (by have := z.n; omega)
  have tq : 2 * q ≤ ρ.t * q := Nat.mul_le_mul_right _ z.t.1
  have sz : Closed.size ρ q N = ρ.t * q + q + 2 ^ honestCalls ρ * (N + 4) + 2 ^ 87 := by unfold Closed.size; ring
  generalize 2 ^ honestCalls ρ * (N + 4) = E at h₁ h₀ sz
  omega
theorem covers_of (hρ : ρ ∈ rows) {C' : PieceSet (Reductions.setting ρ W)} {ld δ d c q N ε a} (f : Bound.Fit C' ld) (cap : W.qRun ≤ 2 ^ 64) (u : Rarely W.identity δ)
    {B : Reductions.Inner ρ W} (b : ((Gains.counted q).under (· + 1) 0).Bounds Call.isOra (Reductions.keyStage B)) (n : Sends Call.isOra (Reductions.keyStage B) N)
    (h : Hedged (Reductions.keyStage B)) (e : eps (Closed.size ρ q N) ≤ ε) (K : Covers d C' ld c B ε a) :
    Closed.Covers C' ld c B ε { a with identity := a.identity + added ρ W N δ ε } :=
  ⟨(keys_le (T := Reductions.signer ρ W) (d := d) (Bound.fitFlags hρ f) cap u ((lin_counted q).under (· + 1) 0) (le_trans (by norm_num) (Nat.le_add_left _ _))
    (calls_le_size hρ q N) e b n h).trans (add_le_add K.identity le_rfl), K.repair, K.kem, K.prf, K.mlwe, K.last, K.msis⟩
theorem side_add (c) (ε x : ℝ) (a : Advantages) : side ρ W c ε { a with identity := a.identity + x } = side ρ W c ε a + x := by
  unfold side; dsimp only; ring
theorem closed : Closed := fun ρ hρ W C' ld f cap δ d c q N w A ε a u hw hq n h e K => by
  obtain ⟨b', n'⟩ := both_pass ((tools.meets _ _ _ _ _).1 A q hq) n
  exact (Closed.claims.1 ρ hρ W C' ld f cap c q N w A ε _ hw hq n e (covers_of hρ f cap.1.1 u b' n' (faced h) e K)).trans_eq (side_add ..)
end Rime.Estimates.Repair.Identity
