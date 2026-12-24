import Rime.Mldsa87.Proof.Closed.Join
import Rime.Mldsa87.Proof.Flags.Top
import Rime.Mldsa87.Proof.Identity.Game.Top
import Rime.Mldsa87.Statement.IdentityClosed
open Rime.Mldsa87.Identity Rime.Mldsa87.MaskedForm.Model.Closed
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Mldsa87.MaskedForm.Model.Identity
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Mldsa87.Identity
open Rime.Mldsa87.MaskedForm Rime.Mldsa87.MaskedForm.Model.Closed
open Rime.Identity (hedged)
variable {ρ : Row} {W : World ρ.n}

theorem price_le {G : Setting} {v : Gains} {f : ℕ → ℕ → ℕ} {Q w N : ℕ} {δ x : ℝ} (S : Size Q) (L : Lin v f) (hi : 2 ^ 22 * G.W.qRun ≤ Q)
    (h : f 1 (calls G w N) ≤ Q) (δ0 : 0 ≤ δ) (x0 : 0 ≤ x) :
    price G w v N δ x ≤ x + ((N + 4) * δ + (1 + G.W.qRun / 2 ^ 22) * eps Q) := by
  obtain ⟨ε0, ε1⟩ := S.eps
  have ε : 0 ≤ eps Q := by linarith only [ε0]
  have i0 : 0 ≤ (G.W.qRun : ℝ) * eps Q := mul_nonneg (Nat.cast_nonneg _) ε
  have a := Closed.sq_le hi
  have e : (f 1 (calls G w N) : ℝ) * (G.W.qRun / 2 ^ 512) ≤ G.W.qRun / 2 ^ 256 * eps Q := (cnt h 256 (Nat.cast_nonneg _)).2
  have p := (pair S h).2
  have d : 0 ≤ ((N : ℝ) + 4) * δ := by positivity
  simp only [price, L.hideX, L.hideE, L.collide]
  push_cast
  refine (add_le_add le_rfl (Closed.flat (y := x + (N + 4) * δ + (1 + G.W.qRun / 2 ^ 24) * eps Q) ?_ ?_)).trans ?_
  · linarith only [a, e, p, i0, ε]
  · linarith only [x0, d, i0, ε]
  · linarith only [a, i0]
theorem euf_le_one (L : Scheme) (B : Forger L) : euf L B ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
theorem row_work : ∀ ρ ∈ allowed, 1 ≤ ρ.t ∧
    2 * (200 * (ρ.n + ρ.n.choose (ρ.t - 1) + 1) ^ 2 + 5 * Share.work ρ) ≤ moves ρ := by decide +kernel
theorem calls_le_size (hρ : ρ ∈ allowed) (whole : Bool) (q N : ℕ) :
    Wide.weight whole (1 + 1) * q + (calls (setting ρ W) (Share.work ρ) (2 * N) + 1 * 0 + (1 + 1) * 0) ≤ Closed.size ρ W whole q N := by
  obtain ⟨t, z⟩ := row_work ρ hρ
  have wd : (setting ρ W).width + 1 ≤ ρ.n + ρ.n.choose (ρ.t - 1) + 1 :=
    Nat.succ_le_succ (Nat.add_le_add_left (Costs.parts_length (setting ρ W)) _)
  have uu : 2 * work (setting ρ W) (Share.work ρ) ≤ moves ρ := by have := Nat.pow_le_pow_left wd 2; unfold work; omega
  have M : calls (setting ρ W) (Share.work ρ) (2 * N) ≤ moves ρ * (N + 1) :=
    (show work (setting ρ W) (Share.work ρ) * (2 * N + 2) = 2 * work (setting ρ W) (Share.work ρ) * (N + 1) by ring).trans_le
      (Nat.mul_le_mul_right _ uu)
  have tq : Wide.weight whole (1 + 1) * q ≤ Wide.weight whole (ρ.t + 1) * q :=
    Nat.mul_le_mul_right _ (by unfold Wide.weight; split_ifs <;> omega)
  unfold Closed.size; omega
theorem keys_le (H : Identity.Hop) {G : Setting} {T : Signer G} {C' ld w N Q δ d f} {v : Gains} (fit : Keygen.Fit T C' ld w)
    (cap : 2 ^ 22 * G.W.qRun ≤ Q) (u : Rarely G.W.identity δ) (L : Lin v f) (lo : 2 ^ 35 ≤ Q) (hf : f 1 (calls G w N) ≤ Q)
    {B : Attacker T} (b : v.Bounds Call.isOra B) (n : Sends Call.isOra B N) (h : Hedged B) :
    ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run B)) ≤
      ∑ i, hedged G.W.identity (forger T i d B) + G.n * ((N + 4) * δ + (1 + G.W.qRun / 2 ^ 22) * eps Q) := by
  have ε : 0 ≤ eps Q := by unfold eps; positivity
  have δ0 := u.1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (N + 4) * δ + (1 + G.W.qRun / 2 ^ 22) * eps Q := ⟨_, rfl⟩
  have c0 : eps Q ≤ c := by
    have : 0 ≤ (N + 4 : ℝ) * δ := by positivity
    have : 0 ≤ (G.W.qRun / 2 ^ 22 : ℝ) * eps Q := by positivity
    rw [hc]; linarith
  have card : (Fintype.card (HonestParty G) : ℝ) ≤ G.n := by exact_mod_cast (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
  rw [← hc]
  refine le_trans (sum_le_sum (g := fun i => hedged G.W.identity (forger T i d B) + c) fun i _ => ?_) ?_
  · have x0 : 0 ≤ hedged G.W.identity (forger T i d B) := ENNReal.toReal_nonneg
    by_cases hQ : Q ≤ 2 ^ 256
    · exact hc ▸ (H G T C' ld w B v N δ d fit b n h u.1 u.2 i).trans (price_le ⟨lo, hQ⟩ L cap hf u.1 x0)
    · have : (2 : ℝ) ^ 256 ≤ Q := by exact_mod_cast (not_le.1 hQ).le
      have : 1 ≤ eps Q := by unfold eps; linarith only [this]
      linarith only [euf_le_one G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run B)), x0, c0, this]
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right card (ε.trans c0))
theorem both_keys (H : Identity.Hop) {G : Setting} {T : Signer G} {C' ld w N Q δ d f x} {v : Gains} (fit : Keygen.Fit T C' ld w)
    (cap : 2 ^ 22 * G.W.qRun ≤ Q) (u : Rarely G.W.identity δ) (L : Lin v f) (lo : 2 ^ 35 ≤ Q) (hf : f 1 (calls G w (2 * N)) ≤ Q)
    {B : Attacker T} (b : v.Bounds Call.isOra B) (n : Sends Call.isOra B (2 * N)) (h : Hedged B)
    (k : ∑ i, hedged G.W.identity (forger T i d B) + ∑ i, hedged G.W.identity (forger T i d ((Whole.toRec T).run B)) ≤ x) :
    ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run B)) +
      ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run ((Whole.toRec T).run B))) ≤
      x + 2 * G.n * ((2 * N + 4) * δ + (1 + G.W.qRun / 2 ^ 22) * eps Q) := by
  have a := keys_le (d := d) H fit cap u L lo hf b n h
  have a' := keys_le (d := d) H fit cap u L lo hf (rec_pass b n).1 (rec_pass b n).2 (rec_hedged h)
  push_cast at a a'
  linarith only [a, a', k]
theorem covers_of (H : Identity.Hop) (hρ : ρ ∈ allowed) {C' : PieceSet (setting ρ W)} {ld δ d weak q N a} (f : Bound.Fit C' ld)
    (u : Rarely W.identity δ) {w : Encoding.Wire (setting ρ W)} {whole} {A : Player (both (code w) whole) (Output ρ W)}
    (b : (Gains.counted q).Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) (K : Covers d C' ld weak (direct A) (eps (Closed.size ρ W whole q N)) a) :
    Closed.Covers C' ld weak (direct A) (eps (Closed.size ρ W whole q N))
      { a with identity := a.identity + added ρ W N δ (eps (Closed.size ρ W whole q N)) } := by
  refine ⟨?_, K.kem, K.prf, K.mlwe, K.last⟩
  obtain ⟨b₀, n₀⟩ := pass_both relayed (code w) whole A b n
  obtain ⟨b', n'⟩ := mat_pass (code w) whole b₀ n₀
  exact both_keys (T := signer ρ W) (B := keyStage (direct A)) H (fitMasked hρ f) (runs_le W whole q N) u
    (((lin_counted q).under (Wide.weight whole) 0).under (· + 1) 0) (size_ge W whole q N)
    (calls_le_size hρ whole q N) b' n' ((faced ρ W).2 (code w) whole A).1 K.identity
theorem side_add (weak : Bool) (ε x : ℝ) (a : Advantages) :
    Closed.side ρ W weak ε { a with identity := a.identity + x } = Closed.side ρ W weak ε a + x := by
  unfold Closed.side; dsimp only; ring
theorem closed_of (H : Identity.Hop) (named : Closed.Claim) : Closed := by
  intro ρ hρ W C' ld f cap δ d x k weak q N w whole A u ok un hw c n ε
  obtain ⟨l, r⟩ := named ρ hρ W C' ld f cap x k weak q N w whole A ok un hw c n
  have b := (tools.meets _ _ _ _ _).1 A q c
  refine ⟨fun a K => ?_, fun a K => (r _ (covers_of H hρ f u b n K)).trans_eq (side_add ..)⟩
  obtain ⟨-, m⟩ := least ρ hρ W w whole A hw
  refine (l (fun h => { a h with identity := (a h).identity + added ρ W N δ ε }) fun h hh => ?_).trans_eq
    (sum_congr rfl fun h _ => side_add ..)
  exact covers_of (W := counting W h) (A := moved h A) H hρ ⟨hh, f.sub, f.lead, f.small, f.sound⟩ u ((m h).2.1 _ b) ((m h).2.2 N n) (K h hh)
theorem flagsClosed_of (K : Closed) : FlagsClosed := fun ρ hρ W C' ld f cap δ d x k weak q N w whole A u ok un hw c n => by
  have st := (steadies ρ W).2 w hw.masked whole
  have p := Flags.passes ρ W _ _ A
  simp only [Flags.chance_eq st]
  exact K ρ hρ W C' ld f cap δ d x k weak q N w whole _ u ok un hw.masked (p.2.2 q c) (p.2.1 N n)
end Rime.Mldsa87.MaskedForm.Model.Identity
