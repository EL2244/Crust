import MoulinUnaided.Proof.QuantumWire.Layers
import MoulinUnaided.Proof.Quantum.Top
import MoulinUnaided.Proof.Wire
import Moulin.IdealSigner.Proof.Top
import Common.Channels.Quantum.Proof.SolversMain
import Common.Channels.Quantum.Proof.Figure
/-! # The bound on real messages against quantum adversaries -/
noncomputable section
namespace MoulinUnaided.QuantumWire
open Classical Common Common.Hop Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (quantumMove simLayer sim_reads sim_moves root extra)
variable {f : Functions} {Q : Caps} (C : Finset ℕ) {𝒜 : Forger f Q} {n q d h M : ℕ}

theorem onWire_of (real : Channels.Quantum.Realizes) : OnWire := fun f Q C 𝒜 n q d h M u => by
  have := (Channels.Quantum.forgeries_of real τ _ _ rounds (protocol Q) (suite f) (model Q) IdealSigner.Oracle.law C 4 n q d h 2
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []) (fun _ => .init, (.empty, 0), .init _)).2.1 𝒜 u.1
    ⟨fun w => (u.2.2 w).of_le fun x => by cases x <;> exact id, fun _ _ x _ _ => acts_step x⟩
  have r := running _ _ _ _ _ _ (.random IdealSigner.Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (leftOpen f Q C 𝒜.shadow) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold Near at this
  unfold Reaches Near forgery
  refine le_trans (Real.sqrt_le_sqrt ?_) (this.trans (by convert le_rfl))
  unfold wireForgery solved toHash Channels.Quantum.solved
  unfold leftOpen at r ⊢
  exact sub_le_sub (by convert le_rfl) (add_le_add (by convert le_rfl) (by convert r))
theorem Reaches.mono {R R' : ℝ} (u : Reaches f Q C 𝒜 n q d h R) (l : R ≤ R') : Reaches f Q C 𝒜 n q d h R' :=
  le_trans u (add_le_add (Real.sqrt_le_sqrt (add_le_add l le_rfl)) le_rfl)

/-- The gains and the count of messages pass to the caller of the ideal signer. -/
theorem passed (u : Counts f Q 𝒜 n q d h M) : (gains q d h M).Bounds IdealSigner.Call.isOracle (caller f Q C 𝒜.shadow) ∧
    Sends IdealSigner.Call.isOracle (caller f Q C 𝒜.shadow) (96 * moves M) := by
  have p₁ := Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (sim_reads (τ := τ) (P := protocol Q) (Γ := suite f) (α := Forgery τ) 2)).1
  have p₂ := Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (board_reads Q C)).1
  have sends : Sends Move.isOracle (Channels.Quantum.simulator (τ := τ) 2 𝒜.shadow) (moves M) :=
    p₁.2.1 _ _ ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ u.2.1).1 _ _ (sim_moves 2))
  have b₁ := p₁.1 ⟨.init fun _ => False⟩ _ _ _ ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ u.2.1).1 _ _ (sim_quiet 2))
    ((Hop.meets _ _ _ _ _).2 𝒜 q d h u.1)
  have b₂ := p₂.1 ⟨(⟨⟨(), []⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩,
    .init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩)⟩ _ _ _
    ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ sends).1 _ _ (board_own Q C)) b₁
  rw [(board_facts Q C).1] at b₂
  refine ⟨?_, Quantum.code_sends C sends⟩
  have e : gains q d h M = ((Gains.quantum q d h).under (max · 2) (0 * (M + 2))).under id (462 * (moves M + 2)) := by
    simp only [gains, Gains.under, id, zero_mul, mul_zero, add_zero]
  exact e ▸ b₂
theorem small_gains {a : ℕ} (cap : q + h + M ≤ 2 ^ 256) (ha : a ≤ 2 ^ 60) : Proof.Rows.Small (gains q d h M) (34 * a + 6) a := by
  have := Proof.Rows.small_of (e := ((2 : ℕ) : ℝ) * q + ((34 * a + 6 + 1 * (462 * (moves M + 2)) : ℕ) + (2 : ℕ) * h)) (by positivity)
    (by unfold moves; exact_mod_cast (show 2 * q + (34 * a + 6 + 1 * (462 * (5 * (M + 2) + 2)) + 2 * h) ≤ 2 ^ 300 by omega)) ha
  exact ⟨this.1, this.2, Real.sqrt_nonneg _, Real.sqrt_le_sqrt this.2⟩
theorem signer {α} (r : IdealSigner.Range Q.signer α) (u : Counts f Q 𝒜 n q d h M) (cap : q + h + M ≤ 2 ^ 256) :
    IdealSigner.Secure Q.signer (caller f Q C 𝒜.shadow) α (gains q d h M) (96 * moves M) :=
  IdealSigner.secure _ r _ _ _ (passed C u).1 (passed C u).2 (small_gains cap r.1) (sq_nonneg _)
/-- Up to the added terms, the simulator wins over the board as often as the caller does in the game on `μ`. -/
theorem to_mu (on : Online) {α} (u : Inside f Q 𝒜 α n q d h M) : forgery Q C (Channels.Quantum.simulator (τ := τ) 2 𝒜.shadow) ≤
    (IdealSigner.game Q.signer .mu).chance (caller f Q C 𝒜.shadow) + added Q q d h M := by
  have m := (signer C u.2.1 u.2.2.1 u.2.2.2).2.2
  have o := on Q C (Channels.Quantum.simulator (τ := τ) 2 𝒜.shadow) u.1
  change _ ≤ (IdealSigner.game Q.signer .message).chance (caller f Q C 𝒜.shadow) + _ at o
  unfold added
  linarith

set_option exponentiation.threshold 600 in
theorem sizes (u : Quantum.Sized Q q d h M) : (gains q d h M).collide 1 (64 * (96 * moves M + 2)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 79 ∧
    searched q d h M ≤ 1 / 2 ^ 227 := by
  obtain ⟨-, -, -, -, hd, hq, hM⟩ := u
  have c : 3 * (q : ℝ) + 2 * h ≤ 3 * 2 ^ 140 := by exact_mod_cast (show 3 * q + 2 * h ≤ 3 * 2 ^ 140 by omega)
  have e : 3 * (d : ℝ) + 2 * h ≤ 3 * 2 ^ 140 := by exact_mod_cast (show 3 * d + 2 * h ≤ 3 * 2 ^ 140 by omega)
  have k : ((64 * (96 * moves M + 2) + 1 * (462 * (moves M + 2)) : ℕ) : ℝ) ≤ 9 * 2 ^ 140 := by
    unfold moves; exact_mod_cast (show 64 * (96 * (5 * (M + 2)) + 2) + 1 * (462 * (5 * (M + 2) + 2)) ≤ 9 * 2 ^ 140 by omega)
  have hq' : (q : ℝ) ≤ 2 ^ 140 := by exact_mod_cast (show q ≤ 2 ^ 140 by omega)
  have hd' : (d : ℝ) ≤ 2 ^ 140 := by exact_mod_cast (show d ≤ 2 ^ 140 by omega)
  have hh : (h : ℝ) ≤ 2 ^ 140 := by exact_mod_cast (show h ≤ 2 ^ 140 by omega)
  simp only [searched, gains, Gains.under, Gains.quantum, show max 1 2 = 2 from rfl, Nat.cast_ofNat,
    show max ((2 : ℝ) * 2 - 1) 0 = 3 by norm_num]
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ (64 * (96 * moves M + 2) + 1 * (462 * (moves M + 2)) : ℕ) := Nat.cast_nonneg _
  generalize ((64 * (96 * moves M + 2) + 1 * (462 * (moves M + 2)) : ℕ) : ℝ) = N at *
  constructor
  · have s : √(2 * (3 * d + 2 * h) * (3 * q + 2 * h)) ≤ 5 * 2 ^ 140 := Quantum.sqrt_le_of (by positivity) <|
      (mul_le_mul (mul_le_mul_of_nonneg_left e zero_le_two) c (by positivity) (by positivity)).trans (by norm_num)
    have t : (2 * √(2 * (3 * d + 2 * h) * (3 * q + 2 * h)) + N) ^ 2 ≤ (19 * 2 ^ 140) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have v : (3 * q + 2 * h + N) * (1 / 2 ^ 512 : ℝ) ≤ 12 * 2 ^ 140 * (1 / 2 ^ 512) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (mul_le_mul t v (by positivity) (by positivity)).trans (by norm_num)
  · have s : √((N + 2 * h) * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 184 := Quantum.sqrt_le_of (by positivity) <|
      (mul_le_mul_of_nonneg_right (show N + 2 * h ≤ 2 ^ 144 by linarith) (by positivity)).trans (by norm_num)
    have t : √(2 * d * q * (1 / 2 ^ 512)) ≤ 3 / 2 ^ 117 := Quantum.sqrt_le_of (by positivity) <|
      (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hd' zero_le_two) hq' q0 (by positivity)) (by positivity)).trans (by norm_num)
    exact (pow_le_pow_left₀ (by positivity) (add_le_add s (mul_le_mul_of_nonneg_left t zero_le_two)) 2).trans (by norm_num)
theorem added_le (u : Quantum.Sized Q q d h M) : added Q q d h M + 1 / 2 ^ 87 + 1 / 2 ^ 137 ≤ 1 / 2 ^ 71 :=
  (add_le_add (add_le_add (add_le_add (sizes u).1 (Quantum.checks_le u.1 u.2.1 u.2.2.1 u.2.2.2.1)) le_rfl) le_rfl).trans (by norm_num)
theorem small : Small := fun _ _ _ _ _ u => ⟨(le_add_of_nonneg_right (by positivity)).trans (added_le u), (sizes u).2⟩

set_option exponentiation.threshold 6000 in
theorem composes_of (on : Online) (real : Channels.Quantum.Realizes) : OnWire ∧ Secure ∧ AtStock ∧ Figure := by
  have wire := onWire_of real
  refine ⟨wire, fun f Q C 𝒜 α n q d h M u => ?_, fun f Q C 𝒜 α n q d h M pre S N L u l l' => ?_, fun f Q C 𝒜 n q d h M z hn u => ?_⟩
  · have w := wire f Q C 𝒜 n q d h M u.2.2.1
    obtain ⟨a, b, -⟩ := signer C u.2.1 u.2.2.1 u.2.2.2
    exact ⟨w.mono C ((to_mu C on u).trans (add_le_add b le_rfl)), w.mono C ((to_mu C on u).trans (add_le_add a le_rfl))⟩
  · obtain ⟨hv, hs⟩ := passed C u.2.2.1
    refine (wire f Q C 𝒜 n q d h M u.2.2.1).mono C ((to_mu C on u).trans (add_le_add ?_ le_rfl))
    refine IdealSigner.bound_of _ u.2.1 _ _ _ hv hs (small_gains u.2.2.2 u.2.1.1) ((IdealSigner.to_forgery _ _ _ _ hv hs).trans ?_)
    rw [max_eq_right (show 0 ≤ (gains q d h M).search 1 _ _ from sq_nonneg _)]
    exact (add_le_add (IdealSigner.toStock_holds _ _ pre S N L l l') le_rfl).trans (le_add_of_nonneg_right (by positivity))
  · have a := added_le z
    have s := (sizes z).2
    obtain ⟨h1, hr, hb, ha, hd, hq, hM⟩ := z
    have range : IdealSigner.Range Q.signer 4096 := ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩
    have m := to_mu C on ⟨h1, range, u, by omega⟩
    have card (n : ℕ) : Fintype.card (Octets n) = 2 ^ (8 * n) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
    have lin := Channels.Quantum.linear_holds τ rounds (suite f) n q d h 2 _
      (forgery Q C (Channels.Quantum.simulator (τ := τ) 2 𝒜.shadow)) (card 32) (card 64) (card 64) le_rfl (by norm_num) hn hd hq
      ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)) (wire f Q C 𝒜 n q d h M u)
    obtain ⟨x, y, -⟩ := signer C range u (by omega)
    have one : (IdealSigner.game Q.signer .mu).chance (caller f Q C 𝒜.shadow) ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    have f0 : 0 ≤ IdealSigner.toForgery Q.signer (caller f Q C 𝒜.shadow) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have s0 : 0 ≤ searched q d h M := sq_nonneg _
    have x' := IdealSigner.bound_figure (Z := IdealSigner.toForgery Q.signer (caller f Q C 𝒜.shadow) + 1 / 2 ^ 148) hr range.1 one
      (add_nonneg (add_nonneg f0 s0) (by positivity)) (by
        have : (1 / 2 ^ 227 + 1 / 2 ^ 4000 : ℝ) ≤ 1 / 2 ^ 148 := by norm_num
        change _ + searched q d h M + _ ≤ _
        linarith) x
    have y' := IdealSigner.bound_figure hr range.1 one (IdealSigner.positive _ _) le_rfl y
    exact ⟨by linarith, by linarith⟩
set_option exponentiation.threshold 600 in
theorem deep_of (on : Online) (deep : Channels.Quantum.Deep) : Deep := fun f Q C 𝒜 α n q d h M u => by
  intro B Close
  have card (n : ℕ) : Fintype.card (Octets n) = 2 ^ (8 * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
  have e32 : (Fintype.card (suite f).Tag : ℝ) = 2 ^ 256 := by exact_mod_cast card 32
  have e64 : (Fintype.card (suite f).Rnd : ℝ) = 2 ^ 512 := by exact_mod_cast card 64
  have c : ((Channels.Quantum.gameCalls (τ := τ) rounds n 2 : ℕ) : ℝ) = n * 258 := by unfold Channels.Quantum.gameCalls; push_cast; norm_num
  have k := deep τ _ _ _ rounds (protocol Q) (suite f) (model Q) IdealSigner.Oracle.law C
    (onLog ((model Q).unanswered 4) (fun _ => .init, (.empty, 0), .init _)) 𝒜 n q d h 2
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []) u.2.2.1.1
    ⟨fun w => (u.2.2.1.2.2 w).of_le fun x => by cases x <;> exact id, fun _ _ x _ _ => acts_step x⟩
  have goal : (onLog ((model Q).unanswered 4) (fun _ => .init, (.empty, 0), .init _)).onWire (Γ := suite f) (ora := fun x => call x)
      (src := (suite f).keyed) = (wired (model Q)).unanswered 4 := funext fun a => funext fun g => (Common.via_self _).trans (by
    simp only [Model.unanswered, Model.forged, onLog, valid_eq, new_eq, answered_eq])
  have r := running _ _ _ _ _ _ (.random IdealSigner.Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (leftOpen f Q C 𝒜.shadow) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  simp only [goal, e32, e64, c] at k
  have close (R : ℝ) (l : forgery Q C (Channels.Quantum.simulator (τ := τ) 2 𝒜.shadow) ≤ R) : Close R := by
    unfold Near at k
    refine le_trans (Real.sqrt_le_sqrt ?_) (k.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (le_trans (by unfold forgery; convert le_rfl; rfl) l)
      (by show _ + _ ≤ _; exact le_of_eq (by norm_num [show rounds.N = 256 from rfl])))) le_rfl))
    unfold wireForgery solved toHash
    unfold leftOpen at r ⊢
    rw [sub_sub]
    exact sub_le_sub (by convert le_rfl) (add_le_add (by convert le_rfl) (by convert r))
  obtain ⟨a, b, -⟩ := signer C u.2.1 u.2.2.1 u.2.2.2
  exact ⟨close _ ((to_mu C on u).trans (add_le_add b le_rfl)), close _ ((to_mu C on u).trans (add_le_add a le_rfl))⟩
end MoulinUnaided.QuantumWire
