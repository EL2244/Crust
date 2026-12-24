import MoulinUnaided.JoinedQuantumWire.Deep.Statement
import MoulinUnaided.Refused.QuantumWire.Proof
import MoulinUnaided.Refused.Joined.Main
/-! # The bound at bounded depth -/
set_option exponentiation.threshold 600
noncomputable section
namespace MoulinUnaided.Joined.QuantumWire.Deep
open Classical Common Common.Hop Common.Prog Common.Threshold Common.Channels Moulin _root_.Quantum
open Common.Channels.Quantum (root deepRoot extra gameCalls)
open MoulinUnaided.QuantumWire (added searched gains moves)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {f : Functions} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {𝒜 : Forger f Q Z C R n} {s q d h M : ℕ}

theorem card (n : ℕ) : Fintype.card (Octets n) = 2 ^ (8 * n) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
theorem e32 : (Fintype.card (suite f).Tag : ℝ) = 2 ^ 256 := by exact_mod_cast card 32
theorem e64 : (Fintype.card (suite f).Rnd : ℝ) = 2 ^ 512 := by exact_mod_cast card 64
theorem calls : ((gameCalls (τ := τ) rounds s 2 : ℕ) : ℝ) = s * 258 := by unfold gameCalls; push_cast; norm_num
theorem onWire (u : Counts 𝒜 s q d h M) : Reaches 𝒜 s q d h (Refused.forgery Q n (inEngine 𝒜.shadow)) := by
  have k := Channels.Quantum.Main.deep τ _ _ _ rounds (joined Q Z C R n) (suite f) (board Q Z C R n) Oracle.law C
    (onLog ((board Q Z C R n).bearing.unanswered 4)
      (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _)) 𝒜 s q d h 2
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []) u.1 ⟨fun w => (u.2.2 w).of_le fun x => by cases x <;> exact id, acts_joined⟩
  have r := running _ _ _ _ _ _ (.random Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (Refused.leftOpen f 𝒜.shadow) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  simp only [← unanswered_onWireBorn, @e32 f, @e64 f, calls] at k
  unfold Near at k
  unfold Reaches Near
  refine le_trans (Real.sqrt_le_sqrt ?_) (k.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add
    (le_trans (by convert le_rfl; rfl) (joined_on_boardBorn Q Z C R n _))
    (by show _ + _ ≤ _; exact le_of_eq (by norm_num [show rounds.N = 256 from rfl])))) le_rfl))
  unfold Refused.wireForgery Refused.solved Refused.toHash
  unfold Refused.leftOpen at r ⊢
  rw [sub_sub]
  exact sub_le_sub (by convert le_rfl) (add_le_add (by convert le_rfl) (by convert r))
theorem Reaches.mono {x y : ℝ} (u : Reaches 𝒜 s q d h x) (l : x ≤ y) : Reaches 𝒜 s q d h y :=
  le_trans u (add_le_add (Real.sqrt_le_sqrt (add_le_add l le_rfl)) le_rfl)
attribute [local irreducible] caller
theorem secure : Secure := fun f Q Z C R n 𝒜 α s q d h M u => by
  have w := onWire u.2.2.2.1
  obtain ⟨a, b, -⟩ := signer u.2.2.1 u.2.2.2.1 u.2.2.2.2
  exact ⟨w.mono (to_muBorn joined_to_signerBorn u b), w.mono (to_muBorn joined_to_signerBorn u a)⟩

set_option exponentiation.threshold 600 in
theorem sizes (u : Sized Q s q d h M) : (gains q d h M).collide 1 (64 * (96 * moves M + 2)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 79 ∧
    searched q d h M ≤ 1 / 2 ^ 227 := by
  obtain ⟨-, -, -, -, hq, hd, hh, hM, -⟩ := u
  have c : 3 * (q : ℝ) + 2 * h ≤ 2 ^ 178 := by exact_mod_cast (show 3 * q + 2 * h ≤ 2 ^ 178 by omega)
  have e : 3 * (d : ℝ) + 2 * h ≤ 3 * 2 ^ 72 := by exact_mod_cast (show 3 * d + 2 * h ≤ 3 * 2 ^ 72 by omega)
  have k : ((64 * (96 * moves M + 2) + 1 * (462 * (moves M + 2)) : ℕ) : ℝ) ≤ 2 ^ 88 := by
    unfold QuantumWire.moves; exact_mod_cast (show 64 * (96 * (5 * (M + 2)) + 2) + 1 * (462 * (5 * (M + 2) + 2)) ≤ 2 ^ 88 by omega)
  have c' : 3 * (q : ℝ) + 2 * h ≤ 3 * 2 ^ 176 + 2 ^ 73 := by exact_mod_cast (show 3 * q + 2 * h ≤ 3 * 2 ^ 176 + 2 ^ 73 by omega)
  have hq' : (q : ℝ) ≤ 2 ^ 176 := by exact_mod_cast hq
  have hd' : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd
  have hh : (h : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hh
  simp only [searched, gains, Gains.under, Gains.quantum, show max 1 2 = 2 from rfl, Nat.cast_ofNat,
    show max ((2 : ℝ) * 2 - 1) 0 = 3 by norm_num]
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ (64 * (96 * moves M + 2) + 1 * (462 * (moves M + 2)) : ℕ) := Nat.cast_nonneg _
  generalize ((64 * (96 * moves M + 2) + 1 * (462 * (moves M + 2)) : ℕ) : ℝ) = N at *
  constructor
  · have s : √(2 * (3 * d + 2 * h) * (3 * q + 2 * h)) ≤ 5 * 2 ^ 124 := Quantum.sqrt_le_of (by positivity) <|
      (mul_le_mul (mul_le_mul_of_nonneg_left e zero_le_two) c (by positivity) (by positivity)).trans (by norm_num)
    have t : (2 * √(2 * (3 * d + 2 * h) * (3 * q + 2 * h)) + N) ^ 2 ≤ (11 * 2 ^ 124) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have v : (3 * q + 2 * h + N) * (1 / 2 ^ 512 : ℝ) ≤ 2 ^ 178 * (1 / 2 ^ 512) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (mul_le_mul t v (by positivity) (by positivity)).trans (by norm_num)
  · have s : √((N + 2 * h) * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 184 := Quantum.sqrt_le_of (by positivity) <|
      (mul_le_mul_of_nonneg_right (show N + 2 * h ≤ 2 ^ 144 by linarith) (by positivity)).trans (by norm_num)
    have t : √(2 * d * q * (1 / 2 ^ 512)) ≤ 3 / 2 ^ 117 := Quantum.sqrt_le_of (by positivity) <|
      (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hd' zero_le_two) hq' q0 (by positivity)) (by positivity)).trans (by norm_num)
    exact (pow_le_pow_left₀ (by positivity) (add_le_add s (mul_le_mul_of_nonneg_left t zero_le_two)) 2).trans (by norm_num)
set_option exponentiation.threshold 600 in
theorem terms (u : Sized Q s q d h M) : root (τ := τ) (suite f) s q d h 2 + deepRoot (τ := τ) (suite f) s q d h 2 ≤ 1 / 2 ^ 43 ∧
    (s * 256 / 2 ^ 256 + (s * 258 + h) / 2 ^ 512 : ℝ) ≤ 1 / 2 ^ 175 := by
  obtain ⟨-, -, -, -, hq, hd, hh, -, hs⟩ := u
  have depth : (d : ℝ) * q ≤ 2 ^ 240 := by exact_mod_cast (Nat.mul_le_mul hd hq).trans_eq (by norm_num)
  have q1 : (q : ℝ) ≤ 2 ^ 176 := by exact_mod_cast hq
  have h1 : (h : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hh
  have s1 : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs
  simp only [root, deepRoot, Gains.quantum, @e64 f, calls, Nat.cast_one, one_mul]
  refine ⟨?_, le_trans (by gcongr : _ ≤ (2 : ℝ) ^ 72 * 256 / 2 ^ 256 + (2 ^ 72 * 258 + 2 ^ 72) / 2 ^ 512) (by norm_num)⟩
  have hide : √((d : ℝ) * q * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 136 :=
    Real.sqrt_le_iff.2 ⟨by positivity, le_trans (by gcongr : _ ≤ (2 : ℝ) ^ 240 * (1 / 2 ^ 512)) (by norm_num)⟩
  have layers : √((d : ℝ) * q) ≤ 2 ^ 120 := Real.sqrt_le_iff.2 ⟨by positivity, depth.trans (by norm_num)⟩
  have range : √(3 * (2 * (q : ℝ) + (s * 258 + h)) / 2 ^ 512) ≤ 5 / 2 ^ 169 :=
    Real.sqrt_le_iff.2 ⟨by positivity, le_trans (by gcongr : _ ≤ 3 * (2 * (2 : ℝ) ^ 176 + (2 ^ 72 * 258 + 2 ^ 72)) / 2 ^ 512) (by norm_num)⟩
  have := Real.pi_pos
  refine (add_le_add (mul_le_mul_of_nonneg_left hide zero_le_two)
    (?_ : _ ≤ 2 * 3.15 * (5 / 2 ^ 169) * (2 * 2 ^ 120 + (2 ^ 72 * 258 + 2 ^ 72) : ℝ))).trans (by norm_num)
  gcongr
  exact Real.pi_lt_d2.le
theorem linear {L R x e : ℝ} (R0 : 0 ≤ R) (x0 : 0 ≤ x) (hx : x ≤ 1 / 2 ^ 43) (e0 : 0 ≤ e) (he : e ≤ 1 / 2 ^ 175) (h : Near L R x e) :
    L ≤ R + √R / 2 ^ 42 + 1 / 2 ^ 85 := by
  have a : √(R + e) ≤ √R + 1 / 2 ^ 87 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : e ≤ (1 / 2 ^ 87) ^ 2 := he.trans (by norm_num)
    nlinarith [Real.sq_sqrt R0, Real.sqrt_nonneg R]
  have b : L ≤ (√(R + e) + x) ^ 2 := (show L ≤ √L ^ 2 from by
    rcases le_total 0 L with p | p
    exacts [(Real.sq_sqrt p).ge, p.trans (sq_nonneg _)]).trans (pow_le_pow_left₀ (Real.sqrt_nonneg L) h 2)
  have c : √(R + e) * x ≤ (√R + 1 / 2 ^ 87) * (1 / 2 ^ 43) := mul_le_mul a hx x0 (by positivity)
  have s := Real.sq_sqrt (add_nonneg R0 e0)
  have t : x ^ 2 ≤ (1 / 2 ^ 43) ^ 2 := pow_le_pow_left₀ x0 hx 2
  have u : (1 / 2 ^ 175 + 2 * (1 / 2 ^ 87 * (1 / 2 ^ 43)) + (1 / 2 ^ 43) ^ 2 : ℝ) ≤ 1 / 2 ^ 85 := by norm_num
  have w : √R / 2 ^ 42 = 2 * (√R * (1 / 2 ^ 43)) := by ring
  nlinarith
set_option exponentiation.threshold 6000 in
theorem figure : Figure := fun f Q Z C R n 𝒜 s q d h M ok z u => by
  have sz := sizes z; have tm := terms (f := f) z
  obtain ⟨h1, hr, hb, ha, hq, hd, hh, hM, -⟩ := z
  have range : IdealSigner.Range Q.signer 4096 := ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩
  have inside : Inside 𝒜 4096 s q d h M := ⟨ok, h1, range, u, by omega⟩
  have a : added Q q d h M + 1 / 2 ^ 87 + 1 / 2 ^ 137 ≤ 1 / 2 ^ 71 :=
    (add_le_add (add_le_add (add_le_add sz.1 (MoulinUnaided.Quantum.checks_le h1 hr hb ha)) le_rfl) le_rfl).trans (by norm_num)
  obtain ⟨x, y, -⟩ := signer range u (by omega)
  have one := (chance_range (IdealSigner.game Q.signer .mu) (caller 𝒜.shadow)).2
  have f0 : 0 ≤ IdealSigner.toForgery Q.signer (caller 𝒜.shadow) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have s0 : 0 ≤ searched q d h M := sq_nonneg _
  have x' := IdealSigner.bound_figure (Z := IdealSigner.toForgery Q.signer (caller 𝒜.shadow) + 1 / 2 ^ 148) hr range.1 one
    (add_nonneg (add_nonneg f0 s0) (by positivity)) (by
      have : (1 / 2 ^ 227 + 1 / 2 ^ 4000 : ℝ) ≤ 1 / 2 ^ 148 := by norm_num
      change _ + searched q d h M + _ ≤ _
      linarith [sz.2]) x
  have y' := IdealSigner.bound_figure hr range.1 one (IdealSigner.positive _ _) le_rfl y
  have lin := linear (chance_range _ _).1 (by unfold root deepRoot Gains.quantum; positivity) tm.1 (by positivity) tm.2 (onWire u)
  have up {t : ℝ} (l : Refused.forgery Q n (inEngine 𝒜.shadow) ≤ t) :
      Refused.wireForgery f 𝒜.shadow - Refused.solved 𝒜.shadow ≤ t + √t / 2 ^ 42 + 1 / 2 ^ 85 :=
    lin.trans (add_le_add (add_le_add l (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt l) (by positivity))) le_rfl)
  exact ⟨up ((to_muBorn joined_to_signerBorn inside x').trans (total_monoBorn (shift a))),
    up ((to_muBorn joined_to_signerBorn inside y').trans (total_monoBorn (shift a)))⟩
set_option exponentiation.threshold 600 in
theorem passes : Passes := fun f s q d h hq => by
  have q1 : (2 : ℝ) ^ 170 ≤ q := by exact_mod_cast hq
  simp only [Channels.Quantum.extra, Gains.quantum, @e32 f, @e64 f, calls, Nat.cast_one, one_mul, mul_one]
  have a : ((2 : ℝ) ^ 171) ^ 3 ≤ (2 * q + (s * 258 + h)) ^ 3 := pow_le_pow_left₀ (by positivity) (by
    have : (0 : ℝ) ≤ s * 258 + h := by positivity
    linarith) 3
  have p : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have b : (1 : ℝ) < Real.pi ^ 2 * (2 * q + (s * 258 + h)) ^ 3 / (3 * 2 ^ 512) :=
    (one_lt_div (by positivity)).2 (lt_of_lt_of_le (by norm_num) (mul_le_mul p a (by positivity) (by positivity)))
  have c : (0 : ℝ) ≤ s * (rounds.N : ℕ) / 2 ^ 256 := by positivity
  have e : (0 : ℝ) ≤ (s * 258 + h) * (1 / 2 ^ 512) := by positivity
  linarith
theorem meets : Meets := fun f =>
  let ⟨𝒜, u, w⟩ := WirePath.wins f
  ⟨𝒜, u.1, by refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide, u.2.2.2.1,
    w.trans_le (MoulinUnaided.Refused.Joined.larger.2.2.1 _ _ _ _ _ f _)⟩
end MoulinUnaided.Joined.QuantumWire.Deep
