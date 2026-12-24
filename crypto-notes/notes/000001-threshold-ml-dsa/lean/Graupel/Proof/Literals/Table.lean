import Graupel.Statement.Sampler
/-! # Graupel: the sampler's table as a list of numbers

The list `table` holds the 155 entries of the table for the discrete Gaussian of width 13.2, and `table_eq` shows that
they are the values `tableEntry 13.2 155 16 k`. With `q = exp(-25/8712)`, the weight of `k` is `q ^ (k ^ 2)`. A series
bounds `q`, and products rounded down or up carry the bounds from `k` to `k + 1`, in units of `2 ^ -256`. The kernel then
tests, for each `k`, that both ends of the interval for a count have the same floor. -/
namespace Graupel.Literals.Table
open Finset

/-- The entries 1 to 155 of the table. -/
def table : List Nat := [
  0x7c21a7f063b9b5bc14e134ec1d3f5a7e, 0x746aa4c83e94ce34fe5176b663fc2d07, 0x6cc48f9675f061f7fb438482e74a2166,
  0x653a5f43edcaf9984e1dd58c621ea368, 0x5dd69196f5398f04636ddf5aa31f423e, 0x56a2ff92235ce0a60f46feab82a52fc2,
  0x4fa8b66b75df2db5d990cddd2229889a, 0x48efd61b1220ef553d2132c0343c860c, 0x427f764a2dd7cdf4c3492dab8e7470a3,
  0x3c5d922d70ee34afa23608eb76281e2c, 0x368efb95898fdd30088b88e6232e0b4c, 0x3117553faf8ca1b565561658404b5060,
  0x2bf914315f5d0208767e7129f568ea84, 0x273587b14f2fb63510434068ee5994cf, 0x22cce73dcd455945b6d73e6721a9be73,
  0x1ebe65b81b3550a28a415654c13e8b00, 0x1b0848de2998f907d4da13e95db7f79d, 0x17a80418eeb8a8783649ac010543da5f,
  0x149a559d76760060be8405287bd2f2a4, 0x11db64e1338909302b09f7e795ccc13f, 0x0f66e16e0ad03f4bf1c92eab3ae0afd9,
  0x0d382136a88a8f8690b0d2ac50ff6118, 0x0b4a3da6474a49203bdb8b1d85980543, 0x09982ec65bf710242c6a519dd11a3f3a,
  0x081ce3f6c10e8e75e3a9b4d76817464e, 0x06d359d834e484e1c593615721ed4492, 0x05b6ad2ba8b1de447657ff25d98f3ebf,
  0x04c22a898ee61100ec43567488f744c7, 0x03f15af1e94e2fe01470d1c933fcbd56, 0x03400d4f71eb3ab922f6f1e40580f609,
  0x02aa5d1d4fcaa89dfc56d4ad70a75609, 0x022cb66f1a3a76a094c25b18c55b222c, 0x01c3d7a679f1f187197c4bce2dc68a38,
  0x016cd128bc61d6af224c3b939fea8e2d, 0x0125036992293ce5928833356a221bc2, 0x00ea1b9f80a693d9366eab608e19c6c1,
  0x00ba0f72e66966af1a1a922d7a585cb1, 0x009317f27a8f3ff4ca104899e3d0aadf, 0x0073ac108e41423c5458880fd7509d9d,
  0x005a7ae3aa693e1776cb2876b28c6172, 0x004665dbf721d33527a5866cbbbe574d, 0x00367b15a6e8b67cee6dd97ac44fb0ba,
  0x0029efe7c7182f34f800451ac55d9398, 0x00201bc6a43dcc9212fdb5a2f0f1fe35, 0x0018738997a0c5560c4d90dc47cf1d49,
  0x0012851db32fed99b50f3389f86c4d17, 0x000df3a967a8b3a7a0de53e6fa96b325, 0x000a7420ecc8dab3c9111cffd76a45ee,
  0x0007ca47d7e207d350c230dfb3536e96, 0x0005c619d4ecb6b2aa94cc9bdf25071d, 0x00044192c68c70cd0dcd89798ada0f1f,
  0x00031ecd8ccad8c768a0b4a643247b38, 0x000246703a5d0ecb7aa649c9d1f4784d, 0x0001a65c77c02339a2c784e1a05fa215,
  0x0001309b1f3dbd8c0f4f762bdc0fd08a, 0x0000da7aa4d6d6c7afdc1bb06666a4d4, 0x00009bd88c72c4fe508dbbcbe0c0980b,
  0x00006e8ef6639f1a48eeba434ddda63e, 0x00004e0018b283912c9d168f99093b85, 0x000036ba48500d2bb59715f6099e8c96,
  0x0000262ff8b2274b75c3ac97a4e15c4c, 0x00001a7fcd8a35b921ca4ab98b910867, 0x000012497e0e855858f3e215b534b49e,
  0x00000c8cda65522bc2a09bfe2be1d2ab, 0x00000890c1e3bd48f52e44a0a452317d, 0x000005d044b5f3fab312ca47a93642ee,
  0x000003ec866c60dfc1af125b862cf561, 0x000002a2427362aa14dcab981eaf71f1, 0x000001c21172893eaf1061d5e32de065,
  0x0000012ac0c8fc6937f176ea9a6b1490, 0x000000c53599433046f2587863c26499, 0x0000008174b954e81060e2ed6ddf978e,
  0x0000005481dcbfb9be3c828af1fcd33d, 0x00000036dbb7784e5be9aa3128bf214b, 0x0000002369c36d4cb8e47e357841459c,
  0x00000016bbaf542c4f16f933f0c32c38, 0x0000000e830f57b0534e6949c22c6c61, 0x000000093650e2ac57dc084f2dcf7710,
  0x00000005d0b2a5828bdc79aade8f8c80, 0x00000003a67f5eeb6869cd4c78df8dca, 0x000000024754e22fc9cdf552bb795b06,
  0x000000016a17313bc626ad42eb69c1fb, 0x00000000df809d88f119d9b977e1bfaa, 0x00000000892f9042530887905e636fcb,
  0x0000000053bba93924697c681f980db2, 0x0000000032d2360e843ce757b7bcc307, 0x000000001eac2ed06899f786c664587e,
  0x000000001268874f48e83a6c42203f86, 0x000000000afc6168d7f22a8f52d3ed34, 0x000000000684f96cd6786632ac67aaf1,
  0x0000000003d8df3448f664c232c72131, 0x000000000241ea0be1f21fca8d3c6613, 0x000000000151359ca4bc01dda8333785,
  0x0000000000c3a74fa166809f1707677e, 0x000000000070e1ec9e83158bc8ba06d1, 0x000000000040c2e57295aeb8120557d6,
  0x000000000024f1e13b38cfe7896c0f7f, 0x000000000014f521aea8d7630def17ec, 0x00000000000bd251775fc502f74d71cf,
  0x000000000006a171e43d5e94498c1ea3, 0x000000000003b2b9136cab88a1f8a518, 0x0000000000020d0b37588058c9a6b7d9,
  0x000000000001218afaa001ce553d4bf1, 0x0000000000009ec5aab954b697e6f9de, 0x0000000000005692836ec5aff5b54db4,
  0x0000000000002ef02e8c18fd12a8e4b7, 0x000000000000194e39bba5cef30faf42, 0x0000000000000d90dbd1f1f891a81110,
  0x000000000000073b396971ebecb4fc5f, 0x00000000000003d53b214e0b939d493f, 0x0000000000000205286e08612ad77b99,
  0x000000000000010f07304f3f03cf0315, 0x000000000000008d3c4cc3d9b9a70d15, 0x00000000000000492eeb004553f60402,
  0x0000000000000025b4e2df63e3fc50ab, 0x0000000000000013516138d73ecc252e, 0x0000000000000009d74b04641d855b8f,
  0x0000000000000004fc207401cd574676, 0x000000000000000282c0f1b34d9c6f23, 0x000000000000000141e835099901ea59,
  0x0000000000000000a04e76fc750a647d, 0x00000000000000004f610b59a6e5f78b, 0x00000000000000002715685ebf5e3935,
  0x000000000000000013226e4f4008e4b7, 0x0000000000000000095094e8649bb722, 0x00000000000000000482401aa0105377,
  0x0000000000000000022b8bccbfe3d338, 0x00000000000000000109df2353e4132f, 0x0000000000000000007e84d608fe46f2,
  0x0000000000000000003bdd544fa8ef1c, 0x0000000000000000001c2a54049cfc31, 0x0000000000000000000d2d1c6e5526b8,
  0x00000000000000000006210c58e80cb5, 0x00000000000000000002d5b96aabd311, 0x000000000000000000014dc2f9835317,
  0x0000000000000000000098a067cddec2, 0x0000000000000000000045661f7ff951, 0x000000000000000000001f605e22a28b,
  0x000000000000000000000e1af5806d35, 0x00000000000000000000064e186d3226, 0x0000000000000000000002cd671a8204,
  0x00000000000000000000013d0bf8162f, 0x00000000000000000000008b51875e0b, 0x00000000000000000000003cdf3190fd,
  0x00000000000000000000001a71e0579a, 0x00000000000000000000000b6c34a568, 0x000000000000000000000004e7c25b06,
  0x000000000000000000000002180b9315, 0x000000000000000000000000e35c4a61, 0x0000000000000000000000005fb93c20,
  0x00000000000000000000000027e8b1aa, 0x0000000000000000000000001060f6b1, 0x000000000000000000000000068406a7,
  0x0000000000000000000000000267b78c, 0x00000000000000000000000000b3a8eb]

theorem table_length : table.length = 155 := by decide +kernel
/-- Each entry is above the next one, and the last entry is above 0. -/
theorem table_falls : ∀ i, i < 155 → table.getD (i + 1) 0 < table.getD i 0 := by decide +kernel
theorem table_sorted : table.Pairwise (· > ·) := by decide +kernel
theorem table_lt : ∀ x ∈ table, x < 2 ^ 127 := by decide +kernel
theorem getD_lt (i : Nat) : table.getD i 0 < 2 ^ 127 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : table[i]? with
  | none => decide
  | some x => exact table_lt x (List.mem_of_getElem? h)
/-- Past the last entry, the list reads as 0. -/
theorem getD_past (i : Nat) (h : 155 ≤ i) : table.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [table_length]; exact h)]; rfl

/-! ## Bounds on the weights -/
def unit : ℕ := 2 ^ 256
def down (a b : ℕ) : ℕ := a * b / unit
def up (a b : ℕ) : ℕ := a * b / unit + 1
/-- With r for q^(k^2), u for q^(2 k + 1) and q2 for q^2, the list holds the next n values of q^(j^2). -/
def run (mul : ℕ → ℕ → ℕ) (q2 : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, r, u => mul r u :: run mul q2 n (mul r u) (mul u q2)
def qlo : ℕ := 0xff44350699737cde8d58d6c4a3b888c88b2af78f60b4278ffb3c86fbf99a653e
def lows : List ℕ := run down (down qlo qlo) 155 unit qlo
def highs : List ℕ := run up (up (qlo + 1) (qlo + 1)) 155 unit (qlo + 1)

def Below (a : ℕ) (x : ℝ) : Prop := (a : ℝ) ≤ unit * x
def Above (a : ℕ) (x : ℝ) : Prop := 0 ≤ x ∧ unit * x ≤ (a : ℝ)

theorem unit_pos : (0 : ℝ) < unit := by unfold unit; positivity
theorem down_below (a b : ℕ) (x y : ℝ) (ha : Below a x) (hb : Below b y) : Below (down a b) (x * y) := by
  have p := unit_pos
  refine Nat.cast_div_le.trans ?_
  rw [div_le_iff₀ p, Nat.cast_mul, show (unit : ℝ) * (x * y) * unit = unit * x * (unit * y) by ring]
  exact mul_le_mul ha hb (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha)
theorem up_above (a b : ℕ) (x y : ℝ) (ha : Above a x) (hb : Above b y) : Above (up a b) (x * y) := by
  have p := unit_pos
  refine ⟨mul_nonneg ha.1 hb.1, le_of_mul_le_mul_left ?_ p⟩
  have h : a * b ≤ unit * (a * b / unit + 1) := (Nat.lt_mul_div_succ _ (by exact_mod_cast p)).le
  have h' : (a : ℝ) * b ≤ unit * (up a b : ℕ) := by exact_mod_cast h
  rw [show (unit : ℝ) * (unit * (x * y)) = unit * x * (unit * y) by ring]
  exact (mul_le_mul ha.2 hb.2 (mul_nonneg p.le hb.1) (Nat.cast_nonneg _)).trans h'

theorem run_length (mul q2) : ∀ n r u, (run mul q2 n r u).length = n
  | 0, _, _ => rfl
  | n + 1, _, _ => congrArg (· + 1) (run_length mul q2 n _ _)
theorem run_holds {R : ℕ → ℝ → Prop} {mul : ℕ → ℕ → ℕ} (h : ∀ a b x y, R a x → R b y → R (mul a b) (x * y)) {q : ℝ}
    {q2 : ℕ} (h2 : R q2 (q * q)) : ∀ n k r u, R r (q ^ k ^ 2) → R u (q ^ (2 * k + 1)) →
      ∀ i < n, R ((run mul q2 n r u).getD i 0) (q ^ (k + i + 1) ^ 2)
  | 0, _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, k, r, u, hr, hu, i, hi => by
    have a : R (mul r u) (q ^ (k + 1) ^ 2) := by
      rw [show (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) by ring, pow_add]; exact h _ _ _ _ hr hu
    have b : R (mul u q2) (q ^ (2 * (k + 1) + 1)) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add, sq q]; exact h _ _ _ _ hu h2
    cases i with
    | zero => exact a
    | succ i =>
      rw [show k + (i + 1) + 1 = k + 1 + i + 1 by ring]
      exact run_holds h h2 n (k + 1) _ _ a b i (by omega)

/-- The first 24 terms of the series of q, and the bound on the rest. -/
def head : ℚ := ∑ m ∈ range 24, (-25 / 8712) ^ m / m.factorial
def rest : ℚ := (25 / 8712) ^ 24 * (25 / ((24 : ℕ).factorial * 24))
theorem series : (qlo : ℚ) ≤ unit * (head - rest) ∧ unit * (head + rest) ≤ (qlo + 1 : ℕ) := by decide +kernel
theorem q_near : |Real.exp (-25 / 8712) - head| ≤ rest := by
  have h := Real.exp_bound (x := -25 / 8712) (by rw [abs_le]; constructor <;> norm_num) (n := 24) (by norm_num)
  rw [show |(-25 / 8712 : ℝ)| = 25 / 8712 by rw [abs_of_neg] <;> norm_num] at h
  unfold head rest; push_cast at h ⊢; exact h
theorem q_below : Below qlo (Real.exp (-25 / 8712)) := by
  have a : (qlo : ℝ) ≤ unit * (head - rest) := by exact_mod_cast series.1
  exact a.trans (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 q_near).1]) unit_pos.le)
theorem q_above : Above (qlo + 1) (Real.exp (-25 / 8712)) := by
  have a : (unit : ℝ) * (head + rest) ≤ (qlo + 1 : ℕ) := by exact_mod_cast series.2
  exact ⟨(Real.exp_pos _).le, (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 q_near).2]) unit_pos.le).trans a⟩

theorem r_eq (k : ℕ) : gaussWeight 13.2 k = Real.exp (-25 / 8712) ^ k ^ 2 := by
  rw [gaussWeight, ← Real.exp_nat_mul]; congr 1; push_cast; ring
theorem lows_below (i : ℕ) (hi : i < 155) : Below (lows.getD i 0) (gaussWeight 13.2 (i + 1)) := by
  have := run_holds down_below (down_below _ _ _ _ q_below q_below) 155 0 unit qlo (by simp [Below])
    (by simpa using q_below) i hi
  rw [r_eq, lows]; simpa only [Nat.zero_add] using this
theorem highs_above (i : ℕ) (hi : i < 155) : Above (highs.getD i 0) (gaussWeight 13.2 (i + 1)) := by
  have := run_holds up_above (up_above _ _ _ _ q_above q_above) 155 0 unit (qlo + 1) (by simp [Above])
    (by simpa using q_above) i hi
  rw [r_eq, highs]; simpa only [Nat.zero_add] using this

/-! ## The entries -/
def zlo : ℕ := unit + 2 * lows.sum
def zhi : ℕ := unit + 2 * highs.sum
/-- The step from entry i to entry i + 1 of a list. -/
def gap (t : List ℕ) (i : ℕ) : ℕ := t.getD i 0 - t.getD (i + 1) 0
def Fits (t : List ℕ) : Prop :=
  ∀ i < 155, gap t i * zhi ≤ 2 ^ 128 * lows.getD i 0 ∧ 2 ^ 128 * highs.getD i 0 < (gap t i + 1) * zlo
theorem fits : Fits table := by unfold Fits; decide +kernel
/-- Control: the same test fails on a list with one entry raised by 1. -/
theorem not_fits : ¬ Fits (table.set 77 (table.getD 77 0 + 1)) := by unfold Fits; decide +kernel

theorem sum_getD : ∀ l : List ℕ, l.sum = ∑ i ∈ range l.length, l.getD i 0
  | [] => rfl
  | a :: l => by rw [List.length_cons, sum_range_succ', List.sum_cons, sum_getD l, Nat.add_comm]; rfl
theorem Z_eq : unit * gaussMass 13.2 155 = unit + 2 * ∑ i ∈ range 155, unit * gaussWeight 13.2 (i + 1) := by
  rw [gaussMass, ← mul_sum, range_eq_Ico, sum_Ico_add' (gaussWeight 13.2) 0 155 1]
  rw [show Ico (0 + 1) (155 + 1) = Icc 1 155 from rfl]; ring
theorem zlo_below : Below zlo (gaussMass 13.2 155) := by
  rw [Below, Z_eq, zlo, sum_getD, show lows.length = 155 from run_length ..]
  push_cast; gcongr with i hi; exact lows_below i (mem_range.1 hi)
theorem zhi_above : unit * gaussMass 13.2 155 ≤ zhi := by
  rw [Z_eq, zhi, sum_getD, show highs.length = 155 from run_length ..]
  push_cast; gcongr with i hi; exact (highs_above i (mem_range.1 hi)).2
theorem Z_pos : 0 < gaussMass 13.2 155 := by
  unfold gaussMass gaussWeight; positivity

theorem m_eq (i : ℕ) (hi : i < 155) : tableCount 13.2 155 16 (i + 1) = gap table i := by
  obtain ⟨a, b⟩ := fits i hi
  have a' : (gap table i : ℝ) * zhi ≤ 2 ^ 128 * lows.getD i 0 := by exact_mod_cast a
  have b' : (2 : ℝ) ^ 128 * highs.getD i 0 < (gap table i + 1) * zlo := by exact_mod_cast b
  have l : (lows.getD i 0 : ℝ) ≤ _ := lows_below i hi
  have h := highs_above i hi
  have zl : (zlo : ℝ) ≤ _ := zlo_below
  have zh := zhi_above
  have z := Z_pos
  have u := unit_pos
  have g : (0 : ℝ) ≤ gap table i := Nat.cast_nonneg _
  rw [tableCount, show (256 : ℝ) ^ 16 = 2 ^ 128 by norm_num,
    Nat.floor_eq_iff (div_nonneg (mul_nonneg (by positivity) h.1) z.le), le_div_iff₀ z, div_lt_iff₀ z]
  generalize gaussWeight 13.2 (i + 1) = r at l h
  generalize gaussMass 13.2 155 = Z at zl zh z
  generalize (gap table i : ℝ) = d at a' b' g
  constructor
  · refine le_of_mul_le_mul_left ?_ u
    calc (unit : ℝ) * (d * Z) = d * (unit * Z) := by ring
      _ ≤ d * zhi := by gcongr
      _ ≤ 2 ^ 128 * (unit * r) := a'.trans (by gcongr)
      _ = _ := by ring
  · refine lt_of_mul_lt_mul_left ?_ u.le
    calc (unit : ℝ) * (2 ^ 128 * r) = 2 ^ 128 * (unit * r) := by ring
      _ ≤ 2 ^ 128 * (highs.getD i 0 : ℝ) := by gcongr; exact h.2
      _ < (d + 1) * (unit * Z) := b'.trans_le (by gcongr)
      _ = _ := by ring

theorem c_step (s : ℝ) (K n k : ℕ) (h : k ≤ K) : tableEntry s K n k = tableCount s K n k + tableEntry s K n (k + 1) := by
  rw [tableEntry, tableEntry, ← add_sum_Ioc_eq_sum_Icc h, Icc_add_one_left_eq_Ioc]
theorem c_from : ∀ n i, i + n = 155 → tableEntry 13.2 155 16 (i + 1) = table.getD i 0
  | 0, i, h => by rw [getD_past i (by omega), tableEntry, Icc_eq_empty (by omega), sum_empty]
  | n + 1, i, h => by
    have f := table_falls i (by omega)
    rw [c_step _ _ _ _ (by omega), m_eq i (by omega), c_from n (i + 1) (by omega), gap]; omega

/-- Place i of the list is entry i + 1 of the table, for every i. Both sides are 0 from i = 155 on. -/
theorem table_getD (i : ℕ) : table.getD i 0 = tableEntry 13.2 155 16 (i + 1) := by
  by_cases h : i ≤ 155
  · exact (c_from (155 - i) i (by omega)).symm
  · rw [getD_past i (by omega), tableEntry, Icc_eq_empty (by omega), sum_empty]
theorem table_eq (k : ℕ) (h : 1 ≤ k) : table.getD (k - 1) 0 = tableEntry 13.2 155 16 k := by
  rw [table_getD, Nat.sub_add_cancel h]
theorem table_map : table = (List.range' 1 155).map (tableEntry 13.2 155 16) := by
  refine List.ext_getElem (by simp [table_length]) fun i h _ => ?_
  rw [← List.getD_eq_getElem _ 0 h, table_getD]; simp [Nat.add_comm]

/-- The size of a draw is the count of the list's values above u, over any n of 155 or more places. -/
theorem size_eq (u n : ℕ) (hn : 155 ≤ n) :
    #{k ∈ Icc 1 155 | u < tableEntry 13.2 155 16 k} = #{i ∈ range n | u < table.getD i 0} := by
  refine (card_bij (fun i _ => i + 1) ?_ (fun _ _ _ _ e => by omega) ?_).symm
  · intro i hi
    obtain ⟨-, b⟩ := mem_filter.1 hi
    have : i < 155 := by
      by_contra c
      rw [getD_past i (by omega)] at b; omega
    exact mem_filter.2 ⟨mem_Icc.2 (by omega), table_getD i ▸ b⟩
  · intro k hk
    obtain ⟨a, b⟩ := mem_filter.1 hk
    have := mem_Icc.1 a
    exact ⟨k - 1, mem_filter.2 ⟨mem_range.2 (by omega), table_eq k this.1 ▸ b⟩, by omega⟩
theorem size_le (u : ℕ) : #{k ∈ Icc 1 155 | u < tableEntry 13.2 155 16 k} ≤ 155 :=
  (card_filter_le _ _).trans (by simp)
/-- One draw, read from the list. -/
theorem tableScan_eq (v : Fin 16 → Fin 256) : tableScan v =
    let x := ∑ i, (v i).val * 256 ^ i.val
    let size : ℤ := #{i ∈ range 155 | x / 2 < table.getD i 0}
    if x % 2 = 1 then -size else size := by
  simp only [tableScan]; rw [← size_eq _ 155 le_rfl]
end Graupel.Literals.Table
