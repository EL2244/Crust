import Rime.Correctness.Proof.Steer
import Rime.Correctness.Witness.NonceA
import Rime.Correctness.Witness.NonceB
import Rime.Correctness.Witness.NonceC
import Rime.Correctness.Witness.Pieces
import Rime.Witness.Controls.Varied
import Rime.Witness.Live.Text
/-! # The piece, the nonce and the matrix of the witness -/
noncomputable section
namespace Rime.Correctness
open Classical Finset Function Common Rime.Lemmas.Sampler
open Rime.Witness.Controls (lone lone_get mgf_lone)

/-! ## Draws -/
/-- The nonzero values of the nonce at the variance V. -/
def first (V : ℕ) : ℕ := 2 ^ (ladder (32 * V) 1).length
def second (V : ℕ) : ℕ := 2 ^ (ladder V 1).length * 2 ^ 6
theorem nonce_draw : ∀ ρ ∈ allowed, ∃ X : ℕ → Strings, ∀ n < 64,
    gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (X n) = some (spikes (1024 + n) n (first ρ.V) (second ρ.V)) := by
  have h : ∀ ρ ∈ rows, Ready (32 * ρ.V, 1) (ρ.V, 1) (4 * 4) 6 := by
    simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨nonce_2100, nonce_2134, nonce_2161, nonce_2184, nonce_1514, nonce_1567, nonce_1618, nonce_1206, nonce_1273,
      nonce_1012, nonce_2228, nonce_2255, nonce_2282, nonce_2309, nonce_1612, nonce_1669, nonce_1707, nonce_1280,
      nonce_1339, nonce_1072, nonce_2228, nonce_2255, nonce_2282, nonce_2309, nonce_1612, nonce_1669, nonce_1707,
      nonce_1280, nonce_1339, nonce_1072⟩
  refine anyK (fun ρ m => ⟨_, fun n l => (sample_spikes l (by omega) (by omega) (h ρ m)).trans ?_⟩) fun _ _ h => h
  simp [first, second]
/-- Half-bytes 4, with one half-byte 3 at the start of the polynomials 3 and 5. -/
def stockSpikes : Strings := fun j y => if (j.val = 12 ∨ j.val = 20) ∧ y.val = 0 then 67 else 68
set_option maxRecDepth 100000 in
theorem stock_draw : stockPiece stockSpikes = some (spikes 768 0 1 1) :=
  Live.bounded_of (b := fun m j => if (m = 3 ∨ m = 5) ∧ j = 0 then 3 else 4) (by decide +kernel)
    (fun k => by have := k.2; show _ = if k.val = 768 then (1 : ℤ) else 0; split_ifs <;> omega)
    fun k => by have := k.2; show _ = if k.val = 0 then (1 : ℤ) else 0; split_ifs <;> omega
attribute [local irreducible] gaussianSample stockPiece Ready strings in
theorem piece_draw : ∀ ρ ∈ allowed, ∃ X, ρ.dist.draw X = some (spikes 768 0 1 1) := by
  have u : ∃ X, PieceDist.uniform.draw X = some (spikes 768 0 1 1) := ⟨_, stock_draw⟩
  have g {a b} (h : Ready (a, 256) (b, 256) (4 * 3) 0) (e : ladder a 256 = [] ∧ ladder b 256 = []) :
      ∃ X, (PieceDist.gauss a b).draw X = some (spikes 768 0 1 1) :=
    ⟨_, (sample_spikes (n := 0) (by omega) (by omega) (by omega) h).trans (by rw [e.1, e.2]; rfl)⟩
  refine anyK ?_ fun _ _ h => h
  simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨g piece_14689 (by decide), g piece_13998 (by decide), g piece_13852 (by decide), g piece_13994 (by decide),
    g piece_14270 (by decide), g piece_14109 (by decide), g piece_16377 (by decide), g piece_14052 (by decide),
    g piece_16377 (by decide), g piece_14306 (by decide),
    u, u, u, u, u, u, u, u, u, u, u, u, u, u, u, u, u, u, u, u⟩

/-! ## The key check -/
theorem gram_spikes (a b : ℤ) (m : Fin 256) : gram (spikes 768 0 a b) m = if m.val = 0 then a ^ 2 + 2 * b ^ 2 else 0 := by
  have one (a : ℤ) : times (Pi.single 0 a) (conj (Pi.single 0 a)) m = if m.val = 0 then a ^ 2 else 0 := by
    have c : conj (Pi.single 0 a) = Pi.single 0 a := by
      funext k; by_cases e : k = 0
      · rw [e]; exact if_pos rfl
      · rw [conj, if_neg e, Pi.single_eq_of_ne e, Pi.single_eq_of_ne (neg_ne_zero.2 e), neg_zero]
    rw [c, times, sum_eq_single 0 (fun l _ e => by rw [Pi.single_eq_of_ne e, mul_zero]) (fun n => (n (mem_univ _)).elim),
      if_pos (Fin.zero_le _), sub_zero, Pi.single_eq_same, Pi.single_apply, ite_mul, zero_mul, sq]
    exact if_congr Fin.ext_iff rfl rfl
  have p {n : ℕ} (s : Fin n) (a : ℤ) (l : Fin n) : part (fun i : Fin (n * 256) => if i.val = 256 * s.val then a else 0) l =
      Pi.single 0 (if l = s then a else 0) := by
    funext k
    show (if k.val + 256 * l.val = 256 * s.val then a else 0) = _
    have := k.2
    simp only [Pi.single_apply, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> first | rfl | omega
  have p₁ := p (3 : Fin 5) a
  have p₂ := p (0 : Fin 6) b
  simp only [gram, show part (spikes 768 0 a b).1 = _ from funext p₁, show part (spikes 768 0 a b).2 = _ from funext p₂, one]
  split_ifs <;> simp
attribute [local irreducible] logMgf gram in
theorem check_spikes (nb nom lam : ℕ) (off : ℤ) (a : ℕ) (h₁ : 4 * a < 2 ^ nb)
    (h₂ : off + lam * (49 * (33 * (a : ℤ) ^ 2 * (2 ^ 88 / nom) / 2 ^ 48) / 2 ^ 10 + 1) + 1176 ≤ 0)
    (h₃ : 4 * 2 ^ 30 - (49 * (33 * (a : ℤ) ^ 2 * (2 ^ 88 / nom) / 2 ^ 48) / 2 ^ 10 + 1) ≠ 0) :
    keyCheck nb nom lam off (spikes 768 0 a (4 * a)) = true := by
  have g : (Vector.ofFn fun m : Fin 128 => gram (spikes 768 0 a (4 * a)) (m.castLE (by decide : 128 ≤ 256)) * (2 ^ 88 / nom) / 2 ^ 48) =
      lone (33 * (a : ℤ) ^ 2 * (2 ^ 88 / nom) / 2 ^ 48) := congrArg _ (funext fun m => by
    rw [gram_spikes, Fin.val_castLE]; split
    · congr 2; ring
    · rw [zero_mul, Int.zero_ediv])
  have b (u : ℤ) : (Vector.ofFn fun m : Fin 128 => (lam : ℤ) * (lone u)[m] / 2 ^ 10) = lone ((lam : ℤ) * u / 2 ^ 10) :=
    congrArg _ (funext fun m => by
      rw [lone_get]; split
      · rfl
      · rw [mul_zero, Int.zero_ediv])
  have r (u : ℤ) : ∑ m ∈ (univ : Finset (Fin 128)).erase 0, (lone u)[m] ^ 2 = 0 :=
    sum_eq_zero fun m q => by rw [lone_get, if_neg (show ¬ m.val = 0 from fun e => (mem_erase.1 q).1 (Fin.ext e))]; rfl
  have z (u : ℤ) : (lone u)[0] = u := by simp [lone]
  have p : 4 * (a : ℤ) < 2 ^ nb := by exact_mod_cast h₁
  simp only [keyCheck, g, spread, b, r, z, mgf_lone, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ⟨trivial, h₂⟩, ?_⟩
  · show _ ≤ (if i.val = 768 then (a : ℤ) else 0) ∧ (if i.val = 768 then (a : ℤ) else 0) < _; split <;> omega
  · show _ ≤ (if i.val = 0 then 4 * (a : ℤ) else 0) ∧ (if i.val = 0 then 4 * (a : ℤ) else 0) < _; split <;> omega
  · rw [mul_zero, Int.zero_ediv]; exact mul_self_pos.2 h₃
/-- A bound on the weight of the piece in a share. -/
def most (ρ : Row) : ℕ := ρ.n.choose (ρ.t - 1) * ρ.L
theorem checks_pass : ∀ ρ ∈ allowed, ∀ a ≤ most ρ, keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (spikes 768 0 a (4 * a)) = true := fun ρ m a ha =>
  have := (anyK (by decide +kernel) fun _ _ h => h : ∀ ρ ∈ allowed, ∀ a ≤ most ρ, 4 * a < 2 ^ ρ.nb ∧
    ρ.off + ρ.tilt * (49 * (33 * (a : ℤ) ^ 2 * (2 ^ 88 / ρ.nom) / 2 ^ 48) / 2 ^ 10 + 1) + 1176 ≤ 0 ∧
    4 * 2 ^ 30 - (49 * (33 * (a : ℤ) ^ 2 * (2 ^ 88 / ρ.nom) / 2 ^ 48) / 2 ^ 10 + 1) ≠ 0) ρ m a ha
  check_spikes _ _ _ _ a this.1 this.2.1 this.2.2

/-! ## The accept test -/
theorem sum_abs {c : Challenge} (h : admissible c) : ∑ k, |c k| ≤ (49 : ℕ) := by
  unfold admissible at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← h.1.2, card_filter]; push_cast
  refine sum_le_sum fun k _ => ?_
  split
  · exact h.1.1 k
  · next e => rw [not_not.1 e]; rfl
theorem size_spikes (j j') (a b : ℕ) : size (spikes j j' a b).1 ≤ a ∧ size (spikes j j' a b).2 ≤ b :=
  ⟨size_le_iff.2 fun i => by simp only [spikes]; split <;> simp, size_le_iff.2 fun i => by simp only [spikes]; split <;> simp⟩
/-- A bound on the integer that the accept test reads. -/
def top (ρ : Row) : ℕ := 2 * ρ.L * (4096 * (49 * most ρ) + 8 * (65536 * (49 * (4 * most ρ)))) +
  (1280 * (49 * most ρ) ^ 2 + 2 * (1536 * (49 * (4 * most ρ)) ^ 2)) + ρ.lnMZ
theorem row_facts : ∀ ρ ∈ allowed, (∀ j : Fin 64, 2 ^ j.val ≤ top ρ → (0 : ℤ) < (powers ρ.Z 64 192).getD j 0) ∧
    (1 ≤ first ρ.V ∧ first ρ.V ≤ 4096) ∧ (32768 ≤ second ρ.V ∧ second ρ.V ≤ 65536) ∧ (first ρ.V).Coprime q ∧
    1 ≤ ρ.n.choose (ρ.t - 1) ∧ ρ.n.choose (ρ.t - 1) ≤ 10 := anyK (by decide +kernel) fun _ _ h => h
theorem accepts_spikes {ρ : Row} (hρ : ρ ∈ allowed) {c : Challenge} (hc : admissible c) {a j : ℕ} (ha : a ≤ most ρ) (hj : j < 64) :
    accept ρ.Z ρ.L ρ.lnMZ c (spikes 768 0 a (4 * a)) (spikes (1024 + j) j (first ρ.V) (second ρ.V)) 0 = true := by
  obtain ⟨pos, ⟨-, f⟩, ⟨-, s⟩, -⟩ := row_facts ρ hρ
  have n := size_spikes 768 0 a (4 * a)
  rw [Nat.cast_mul, Nat.cast_ofNat] at n
  generalize spikes 768 0 a (4 * a) = N at n
  have b₁ (i) : |scale c N.1 i| ≤ (49 * most ρ : ℕ) := (abs_le_size _ i).trans (Nat.cast_le.2 ((size_scale_le (sum_abs hc) _).trans (by omega)))
  have b₂ (i) : |scale c N.2 i| ≤ (49 * (4 * most ρ) : ℕ) :=
    (abs_le_size _ i).trans (Nat.cast_le.2 ((size_scale_le (sum_abs hc) _).trans (by omega)))
  have spike {m : ℕ} (j : Fin m) (y Y b : ℕ) (v : Fin m → ℤ) (hy : y ≤ Y) (hv : ∀ i, |v i| ≤ b) :
      dot (fun i => if i.val = j.val then (y : ℤ) else 0) v ≤ (Y * b : ℕ) := by
    rw [dot, sum_eq_single j (fun i _ e => by rw [if_neg fun u => e (Fin.ext u), zero_mul]) (by simp), if_pos rfl]
    push_cast
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hv j)) (Int.natCast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hy) (Int.natCast_nonneg _))
  have sq {m : ℕ} (b : ℕ) (v : Fin m → ℤ) (hv : ∀ i, |v i| ≤ b) : ∑ i, v i ^ 2 ≤ (m * b ^ 2 : ℕ) :=
    (sum_le_card_nsmul _ _ ((b : ℤ) ^ 2) fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2).trans (by simp)
  have c₁ := spike (⟨1024 + j, by omega⟩ : Fin (5 * 256)) _ _ _ _ f b₁
  have c₂ := spike (⟨j, by omega⟩ : Fin (6 * 256)) _ _ _ _ s b₂
  have E : 2 * (ρ.L : ℤ) * cross c N (spikes (1024 + j) j (first ρ.V) (second ρ.V)) + energy c N + ρ.lnMZ ≤ top ρ := by
    rw [top, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul 2, Nat.cast_add, Nat.cast_mul 8, Nat.cast_add, Nat.cast_mul 2]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add c₁ (mul_le_mul_of_nonneg_left c₂ (by norm_num))) (by positivity))
      (add_le_add (sq _ _ b₁) (mul_le_mul_of_nonneg_left (sq _ _ b₂) (by norm_num)))) le_rfl
  have l : le (0 : B 8) = 0 := by simp [le]
  simp only [accept, Bool.or_eq_true, decide_eq_true_eq, Pi.zero_apply, l]
  exact .inr fun j t => by simpa using pos j ((Nat.ge_two_pow_of_testBit t).trans (Int.toNat_le.2 E))

/-! ## The matrix -/
/-- Steps of 2 γ₂ in most places. The product of column 4 with n is two steps, and at its first place two steps and a
distance that ends 3,000 below the edge of an interval. -/
def matrix (n : ℕ) : Mat := fun r s k => if s = 1 then 2 * 523776 else if s = 3 then 8193 else
  if s = 4 then (2 * 523776 + if r.val = 0 ∧ k.val = 0 then 258888 else 0) * (n : Fq)⁻¹ else 523776
theorem app_spike (A : Mat) (s : Fin 5) (n : Fin 256) (a : Fq) {v : Vec 5 Fq} (h : ∀ i, v i = if i.val = 256 * s.val + n then a else 0) (i) :
    A.app v i = (if n ≤ i.modNat then A i.divNat s (i.modNat - n) else -A i.divNat s (i.modNat - n)) * a := by
  have e (j : Fin 5) (m : Fin 256) : v (finProdFinEquiv (j, m)) = if j = s ∧ m = n then a else 0 := by
    have := m.2; have := n.2
    rw [h]; exact if_congr (by show m.val + 256 * j.val = _ ↔ _; simp only [Fin.ext_iff]; omega) rfl rfl
  rw [Mat.app, sum_eq_single s (fun j _ u => by exact sum_eq_zero fun m _ => by simp [e, u]) (by simp), ringMul,
    sum_eq_single n (fun m _ u => by simp [e, u]) (by simp), e, if_pos (show s = s ∧ n = n from ⟨rfl, rfl⟩)]
theorem app_nonce {n : ℕ} (co : n.Coprime q) {j : ℕ} (hj : j < 64) (b i) : ∃ m : ℤ, (m = 2 ∨ m = -2) ∧
    (matrix n).app (modq (spikes (1024 + j) j n b).1) i = 523776 * m + if i.val = j then 258888 else 0 := by
  have inv := ZMod.coe_mul_inv_eq_one _ co
  have v : i.val = 256 * i.divNat.val + i.modNat.val := by simp [Nat.div_add_mod]
  have s := Fin.sub_val_of_le (a := i.modNat) (b := ⟨j, by omega⟩)
  have s' := Fin.coe_sub_iff_lt (a := i.modNat) (b := ⟨j, by omega⟩)
  have := i.modNat.2
  rw [app_spike _ 4 ⟨j, by omega⟩ n fun i => by simp [modq, spikes]]
  simp only [matrix, Fin.le_def, Fin.lt_def] at s s' ⊢
  rw [if_neg (show ¬ (4 : Fin 5) = 1 by decide), if_neg (show ¬ (4 : Fin 5) = 3 by decide), if_pos trivial]
  split
  · next l => exact ⟨2, .inl rfl, by
      rw [mul_assoc, mul_comm _⁻¹, inv, mul_one, s l, if_congr (show _ ↔ i.val = j by omega) rfl rfl]; push_cast; ring⟩
  · next l => exact ⟨-2, .inr rfl, by
      rw [neg_mul, mul_assoc, mul_comm _⁻¹, inv, mul_one, s'.2 (by omega), if_neg (by omega), if_neg (by omega)]; push_cast; ring⟩
theorem app_offset (n κ i) : ∃ m : ℤ, (m = 1 ∨ m = -1 ∨ m = 3 ∨ m = -3) ∧ (matrix n).app (shiftOf κ) i = 523776 * m := by
  rw [app_shift]
  simp only [matrix]
  split_ifs <;> first | contradiction | skip
  exacts [⟨-3, by simp, by push_cast; ring⟩, ⟨1, by simp, by push_cast; ring⟩, ⟨-1, by simp, by push_cast; ring⟩, ⟨3, by simp, by push_cast; ring⟩]
theorem gap_step {m s e : ℤ} (hm : |m| ≤ 15) (hs : |s| ≤ 3) (he : |e| ≤ 300000) :
    gap (m : ZMod 16) (523776 * (m + s) + e) = 523776 * s + e + if m < 0 then 1 else 0 := by
  rw [abs_le] at hm hs he
  have v : (((m : ZMod 16).val : ℕ) : ℤ) = m + if m < 0 then 16 else 0 := by rw [ZMod.val_intCast]; split <;> omega
  refine gap_eq ?_ (by split <;> omega) (by split <;> omega)
  rw [← Int.cast_natCast (m : ZMod 16).val, v]
  split <;> push_cast
  · linear_combination -q_zero
  · ring
/-- A point well inside the interval m has no other interval near it. -/
theorem pin {a : ZMod 16} {v : Fq} {m e : ℤ} (hm : |m| ≤ 14) (hv : v = 523776 * m + e) (he : |e| ≤ 261690)
    (h : |gap a v| ≤ 262080) : a = m := by
  rw [abs_le] at hm he h
  have : (v.val : ℤ) = 523776 * m + e + if 523776 * m + e < 0 then 8380417 else 0 :=
    val_of_int (by rw [hv]; split <;> push_cast <;> simp [q_zero]) (by split <;> omega) (by split <;> omega)
  have := gap_spec a v
  have : a.val < 16 := ZMod.val_lt a
  rw [eq_comm, cast_eq]
  split_ifs at * <;> omega
end Rime.Correctness
