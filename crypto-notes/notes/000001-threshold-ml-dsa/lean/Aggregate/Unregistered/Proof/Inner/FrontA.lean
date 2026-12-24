import Aggregate.Unregistered.Proof.Inner.FrontKey
import Aggregate.Unregistered.Statement.Inner.Front
open Aggregate.Circuit.Unregistered.KOk Aggregate.Iop.Decode Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered.KOk (SixRows ownRows blockL)
open Aggregate.Iop.Inner.FrontProof
open scoped Classical

namespace Aggregate.Iop.Inner.Any.Fr

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)

def Vanish (n s : ℕ) (T : ℕ → ℕ → BitVec 64) (π : Fin 2) (Rs : ℕ → ℕ → ℕ → ℤ) :
    Set ((Fin 9 → K) × (Fin n → Fin 9 → K)) :=
  {d | ∀ u < 256, FrontProof.coef n s (onF π) (inv32 π) T Rs (chalF β π (point d.1)) (tfOf β π d.2) u = 0}

theorem vanish_digest (n s : ℕ) (T : ℕ → ℕ → BitVec 64) (π : Fin 2) (Rs : ℕ → ℕ → ℕ → ℤ) {k u : ℕ}
    (hk : k < 27) (hu : u < 256) (h : (digestD n T Rs k u : F π) ≠ 0) :
    chance (Vanish β n s T π Rs) ≤ max (33 * eps 0) (27 * eps 1) := by
  have hm : (0 : ℚ) ≤ max (33 * eps 0) (27 * eps 1) :=
    le_max_of_le_left (mul_nonneg (by norm_num) (eps_nonneg 0))
  have key : ∀ tf : Fin n → Fin 9 → K, chance {w : Fin 9 → K | FrontProof.coef n s (onF π) (inv32 π) T
      Rs (chalF β π (point w)) (tfOf β π tf) u = 0} ≤ max (33 * eps 0) (27 * eps 1) := by
    intro tf
    obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
    · obtain ⟨P, P0, Pd, Pe⟩ := coef_poly n s (onF 0) (inv32 0) T _ (tfOf β 0 tf) hk h
      have := chance_root β front_fields mass_sound 0 P0 Pd
      simp only [Pe] at this
      exact this.trans (le_max_of_le_left (by norm_num))
    · have := domainF front_fields 1
      obtain ⟨P, P0, Pd, Pe⟩ := coef_poly_off n s (inv32 1) T _ (tfOf β 1 tf) hk h
      rw [onF_one]
      exact ((chance_mono fun w hw => Pe _ hw).trans
        (chance_root β front_fields mass_sound 1 P0 Pd)).trans (le_max_of_le_right (by norm_num))
  refine le_trans (chance_mono ?_) (OpFrame.chance_fst_le _ hm key)
  intro d hd
  exact hd u hu

theorem vanish_ring {n s : ℕ} (hn : n + 6 ≤ 33) (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ)
    (hs : ∀ k < 27, ∀ u < 256, (digestD n T Rs k u : F 0) = 0) {j k u : ℕ} (hj : j < 2 ^ n)
    (hk : k < 7) (hu : u < 256)
    (h : ringD (blk (T j)) (Rs j) (if j < s then 1 else 0) (inv32 0) k u ≠ 0) :
    chance (Vanish β n s T 0 Rs) ≤ max (33 * eps 0) (27 * eps 1) := by
  let c : ℕ → ℕ → F 0 := fun i k =>
    ringD (blk (T i)) (Rs i) (if i < s then 1 else 0) (inv32 0) k u
  have hU := chance_root β front_fields mass_sound 0 (polyOf_ne (N := 6) (c := c j) (by omega) h)
    (polyOf_deg 6 (c j))
  have e0 := eps_nonneg 0
  refine le_trans (chance_mono fun d hd => ?_) (le_trans (chance_fst_or_snd_le _
    (fun w => {tf : Fin n → Fin 9 → K | ∑ i ∈ range (2 ^ n), eqZ n (tfOf β 0 tf) i *
      (polyOf 6 (c i)).eval (chalF β 0 (point w)) = 0}) hU (y := n * eps 0) (by positivity)
    fun w hw => chance_table β 0 hj _ hw) (le_max_of_le_left ?_))
  · right
    have := hd u hu
    rw [FrontProof.coef, onF_zero, one_mul, sum_eq_zero (s := range 27) fun i hi => by
      rw [hs i (mem_range.1 hi) u hu, mul_zero], add_zero] at this
    simp only [Set.mem_setOf_eq, polyOf_eval]
    exact this
  · have : (n : ℚ) + 6 ≤ 33 := by exact_mod_cast hn
    push_cast
    nlinarith

theorem exists_half {l : KInner} {n : ℕ} (hn : n + 6 ≤ 33) (hc : l.s ≤ 2 ^ n)
    {T : ℕ → ℕ → BitVec 64} (h : ¬ (RingRows l T ∧ Digest l T)) :
    ∃ π, chance (Vanish β n l.s (sigOf T) π (rowsAt l T π)) ≤ max (33 * eps 0) (27 * eps 1) := by
  by_cases hs : Digest l T
  · have hr : ¬ RingRows l T := fun hr => h ⟨hr, hs⟩
    simp only [RingRows, not_forall] at hr
    obtain ⟨j, hj, hne⟩ := hr
    obtain ⟨h1, h2⟩ := mem_Ico.1 hj
    simp only [six_iff (pairRow l) l.s T h1, not_forall] at hne
    obtain ⟨k, hk, u, hu, hne⟩ := hne
    refine ⟨0, vanish_ring β hn _ _ ((digest_iff l T hc).1 hs 0) (j := j) (by omega) hk hu ?_⟩
    rwa [if_pos h2]
  · simp only [digest_iff l T hc, not_forall] at hs
    obtain ⟨π, k, hk, u, hu, hne⟩ := hs
    exact ⟨π, vanish_digest β n l.s _ π _ hk hu hne⟩

section Pack
omit [Fintype K] [Algebra (ZMod 2) K]
variable {n : ℕ} (π : Fin 2) (wR : Fin 9 → K) (tf : Fin n → Fin 9 → K) (mq : Read K 256 256)
  (r : Fin 9 → K) (s : Rounds K) (v : Read K 11 11) (phi : Fin 9 → K)

theorem pack_r : packA n wR tf mq r s v phi π (n + 257) = point r := by
  unfold packA
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem pack_phi : packA n wR tf mq r s v phi π (5 * n + 269) = point phi := by
  unfold packA
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem pack_tf {k : ℕ} (hk : k < n) :
    packA n wR tf mq r s v phi π (n - k) = point (point tf (n - k - 1)) := by
  unfold packA
  rw [if_neg (by omega), if_pos (by omega)]

theorem pack_mq {u : ℕ} (hu : u < 256) : packA n wR tf mq r s v phi π (n + 1 + u) = mq.items π u := by
  unfold packA
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem pack_x {k : ℕ} (hk : k < n) :
    packA n wR tf mq r s v phi π (n + 258 + 4 * (n - 1 - k) + 3) = s.2 k := by
  unfold packA
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), if_pos (by omega),
    show n - 1 - (n + 258 + 4 * (n - 1 - k) + 3 - (n + 258)) / 4 = k by omega]

theorem pack_v {i : ℕ} (hi : i < 11) :
    packA n wR tf mq r s v phi π (5 * n + 258 + i) = v.items π i := by
  unfold packA
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem pack_d {k j : ℕ} (hk : k < n) (hj : j < 3) :
    packA n wR tf mq r s v phi π (n + 258 + 4 * (n - 1 - k) + j) = s.1 k π j := by
  unfold packA
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), if_neg (by omega),
    show n - 1 - (n + 258 + 4 * (n - 1 - k) + j - (n + 258)) / 4 = k by omega,
    show (n + 258 + 4 * (n - 1 - k) + j - (n + 258)) % 4 = j by omega]

end Pack

omit [Fintype K] in
theorem valsA_pack (n : ℕ) (π : Fin 2) (wR : Fin 9 → K) (tf : Fin n → Fin 9 → K)
    (mq : Read K 256 256) (r : Fin 9 → K) (s : Rounds K) (v : Read K 11 11) (phi : Fin 9 → K) :
    valsA β n π (packA n wR tf mq r s v phi) =
      { wR := chalF β π (point wR), r := chalF β π (point r), phi := chalF β π (point phi)
        tf := tfOf β π tf
        mq := fun u => if u < 256 then readF β π (mq.items π u) else 0
        xs := cut n (xOf β π s)
        v := fun i => if i < 11 then readF β π (v.items π i) else 0
        d := fun k j => if k < n ∧ j < 3 then dOf β π s k j else 0 } := by
  refine valsA_ext (congrArg (chalF β π) (if_pos rfl))
    (congrArg (chalF β π) (pack_r π wR tf mq r s v phi))
    (congrArg (chalF β π) (pack_phi π wR tf mq r s v phi))
    (funext fun k => if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl)
    (funext fun u => if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl)
    (funext fun k => if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl)
    (funext fun i => if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl)
    (funext fun k => funext fun j => if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl)
  · exact congrArg (chalF β π) (pack_tf π wR tf mq r s v phi h)
  · exact congrArg (readF β π) (pack_mq π wR tf mq r s v phi h)
  · exact congrArg (chalF β π) (pack_x π wR tf mq r s v phi h)
  · exact congrArg (readF β π) (pack_v π wR tf mq r s v phi h)
  · exact congrArg (readF β π) (pack_d π wR tf mq r s v phi h.1 h.2)

def MiddleOn (pr : Fin 2 → ℕ → ℕ → ℕ → ℤ) (s n lr0 : ℕ) (t : Items K) (a : Tab K) : Prop :=
  ∀ π, let V := valsA β n π t
    Check1 V n s (onF π) (inv32 π) (slots β n lr0 a) ∧
      batch V = ∑ x ∈ range s, eqZ n V.xs x * ∑ c ∈ Ico 37 69, V.wc c * ∑ u ∈ range 256, (pr π x c u : F π) * V.r ^ u

omit [Fintype K] in
theorem middle_pack {pr : Fin 2 → ℕ → ℕ → ℕ → ℤ} {s n lr0 : ℕ} (hc : s ≤ 2 ^ n)
    (a : Tab K) (wR : Fin 9 → K) (tf : Fin n → Fin 9 → K) (mq : Read K 256 256) (r : Fin 9 → K)
    (o : Rounds K) (v : Read K 11 11) (phi : Fin 9 → K) :
    MiddleOn β pr s n lr0 (packA n wR tf mq r o v phi) a ↔ ∀ π,
      rounds (fun j c => cubic (dOf β π o j) (xOf β π o j) c) n
        ((chalF β π (point r) ^ 256 + 1) *
          ∑ u ∈ range 256, readF β π (mq.items π u) * chalF β π (point r) ^ u) =
        rhs (FrontProof.mk (chalF β π (point wR)) (tfOf β π tf) (chalF β π (point r)) (cut n (xOf β π o))
          fun i => if i < 11 then readF β π (v.items π i) else tv n (rowsOn pr s (slots β n lr0 a) π)
            (chalF β π (point wR)) (chalF β π (point r)) (cut n (xOf β π o)) i) n s (onF π) (inv32 π)
          (sigOf (slots β n lr0 a)) ∧
      ∑ i ∈ range 11, chalF β π (point phi) ^ i * readF β π (v.items π i) =
        ∑ i ∈ range 11, chalF β π (point phi) ^ i * tv n (rowsOn pr s (slots β n lr0 a) π) (chalF β π (point wR))
          (chalF β π (point r)) (cut n (xOf β π o)) i := by
  refine forall_congr' fun π => ?_
  simp only
  rw [batch_tv pr s (slots β n lr0 a) hc π, check1_iff pr, valsA_pack]
  refine and_congr (Eq.congr ?_ ?_) (Eq.congr_left ?_)
  · rw [rounds_congr (g := fun j c => cubic (dOf β π o j) (xOf β π o j) c) n _ fun j hj => by
      funext c; simp [ValsA.slotStep, cubic, cut, hj]]
    simp only
    rw [sum_if]
  · congr 2
    funext i
    simp only
    split
    · rfl
    · rfl
  · exact sum_congr rfl fun i hi => by simp only; rw [if_pos (mem_range.1 hi)]

theorem front_a : FrontAStmt := by
  intro K _ _ _ β p l lr0 κ a hok hl hc hbad
  obtain ⟨-, hn, -, -, hg⟩ := hok
  obtain ⟨l1, l2, l3, l4, -, -⟩ := hl
  have g1 := hg p.gW (by simp)
  have g2 := hg p.gR (by simp)
  have g3 := hg p.gSlot (by simp)
  have g4 := hg p.gPhi (by simp)
  obtain ⟨π, hπ⟩ := exists_half β hn hc hbad
  have := domainF front_fields π
  have h16 : 16 ≤ 2 ^ p.n := le_trans (Nat.le_add_right 16 _) hc
  refine doomed_ground_of (by omega) _ hπ l1 fun d hd mq => ?_
  obtain ⟨u, hu, hne⟩ : ∃ u < 256, FrontProof.coef p.n l.s (onF π) (inv32 π) (sigOf (slots β p.n lr0 a))
      (rowsAt l (slots β p.n lr0 a) π)
      (chalF β π (point d.1)) (tfOf β π d.2) u ≠ 0 := by
    by_contra hh
    exact hd fun u hu => by_contra fun h => hh ⟨u, hu, h⟩
  obtain ⟨P, P0, Pd, Pe⟩ := (red_cube hc h16 (onF π) (inv32 π) (sigOf (slots β p.n lr0 a))
      (rowsAt l (slots β p.n lr0 a) π)
    (chalF β π (point d.1)) (tfOf β π d.2)).gap hu hne fun u => readF β π (mq.items π u)
  refine doomed_ground_of (by omega) _ ((chance_root β front_fields mass_sound π P0 Pd).trans
    (mul_le_mul_of_nonneg_left (eps_le_one π) (by norm_num))) (by exact_mod_cast l2) fun r hr => ?_
  have hr' : _ ≠ _ := fun e => hr (show P.eval _ = 0 by rw [Pe]; exact sub_eq_zero.2 e)
  refine Doomed.bind ?_ (rounds_doomed β front_fields mass_sound π (a := 3) (b := 2) g3 ?_
    (deg_Phi (n := p.n) (s := l.s) (i32 := inv32 π) (sigOf (slots β p.n lr0 a))
      (rowsAt l (slots β p.n lr0 a) π)
      (chalF β π (point d.1)) (tfOf β π d.2) (chalF β π (point r)) (deg_half π)) cubic ?_ p.n _
      hr'.symm)
  · intro o ho v
    let gap : ℕ → F π := fun i => readF β π (v.items π i) -
      tv p.n (rowsAt l (slots β p.n lr0 a) π) (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o)) i
    have hm : (10 : ℚ) * eps π ≤ max (10 * eps 0) (10 * eps 1) :=
      le_max_of_le_right (mul_le_mul_of_nonneg_left (eps_le_one π) (by norm_num))
    by_cases hv : ∃ i < 11, gap i ≠ 0
    · obtain ⟨i, hi, hne⟩ := hv
      have hB : chance {phi : Fin 9 → K | (polyOf 10 gap).eval (chalF β π (point phi)) = 0} ≤
          max (10 * eps 0) (10 * eps 1) :=
        (chance_root β front_fields mass_sound π (polyOf_ne (N := 10) (by omega) hne)
          (polyOf_deg 10 gap)).trans (by exact_mod_cast hm)
      refine doomed_ground_of (by omega) _ hB l4 fun phi hphi hm => hphi ?_
      have := ((middle_pack β hc a _ _ _ _ _ _ _).1 hm π).2
      show (polyOf 10 gap).eval _ = 0
      rw [polyOf_eval]
      simp only [gap, mul_sub, sum_sub_distrib]
      exact sub_eq_zero.2 this
    · refine doomed_ground_of (by omega) ∅ (x := max (10 * eps 0) (10 * eps 1))
        (by rw [chance_empty]; exact le_trans (mul_nonneg (by norm_num) (eps_nonneg π)) hm) l4
        fun phi _ hm => ho ?_
      have e : (fun i => if i < 11 then readF β π (v.items π i) else tv p.n (rowsAt l (slots β p.n lr0 a) π)
          (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o)) i) = tv p.n (rowsAt l (slots β p.n lr0 a) π)
          (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o)) := by
        funext i
        split
        · rename_i hi
          exact sub_eq_zero.1 (by_contra fun h => hv ⟨i, hi, h⟩)
        · rfl
      have := ((middle_pack β hc a _ _ _ _ _ _ _).1 hm π).1
      rw [e] at this
      exact this
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (pass_nonneg _)) l3
    obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
    · exact le_max_of_le_left (by norm_num [slotDeg])
    · exact le_max_of_le_right (by norm_num [slotDeg])
  · intro m c
    let e : ℕ → F π := fun j => readF β π (m.items π j)
    refine ⟨C (e 0) + C (c - 2 * e 0 - e 1 - e 2) * X + C (e 1) * X ^ 2 + C (e 2) * X ^ 3, ?_,
      by simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]; ring,
      fun x => by simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, cubic, e]; ring⟩
    obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
    · show _ ≤ 3
      compute_degree
    · show _ ≤ 2
      rw [show e 2 = 0 from read_zero β m 1 (by simp), C_0, zero_mul, add_zero]
      compute_degree

theorem coef_zero {pr : Fin 2 → ℕ → ℕ → ℕ → ℤ} {s n : ℕ} (h1 : 16 ≤ s) {T : ℕ → ℕ → BitVec 64}
    (hr : ∀ j ∈ Ico 16 s, SixRows (ownRows (T j)) (blockL (T j)))
    (hs : ∀ π : Fin 2, ∀ k < 27, ∀ u < 256, (digestD n (sigOf T) (rowsOn pr s T π) k u : F π) = 0)
    (hf : Filled n s T) (π : Fin 2) (wR : F π) (tf : ℕ → F π) {u : ℕ}
    (hu : u < 256) : FrontProof.coef n s (onF π) (inv32 π) (sigOf T) (rowsOn pr s T π) wR tf u = 0 := by
  rw [FrontProof.coef, sum_eq_zero (s := range 27) fun k hk => by
    rw [hs π k (mem_range.1 hk) u hu, mul_zero], add_zero]
  obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun j hj => mul_eq_zero_of_right _
      (sum_eq_zero fun k hk => mul_eq_zero_of_right _ ?_))
    rw [blk_sigOf]
    by_cases hm : j ∈ Ico 16 s
    · obtain ⟨h2, h3⟩ := mem_Ico.1 hm
      rw [if_pos h3]
      exact (six_iff pr s T h2).1 (hr j hm) k (mem_range.1 hk) u hu
    · rw [mem_Ico] at hm
      unfold ringD
      split
      · rename_i hk6
        obtain ⟨a, b⟩ := hf k hk6 u hu
        by_cases h16 : j < 16
        · have z : ∀ g, mulX 256 0 g u = 0 := fun g => sum_eq_zero fun x _ => zero_mul _
          have low : ∀ c < 36, rowsOn pr s T 0 j c = 0 := fun c hc => by
            unfold rowsOn
            rw [if_pos hc, if_neg (by omega)]
          have := (modEq_iff 0 _ _).1 (a j h16)
          rw [if_pos (by omega), this, low _ (by omega), z, sum_eq_zero fun m hm => by
            rw [low _ (by have := mem_range.1 hm; omega), z, Int.cast_zero]]
          simp
        · have := (modEq_iff 0 _ _).1 (b j (mem_Ico.2 ⟨by omega, mem_range.1 hj⟩))
          have hz : ∀ m, zc (blockL (T j)) 0 m = Z (blockL (T j)) m := fun m => funext fun x => by
            simp [zc]
          rw [if_neg (by omega), rowsOn_own pr s T (by omega) (by omega), sum_congr rfl fun m hm => by
            rw [rowsOn_own pr s T (by omega) (by have := mem_range.1 hm; omega), hz]]
          have h32 := inv32_mul 0
          change ((32 * (_ + mulX 256 _ (cc (blockL (T j))) u) : ℤ) : F 0) = _ at this
          push_cast at this ⊢
          rw [add_zero, ← this]
          linear_combination (-(∑ m ∈ range 5, (mulX 256 (ownRows (T j) (5 * k + m)) (Z (blockL (T j)) m) u : F 0)
            + (mulX 256 (ownRows (T j) (30 + k)) (cc (blockL (T j))) u : F 0))) * h32
      · exact sub_self _
  · rw [onF_one, zero_mul]

theorem live_on {p : FrontPins} {pr : Fin 2 → ℕ → ℕ → ℕ → ℤ} {s lr0 : ℕ} {δ : ℚ} {a : Tab K} (hok : p.Ok)
    (h1 : 16 ≤ s) (hc : s ≤ 2 ^ p.n) (h0 : 0 ≤ δ)
    (hδ : ∀ b ∈ [p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound], δ < pass b)
    (hr : ∀ j ∈ Ico 16 s, SixRows (ownRows (slots β p.n lr0 a j)) (blockL (slots β p.n lr0 a j)))
    (hs : ∀ π : Fin 2, ∀ k < 27, ∀ u < 256,
      (digestD p.n (sigOf (slots β p.n lr0 a)) (rowsOn pr s (slots β p.n lr0 a) π) k u : F π) = 0)
    (hf : Filled p.n s (slots β p.n lr0 a)) :
    ¬ Doomed (ENNReal.ofReal δ) (fun t => MiddleOn β pr s p.n lr0 t a) (frontA p) := by
  obtain ⟨-, -, -, -, hg⟩ := hok
  have g1 := hg p.gW (by simp)
  have g2 := hg p.gR (by simp)
  have g3 := hg p.gSlot (by simp)
  have g4 := hg p.gPhi (by simp)
  have h16 : 16 ≤ 2 ^ p.n := h1.trans hc
  refine Complete.nd_ground (by omega) Set.univ h0
    (by rw [Complete.chance_univ, mul_one]; exact hδ _ (by simp)) fun d _ => ?_
  choose Q Qd Qe using fun π => red_cube hc h16 (onF π) (inv32 π) (sigOf (slots β p.n lr0 a))
    (rowsOn pr s (slots β p.n lr0 a) π) (chalF β π (point d.1)) (tfOf β π d.2)
  obtain ⟨mq, hmq⟩ := exists_Read β 256 256 fun π u => (Q π).coeff u
  refine Complete.nd_send mq (Complete.nd_ground (by omega) Set.univ h0
    (by rw [Complete.chance_univ, mul_one]; exact hδ _ (by simp)) fun r _ => ?_)
  refine Complete.nd_bind ?_ (rounds_live β (a := 3) (b := 2) g3 h0 (hδ _ (by simp))
    (fun π => deg_Phi (n := p.n) (s := s) (i32 := inv32 π) (sigOf (slots β p.n lr0 a))
      (rowsOn pr s (slots β p.n lr0 a) π)
      (chalF β π (point d.1)) (tfOf β π d.2) (chalF β π (point r)) (deg_half π))
    (fun _ => cubic) ?_ p.n)
  · intro o ho
    obtain ⟨v, hv⟩ := exists_Read β 11 11 fun π =>
      tv p.n (rowsOn pr s (slots β p.n lr0 a) π) (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o))
    have hv' : ∀ π, ∀ i < 11, readF β π (v.items π i) = tv p.n (rowsOn pr s (slots β p.n lr0 a) π)
        (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o)) i :=
      fun π i hi => hv π i (by split <;> exact hi)
    refine Complete.nd_send v (Complete.nd_ground (by omega) Set.univ h0
      (by rw [Complete.chance_univ, mul_one]; exact hδ _ (by simp)) fun phi _ => ?_)
    rw [doomed_ret, not_not, middle_pack β hc]
    refine fun π => ⟨?_, sum_congr rfl fun i hi => by rw [hv' π i (mem_range.1 hi)]⟩
    have e : (fun i => if i < 11 then readF β π (v.items π i) else tv p.n (rowsOn pr s (slots β p.n lr0 a) π)
        (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o)) i) = tv p.n (rowsOn pr s (slots β p.n lr0 a) π)
        (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o)) := by
      funext i
      split
      · rename_i hi; exact hv' π i hi
      · rfl
    have e2 := Qe π (chalF β π (point r))
    beta_reduce at e2
    rw [sum_eq_zero (s := range 256) fun u hu => by
      rw [coef_zero h1 hr hs hf π _ _ (mem_range.1 hu), zero_mul], zero_add,
      eval_eq_sum_range' (Nat.lt_succ_of_le (Qd π))] at e2
    have e3 : ∑ u ∈ range 256, readF β π (mq.items π u) * chalF β π (point r) ^ u =
        ∑ u ∈ range 256, (Q π).coeff u * chalF β π (point r) ^ u :=
      sum_congr rfl fun u hu => by rw [hmq π u (by split <;> exact mem_range.1 hu)]
    have e4 := ho π
    rw [e2] at e4
    rw [e, e3]
    exact e4
  · intro h hd
    obtain ⟨m, hm⟩ := exists_Read β 3 2 fun π j => (h π).coeff (if j = 0 then 0 else j + 1)
    refine ⟨m, fun π x => ?_⟩
    have d3 : (h π).natDegree < 4 := by
      have := hd π
      unfold slotDeg at this
      split at this <;> omega
    have a0 := hm π 0 (by split <;> norm_num)
    have a1 := hm π 1 (by split <;> norm_num)
    have a2 : readF β π (m.items π 2) = (h π).coeff 3 := by
      obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
      · exact hm 0 2 (by norm_num)
      · rw [read_zero β m 1 (by simp), coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (hd 1) (by simp [slotDeg]))]
    simp only [cubic, a0, a1, a2, eval_eq_sum_range' d3, sum_range_succ, sum_range_zero]
    norm_num
    ring

theorem front_a_live {p : FrontPins} {l : KInner} {lr0 : ℕ} {δ : ℚ} {a : Tab K} (hok : p.Ok)
    (hc : l.s ≤ 2 ^ p.n) (h0 : 0 ≤ δ)
    (hδ : ∀ b ∈ [p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound], δ < pass b)
    (hr : RingRows l (slots β p.n lr0 a)) (hs : Digest l (slots β p.n lr0 a))
    (hf : Filled p.n l.s (slots β p.n lr0 a)) :
    ¬ Doomed (ENNReal.ofReal δ) (fun t => Middle β l p.n lr0 t a) (frontA p) :=
  live_on β hok (Nat.le_add_right 16 _) hc h0 hδ hr ((digest_iff l _ hc).1 hs) hf

end Aggregate.Iop.Inner.Any.Fr
