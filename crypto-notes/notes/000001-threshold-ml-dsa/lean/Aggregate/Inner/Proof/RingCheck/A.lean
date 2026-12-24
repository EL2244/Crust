import Aggregate.Inner.Proof.RingCheck.Index
import Aggregate.Inner.Proof.RingCheck.Num
import Aggregate.Inner.Proof.RingCheckBase.A
open Aggregate.Iop.Decode Aggregate.Iop.Inner.FrontProof Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt
open Aggregate.Iop.Inner.FrontProof hiding coef gv tv Phi rhs mix mk Vanish tv_high tv_half_one coef_zero middle_pack exists_half vanish_ring coef_poly coef_poly_off front_a front_a_live red_cube deg_Phi batch_tv slot_mem image_slot
open scoped Classical

namespace Aggregate.Iop.Mod.FrontA

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)
  {s : Shape}

def Vanish (s : Shape) (l : InnerStmt) (n m : ℕ) (T : ℕ → ℕ → BitVec 64) (π : Fin 2) :
    Set ((Fin 9 → K) × (Fin n → Fin 9 → K)) :=
  {d | ∀ u < 256, coef s n m (onF π) (inv32 π) (chalF β π (point d.1)) (tfOf β π d.2) T
    (slotRow s l π) u = 0}

theorem coef_poly {G : Type} [CommRing G] (n m : ℕ) (on i32 : G) (T : ℕ → ℕ → BitVec 64)
    (Rs : ℕ → ℕ → ℕ → ℤ) (tf : ℕ → G) {ρ u : ℕ} (hρ : ρ < s.E) (h : (digestD s n T Rs ρ u : G) ≠ 0) :
    ∃ P : G[X], P ≠ 0 ∧ P.natDegree ≤ s.E + 6 ∧ ∀ w, P.eval w = coef s n m on i32 w tf T Rs u := by
  let c : ℕ → G := fun i => if i < 7 then on * ∑ j ∈ range (2 ^ n), eqZ n tf j *
      ringD (blk (T j)) (Rs j) (if j < m then 1 else 0) i32 i u
    else (digestD s n T Rs (i - 7) u : G)
  refine ⟨polyOf (s.E + 6) c, polyOf_ne (k := 7 + ρ) (by omega) (by
    simp only [c]; rwa [if_neg (by omega), Nat.add_sub_cancel_left]), polyOf_deg _ c, fun w => ?_⟩
  rw [polyOf_eval, show s.E + 6 + 1 = 7 + s.E by omega, sum_range_add]
  unfold coef
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_congr rfl fun i hi => by simp only [c]; rw [if_pos (mem_range.1 hi)]]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun i _ => by
      simp only [c]; rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem coef_poly_off {G : Type} [CommRing G] [IsDomain G] (n m : ℕ) (i32 : G)
    (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (tf : ℕ → G) {ρ u : ℕ} (hρ : ρ < s.E)
    (h : (digestD s n T Rs ρ u : G) ≠ 0) :
    ∃ P : G[X], P ≠ 0 ∧ P.natDegree ≤ s.E ∧
      ∀ w, coef s n m 0 i32 w tf T Rs u = 0 → P.eval w = 0 := by
  let c : ℕ → G := fun i => (digestD s n T Rs i u : G)
  refine ⟨X * polyOf (s.E - 1) c, mul_ne_zero X_ne_zero (polyOf_ne (k := ρ) (by omega) h),
    natDegree_mul_le.trans (by have := polyOf_deg (s.E - 1) c; rw [natDegree_X]; omega),
    fun w hw => ?_⟩
  rw [coef, zero_mul, zero_add] at hw
  simp only [pow_add, mul_assoc, ← mul_sum] at hw
  rw [eval_mul, eval_X, polyOf_eval, show s.E - 1 + 1 = s.E by omega]
  rcases mul_eq_zero.1 hw with h0 | h0
  · rw [pow_eq_zero_iff (by norm_num) |>.1 h0, zero_mul]
  · exact mul_eq_zero_of_right _ h0

theorem chargeW_nonneg : 0 ≤ chargeW s :=
  le_max_of_le_right (mul_nonneg (Nat.cast_nonneg _) (eps_nonneg 1))

theorem vanish_digest (l : InnerStmt) (n m : ℕ) (T : ℕ → ℕ → BitVec 64) (π : Fin 2) {ρ u : ℕ}
    (hρ : ρ < s.E) (hu : u < 256) (h : (digestD s n T (slotRow s l π) ρ u : F π) ≠ 0) :
    chance (Vanish β s l n m T π) ≤ chargeW s := by
  have key : ∀ tf : Fin n → Fin 9 → K, chance {w : Fin 9 → K | coef s n m (onF π) (inv32 π)
      (chalF β π (point w)) (tfOf β π tf) T (slotRow s l π) u = 0} ≤ chargeW s := by
    intro tf
    obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
    · obtain ⟨P, P0, Pd, Pe⟩ := coef_poly n m (onF 0) (inv32 0) T _ (tfOf β 0 tf) hρ h
      have := chance_root β front_fields mass_sound 0 P0 Pd
      simp only [Pe] at this
      exact this.trans (le_max_of_le_left (by push_cast; exact le_rfl))
    · have := domainF front_fields 1
      obtain ⟨P, P0, Pd, Pe⟩ := coef_poly_off n m (inv32 1) T _ (tfOf β 1 tf) hρ h
      rw [onF_one]
      exact ((chance_mono fun w hw => Pe _ hw).trans
        (chance_root β front_fields mass_sound 1 P0 Pd)).trans (le_max_right _ _)
  refine le_trans (chance_mono ?_) (OpFrame.chance_fst_le _ chargeW_nonneg key)
  intro d hd
  exact hd u hu

theorem vanish_ring (l : InnerStmt) {n m : ℕ} (hn : n ≤ s.E) (T : ℕ → ℕ → BitVec 64)
    (hs : ∀ ρ < s.E, ∀ u < 256, (digestD s n T (slotRow s l 0) ρ u : F 0) = 0) {j k u : ℕ}
    (hj : j < 2 ^ n) (hk : k < 7) (hu : u < 256)
    (h : ringD (blk (T j)) (slotRow s l 0 j) (if j < m then 1 else 0) (inv32 0) k u ≠ 0) :
    chance (Vanish β s l n m T 0) ≤ chargeW s := by
  let c : ℕ → ℕ → F 0 := fun i k =>
    ringD (blk (T i)) (slotRow s l 0 i) (if i < m then 1 else 0) (inv32 0) k u
  have hU := chance_root β front_fields mass_sound 0 (polyOf_ne (N := 6) (c := c j) (by omega) h)
    (polyOf_deg 6 (c j))
  have e0 := eps_nonneg 0
  refine le_trans (chance_mono fun d hd => ?_) (le_trans (chance_fst_or_snd_le _
    (fun w => {tf : Fin n → Fin 9 → K | ∑ i ∈ range (2 ^ n), eqZ n (tfOf β 0 tf) i *
      (polyOf 6 (c i)).eval (chalF β 0 (point w)) = 0}) hU (y := n * eps 0) (by positivity)
    fun w hw => chance_table β 0 hj _ hw) (le_max_of_le_left ?_))
  · right
    have := hd u hu
    rw [coef, onF_zero, one_mul, sum_eq_zero (s := range s.E) fun i hi => by
      rw [hs i (mem_range.1 hi) u hu, mul_zero], add_zero] at this
    simp only [Set.mem_ofPred_eq, polyOf_eval]
    exact this
  · have : (n : ℚ) ≤ s.E := by exact_mod_cast hn
    push_cast
    nlinarith

theorem exists_half {l : InnerStmt} {n m : ℕ} (hn : n ≤ s.E) (hc : Count s l n m)
    {T : ℕ → ℕ → BitVec 64} (h : ¬ (Ring s l T ∧ DigestRows s l T)) :
    ∃ π, chance (Vanish β s l n m T π) ≤ chargeW s := by
  by_cases hs : DigestRows s l T
  · have hr : ¬ Ring s l T := fun hr => h ⟨hr, hs⟩
    simp only [Ring, ring_iff, not_forall] at hr
    obtain ⟨i, hi, k, hk, u, hu, hne⟩ := hr
    have hm := mem_Ico.1 (slot_mem (s := s) l hi)
    have h1 := hc.1
    have h2 := hc.2
    refine ⟨0, vanish_ring β l hn T ((digest_iff l hc T).1 hs 0) (j := l.slot s i) (by omega) hk hu ?_⟩
    rwa [slotRow_slot l 0 hi, indexRow_zero, if_pos (by omega)]
  · simp only [digest_iff l hc T, not_forall] at hs
    obtain ⟨π, k, hk, u, hu, hne⟩ := hs
    exact ⟨π, vanish_digest β l n m T π hk hu hne⟩

theorem eps_small : 511 * eps 1 < 1 := by
  rw [eps_eq]
  norm_num [classSize, prime]

theorem numerator_congr {G : Type} [CommRing G] {n m : ℕ} {on i32 wR : G} {tf tf' : ℕ → G}
    (h : ∀ k < n, tf k = tf' k) (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (r : G) :
    numerator s n m on i32 wR tf T Rs r = numerator s n m on i32 wR tf' T Rs r := by
  unfold numerator
  simp only [eqZ_congr h]

theorem round : RoundStmt := by
  intro K _ _ _ β s l n m T hs hn hc hbad
  obtain ⟨π, hπ⟩ := exists_half β hn hc hbad
  refine le_trans (chance_mono ?_) hπ
  intro d hd u hu
  obtain ⟨mq, hmq⟩ := hd π
  have := domainF front_fields π
  by_contra hne
  obtain ⟨P, P0, Pd, Pe⟩ := (red_numerator hs.1 n m (onF π) (inv32 π) (chalF β π (point d.1))
    (tfOf β π d.2) T (slotRow s l π)).gap hu hne mq
  have h1 := chance_root β front_fields mass_sound π P0 Pd
  have h2 : {ws : Fin 9 → K | P.eval (chalF β π (point ws)) = 0} = Set.univ :=
    Set.eq_univ_of_forall fun ws => by
      show P.eval _ = 0
      rw [Pe, ← hmq, sub_eq_zero]
      exact numerator_congr (fun k hk => by rw [tfOf, if_pos hk, Nat.sub_right_comm]) _ _ _
  rw [h2, Complete.chance_univ] at h1
  have h3 := eps_le_one π
  have h4 := eps_small
  push_cast at h1
  linarith

theorem red_cube {G : Type} [CommRing G] {n m : ℕ} (hw : 0 < s.w) (hs : m ≤ 2 ^ n)
    (hE : (s.E + 1) / 2 ≤ 2 ^ n) (on i32 : G) (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (wR : G)
    (tf : ℕ → G) :
    Red (fun r => ∑ j ∈ range (2 ^ n), Phi s n m on i32 T Rs wR tf r (FrontProof.mix n j 0))
      (coef s n m on i32 wR tf T Rs) :=
  (red_numerator hw n m on i32 wR tf T Rs).congr
    (fun r => cube_numerator hs hE on i32 T Rs wR tf r) fun _ _ => rfl

omit [Fintype K] in
theorem middle_pack {l : InnerStmt} {n m lr0 : ℕ} (hw : 0 < s.w) (hb : l.bm ⊆ range (2 ^ n))
    (hc : Count s l n m)
    (a : Tab K) (wR : Fin 9 → K) (tf : Fin n → Fin 9 → K) (mq : Read K 256 256) (r : Fin 9 → K)
    (o : Rounds K) (v : Read K 18 11) (phi : Fin 9 → K) :
    Middle s β l n lr0 m (packA n wR tf mq r o v phi) a ↔ ∀ π,
      rounds (fun j c => cubic (dOf β π o j) (xOf β π o j) c) n
        ((chalF β π (point r) ^ 256 + 1) *
          ∑ u ∈ range 256, readF β π (mq.items π u) * chalF β π (point r) ^ u) =
        rhs s (FrontProof.mk (chalF β π (point wR)) (tfOf β π tf) (chalF β π (point r)) (cut n (xOf β π o))
          fun i => if i < 18 then readF β π (v.items π i) else 0) n m (onF π) (inv32 π)
          (slots β n lr0 a) ∧
      ∑ i ∈ range 18, chalF β π (point phi) ^ i * readF β π (v.items π i) =
        ∑ i ∈ range 18, chalF β π (point phi) ^ i * tv s n (slotRow s l π) (chalF β π (point wR))
          (chalF β π (point r)) (cut n (xOf β π o)) i := by
  refine forall_congr' fun π => ?_
  simp only
  rw [batch_tv l hw hb hc π, valsA_pack]
  refine and_congr (Eq.congr ?_ rfl) (Eq.congr_left ?_)
  · rw [rounds_congr (g := fun j c => cubic (dOf β π o j) (xOf β π o j) c) n _ fun j hj => by
      funext c; simp [ValsA.slotStep, cubic, cut, hj]]
    simp only
    rw [sum_if]
  · exact sum_congr rfl fun i hi => by simp only; rw [if_pos (mem_range.1 hi)]

theorem tv_high {G : Type} [CommRing G] (n : ℕ) (Rs : ℕ → ℕ → ℕ → ℤ) (wR r : G) (p : ℕ → G) {i : ℕ}
    (hi : 18 ≤ i) : tv s n Rs wR r p i = 0 :=
  sum_eq_zero fun j _ => by
    rw [gv_high _ _ _ (by omega), FrontProof.gv, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), mul_zero]

theorem tv_half_one {G : Type} [CommRing G] (l : InnerStmt) (n : ℕ) (wR r : G) (p : ℕ → G) {i : ℕ}
    (hi : 11 ≤ i) : tv s n (slotRow s l 1) wR r p i = 0 := by
  have z : ∀ j, ∀ c < 37, ev (slotRow s l 1 j c) r = 0 := fun j c hc =>
    sum_eq_zero fun u _ => by simp [slotRow, indexRow, hc]
  refine sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
  rw [gv_high _ _ _ hi]
  unfold FrontProof.gv
  rw [if_neg (by omega)]
  split_ifs
  · exact sum_eq_zero fun k hk => by
      have := mem_range.1 hk
      simp only; rw [z j _ (by omega), mul_zero]
  · exact sum_eq_zero fun k hk => by
      have := mem_range.1 hk
      simp only; rw [z j _ (by omega), mul_zero]
  · exact z j 36 (by norm_num)
  · rfl

theorem front_a : FrontAStmt := by
  intro K _ _ _ β s p l lr0 m κ a hs hok hl hb hc hbad
  obtain ⟨-, hn, -, -, hg⟩ := hok
  obtain ⟨l1, l2, l3, l4, -, -⟩ := hl
  have g1 := hg p.gW (by simp)
  have g2 := hg p.gR (by simp)
  have g3 := hg p.gSlot (by simp)
  have g4 := hg p.gPhi (by simp)
  obtain ⟨π, hπ⟩ := exists_half β hn hc hbad
  have := domainF front_fields π
  have hE : (s.E + 1) / 2 ≤ 2 ^ p.n := by have := hc.1; have := hc.2; have := hs.2; omega
  refine doomed_ground_of (by omega) _ hπ l1 fun d hd mq => ?_
  obtain ⟨u, hu, hne⟩ : ∃ u < 256, coef s p.n m (onF π) (inv32 π) (chalF β π (point d.1))
      (tfOf β π d.2) (slots β p.n lr0 a) (slotRow s l π) u ≠ 0 := by
    by_contra hh
    exact hd fun u hu => by_contra fun h => hh ⟨u, hu, h⟩
  obtain ⟨P, P0, Pd, Pe⟩ := (red_cube hs.1 hc.2 hE (onF π) (inv32 π) (slots β p.n lr0 a) (slotRow s l π)
    (chalF β π (point d.1)) (tfOf β π d.2)).gap hu hne fun u => readF β π (mq.items π u)
  refine doomed_ground_of (by omega) _ ((chance_root β front_fields mass_sound π P0 Pd).trans
    (mul_le_mul_of_nonneg_left (eps_le_one π) (by norm_num))) (by exact_mod_cast l2) fun r hr => ?_
  have hr' : _ ≠ _ := fun e => hr (show P.eval _ = 0 by rw [Pe]; exact sub_eq_zero.2 e)
  refine Doomed.bind ?_ (rounds_doomed β front_fields mass_sound π (a := 3) (b := 2) g3 ?_
    (deg_Phi (s := s) (n := p.n) (m := m) (i32 := inv32 π) (slots β p.n lr0 a) (slotRow s l π)
      (chalF β π (point d.1)) (tfOf β π d.2) (chalF β π (point r)) (deg_half π)) cubic ?_ p.n _
      hr'.symm)
  · intro o ho v
    let gap : ℕ → F π := fun i => readF β π (v.items π i) -
      tv s p.n (slotRow s l π) (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o)) i
    by_cases hv : ∃ i < 18, gap i ≠ 0
    · obtain ⟨i, hi, hne⟩ := hv
      have hB : chance {phi : Fin 9 → K | (polyOf 17 gap).eval (chalF β π (point phi)) = 0} ≤
          17 * eps 0 := by
        obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
        · exact_mod_cast chance_root β front_fields mass_sound 0 (polyOf_ne (by omega) hne)
            (polyOf_deg 17 gap)
        · have hz : ∀ i, 11 ≤ i → gap i = 0 := fun i hi => by
            simp only [gap]
            rw [read_zero β v 1 (by simpa using hi), tv_half_one l _ _ _ _ hi, sub_zero]
          have e : polyOf 17 gap = polyOf 10 gap := by
            unfold polyOf
            rw [show 17 + 1 = 10 + 1 + 7 from rfl, sum_range_add, sum_eq_zero (s := range 7)
              fun k _ => by rw [hz _ (by omega), C_0, zero_mul], add_zero]
          have hi' : i ≤ 10 := by
            by_contra h
            exact hne (hz i (by omega))
          rw [e]
          exact (chance_root β front_fields mass_sound 1 (polyOf_ne hi' hne)
            (polyOf_deg 10 gap)).trans (by exact_mod_cast eps_le.2)
      refine doomed_ground_of (by omega) _ hB l4 fun phi hphi hm => hphi ?_
      have := ((middle_pack β hs.1 hb hc a _ _ _ _ _ _ _).1 hm π).2
      show (polyOf 17 gap).eval _ = 0
      rw [polyOf_eval]
      simp only [gap, mul_sub, sum_sub_distrib]
      exact sub_eq_zero.2 this
    · refine doomed_ground_of (by omega) ∅ (x := 17 * eps 0)
        (by rw [chance_empty]; exact mul_nonneg (by norm_num) (eps_nonneg 0)) l4 fun phi _ hm => ho ?_
      have e : (fun i => if i < 18 then readF β π (v.items π i) else 0) =
          tv s p.n (slotRow s l π) (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o)) := by
        funext i
        split
        · rename_i hi
          exact sub_eq_zero.1 (by_contra fun h => hv ⟨i, hi, h⟩)
        · rw [tv_high _ _ _ _ _ (by omega)]
      have := ((middle_pack β hs.1 hb hc a _ _ _ _ _ _ _).1 hm π).1
      rw [e] at this
      exact this
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (pass_nonneg _)) l3
    obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
    · exact le_max_of_le_left (by norm_num [slotDeg])
    · exact le_max_of_le_right (by norm_num [slotDeg])
  · intro y c
    let e : ℕ → F π := fun j => readF β π (y.items π j)
    refine ⟨C (e 0) + C (c - 2 * e 0 - e 1 - e 2) * X + C (e 1) * X ^ 2 + C (e 2) * X ^ 3, ?_,
      by simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]; ring,
      fun x => by simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, cubic, e]; ring⟩
    obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
    · show _ ≤ 3
      compute_degree
    · show _ ≤ 2
      rw [show e 2 = 0 from read_zero β y 1 (by simp), C_0, zero_mul, add_zero]
      compute_degree

theorem coef_zero {l : InnerStmt} {n m : ℕ} (hc : Count s l n m) {T : ℕ → ℕ → BitVec 64}
    (hr : Ring s l T) (hs : DigestRows s l T) (hf : Filled s n m T) (π : Fin 2) (wR : F π) (tf : ℕ → F π)
    {u : ℕ} (hu : u < 256) : coef s n m (onF π) (inv32 π) wR tf T (slotRow s l π) u = 0 := by
  rw [coef, sum_eq_zero (s := range s.E) fun k hk => by
    rw [(digest_iff l hc T).1 hs π k (mem_range.1 hk) u hu, mul_zero], add_zero]
  obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun j hj => mul_eq_zero_of_right _
      (sum_eq_zero fun k hk => mul_eq_zero_of_right _ ?_))
    have h1 := hc.1
    by_cases hm : j ∈ l.bm.image (l.slot s)
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
      have := mem_Ico.1 (slot_mem (s := s) l hi)
      rw [slotRow_slot l 0 hi, indexRow_zero, if_pos (by omega)]
      exact (ring_iff _ _).1 (hr i hi) k (mem_range.1 hk) u hu
    · rw [slotRow_none l 0 hm]
      rw [image_slot, mem_Ico] at hm
      obtain ⟨a, b⟩ := hf j (mem_range.1 hj) (by omega) u hu
      have z : ∀ g, mulX 256 0 g u = 0 := fun g => sum_eq_zero fun x _ => zero_mul _
      unfold ringD
      split
      · rename_i hk6
        have := (modEq_iff 0 _ _).1 (a k hk6)
        simp only [Pi.zero_apply, z]
        rw [this]; simp
      · have := (modEq_iff 0 _ _).1 b
        rw [this]; simp
  · rw [onF_one, zero_mul]

theorem front_a_live {p : FrontPins} {l : InnerStmt} {lr0 m : ℕ} {δ : ℚ} {a : Tab K} (h0 : 0 ≤ δ)
    (hs : s.Fits) (hok : PinsOk s p) (hb : l.bm ⊆ range (2 ^ p.n)) (hc : Count s l p.n m)
    (hδ : ∀ b ∈ [p.gW, p.gR, p.gSlot, p.gPhi], δ < pass b)
    (hr : Ring s l (slots β p.n lr0 a)) (hse : DigestRows s l (slots β p.n lr0 a))
    (hf : Filled s p.n m (slots β p.n lr0 a)) :
    ¬ Doomed (ENNReal.ofReal δ) (fun t => Middle s β l p.n lr0 m t a) (frontA p) := by
  obtain ⟨-, -, -, -, hg⟩ := hok
  have g1 := hg p.gW (by simp)
  have g2 := hg p.gR (by simp)
  have g3 := hg p.gSlot (by simp)
  have g4 := hg p.gPhi (by simp)
  have hE : (s.E + 1) / 2 ≤ 2 ^ p.n := by have := hc.1; have := hc.2; have := hs.2; omega
  refine Complete.nd_ground (by omega) Set.univ h0
    (by rw [Complete.chance_univ, mul_one]; exact hδ _ (by simp)) fun d _ => ?_
  choose Q Qd Qe using fun π => red_cube hs.1 hc.2 hE (onF π) (inv32 π) (slots β p.n lr0 a)
    (slotRow s l π) (chalF β π (point d.1)) (tfOf β π d.2)
  obtain ⟨mq, hmq⟩ := exists_Read β 256 256 fun π u => (Q π).coeff u
  refine Complete.nd_send mq (Complete.nd_ground (by omega) Set.univ h0
    (by rw [Complete.chance_univ, mul_one]; exact hδ _ (by simp)) fun r _ => ?_)
  refine Complete.nd_bind ?_ (rounds_live β (a := 3) (b := 2) g3 h0 (hδ _ (by simp))
    (fun π => deg_Phi (s := s) (n := p.n) (m := m) (i32 := inv32 π) (slots β p.n lr0 a) (slotRow s l π)
      (chalF β π (point d.1)) (tfOf β π d.2) (chalF β π (point r)) (deg_half π))
    (fun _ => cubic) ?_ p.n)
  · intro o ho
    obtain ⟨v, hv⟩ := exists_Read β 18 11 fun π =>
      tv s p.n (slotRow s l π) (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o))
    have hv' : ∀ π, ∀ i < 18, readF β π (v.items π i) = tv s p.n (slotRow s l π) (chalF β π (point d.1))
        (chalF β π (point r)) (cut p.n (xOf β π o)) i := fun π i hi => by
      by_cases h : i < if π = 0 then 18 else 11
      · exact hv π i h
      · obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
        · exact absurd hi (by simpa using h)
        · rw [read_zero β v 1 (not_lt.1 h), tv_half_one l _ _ _ _ (by simpa using h)]
    refine Complete.nd_send v (Complete.nd_ground (by omega) Set.univ h0
      (by rw [Complete.chance_univ, mul_one]; exact hδ _ (by simp)) fun phi _ => ?_)
    rw [doomed_ret, not_not, middle_pack β hs.1 hb hc]
    refine fun π => ⟨?_, sum_congr rfl fun i hi => by rw [hv' π i (mem_range.1 hi)]⟩
    have e : (fun i => if i < 18 then readF β π (v.items π i) else 0) =
        tv s p.n (slotRow s l π) (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o)) := by
      funext i
      split
      · rename_i hi; exact hv' π i hi
      · rw [tv_high _ _ _ _ _ (by omega)]
    have e2 := Qe π (chalF β π (point r))
    beta_reduce at e2
    rw [sum_eq_zero (s := range 256) fun u hu => by
      rw [coef_zero hc hr hse hf π _ _ (mem_range.1 hu), zero_mul], zero_add,
      eval_eq_sum_range' (Nat.lt_succ_of_le (Qd π))] at e2
    have e3 : ∑ u ∈ range 256, readF β π (mq.items π u) * chalF β π (point r) ^ u =
        ∑ u ∈ range 256, (Q π).coeff u * chalF β π (point r) ^ u :=
      sum_congr rfl fun u hu => by rw [hmq π u (by split <;> exact mem_range.1 hu)]
    have e4 := ho π
    rw [e2] at e4
    rw [e, e3]
    exact e4
  · intro h hd
    obtain ⟨y, hm⟩ := exists_Read β 3 2 fun π j => (h π).coeff (if j = 0 then 0 else j + 1)
    refine ⟨y, fun π x => ?_⟩
    have d3 : (h π).natDegree < 4 := by
      have := hd π
      unfold slotDeg at this
      split at this <;> omega
    have a0 := hm π 0 (by split <;> norm_num)
    have a1 := hm π 1 (by split <;> norm_num)
    have a2 : readF β π (y.items π 2) = (h π).coeff 3 := by
      obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
      · exact hm 0 2 (by norm_num)
      · rw [read_zero β y 1 (by simp), coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (hd 1) (by simp [slotDeg]))]
    simp only [cubic, a0, a1, a2, eval_eq_sum_range' d3, sum_range_succ, sum_range_zero]
    norm_num
    ring

end Aggregate.Iop.Mod.FrontA
