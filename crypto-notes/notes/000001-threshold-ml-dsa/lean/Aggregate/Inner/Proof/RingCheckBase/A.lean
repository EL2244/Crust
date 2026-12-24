import Aggregate.Inner.Proof.RingCheckBase.Index
open Aggregate.Iop.Decode Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.FrontProof

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)

theorem eps_le_one (π : Fin 2) : eps π ≤ eps 1 := by
  fin_cases π
  exacts [eps_le.1, le_rfl]

theorem onF_zero : onF 0 = 1 := by simp [onF]
theorem onF_one : onF 1 = 0 := by simp [onF]

def Vanish (l : Decode.InnerStmt) (n s : ℕ) (T : ℕ → ℕ → BitVec 64) (π : Fin 2) :
    Set ((Fin 9 → K) × (Fin n → Fin 9 → K)) :=
  {d | ∀ u < 256, coef n s (onF π) (inv32 π) T (slotRows l π) (chalF β π (point d.1))
    (tfOf β π d.2) u = 0}

theorem coef_poly {G : Type} [CommRing G] (n s : ℕ) (on i32 : G) (T : ℕ → ℕ → BitVec 64)
    (Rs : ℕ → ℕ → ℕ → ℤ) (tf : ℕ → G) {k u : ℕ} (hk : k < 27) (h : (digestD n T Rs k u : G) ≠ 0) :
    ∃ P : G[X], P ≠ 0 ∧ P.natDegree ≤ 33 ∧ ∀ w, P.eval w = coef n s on i32 T Rs w tf u := by
  let c : ℕ → G := fun i => if i < 7 then on * ∑ j ∈ range (2 ^ n), eqZ n tf j *
      ringD (blk (T j)) (Rs j) (if j < s then 1 else 0) i32 i u else (digestD n T Rs (i - 7) u : G)
  refine ⟨polyOf 33 c, polyOf_ne (k := 7 + k) (by omega) (by
    simp only [c]; rwa [if_neg (by omega), Nat.add_sub_cancel_left]), polyOf_deg 33 c, fun w => ?_⟩
  rw [polyOf_eval, show 33 + 1 = 7 + 27 from rfl, sum_range_add]
  unfold coef
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_congr rfl fun i hi => by simp only [c]; rw [if_pos (mem_range.1 hi)]]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun i _ => by
      simp only [c]; rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem coef_poly_off {G : Type} [CommRing G] [IsDomain G] (n s : ℕ) (i32 : G)
    (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (tf : ℕ → G) {k u : ℕ} (hk : k < 27)
    (h : (digestD n T Rs k u : G) ≠ 0) :
    ∃ P : G[X], P ≠ 0 ∧ P.natDegree ≤ 27 ∧ ∀ w, coef n s 0 i32 T Rs w tf u = 0 → P.eval w = 0 := by
  let c : ℕ → G := fun i => (digestD n T Rs i u : G)
  refine ⟨X * polyOf 26 c, mul_ne_zero X_ne_zero (polyOf_ne (k := k) (by omega) h),
    natDegree_mul_le.trans (by have := polyOf_deg 26 c; rw [natDegree_X]; omega), fun w hw => ?_⟩
  rw [coef, zero_mul, zero_add] at hw
  simp only [pow_add, mul_assoc, ← mul_sum] at hw
  rw [eval_mul, eval_X, polyOf_eval]
  rcases mul_eq_zero.1 hw with h0 | h0
  · rw [pow_eq_zero_iff (by norm_num) |>.1 h0, zero_mul]
  · exact mul_eq_zero_of_right _ h0

theorem vanish_digest (l : Decode.InnerStmt) (n s : ℕ) (T : ℕ → ℕ → BitVec 64) (π : Fin 2) {k u : ℕ}
    (hk : k < 27) (hu : u < 256) (h : (digestD n T (slotRows l π) k u : F π) ≠ 0) :
    chance (Vanish β l n s T π) ≤ max (33 * eps 0) (27 * eps 1) := by
  have hm : (0 : ℚ) ≤ max (33 * eps 0) (27 * eps 1) :=
    le_max_of_le_left (mul_nonneg (by norm_num) (eps_nonneg 0))
  have key : ∀ tf : Fin n → Fin 9 → K, chance {w : Fin 9 → K | coef n s (onF π) (inv32 π) T
      (slotRows l π) (chalF β π (point w)) (tfOf β π tf) u = 0} ≤ max (33 * eps 0) (27 * eps 1) := by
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

theorem vanish_ring (l : Decode.InnerStmt) {n s : ℕ} (hn : n + 6 ≤ 33) (T : ℕ → ℕ → BitVec 64)
    (hs : ∀ k < 27, ∀ u < 256, (digestD n T (slotRows l 0) k u : F 0) = 0) {j k u : ℕ} (hj : j < 2 ^ n)
    (hk : k < 7) (hu : u < 256)
    (h : ringD (blk (T j)) (slotRows l 0 j) (if j < s then 1 else 0) (inv32 0) k u ≠ 0) :
    chance (Vanish β l n s T 0) ≤ max (33 * eps 0) (27 * eps 1) := by
  let c : ℕ → ℕ → F 0 := fun i k =>
    ringD (blk (T i)) (slotRows l 0 i) (if i < s then 1 else 0) (inv32 0) k u
  have hU := chance_root β front_fields mass_sound 0 (polyOf_ne (N := 6) (c := c j) (by omega) h)
    (polyOf_deg 6 (c j))
  have e0 := eps_nonneg 0
  refine le_trans (chance_mono fun d hd => ?_) (le_trans (chance_fst_or_snd_le _
    (fun w => {tf : Fin n → Fin 9 → K | ∑ i ∈ range (2 ^ n), eqZ n (tfOf β 0 tf) i *
      (polyOf 6 (c i)).eval (chalF β 0 (point w)) = 0}) hU (y := n * eps 0) (by positivity)
    fun w hw => chance_table β 0 hj _ hw) (le_max_of_le_left ?_))
  · right
    have := hd u hu
    rw [coef, onF_zero, one_mul, sum_eq_zero (s := range 27) fun i hi => by
      rw [hs i (mem_range.1 hi) u hu, mul_zero], add_zero] at this
    simp only [Set.mem_setOf_eq, polyOf_eval]
    exact this
  · have : (n : ℚ) + 6 ≤ 33 := by exact_mod_cast hn
    push_cast
    nlinarith

theorem exists_half {l : Decode.InnerStmt} {n s : ℕ} (hn : n + 6 ≤ 33) (hc : Count l n s)
    {T : ℕ → ℕ → BitVec 64} (h : ¬ (l.Ring T ∧ l.DigestRows T)) :
    ∃ π, chance (Vanish β l n s T π) ≤ max (33 * eps 0) (27 * eps 1) := by
  by_cases hs : l.DigestRows T
  · have hr : ¬ l.Ring T := fun hr => h ⟨hr, hs⟩
    simp only [InnerStmt.Ring, ring_iff, not_forall] at hr
    obtain ⟨i, hi, k, hk, u, hu, hne⟩ := hr
    have hm := mem_Ico.1 (slot_mem l hi)
    have h1 := hc.1
    have h2 := hc.2
    refine ⟨0, vanish_ring β l hn T ((digest_iff l hc T).1 hs 0) (j := l.slot i) (by omega) hk hu ?_⟩
    rwa [slotRows_slot l 0 hi, keyRow_zero, if_pos (by omega)]
  · simp only [digest_iff l hc T, not_forall] at hs
    obtain ⟨π, k, hk, u, hu, hne⟩ := hs
    exact ⟨π, vanish_digest β l n s T π hk hu hne⟩

def cubic {G : Type} [CommRing G] (d : ℕ → G) (x c : G) : G :=
  d 0 + x * ((c - 2 * d 0 - d 1 - d 2) + x * (d 1 + x * d 2))

theorem valsA_ext {G : Type} {V W : ValsA G} (h1 : V.wR = W.wR) (h2 : V.r = W.r)
    (h3 : V.phi = W.phi) (h4 : V.tf = W.tf) (h5 : V.mq = W.mq) (h6 : V.xs = W.xs) (h7 : V.v = W.v)
    (h8 : V.d = W.d) : V = W := by
  cases V; cases W; simp_all

section Pack
omit [Fintype K] [Algebra (ZMod 2) K]
variable {n : ℕ} (π : Fin 2) (wR : Fin 9 → K) (tf : Fin n → Fin 9 → K) (mq : Read K 256 256)
  (r : Fin 9 → K) (s : Rounds K) (v : Read K 18 11) (phi : Fin 9 → K)

theorem pack_r : packA n wR tf mq r s v phi π (n + 257) = point r := by
  unfold packA
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem pack_phi : packA n wR tf mq r s v phi π (5 * n + 276) = point phi := by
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

theorem pack_v {i : ℕ} (hi : i < 18) :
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
    (mq : Read K 256 256) (r : Fin 9 → K) (s : Rounds K) (v : Read K 18 11) (phi : Fin 9 → K) :
    valsA β n π (packA n wR tf mq r s v phi) =
      { wR := chalF β π (point wR), r := chalF β π (point r), phi := chalF β π (point phi)
        tf := tfOf β π tf
        mq := fun u => if u < 256 then readF β π (mq.items π u) else 0
        xs := cut n (xOf β π s)
        v := fun i => if i < 18 then readF β π (v.items π i) else 0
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

theorem sum_if {G : Type} [CommRing G] (N : ℕ) (f g : ℕ → G) :
    ∑ u ∈ range N, (if u < N then f u else 0) * g u = ∑ u ∈ range N, f u * g u :=
  sum_congr rfl fun u hu => by rw [if_pos (mem_range.1 hu)]

omit [Fintype K] in
theorem middle_pack {l : Decode.InnerStmt} {n s lr0 : ℕ} (hb : l.bm ⊆ range (2 ^ n)) (hc : Count l n s)
    (a : Tab K) (wR : Fin 9 → K) (tf : Fin n → Fin 9 → K) (mq : Read K 256 256) (r : Fin 9 → K)
    (o : Rounds K) (v : Read K 18 11) (phi : Fin 9 → K) :
    Middle β l n lr0 s (packA n wR tf mq r o v phi) a ↔ ∀ π,
      rounds (fun j c => cubic (dOf β π o j) (xOf β π o j) c) n
        ((chalF β π (point r) ^ 256 + 1) *
          ∑ u ∈ range 256, readF β π (mq.items π u) * chalF β π (point r) ^ u) =
        rhs (mk (chalF β π (point wR)) (tfOf β π tf) (chalF β π (point r)) (cut n (xOf β π o))
          fun i => if i < 18 then readF β π (v.items π i) else 0) n s (onF π) (inv32 π)
          (slots β n lr0 a) ∧
      ∑ i ∈ range 18, chalF β π (point phi) ^ i * readF β π (v.items π i) =
        ∑ i ∈ range 18, chalF β π (point phi) ^ i * tv n (slotRows l π) (chalF β π (point wR))
          (chalF β π (point r)) (cut n (xOf β π o)) i := by
  refine forall_congr' fun π => ?_
  simp only
  rw [batch_tv l hb hc π, valsA_pack]
  refine and_congr (Eq.congr ?_ rfl) (Eq.congr_left ?_)
  · rw [rounds_congr (g := fun j c => cubic (dOf β π o j) (xOf β π o j) c) n _ fun j hj => by
      funext c; simp [ValsA.slotStep, cubic, cut, hj]]
    simp only
    rw [sum_if]
  · exact sum_congr rfl fun i hi => by simp only; rw [if_pos (mem_range.1 hi)]

theorem tv_high {G : Type} [CommRing G] (n : ℕ) (Rs : ℕ → ℕ → ℕ → ℤ) (wR r : G) (p : ℕ → G) {i : ℕ}
    (hi : 18 ≤ i) : tv n Rs wR r p i = 0 :=
  sum_eq_zero fun j _ => by
    rw [gv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero]

theorem tv_half_one {G : Type} [CommRing G] (l : Decode.InnerStmt) (n : ℕ) (wR r : G) (p : ℕ → G) {i : ℕ}
    (hi : 11 ≤ i) : tv n (slotRows l 1) wR r p i = 0 := by
  have z : ∀ j, ∀ c < 37, ev (slotRows l 1 j c) r = 0 := fun j c hc =>
    sum_eq_zero fun u _ => by simp [slotRows, keyRow, hc]
  refine sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
  unfold gv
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

def slotDeg (π : Fin 2) : ℕ := if π = 0 then 1 else 0

theorem deg_half (π : Fin 2) : slotDeg π = 1 ∨ onF π = 0 := by
  fin_cases π
  exacts [Or.inl rfl, Or.inr onF_one]

theorem front_a : FrontAStmt := by
  intro K _ _ _ β p l lr0 s κ a hok hl hb hc hbad
  obtain ⟨-, hn, -, -, hg⟩ := hok
  obtain ⟨l1, l2, l3, l4, -, -⟩ := hl
  have g1 := hg p.gW (by simp)
  have g2 := hg p.gR (by simp)
  have g3 := hg p.gSlot (by simp)
  have g4 := hg p.gPhi (by simp)
  obtain ⟨π, hπ⟩ := exists_half β hn hc hbad
  have := domainF front_fields π
  have h16 : 16 ≤ 2 ^ p.n := by have := hc.1; have := hc.2; omega
  refine doomed_ground_of (by omega) _ hπ l1 fun d hd mq => ?_
  obtain ⟨u, hu, hne⟩ : ∃ u < 256, coef p.n s (onF π) (inv32 π) (slots β p.n lr0 a) (slotRows l π)
      (chalF β π (point d.1)) (tfOf β π d.2) u ≠ 0 := by
    by_contra hh
    exact hd fun u hu => by_contra fun h => hh ⟨u, hu, h⟩
  obtain ⟨P, P0, Pd, Pe⟩ := (red_cube hc.2 h16 (onF π) (inv32 π) (slots β p.n lr0 a) (slotRows l π)
    (chalF β π (point d.1)) (tfOf β π d.2)).gap hu hne fun u => readF β π (mq.items π u)
  refine doomed_ground_of (by omega) _ ((chance_root β front_fields mass_sound π P0 Pd).trans
    (mul_le_mul_of_nonneg_left (eps_le_one π) (by norm_num))) (by exact_mod_cast l2) fun r hr => ?_
  have hr' : _ ≠ _ := fun e => hr (show P.eval _ = 0 by rw [Pe]; exact sub_eq_zero.2 e)
  refine Doomed.bind ?_ (rounds_doomed β front_fields mass_sound π (a := 3) (b := 2) g3 ?_
    (deg_Phi (n := p.n) (s := s) (i32 := inv32 π) (slots β p.n lr0 a) (slotRows l π)
      (chalF β π (point d.1)) (tfOf β π d.2) (chalF β π (point r)) (deg_half π)) cubic ?_ p.n _
      hr'.symm)
  · intro o ho v
    let gap : ℕ → F π := fun i => readF β π (v.items π i) -
      tv p.n (slotRows l π) (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o)) i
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
      have := ((middle_pack β hb hc a _ _ _ _ _ _ _).1 hm π).2
      show (polyOf 17 gap).eval _ = 0
      rw [polyOf_eval]
      simp only [gap, mul_sub, sum_sub_distrib]
      exact sub_eq_zero.2 this
    · refine doomed_ground_of (by omega) ∅ (x := 17 * eps 0)
        (by rw [chance_empty]; exact mul_nonneg (by norm_num) (eps_nonneg 0)) l4 fun phi _ hm => ho ?_
      have e : (fun i => if i < 18 then readF β π (v.items π i) else 0) =
          tv p.n (slotRows l π) (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o)) := by
        funext i
        split
        · rename_i hi
          exact sub_eq_zero.1 (by_contra fun h => hv ⟨i, hi, h⟩)
        · rw [tv_high _ _ _ _ _ (by omega)]
      have := ((middle_pack β hb hc a _ _ _ _ _ _ _).1 hm π).1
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

theorem coef_zero {l : Decode.InnerStmt} {n s : ℕ} (hc : Count l n s) {T : ℕ → ℕ → BitVec 64}
    (hr : l.Ring T) (hs : l.DigestRows T) (hf : Filled n s T) (π : Fin 2) (wR : F π) (tf : ℕ → F π) {u : ℕ}
    (hu : u < 256) : coef n s (onF π) (inv32 π) T (slotRows l π) wR tf u = 0 := by
  rw [coef, sum_eq_zero (s := range 27) fun k hk => by
    rw [(digest_iff l hc T).1 hs π k (mem_range.1 hk) u hu, mul_zero], add_zero]
  obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun j hj => mul_eq_zero_of_right _
      (sum_eq_zero fun k hk => mul_eq_zero_of_right _ ?_))
    have h1 := hc.1
    by_cases hm : j ∈ l.bm.image l.slot
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
      have := mem_Ico.1 (slot_mem l hi)
      rw [slotRows_slot l 0 hi, keyRow_zero, if_pos (by omega)]
      exact (ring_iff _ _).1 (hr i hi) k (mem_range.1 hk) u hu
    · rw [slotRows_none l 0 hm]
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

theorem front_a_live {p : FrontPins} {l : Decode.InnerStmt} {lr0 s : ℕ} {δ : ℚ} {a : Tab K} (hok : p.Ok)
    (hb : l.bm ⊆ range (2 ^ p.n)) (hc : Count l p.n s) (h0 : 0 ≤ δ)
    (hδ : ∀ b ∈ [p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound], δ < pass b)
    (hr : l.Ring (slots β p.n lr0 a)) (hs : l.DigestRows (slots β p.n lr0 a))
    (hf : Filled p.n s (slots β p.n lr0 a)) :
    ¬ Doomed (ENNReal.ofReal δ) (fun t => Middle β l p.n lr0 s t a) (frontA p) := by
  obtain ⟨-, -, -, -, hg⟩ := hok
  have g1 := hg p.gW (by simp)
  have g2 := hg p.gR (by simp)
  have g3 := hg p.gSlot (by simp)
  have g4 := hg p.gPhi (by simp)
  have h16 : 16 ≤ 2 ^ p.n := by have := hc.1; have := hc.2; omega
  refine Complete.nd_ground (by omega) Set.univ h0
    (by rw [Complete.chance_univ, mul_one]; exact hδ _ (by simp)) fun d _ => ?_
  choose Q Qd Qe using fun π => red_cube hc.2 h16 (onF π) (inv32 π) (slots β p.n lr0 a)
    (slotRows l π) (chalF β π (point d.1)) (tfOf β π d.2)
  obtain ⟨mq, hmq⟩ := exists_Read β 256 256 fun π u => (Q π).coeff u
  refine Complete.nd_send mq (Complete.nd_ground (by omega) Set.univ h0
    (by rw [Complete.chance_univ, mul_one]; exact hδ _ (by simp)) fun r _ => ?_)
  refine Complete.nd_bind ?_ (rounds_live β (a := 3) (b := 2) g3 h0 (hδ _ (by simp))
    (fun π => deg_Phi (n := p.n) (s := s) (i32 := inv32 π) (slots β p.n lr0 a) (slotRows l π)
      (chalF β π (point d.1)) (tfOf β π d.2) (chalF β π (point r)) (deg_half π))
    (fun _ => cubic) ?_ p.n)
  · intro o ho
    obtain ⟨v, hv⟩ := exists_Read β 18 11 fun π =>
      tv p.n (slotRows l π) (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o))
    have hv' : ∀ π, ∀ i < 18, readF β π (v.items π i) = tv p.n (slotRows l π) (chalF β π (point d.1))
        (chalF β π (point r)) (cut p.n (xOf β π o)) i := fun π i hi => by
      by_cases h : i < if π = 0 then 18 else 11
      · exact hv π i h
      · obtain rfl | rfl : π = 0 ∨ π = 1 := by fin_cases π <;> simp
        · exact absurd hi (by simpa using h)
        · rw [read_zero β v 1 (not_lt.1 h), tv_half_one l _ _ _ _ (by simpa using h)]
    refine Complete.nd_send v (Complete.nd_ground (by omega) Set.univ h0
      (by rw [Complete.chance_univ, mul_one]; exact hδ _ (by simp)) fun phi _ => ?_)
    rw [doomed_ret, not_not, middle_pack β hb hc]
    refine fun π => ⟨?_, sum_congr rfl fun i hi => by rw [hv' π i (mem_range.1 hi)]⟩
    have e : (fun i => if i < 18 then readF β π (v.items π i) else 0) =
        tv p.n (slotRows l π) (chalF β π (point d.1)) (chalF β π (point r)) (cut p.n (xOf β π o)) := by
      funext i
      split
      · rename_i hi; exact hv' π i hi
      · rw [tv_high _ _ _ _ _ (by omega)]
    have e2 := Qe π (chalF β π (point r))
    beta_reduce at e2
    rw [sum_eq_zero (s := range 256) fun u hu => by
      rw [coef_zero hc hr hs hf π _ _ (mem_range.1 hu), zero_mul], zero_add,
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

end Aggregate.Iop.Inner.FrontProof
