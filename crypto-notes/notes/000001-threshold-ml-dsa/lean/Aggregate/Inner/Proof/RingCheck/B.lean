import Aggregate.Inner.Proof.RingCheckBase.BLive
import Aggregate.Inner.Statement.RingCheckEnd
open Aggregate.Iop.Inner.FrontProof

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt leafVal leafItem packB frontB leafCol Checks FrontBStmt front_b front_b_live
open Aggregate.Iop.Inner.FrontProof hiding mix fold yq_eq batch_eq xq_eq check2_iff valsA_packB packB_mu packB_y packB_m packB_f packB_u check2_packB
open scoped Classical

namespace Aggregate.Iop.Mod.FrontB

variable {s : Shape}

section Ring
variable {F : Type} [CommRing F]

def fold (s : Shape) (V : ValsA F) (R : ℕ → ℕ → ℕ → ℤ) (key l : ℕ) : F :=
  ∑ c ∈ range (37 + (s.k + s.w) * s.w), ∑ h ∈ range 4, V.r ^ (64 * h) * wc s V c * (R key c (64 * h + l) : F)

theorem yq_eq (B : ValsB F) (V : ValsA F) (n q : ℕ) (R : ℕ → ℕ → ℕ → ℤ) (z : F)
    (hl : ∀ c < 37 + (s.k + s.w) * s.w, ∀ h < 4, B.leaf q (leafCol s n c h) =
      ∑ i ∈ range (2 ^ n), ∑ k ∈ range 64, (R i c (64 * h + k) : F) * z ^ (64 * i + k)) :
    yq s B V n q = pv n 6 (fold s V R) z := by
  unfold yq pv fold
  rw [sum_congr rfl fun c hc => sum_congr rfl fun h hh => by
    rw [hl c (mem_range.1 hc) h (mem_range.1 hh)], show 2 ^ 6 = 64 from rfl]
  generalize range (37 + (s.k + s.w) * s.w) = I
  generalize range 4 = J
  generalize range 64 = L
  simp only [mul_sum, sum_mul]
  rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem batch_eq (V : ValsA F) (n : ℕ) (R : ℕ → ℕ → ℕ → ℤ) (eh : ℕ → F) :
    ∑ key ∈ range (2 ^ n), eh key * ∑ c ∈ range (37 + (s.k + s.w) * s.w), wc s V c *
      ∑ u ∈ range 256, (R key c u : F) * V.r ^ u = bv n 6 (fold s V R) eh V.r := by
  unfold bv fold
  refine sum_congr rfl fun key _ => ?_
  have e : ∀ c, ∑ u ∈ range 256, (R key c u : F) * V.r ^ u =
      ∑ h ∈ range 4, ∑ l ∈ range 64, (R key c (64 * h + l) : F) * V.r ^ (64 * h + l) :=
    fun c => sum_blocks 64 4 _
  rw [show 2 ^ 6 = 64 from rfl, sum_congr rfl fun c _ => by rw [e c]]
  generalize range (37 + (s.k + s.w) * s.w) = I
  generalize range 4 = J
  generalize range 64 = L
  simp only [mul_sum, sum_mul]
  rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [pow_add]; ring

theorem xq_eq (B : ValsB F) {n : ℕ} (hn : Even n) (q : ℕ) (z : F)
    (hl : ∀ j < np n, B.leaf q (s.cols + j) = z ^ powExp n j) :
    xq s B n q = pw 6 z (fun k => B.y (n + k)) * pw n (z ^ 2 ^ 6) B.y := by
  obtain ⟨a, rfl⟩ := hn
  have ha : (a + a) / 2 = a := by omega
  have hp : 0 < 2 ^ a := by positivity
  unfold np powExp at hl
  unfold xq
  generalize s.cols = b at hl ⊢
  rw [ha] at hl ⊢
  rw [powers_eq B q 3 _ b z fun j h0 h1 => by
      rw [show b + j - 1 = b + (j - 1) by omega, hl _ (by omega), if_pos (by omega),
        show j - 1 + 1 = j by omega],
    powers_eq B q 3 _ (b + 7) (z ^ 2 ^ 3) fun j h0 h1 => by
      rw [show b + 7 + j - 1 = b + (j + 6) by omega, hl _ (by omega), if_neg (by omega),
        if_pos (by omega), Nat.add_sub_cancel, mul_comm, pow_mul],
    powers_eq B q a 0 (b + 14) (z ^ 2 ^ 6) fun j h0 h1 => by
      rw [show b + 14 + j - 1 = b + (j + 13) by omega, hl _ (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel, mul_comm, pow_mul],
    powers_eq B q a a _ ((z ^ 2 ^ 6) ^ 2 ^ a) fun j h0 h1 => by
      rw [show b + 14 + (2 ^ a - 1) + j - 1 = b + (j + 13 + (2 ^ a - 1)) by omega, hl _ (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show j + 13 + (2 ^ a - 1) - 13 - (2 ^ a - 1) = j by omega, mul_comm, pow_mul, pow_add,
        pow_mul],
    show pw 6 z (fun k => B.y (a + a + k)) = _ from pw_add 3 3 z _, pw_add a a]
  simp only [Nat.zero_add, Nat.add_assoc]
  ring

theorem check2_iff (B : ValsB F) (V : ValsA F) {n : ℕ} (hn : Even n) (nq : ℕ)
    (R : ℕ → ℕ → ℕ → ℤ) (z : ℕ → F) (f : ℕ → ℕ → F) (eh : ℕ → F)
    (h1 : ∀ q < nq, ∀ c < 37 + (s.k + s.w) * s.w, ∀ h < 4, B.leaf q (leafCol s n c h) =
      ∑ i ∈ range (2 ^ n), ∑ k ∈ range 64, (R i c (64 * h + k) : F) * z q ^ (64 * i + k))
    (h2 : ∀ q < nq, ∀ j < np n, B.leaf q (s.cols + j) = z q ^ powExp n j)
    (hu : B.u = eExt n eh B.y) (hf : B.f = fExt n 6 f B.y) :
    Check2 s B V n nq ↔ rounds B.regStep (n + 6)
      (V.batch + ∑ q ∈ range nq, B.mu ^ (nq - q) * pv n 6 (fold s V R) (z q)) =
        Psi n 6 nq f eh V.r B.mu z B.y := by
  unfold Check2 Psi
  rw [hu, hf, sum_congr rfl fun q hq => by rw [yq_eq B V n q R (z q) (h1 q (mem_range.1 hq))],
    sum_congr (f := fun q => B.mu ^ (nq - q) * xq s B n q) rfl fun q hq => by
      rw [xq_eq B hn q (z q) (h2 q (mem_range.1 hq))]]
  rfl

end Ring

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

theorem leaf_limb (l : InnerStmt) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) (i : ℕ) :
    (limb β (leafItem s β l n π x (i / 2)) (i % 2) : F π) =
      if i < (if π = 0 then 148 + s.cols else s.cols) + np n then
        algebraMap (ZMod (prime π)) (F π) (leafVal s l n π (regPoint π x) i) else 0 := by
  have : NeZero (prime π) := ⟨(prime_prime π).ne_zero⟩
  have hnp := np_even n
  have hb : (if π = 0 then 148 + s.cols else s.cols) % 2 = 0 := by
    unfold Shape.cols; split <;> omega
  generalize hB : (if π = 0 then 148 + s.cols else s.cols) = b at hb
  unfold leafItem
  rw [hB]
  by_cases hi : i < b + np n
  · rw [if_pos hi, if_pos (by omega), ← val_cast]
    have := limb_pair β
      ((ZMod.val_lt (leafVal s l n π (regPoint π x) (2 * (i / 2)))).trans (prime_lt π))
      ((ZMod.val_lt (leafVal s l n π (regPoint π x) (2 * (i / 2) + 1))).trans (prime_lt π))
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [h, this.1, show 2 * (i / 2) = i by omega]
    · rw [h, this.2, show 2 * (i / 2) + 1 = i by omega]
  · rw [if_neg hi, if_neg (by omega), limb_zero, Nat.cast_zero]

theorem leaf_key (l : InnerStmt) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) {c h : ℕ}
    (hc : c < 37 + (s.k + s.w) * s.w) (hh : h < 4) :
    (limb β (leafItem s β l n π x (leafCol s n c h / 2)) (leafCol s n c h % 2) : F π) =
      ∑ i ∈ range (2 ^ n), ∑ k ∈ range 64,
        (indexRow l π i c (64 * h + k) : F π) * zAt π x ^ (64 * i + k) := by
  have hb : s.cols = 4 * ((s.k + s.w) * s.w) := rfl
  rw [leaf_limb]
  by_cases h37 : 37 ≤ c
  · have e : leafCol s n c h = 4 * (c - 37) + h := if_pos h37
    rw [e, if_pos (by split <;> omega), leafVal, if_pos (by omega),
      show 37 + (4 * (c - 37) + h) / 4 = c by omega, show (4 * (c - 37) + h) % 4 = h by omega,
      map_keyCol]
    simp only [indexRow, if_neg (show ¬ (π = 1 ∧ c < 37) by omega)]
  · have e : leafCol s n c h = s.cols + np n + 4 * c + h := if_neg h37
    by_cases hπ : π = 0
    · rw [e, if_pos hπ, if_pos (by omega), leafVal, if_neg (by omega), if_neg (by omega),
        show (s.cols + np n + 4 * c + h - s.cols - np n) / 4 = c by omega,
        show (s.cols + np n + 4 * c + h - s.cols - np n) % 4 = h by omega, map_keyCol]
      simp only [indexRow, if_neg (show ¬ (π = 1 ∧ c < 37) by omega)]
    · rw [e, if_neg hπ, if_neg (by omega)]
      simp only [indexRow, if_pos (show π = 1 ∧ c < 37 by omega), Int.cast_zero, zero_mul,
        sum_const_zero]

theorem leaf_pow (l : InnerStmt) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) {j : ℕ} (hj : j < np n) :
    (limb β (leafItem s β l n π x ((s.cols + j) / 2)) ((s.cols + j) % 2) : F π) =
      zAt π x ^ powExp n j := by
  rw [leaf_limb, if_pos (by split <;> omega), leafVal, if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left, map_pow, zAt]

section Pack
variable [Fintype K] (l : InnerStmt) (n nq : ℕ) (t₀ : Items K) (mu : Fin 9 → K)
  (qs : List (ℕ × ℕ)) (o : Rounds K) (fu : Read K 2 2) (π : Fin 2)

omit [Fintype K] in
theorem pack_out {i : ℕ} (h : ¬ (5 * n + 278 ≤ i ∧ i < 5 * n + 278 + nq)) :
    packB s β l n nq t₀ mu qs o fu π i =
      Inner.packB β ⟨l.R, l.bm, l.msg, 0⟩ n nq t₀ mu qs o fu π i := if_neg h

theorem valsA_packB : valsA β n π (packB s β l n nq t₀ mu qs o fu) = valsA β n π t₀ :=
  valsA_congr β n π fun _ hi =>
    (pack_out β l n nq t₀ mu qs o fu π (by omega)).trans (packB_lt β _ n nq t₀ mu qs o fu π hi)

theorem packB_mu : (valsB β n nq π (packB s β l n nq t₀ mu qs o fu)).mu = chalF β π (point mu) :=
  (congrArg (chalF β π) (pack_out β l n nq t₀ mu qs o fu π (by omega))).trans
    (FrontProof.packB_mu β _ n nq t₀ mu qs o fu π)

omit [Fintype K] in
theorem packB_leaf {q : ℕ} (hq : q < nq) (i : ℕ) :
    (valsB β n nq π (packB s β l n nq t₀ mu qs o fu)).leaf q i =
      (limb β (leafItem s β l n π (qs.getD q 0) (i / 2)) (i % 2) : F π) := by
  show (if q < nq then
    (limb β (packB s β l n nq t₀ mu qs o fu π (5 * n + 278 + q) (i / 2)) (i % 2) : F π) else 0) = _
  unfold packB
  rw [if_pos hq, if_pos (by omega), Nat.add_sub_cancel_left]

theorem packB_y :
    (valsB β n nq π (packB s β l n nq t₀ mu qs o fu)).y = cut (n + 6) (xOf β π o) := by
  funext k
  refine Eq.trans ?_ (congrFun (FrontProof.packB_y β ⟨l.R, l.bm, l.msg, 0⟩ n nq t₀ mu qs o fu π) k)
  exact if_ctx_congr Iff.rfl
    (fun _ => congrArg (chalF β π) (pack_out β l n nq t₀ mu qs o fu π (by omega))) fun _ => rfl

theorem packB_m {k j : ℕ} (hk : k < n + 6) (hj : j < 2) :
    (valsB β n nq π (packB s β l n nq t₀ mu qs o fu)).m k j = dOf β π o k j := by
  refine Eq.trans ?_ (FrontProof.packB_m β ⟨l.R, l.bm, l.msg, 0⟩ n nq t₀ mu qs o fu π hk hj)
  exact if_ctx_congr Iff.rfl
    (fun _ => congrArg (readF β π) (pack_out β l n nq t₀ mu qs o fu π (by omega))) fun _ => rfl

theorem packB_f :
    (valsB β n nq π (packB s β l n nq t₀ mu qs o fu)).f = readF β π (fu.items π 0) :=
  (congrArg (readF β π) (pack_out β l n nq t₀ mu qs o fu π (by omega))).trans
    (FrontProof.packB_f β _ n nq t₀ mu qs o fu π)

theorem packB_u :
    (valsB β n nq π (packB s β l n nq t₀ mu qs o fu)).u = readF β π (fu.items π 1) :=
  (congrArg (readF β π) (pack_out β l n nq t₀ mu qs o fu π (by omega))).trans
    (FrontProof.packB_u β _ n nq t₀ mu qs o fu π)

theorem check2_packB (hn : Even n) (V : ValsA (F π)) (f : ℕ → ℕ → F π) (eh : ℕ → F π)
    (hu : readF β π (fu.items π 1) = eExt n eh (cut (n + 6) (xOf β π o)))
    (hf : readF β π (fu.items π 0) = fExt n 6 f (cut (n + 6) (xOf β π o))) :
    Check2 s (valsB β n nq π (packB s β l n nq t₀ mu qs o fu)) V n nq ↔
      rounds (fun j c => stepR (dOf β π o j) (xOf β π o j) c) (n + 6)
        (V.batch + ∑ q ∈ range nq, chalF β π (point mu) ^ (nq - q) *
          pv n 6 (fold s V (indexRow l π)) (zAt π (qs.getD q 0))) =
      Psi n 6 nq f eh V.r (chalF β π (point mu)) (fun q => zAt π (qs.getD q 0))
        (cut (n + 6) (xOf β π o)) := by
  rw [check2_iff _ V hn nq (indexRow l π) (fun q => zAt π (qs.getD q 0)) f eh
    (fun q hq c hc h hh => by rw [packB_leaf _ _ _ _ _ _ _ _ _ _ hq, leaf_key _ _ _ _ _ hc hh])
    (fun q hq j hj => by rw [packB_leaf _ _ _ _ _ _ _ _ _ _ hq, leaf_pow _ _ _ _ _ hj])
    (by rw [packB_u, packB_y, hu]) (by rw [packB_f, packB_y, hf]), packB_mu, packB_y,
    rounds_congr (g := fun j c => stepR (dOf β π o j) (xOf β π o j) c) (n + 6) _ fun j hj => ?_]
  funext c
  unfold ValsB.regStep stepR
  rw [packB_m _ _ _ _ _ _ _ _ _ _ hj (by norm_num), packB_m _ _ _ _ _ _ _ _ _ _ hj (by norm_num),
    packB_y, show cut (n + 6) (xOf β π o) j = xOf β π o j from if_pos hj]

end Pack

theorem front_b : FrontBStmt := by
  intro K _ _ _ β s p l lr0 m1 m κ t a c hok hl hmid
  obtain ⟨hn, -, hc, ht, hg⟩ := hok
  obtain ⟨π, hπ⟩ := not_forall.1 hmid
  have gReg : p.gReg ≤ 56 := hg _ (by simp)
  have gRound : p.gRound ≤ 56 := hg _ (by simp)
  have hκ6 := hl.2.2.2.2.2
  have he : eps π ≤ eps 1 := by
    fin_cases π
    exacts [eps_le.1, le_rfl]
  by_cases h1 : Check1 s (valsA β p.n π t) p.n m (onF π) (inv32 π) (slots β p.n lr0 a)
  · have hb : (valsA β p.n π t).batch ≠ bv p.n 6 (fold s (valsA β p.n π t) (indexRow l π))
        (ehat s (valsA β p.n π t) p.n l) (valsA β p.n π t).r := fun e =>
      hπ ⟨h1, e.trans (batch_eq _ _ _ _).symm⟩
    refine doomed_ground_of (by omega) _ (chance_start β π hc ht _ _ _
      (fOf (AdjoinRoot.root _) (fInt β p.n m1 c π)) _ hb) hκ6 fun d hd => ?_
    have hκ5 : ((2 : ℕ) : ℚ) * eps π * pass p.gRound ≤ κ :=
      le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (pass_nonneg _)) hl.2.2.2.2.1
    refine Doomed.bind ?_ (rounds_doomed β front_fields mass_sound π (a := 2) (b := 2) gRound hκ5
      (deg_Psi p.n 6 p.t (fOf (AdjoinRoot.root _) (fInt β p.n m1 c π))
        (ehat s (valsA β p.n π t) p.n l) (valsA β p.n π t).r (chalF β π (point d.2))
        fun q => zAt π ((queryList p.t p.capLog d.1).getD q 0))
      stepR (fun m c => stepR_poly _ c) (p.n + 6) _ (by rw [cube_Psi]; exact hd))
    intro o ho fu hch
    obtain ⟨-, c2, c3, c4⟩ := hch π
    rw [valsA_packB] at c2 c3
    rw [check4_iff, packB_f, packB_y] at c4
    refine ho ((check2_packB β l p.n p.t t d.2 _ o fu π hn _ _ _ ?_ c4).1 c2)
    have := c3
    unfold Check3 at this
    rw [packB_u, packB_y] at this
    exact this
  · have h0 : (0 : ℚ) ≤ κ := le_trans (mul_nonneg (mul_nonneg (by norm_num) (eps_nonneg 1))
      (pass_nonneg _)) hl.2.2.2.2.1
    refine doomed_ground_of (by omega) ∅ (x := 0) (by rw [chance_empty]) (by simpa using h0)
      fun d _ => ?_
    refine Doomed.bind (R := fun _ => False) ?_ (doomed_of_false _ _)
    intro o _ fu hch
    have := (hch π).1
    rw [valsA_packB] at this
    exact h1 this

theorem front_b_live : FrontBLiveStmt := by
  refine ⟨rfl, rfl, ?_⟩
  intro K _ _ _ β s p l lr0 m1 m g δ t a hok h6 h1 h2 hg h0 hδ hmid
  obtain ⟨hn, -, -, -, hgs⟩ := hok
  have gReg : p.gReg ≤ 56 := hgs _ (by simp)
  have gRound : p.gRound ≤ 56 := hgs _ (by simp)
  obtain ⟨c, hon, hc⟩ := exists_c2 β h6 h1 h2 hg fun π => fold s (valsA β p.n π t) (indexRow l π)
  refine ⟨c, hon, Complete.nd_ground (by omega) Set.univ h0
    (by rw [Complete.chance_univ, mul_one]; exact hδ _ (by simp)) fun d _ => ?_⟩
  refine Complete.nd_bind ?_ (rounds_live β (a := 2) (b := 2) gRound h0 (hδ _ (by simp))
    (d := fun _ => 2) (fun π => deg_Psi p.n 6 p.t (fold s (valsA β p.n π t) (indexRow l π))
      (ehat s (valsA β p.n π t) p.n l) (valsA β p.n π t).r (chalF β π (point d.2))
      fun q => zAt π ((queryList p.t p.capLog d.1).getD q 0))
    (fun _ => stepR) (fun h hd => ?_) (p.n + 6))
  · intro o ho
    obtain ⟨fu, hfu⟩ := exists_Read β 2 2 fun π j => if j = 0 then
      fExt p.n 6 (fold s (valsA β p.n π t) (indexRow l π)) (cut (p.n + 6) (xOf β π o))
      else eExt p.n (ehat s (valsA β p.n π t) p.n l) (cut (p.n + 6) (xOf β π o))
    refine Complete.nd_send fu fun hd => hd fun π => ?_
    have e0 := hfu π 0 (by split <;> norm_num)
    have e1 := hfu π 1 (by split <;> norm_num)
    rw [if_pos rfl] at e0
    rw [if_neg one_ne_zero] at e1
    have hb := (hmid π).2.trans (batch_eq _ _ _ _)
    have hr := ho π
    rw [cube_Psi, ← hb] at hr
    simp only [valsA_packB]
    refine ⟨(hmid π).1, (check2_packB β l p.n p.t t d.2 _ o fu π hn _ _ _ e1 e0).2 hr, ?_, ?_⟩
    · unfold Check3
      rw [packB_u, packB_y]
      exact e1
    · rw [check4_iff, packB_f, packB_y, fExt_congr (hc π)]
      exact e0
  · obtain ⟨y, hm⟩ := exists_Read β 2 2 fun π j => if j = 0 then (h π).coeff 0 else (h π).coeff 2
    refine ⟨y, fun π x => stepR_true (hd π) ?_ ?_ x⟩
    · exact (hm π 0 (by split <;> norm_num)).trans (if_pos rfl)
    · exact (hm π 1 (by split <;> norm_num)).trans (if_neg one_ne_zero)

end Aggregate.Iop.Mod.FrontB

namespace Aggregate.Iop.Mod

theorem front_b_all : FrontBStmt ∧ FrontBLiveStmt := ⟨FrontB.front_b, FrontB.front_b_live⟩

end Aggregate.Iop.Mod
