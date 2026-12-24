import Aggregate.Inner.Proof.RingCheckBase.B
import Aggregate.Unregistered.Statement.Inner.Front
open Aggregate.Circuit.Unregistered.KOk

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner.FrontProof
open scoped Classical

namespace Aggregate.Iop.Inner.Any.Fr

section Ring
variable {G : Type} [CommRing G]

def fold (V : ValsA G) (R : ℕ → ℕ → ℕ → ℤ) (key l : ℕ) : G :=
  ∑ c ∈ Ico 37 69, ∑ h ∈ range 4, V.r ^ (64 * h) * V.wc c * (R key c (64 * h + l) : G)

def indexW (V : ValsA G) (n s x : ℕ) : G := if x < s then eqZ n V.xs x else 0

theorem sum_indexW (V : ValsA G) {n s : ℕ} (hs : s ≤ 2 ^ n) (g : ℕ → G) :
    ∑ x ∈ range (2 ^ n), indexW V n s x * g x = ∑ x ∈ range s, eqZ n V.xs x * g x := by
  rw [← sum_subset (range_subset_range.2 hs) fun x _ hx => by
    rw [indexW, if_neg (by simpa using hx), zero_mul]]
  exact sum_congr rfl fun x hx => by rw [indexW, if_pos (mem_range.1 hx)]

theorem check3_iff (V : ValsA G) (B : ValsB G) {n s : ℕ} (hs : s ≤ 2 ^ n) :
    Check3 V B n s ↔ B.u = eExt n (indexW V n s) B.y := by
  unfold Check3 eExt
  refine Eq.congr_right ?_
  simp only [mul_comm (eqZ n B.y _)]
  rw [sum_indexW V hs]

theorem yq_eq (B : ValsB G) (V : ValsA G) (n q : ℕ) (R : ℕ → ℕ → ℕ → ℤ) (z : G)
    (hl : ∀ c ∈ Ico 37 69, ∀ h < 4, B.leaf q (4 * (c - 37) + h) =
      ∑ i ∈ range (2 ^ n), ∑ k ∈ range 64, (R i c (64 * h + k) : G) * z ^ (64 * i + k)) :
    yq V B q = pv n 6 (fold V R) z := by
  unfold yq pv fold
  rw [sum_congr rfl fun c hc => sum_congr rfl fun h hh => by
    rw [hl c hc h (mem_range.1 hh)], show 2 ^ 6 = 64 from rfl]
  generalize Ico 37 69 = I
  generalize range 4 = J
  generalize range 64 = L
  simp only [mul_sum, sum_mul]
  rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem batch_eq (V : ValsA G) {n s : ℕ} (hs : s ≤ 2 ^ n) (R : ℕ → ℕ → ℕ → ℤ) :
    ∑ x ∈ range s, eqZ n V.xs x * ∑ c ∈ Ico 37 69, V.wc c *
      ∑ u ∈ range 256, (R x c u : G) * V.r ^ u = bv n 6 (fold V R) (indexW V n s) V.r := by
  rw [← sum_indexW V hs]
  unfold bv fold
  refine sum_congr rfl fun key _ => ?_
  have e : ∀ c, ∑ u ∈ range 256, (R key c u : G) * V.r ^ u =
      ∑ h ∈ range 4, ∑ l ∈ range 64, (R key c (64 * h + l) : G) * V.r ^ (64 * h + l) :=
    fun c => sum_blocks 64 4 _
  rw [show 2 ^ 6 = 64 from rfl, sum_congr rfl fun c _ => by rw [e c]]
  generalize Ico 37 69 = I
  generalize range 4 = J
  generalize range 64 = L
  simp only [mul_sum, sum_mul]
  rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [pow_add]; ring

theorem check2_iff (B : ValsB G) (V : ValsA G) {n : ℕ} (hn : Even n) (nq : ℕ)
    (R : ℕ → ℕ → ℕ → ℤ) (z : ℕ → G) (f : ℕ → ℕ → G) (eh : ℕ → G)
    (h1 : ∀ q < nq, ∀ c ∈ Ico 37 69, ∀ h < 4, B.leaf q (4 * (c - 37) + h) =
      ∑ i ∈ range (2 ^ n), ∑ k ∈ range 64, (R i c (64 * h + k) : G) * z q ^ (64 * i + k))
    (h2 : ∀ q < nq, ∀ j < np n, B.leaf q (128 + j) = z q ^ powExp n j)
    (hu : B.u = eExt n eh B.y) (hf : B.f = fExt n 6 f B.y) :
    Check2 V B n nq ↔ rounds B.regStep (n + 6)
      (batch V + ∑ q ∈ range nq, B.mu ^ (nq - q) * pv n 6 (fold V R) (z q)) =
        Psi n 6 nq f eh V.r B.mu z B.y := by
  unfold Check2 Psi
  rw [hu, hf, sum_congr rfl fun q hq => by rw [yq_eq B V n q R (z q) (h1 q (mem_range.1 hq))],
    sum_congr (f := fun q => B.mu ^ (nq - q) * B.xq n q) rfl fun q hq => by
      rw [xq_eq B hn q (z q) (h2 q (mem_range.1 hq))]]
  rfl

end Ring

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

theorem inner_limb (l : KInner) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) (i : ℕ) :
    (limb β (leafItem β l n π x (i / 2)) (i % 2) : F π) =
      algebraMap (ZMod (prime π)) (F π) (leafVal l n π (regPoint π x) i) := by
  haveI : NeZero (prime π) := ⟨(prime_prime π).ne_zero⟩
  unfold leafItem
  rw [← val_cast]
  have := limb_pair β
    ((ZMod.val_lt (leafVal l n π (regPoint π x) (2 * (i / 2)))).trans (prime_lt π))
    ((ZMod.val_lt (leafVal l n π (regPoint π x) (2 * (i / 2) + 1))).trans (prime_lt π))
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [h, this.1, show 2 * (i / 2) = i by omega]
  · rw [h, this.2, show 2 * (i / 2) + 1 = i by omega]

theorem inner_pair (l : KInner) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) {c h : ℕ} (hc : c ∈ Ico 37 69) (hh : h < 4) :
    (limb β (leafItem β l n π x ((4 * (c - 37) + h) / 2)) ((4 * (c - 37) + h) % 2) : F π) =
      ∑ i ∈ range (2 ^ n), ∑ k ∈ range 64,
        (pairRow l π i c (64 * h + k) : F π) * zAt π x ^ (64 * i + k) := by
  obtain ⟨h1, h2⟩ := mem_Ico.1 hc
  rw [inner_limb, leafVal, if_pos (by omega), show 37 + (4 * (c - 37) + h) / 4 = c by omega,
    show (4 * (c - 37) + h) % 4 = h by omega]
  unfold pairCol zAt
  simp only [map_sum, map_mul, map_pow, map_intCast]

theorem inner_pow (l : KInner) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) {j : ℕ} (hj : j < np n) :
    (limb β (leafItem β l n π x ((128 + j) / 2)) ((128 + j) % 2) : F π) = zAt π x ^ powExp n j := by
  rw [inner_limb, leafVal, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, map_pow, zAt]

variable [Fintype K] (l : KInner) (n nq : ℕ) (t₀ : Items K) (mu : Fin 9 → K)
  (qs : List (ℕ × ℕ)) (s : Rounds K) (fu : Read K 2 2) (π : Fin 2)

theorem packB_lt {i : ℕ} (h : i < 5 * n + 270) : packB β l n nq t₀ mu qs s fu π i = t₀ π i :=
  if_pos h

omit [Fintype K] in
theorem valsA_congr {t t' : Items K} (h : ∀ i < 5 * n + 270, t π i = t' π i) :
    valsA β n π t = valsA β n π t' := by
  unfold valsA
  rw [ValsA.mk.injEq]
  refine ⟨by rw [h _ (by omega)], by rw [h _ (by omega)], by rw [h _ (by omega)],
    funext fun k => ?_, funext fun k => ?_, funext fun k => ?_, funext fun k => ?_,
    funext fun k => funext fun j => ?_⟩
  all_goals
    split
    · rw [h _ (by omega)]
    · rfl

theorem valsA_packB : valsA β n π (packB β l n nq t₀ mu qs s fu) = valsA β n π t₀ :=
  valsA_congr β n π fun _ hi => packB_lt β l n nq t₀ mu qs s fu π hi

theorem packB_mu : (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).mu = chalF β π (point mu) := by
  show chalF β π (packB β l n nq t₀ mu qs s fu π (5 * n + 270)) = _
  unfold packB itemsA
  rw [if_neg (by omega), if_pos rfl]

theorem packB_inner {q : ℕ} (hq : q < nq) (i : ℕ) :
    (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).leaf q i =
      (limb β (leafItem β l n π (qs.getD q 0) (i / 2)) (i % 2) : F π) := by
  show (if q < nq then
    (limb β (packB β l n nq t₀ mu qs s fu π (5 * n + 271 + q) (i / 2)) (i % 2) : F π) else 0) = _
  unfold packB itemsA
  rw [if_pos hq, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem packB_y : (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).y = cut (n + 6) (xOf β π s) := by
  funext k
  show (if k < n + 6 then chalF β π (packB β l n nq t₀ mu qs s fu π
    (5 * n + 271 + nq + 3 * (n + 5 - k) + 2)) else 0) = if k < n + 6 then chalF β π (s.2 k) else 0
  split
  · unfold packB itemsA
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_pos (by omega),
      show n + 5 - (5 * n + 271 + nq + 3 * (n + 5 - k) + 2 - (5 * n + 271 + nq)) / 3 = k by omega]
  · rfl

theorem packB_m {k j : ℕ} (hk : k < n + 6) (hj : j < 2) :
    (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).m k j = dOf β π s k j := by
  show (if k < n + 6 ∧ j < 2 then readF β π (packB β l n nq t₀ mu qs s fu π
    (5 * n + 271 + nq + 3 * (n + 5 - k) + j)) else 0) = readF β π (s.1 k π j)
  unfold packB itemsA
  rw [if_pos ⟨hk, hj⟩, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    if_neg (by omega),
    show n + 5 - (5 * n + 271 + nq + 3 * (n + 5 - k) + j - (5 * n + 271 + nq)) / 3 = k by omega,
    show (5 * n + 271 + nq + 3 * (n + 5 - k) + j - (5 * n + 271 + nq)) % 3 = j by omega]

theorem packB_f : (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).f = readF β π (fu.items π 0) := by
  show readF β π (packB β l n nq t₀ mu qs s fu π (8 * n + 289 + nq)) = _
  unfold packB itemsA
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.sub_self]

theorem packB_u : (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).u = readF β π (fu.items π 1) := by
  show readF β π (packB β l n nq t₀ mu qs s fu π (8 * n + 290 + nq)) = _
  unfold packB itemsA
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show 8 * n + 290 + nq - (8 * n + 289 + nq) = 1 by omega]

theorem check2_packB (hn : Even n) (V : ValsA (F π)) (f : ℕ → ℕ → F π) (eh : ℕ → F π)
    (hu : readF β π (fu.items π 1) = eExt n eh (cut (n + 6) (xOf β π s)))
    (hf : readF β π (fu.items π 0) = fExt n 6 f (cut (n + 6) (xOf β π s))) :
    Check2 V (valsB β n nq π (packB β l n nq t₀ mu qs s fu)) n nq ↔
      rounds (fun j c => stepR (dOf β π s j) (xOf β π s j) c) (n + 6)
        (batch V + ∑ q ∈ range nq, chalF β π (point mu) ^ (nq - q) *
          pv n 6 (fold V (pairRow l π)) (zAt π (qs.getD q 0))) =
      Psi n 6 nq f eh V.r (chalF β π (point mu)) (fun q => zAt π (qs.getD q 0))
        (cut (n + 6) (xOf β π s)) := by
  rw [check2_iff _ V hn nq (pairRow l π) (fun q => zAt π (qs.getD q 0)) f eh
    (fun q hq c hc h hh => by rw [packB_inner _ _ _ _ _ _ _ _ _ _ hq, inner_pair _ _ _ _ _ hc hh])
    (fun q hq j hj => by rw [packB_inner _ _ _ _ _ _ _ _ _ _ hq, inner_pow _ _ _ _ _ hj])
    (by rw [packB_u, packB_y, hu]) (by rw [packB_f, packB_y, hf]), packB_mu, packB_y,
    rounds_congr (g := fun j c => stepR (dOf β π s j) (xOf β π s j) c) (n + 6) _ fun j hj => ?_]
  funext c
  unfold ValsB.regStep stepR
  rw [packB_m _ _ _ _ _ _ _ _ _ _ hj (by norm_num), packB_m _ _ _ _ _ _ _ _ _ _ hj (by norm_num),
    packB_y, show cut (n + 6) (xOf β π s) j = xOf β π s j from if_pos hj]

theorem front_b : FrontBStmt := by
  intro K _ _ _ β p l lr0 m1 κ t a c hok hl hs hmid
  obtain ⟨hn, -, hc, ht, hg⟩ := hok
  obtain ⟨π, hπ⟩ := not_forall.1 hmid
  have gReg : p.gReg ≤ 56 := hg _ (by simp)
  have gRound : p.gRound ≤ 56 := hg _ (by simp)
  have hκ6 := hl.2.2.2.2.2
  have he : eps π ≤ eps 1 := by
    fin_cases π
    exacts [eps_le.1, le_rfl]
  by_cases h1 : Check1 (valsA β p.n π t) p.n l.s (onF π) (inv32 π) (slots β p.n lr0 a)
  · have hb : batch (valsA β p.n π t) ≠ bv p.n 6 (fold (valsA β p.n π t) (pairRow l π))
        (indexW (valsA β p.n π t) p.n l.s) (valsA β p.n π t).r := fun e =>
      hπ ⟨h1, by rw [batch_eq _ hs]; exact e⟩
    refine doomed_ground_of (by omega) _ (chance_start β π hc ht _ _ _
      (fOf (AdjoinRoot.root _) (fInt β p.n m1 c π)) _ hb) hκ6 fun d hd => ?_
    have hκ5 : ((2 : ℕ) : ℚ) * eps π * pass p.gRound ≤ κ :=
      le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (pass_nonneg _)) hl.2.2.2.2.1
    refine Doomed.bind ?_ (rounds_doomed β front_fields mass_sound π (a := 2) (b := 2) gRound hκ5
      (deg_Psi p.n 6 p.t (fOf (AdjoinRoot.root _) (fInt β p.n m1 c π))
        (indexW (valsA β p.n π t) p.n l.s) (valsA β p.n π t).r (chalF β π (point d.2))
        fun q => zAt π ((queryList p.t p.capLog d.1).getD q 0))
      stepR (fun m c => stepR_poly _ c) (p.n + 6) _ (by rw [cube_Psi]; exact hd))
    intro o ho fu hch
    obtain ⟨-, c2, c3, c4⟩ := hch π
    rw [valsA_packB] at c2 c3
    rw [check4_iff, packB_f, packB_y] at c4
    rw [check3_iff _ _ hs, packB_u, packB_y] at c3
    exact ho ((check2_packB β l p.n p.t t d.2 _ o fu π hn _ _ _ c3 c4).1 c2)
  · have h0 : (0 : ℚ) ≤ κ := le_trans (mul_nonneg (mul_nonneg (by norm_num) (eps_nonneg 1))
      (pass_nonneg _)) hl.2.2.2.2.1
    refine doomed_ground_of (by omega) ∅ (x := 0) (by rw [chance_empty]) (by simpa using h0)
      fun d _ => ?_
    refine Doomed.bind (R := fun _ => False) ?_ (doomed_of_false _ _)
    intro o _ fu hch
    have := (hch π).1
    rw [valsA_packB] at this
    exact h1 this

end Aggregate.Iop.Inner.Any.Fr
