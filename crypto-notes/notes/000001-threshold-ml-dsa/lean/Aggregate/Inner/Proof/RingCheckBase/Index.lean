import Aggregate.Inner.Proof.RingCheckBase.Num
import Aggregate.Inner.Proof.RingCheckBase.Words
open Aggregate.Iop.Decode

open Finset Polynomial
open scoped Classical

namespace Aggregate.Iop.Inner.FrontProof

noncomputable def slotRows (l : Decode.InnerStmt) (π : Fin 2) (j : ℕ) : ℕ → ℕ → ℤ :=
  fun c u => ∑ i ∈ l.bm, if l.slot i = j then keyRow l π i c u else 0

variable (l : Decode.InnerStmt)

theorem slot_lt_slot {i i' : ℕ} (hi : i ∈ l.bm) (h : i < i') : l.slot i < l.slot i' := by
  unfold InnerStmt.slot
  refine Nat.add_lt_add_left (card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩) _
  · simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩
  · have := hs (mem_filter.2 ⟨hi, h⟩); simp at this

theorem slot_inj : Set.InjOn l.slot l.bm := fun i hi i' hi' h => by
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd h (slot_lt_slot l hi h1).ne
  · exact h1
  · exact absurd h (slot_lt_slot l hi' h1).ne'

theorem slot_mem {i : ℕ} (hi : i ∈ l.bm) : l.slot i ∈ Ico 16 (16 + l.bm.card) := by
  unfold InnerStmt.slot
  refine mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (card_lt_card
    ⟨filter_subset _ _, fun hs => ?_⟩) _⟩
  have := hs hi; simp at this

theorem image_slot : l.bm.image l.slot = Ico 16 (16 + l.bm.card) :=
  eq_of_subset_of_card_le (fun j hj => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj; exact slot_mem l hi)
    (by rw [card_image_of_injOn (slot_inj l)]; simp)

theorem slotRows_slot (π : Fin 2) {i : ℕ} (hi : i ∈ l.bm) : slotRows l π (l.slot i) = keyRow l π i := by
  funext c u
  unfold slotRows
  rw [sum_eq_single i, if_pos rfl]
  · intro b hb hne; exact if_neg fun h => hne (slot_inj l hb hi h)
  · intro h; exact absurd hi h

theorem slotRows_none (π : Fin 2) {j : ℕ} (h : j ∉ l.bm.image l.slot) : slotRows l π j = 0 := by
  funext c u
  exact sum_eq_zero fun i hi => if_neg fun e => h (mem_image.2 ⟨i, hi, e⟩)

theorem sum_slots {M : Type} [AddCommMonoid M] {n s : ℕ} (hc : Count l n s) (π : Fin 2)
    (f : (ℕ → ℕ → ℤ) → ℕ → M) (h0 : ∀ j, f 0 j = 0) :
    ∑ j ∈ range (2 ^ n), f (slotRows l π j) j = ∑ i ∈ l.bm, f (keyRow l π i) (l.slot i) := by
  rw [← sum_subset (s₁ := l.bm.image l.slot) (fun j hj => ?_)
    (fun j _ hj => by rw [slotRows_none l π hj, h0]), sum_image (slot_inj l)]
  · exact sum_congr rfl fun i hi => by rw [slotRows_slot l π hi]
  · rw [image_slot, mem_Ico] at hj
    have := hc.1; have := hc.2
    exact mem_range.2 (by omega)

theorem batch_tv {F : Type} [CommRing F] {n s : ℕ} (hb : l.bm ⊆ range (2 ^ n)) (hc : Count l n s)
    (π : Fin 2) (V : ValsA F) :
    ∑ key ∈ range (2 ^ n), V.ehat n l key *
        ∑ c ∈ range 69, V.wc c * ∑ u ∈ range 256, (keyRow l π key c u : F) * V.r ^ u =
      ∑ v ∈ range 18, V.phi ^ v * tv n (slotRows l π) V.wR V.r V.xs v := by
  have e := sum_slots l hc π (fun R j => eqZ n V.xs j * ∑ c ∈ range 69, V.wc c * ev (R c) V.r)
    (fun j => by simp [ev])
  rw [← sum_subset hb fun k _ hk => by simp [ValsA.ehat, hk],
    sum_congr rfl fun k hk => by rw [ValsA.ehat, if_pos hk]]
  refine e.symm.trans ?_
  simp only [wc_sum, tv, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem modEq_iff (π : Fin 2) (a b : ℤ) : a ≡ b [ZMOD prime π] ↔ (a : F π) = b :=
  haveI := charF π
  (CharP.intCast_eq_intCast (F π) (prime π)).symm

theorem turn_keyRow (π : Fin 2) (i : ℕ) {o v : ℕ} (k : ℕ) (ho : 37 ≤ o) (hv : v < 11) :
    turn (keyRow l π i) o k v = turn (l.R π i) o k v := by
  funext u
  unfold turn keyRow
  split
  · rw [if_neg (by omega)]
  · rw [if_neg (show ¬ (π = 1 ∧ o + 16 + k - v < 37) by omega),
      if_neg (show ¬ (π = 1 ∧ o + 16 + k - v < 37) by omega)]

theorem digest_sum {n s : ℕ} (hc : Count l n s) (π : Fin 2) (T : ℕ → ℕ → BitVec 64) {o : ℕ}
    (ho : 37 ≤ o) (k u : ℕ) :
    ∑ j ∈ range (2 ^ n), ∑ v ∈ range 11,
      mulX 256 (turn (slotRows l π j) o k v) (digit (blk (T j)) v) u =
    ∑ j ∈ l.bm, ∑ v ∈ range 11,
      mulX 256 (turn (l.R π j) o k v) (digit (blk (T (l.slot j))) v) u := by
  rw [sum_slots l hc π (fun R j => ∑ v ∈ range 11,
    mulX 256 (turn R o k v) (digit (blk (T j)) v) u) fun j =>
      sum_eq_zero fun v _ => sum_eq_zero fun x _ => by
        have : turn 0 o k v x = 0 := by unfold turn; split_ifs <;> simp
        rw [this, zero_mul]]
  exact sum_congr rfl fun i _ => sum_congr rfl fun v hv => by
    rw [turn_keyRow l π i k ho (mem_range.1 hv)]

theorem qHalf_eq (π : Fin 2) : qHalf π = (prime π : ℤ) := by fin_cases π <;> rfl

theorem digest_iff {n s : ℕ} (hc : Count l n s) (T : ℕ → ℕ → BitVec 64) :
    l.DigestRows T ↔ ∀ π : Fin 2, ∀ k < 27, ∀ u < 256, (digestD n T (slotRows l π) k u : F π) = 0 := by
  constructor
  · intro h π k hk u hu
    have := h π π.2 u hu
    rw [qHalf_eq] at this
    unfold digestD
    split
    · rename_i h16
      rw [digest_sum l hc π T le_rfl, Int.cast_sub, sub_eq_zero, ← modEq_iff]
      exact this.1 k h16
    · rw [digest_sum l hc π T (by norm_num), Int.cast_sub, sub_eq_zero, ← modEq_iff]
      exact this.2 _ (by omega)
  · intro h π hπ u hu
    have hq := qHalf_eq ⟨π, hπ⟩
    simp only at hq
    rw [hq]
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h ⟨π, hπ⟩ k (by omega) u hu
      rwa [digestD, if_pos hk, digest_sum l hc _ T le_rfl, Int.cast_sub, sub_eq_zero, ← modEq_iff] at this
    · have := h ⟨π, hπ⟩ (16 + k) (by omega) u hu
      rwa [digestD, if_neg (by omega), Nat.add_sub_cancel_left, digest_sum l hc _ T (by norm_num),
        Int.cast_sub, sub_eq_zero, ← modEq_iff] at this

theorem ring_iff (R : ℕ → ℕ → ℤ) (L : ℕ → BitVec 64) :
    RingRows R L ↔ ∀ k < 7, ∀ u < 256, ringD L R 1 (inv32 0) k u = 0 := by
  have hz : ∀ m, zc L 1 m = fun n => Z L m n - 524091 := fun m => funext fun u => by
    unfold zc; ring
  have h32 := inv32_mul 0
  have key : RingRows R L ↔ (∃ w : ℕ → ℕ → ℤ, ∀ k < 6, ∀ u < 256,
      yv L k u ≡ 32 * w k u - 1 [ZMOD prime 0] ∧
      ∑ m ∈ range 5, mulX 256 (R (5 * k + m)) (zc L 1 m) u + mulX 256 (R (30 + k)) (cc L) u -
        w k u ≡ 0 [ZMOD prime 0]) ∧ ∀ u < 256, R 36 u - bits L 252 4 u ≡ 0 [ZMOD prime 0] := by
    simp only [hz]; rfl
  rw [key]
  simp only [modEq_iff]
  constructor
  · rintro ⟨⟨w, hw⟩, h6⟩ k hk u hu
    unfold ringD
    split
    · rename_i hk6
      obtain ⟨a, b⟩ := hw k hk6 u hu
      push_cast at a b ⊢
      rw [a]
      linear_combination b - (w k u : F 0) * h32
    · have := h6 u hu
      push_cast at this
      exact this
  · intro h
    refine ⟨⟨fun k u => (yv L k u + 1) * -(((prime 0 - 1) / 32 : ℕ) : ℤ), fun k hk u hu => ?_⟩,
      fun u hu => ?_⟩
    · have e : ((-(((prime 0 - 1) / 32 : ℕ) : ℤ) : ℤ) : F 0) = inv32 0 := by
        rw [Int.cast_neg, Int.cast_natCast]; rfl
      have := h k (by omega) u hu
      rw [ringD, if_pos hk] at this
      generalize -(((prime 0 - 1) / 32 : ℕ) : ℤ) = z at e ⊢
      push_cast at this ⊢
      rw [e]
      exact ⟨by linear_combination (-(yv L k u : F 0) - 1) * h32, this⟩
    · have := h 6 (by norm_num) u hu
      rw [ringD, if_neg (by norm_num)] at this
      push_cast
      exact this

theorem keyRow_zero (i : ℕ) : keyRow l 0 i = l.R 0 i := by
  funext c u; simp [keyRow]

section
variable {F : Type} [CommRing F]

noncomputable def polyOf (N : ℕ) (c : ℕ → F) : F[X] := ∑ k ∈ range (N + 1), C (c k) * X ^ k

theorem polyOf_deg (N : ℕ) (c : ℕ → F) : (polyOf N c).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun u hu => (natDegree_C_mul_X_pow_le _ _).trans
    (by have := mem_range.1 hu; omega)

theorem polyOf_eval (N : ℕ) (c : ℕ → F) (x : F) :
    (polyOf N c).eval x = ∑ k ∈ range (N + 1), x ^ k * c k := by
  rw [polyOf, eval_finsetSum]
  exact sum_congr rfl fun k _ => by rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]

theorem polyOf_ne {N k : ℕ} {c : ℕ → F} (hk : k ≤ N) (hc : c k ≠ 0) : polyOf N c ≠ 0 := fun h => by
  have := congrArg (fun P : F[X] => P.coeff k) h
  exact hc (by simpa [polyOf, finsetSum_coeff, coeff_C_mul, coeff_X_pow, hk] using this)

theorem eqZ_congr {n : ℕ} {p p' : ℕ → F} (h : ∀ k < n, p k = p' k) (j : ℕ) :
    eqZ n p j = eqZ n p' j := prod_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]

end

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] (β : Module.Basis (Fin 64) (ZMod 2) K)

noncomputable def tfOf (π : Fin 2) {n : ℕ} (d : Fin n → Fin 9 → K) : ℕ → F π :=
  fun k => if k < n then chalF β π (point (point d (n - k - 1))) else 0

theorem chance_table (π : Fin 2) {n i : ℕ} (hi : i < 2 ^ n) (t : ℕ → F π) (ht : t i ≠ 0) :
    Compressed.chance {d : Fin n → Fin 9 → K | ∑ j ∈ range (2 ^ n), eqZ n (tfOf β π d) j * t j = 0} ≤
      n * eps π := by
  let Y : ℕ → MvPolynomial (Fin n) (F π) := fun k =>
    if h : n - k - 1 < n then MvPolynomial.X ⟨n - k - 1, h⟩ else 0
  let Φ : MvPolynomial (Fin n) (F π) := ∑ j ∈ range (2 ^ n), eqZ n Y j * MvPolynomial.C (t j)
  have hev : ∀ (w : Fin n → F π) (p : ℕ → F π), (∀ k (h : n - k - 1 < n), k < n → w ⟨_, h⟩ = p k) →
      MvPolynomial.eval w Φ = ∑ j ∈ range (2 ^ n), eqZ n p j * t j := fun w p h => by
    simp only [Φ, map_sum, map_mul, MvPolynomial.eval_C, eqZ, map_prod]
    refine sum_congr rfl fun j _ => congrArg (· * t j) (prod_congr rfl fun k hk => ?_)
    have hk' := mem_range.1 hk
    have h1 : n - k - 1 < n := by omega
    split <;> simp [Y, h1, h k h1 hk']
  have h0 : Φ ≠ 0 := fun e => ht (by
    have := hev (fun x => mix n i 0 (n - x - 1)) (mix n i 0) fun k _ hk => by
      simp only; congr 1; omega
    rw [e, map_zero, sum_eqZ_mix hi] at this
    exact this.symm)
  have hY : ∀ k, (Y k).totalDegree ≤ 1 := fun k => by
    simp only [Y]; split <;> simp
  have hd : Φ.totalDegree ≤ n := by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
    refine (sum_le_sum (g := fun _ => 1) fun k _ => ?_).trans (by simp)
    split
    · exact hY k
    · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hY k))
  refine le_trans (chance_mono fun d hd' => ?_) (((mass_sound K β π).2 n Φ h0).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (eps_nonneg π)))
  show MvPolynomial.eval _ Φ = 0
  rw [hev _ (tfOf β π d) fun k h hk => by rw [tfOf, if_pos hk, point_of_lt _ h]]
  exact hd'

end Aggregate.Iop.Inner.FrontProof
