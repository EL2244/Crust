import GyreHelped.Engine.Proof.Bare.KernelFind
/-! # The moves of the pads

The difference between the two layers' messages sums to zero over the honest signers of a nonce, by the Lagrange identities
for the shares of the key on both sides, so a pad moved by it has the law of a pad, and the messages agree. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField dot sigma pubPart Share KeyShare Third packE packMask highOfPacked point weight padAt
  oracleAt lockOf NonceRec W realHost viewOf putAt padLaw fill putAt_self putAt_ne putAt_of_some lawW_pure lawW_bind
  lawW_sample lawW_map law_padAt law_oracleAt_put)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {ν : Type}

section Shift
variable (L : LockField) {N : ℕ} {T : ℕ} (a : Rho × Mat) (s : Pair) {C P : Finset (Fin N)} (K : Fin N → Fin L.ℓ → L.F)
  (key : Fin N → KeyShare L N) {r : NonceRec L N}

/-- A value placed at the least member of a nonempty set sums to itself. -/
theorem sum_least {Γ : Type} [AddCommMonoid Γ] {S : Finset (Fin N)} (hS : S.Nonempty) (v : Γ) :
    ∑ j ∈ S, (if S.min = (j : WithTop (Fin N)) then v else 0) = v := by
  have e (j : Fin N) : S.min = (j : WithTop (Fin N)) ↔ S.min' hS = j := by
    rw [← coe_min' hS]; exact WithTop.coe_inj
  simp only [e]
  rw [Finset.sum_ite_eq, if_pos (min'_mem S hS)]

theorem honest_nonempty (hCP : C ⊆ P) (hPT : P.card < T) {S : Finset (Fin N)} (hS : S.card = T) : (S \ C).Nonempty := by
  rw [sdiff_nonempty]
  intro h
  have := (card_le_card h).trans (card_le_card hCP)
  omega

theorem sum_barShares (hne : (r.S \ C).Nonempty) : ∑ j ∈ r.S \ C, barShares L C r j = ∑ j ∈ r.S \ C, r.share j :=
  sum_least hne _

/-- A weighted sum over the signers splits into the honest and the corrupt ones. -/
theorem sum_honest {M : Type} [AddCommGroup M] (S C : Finset (Fin N)) (f : Fin N → M) :
    ∑ j ∈ S \ C, f j = ∑ j ∈ S, f j - ∑ j ∈ S ∩ C, f j := by
  rw [eq_sub_iff_add_eq, ← sum_sdiff (inter_subset_left (s₁ := S) (s₂ := C)), sdiff_inter_self_left]

theorem shift1_off : ∀ j ∉ r.S \ C, shift1 L C r j = 0 := fun _ h => if_neg h
theorem shift2_off (c : Fin 256 → ℤ) : ∀ j ∉ r.S \ C, shift2 L a s C P K key r c j = 0 := fun _ h => if_neg h
theorem shift3_off (c : Fin 256 → ℤ) : ∀ j ∉ r.S \ C, shift3 L a s C P K key r c j = 0 := fun _ h => if_neg h

theorem shift1_sum (hne : (r.S \ C).Nonempty) : ∑ j ∈ r.S \ C, shift1 L C r j = 0 := by
  simp only [shift1]
  rw [sum_congr rfl fun j hj => if_pos hj, sum_sub_distrib]
  have := congrArg (fun x : Share L N => x.2.2.1) (sum_barShares L hne)
  simp only [Prod.snd_sum, Prod.fst_sum] at this
  rw [this, sub_self]

variable (hfit : Layer.KeysFit L T a s K key) (hbar : Layer.KeysFit L T a s K (keyOf L a.2 s P K))
  (hzero : ∀ c ∈ C, keyOf L a.2 s P K c = 0) (hT : r.S.card = T)
include hfit hbar hzero hT

/-- The honest signers' weighted shares of `s₁` in the signing layer, less those in the bare layer, are the corrupt ones'
with the sign changed. -/
theorem sum_key_fst : ∑ j ∈ r.S \ C, weight r.S j • ((key j).1 - (keyOf L a.2 s P K j).1) =
    -∑ j ∈ r.S ∩ C, weight r.S j • (key j).1 := by
  simp only [smul_sub, sum_sub_distrib, sum_honest, hfit.1 r.S hT, hbar.1 r.S hT]
  rw [sum_eq_zero (s := r.S ∩ C) (f := fun j => weight r.S j • (keyOf L a.2 s P K j).1) fun j hj => by
    rw [hzero j (mem_inter.1 hj).2, Prod.fst_zero, smul_zero]]
  abel

/-- The same for each `σᵢ`. -/
theorem sum_key_snd (i : Fin N) (k : Fin 256) :
    ∑ j ∈ r.S \ C, weight r.S j • ((key j).2 i k - (keyOf L a.2 s P K j).2 i k) =
      -∑ j ∈ r.S ∩ C, weight r.S j • (key j).2 i k := by
  simp only [smul_sub, sum_sub_distrib, sum_honest, hfit.2 r.S hT, hbar.2 r.S hT]
  rw [sum_eq_zero (s := r.S ∩ C) (f := fun j => weight r.S j • (keyOf L a.2 s P K j).2 i k) fun j hj => by
    rw [hzero j (mem_inter.1 hj).2]; simp]
  abel

theorem shift2_sum (hne : (r.S \ C).Nonempty) (c : Fin 256 → ℤ) : ∑ j ∈ r.S \ C, shift2 L a s C P K key r c j = 0 := by
  simp only [shift2]
  rw [sum_congr rfl fun j hj => if_pos hj, sum_add_distrib, sum_least hne]
  have h1 := congrArg (fun x : Share L N => x.1) (sum_barShares L hne)
  have h2 := congrArg (fun x : Share L N => x.2.1) (sum_barShares L hne)
  simp only [Prod.snd_sum, Prod.fst_sum] at h1 h2
  have hv : ∀ i ∈ r.S ∩ C, (viewOf C key i).getD 0 = key i := fun i hi => by simp [viewOf, (mem_inter.1 hi).2]
  have hk := sum_key_fst L a s K key hfit hbar hzero hT
  have ha : added2 a.2 C r.S (viewOf C key) c = (8 • scale c (∑ j ∈ r.S ∩ C, weight r.S j • (key j).1),
      16 • a.2.app (scale c (∑ j ∈ r.S ∩ C, weight r.S j • (key j).1))) := by
    unfold added2
    rw [sum_congr rfl fun i hi => by rw [hv i hi]]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, scale_sum, smul_sum]
    · simp only [Prod.snd_sum, scale_sum, app_sum, smul_sum]
  rw [ha]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sum, sum_add_distrib, sum_sub_distrib, h1, sub_self, zero_add, Prod.fst_zero]
    rw [← smul_sum, ← scale_sum, hk, scale_neg, smul_neg, neg_add_cancel]
  · simp only [Prod.snd_add, Prod.snd_sum, sum_add_distrib, sum_sub_distrib, h2, sub_self, zero_add, Prod.snd_zero]
    rw [← smul_sum, ← app_sum, ← scale_sum, hk, scale_neg, app_neg, smul_neg, neg_add_cancel]

theorem shift3_sum (hne : (r.S \ C).Nonempty) (c : Fin 256 → ℤ) : ∑ j ∈ r.S \ C, shift3 L a s C P K key r c j = 0 := by
  simp only [shift3]
  rw [sum_congr rfl fun j hj => if_pos hj, sum_add_distrib, sum_least hne]
  have h1 := congrArg (fun x : Share L N => x.2.2.2.1) (sum_barShares L hne)
  simp only [Prod.snd_sum, Prod.fst_sum] at h1
  have hv : ∀ i ∈ r.S ∩ C, (viewOf C key i).getD 0 = key i := fun i hi => by simp [viewOf, (mem_inter.1 hi).2]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [Prod.fst_add, Prod.fst_sum, sum_sub_distrib, h1, sub_self, add_zero, Prod.fst_zero]
  · have h2 := congrArg (fun x : Share L N => x.2.2.2.2 i) (sum_barShares L hne)
    simp only [Prod.snd_sum, Finset.sum_apply] at h2
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Prod.snd_zero, Pi.zero_apply, added3]
    by_cases hi : i ∈ r.S
    · simp only [if_pos hi, sum_add_distrib, sum_sub_distrib, h2, sub_self, zero_add]
      rw [sum_congr (s₁ := r.S ∩ C) rfl fun i' hi' => by rw [hv i' hi'], sum_comm (s := r.S \ C),
        sum_comm (s := r.S ∩ C), ← sum_add_distrib]
      refine sum_eq_zero fun k _ => ?_
      rw [← smul_sum, ← smul_sum, sum_key_snd L a s K key hfit hbar hzero hT, smul_neg, neg_add_cancel]
    · simp only [if_neg hi, sum_const_zero, add_zero]
end Shift

section Messages
variable (L : LockField) {N : ℕ} (a : Rho × Mat) (s : Pair) {C P : Finset (Fin N)} (K : Fin N → Fin L.ℓ → L.F)
  (key : Fin N → KeyShare L N) {r : NonceRec L N} {j : Fin N} (hj : j ∈ r.S \ C)
include hj

/-- Round 1: the bare layer's message under the moved pad is the signing layer's. -/
theorem msg1_eq (p : Fin N → Fin 308 → Fq) :
    (barShares L C r j).2.2.1 + (p + shift1 L C r) j = (r.share j).2.2.1 + p j := by
  rw [Pi.add_apply, shift1, if_pos hj]; abel

/-- Round 2: the bare layer's message under the moved pad is the signing layer's with what `toLayer` adds. -/
theorem msg2_eq (c : Fin 256 → ℤ) (p : Fin N → Vec 5 Fq × Vec 6 Fq) :
    ((barShares L C r j).1 + 8 • scale c (weight r.S j • (keyOf L a.2 s P K j).1),
      (barShares L C r j).2.1 + 16 • a.2.app (scale c (weight r.S j • (keyOf L a.2 s P K j).1))) +
        (p + shift2 L a s C P K key r c) j =
    (((r.share j).1 + 8 • scale c (weight r.S j • (key j).1),
      (r.share j).2.1 + 16 • a.2.app (scale c (weight r.S j • (key j).1))) + p j) +
      if (r.S \ C).min = (j : WithTop (Fin N)) then added2 a.2 C r.S (viewOf C key) c else 0 := by
  rw [Pi.add_apply, shift2, if_pos hj]
  simp only [smul_sub, scale_sub, app_sub]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add]; abel
  · simp only [Prod.snd_add]; abel

/-- Round 3: the same, since the seed and the value of `G` are shared. -/
theorem msg3_eq (c : Fin 256 → ℤ) (p : Fin N → Third L N) (m : Fin 640 → Fq) (g : L.F) (t : Vec 6 Fq)
    (v : Fin L.ℓ → L.F) :
    ((barShares L C r j).2.2.2.1 + m, lockOf L r.S j (barShares L C r j) (keyOf L a.2 s P K j) (K j) g c t v) +
        (p + shift3 L a s C P K key r c) j =
    ((r.share j).2.2.2.1 + m + (p j).1, lockOf L r.S j (r.share j) (key j) (K j) g c t v + (p j).2 +
      if (r.S \ C).min = (j : WithTop (Fin N)) then added3 C r.S (viewOf C key) c else 0) := by
  rw [Pi.add_apply, shift3, if_pos hj]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [Prod.fst_add]
    split <;> simp only [Prod.fst_zero, add_zero] <;> abel
  · simp only [Prod.snd_add, Pi.add_apply, lockOf]
    have e : (if (r.S \ C).min = (j : WithTop (Fin N)) then ((0 : Fin 640 → Fq), added3 C r.S (viewOf C key) c)
        else 0).2 i = (if (r.S \ C).min = (j : WithTop (Fin N)) then added3 C r.S (viewOf C key) c else 0) i := by
      split <;> rfl
    rw [e]
    by_cases hi : i ∈ r.S
    · simp only [if_pos hi, smul_sub, sum_sub_distrib]; abel
    · simp only [if_neg hi]; abel
end Messages
end GyreHelped.Engine.Bare
