import NunatakCores.Wire.Statement
import SeedEngine.Proof.SharingTools
/-! # The terms split into a named part and a part that sums to the value -/
noncomputable section
namespace NunatakCores.Wire
open Classical Finset Function Common Common.KeyOnly SeedEngine
variable {p : Profile} {Γ : Parties} {R : Rings Γ} {C' : Finset Γ.Party} {ε : ℝ}

section Points
variable {H Λ : Type} [CommRing Λ] (π : Points H Λ) (a : Λ) (B : Finset H)
theorem fill_zero (v : Λ) (j : H) : π.fill a B v 0 j = v * π.phi a B (π.x j) := by simp [Points.fill]
theorem fill_split (v w : Λ) (y : H → Λ) (j : H) : π.fill a B (v + w) y j = v * π.phi a B (π.x j) + π.fill a B w y j := by
  simp only [Points.fill]; ring
variable {π a B} in
/-- The factors of the value in the weighted points of the honest senders sum to 1. -/
theorem sum_factors [DecidableEq H] (h : π.Slot a) {S C : Finset H} (hC : C ⊆ B) (hS : #B < #S) :
    ∑ j ∈ S \ C, π.weight a S j * π.phi a B (π.x j) = 1 := by
  have := (Points.shares_fill h Set.univ B 1 0).interpolate (Set.subset_univ _) hS
  simp only [fill_zero, one_mul] at this
  rw [← this]
  refine sum_subset sdiff_subset fun j hj hj' => ?_
  rw [π.phi_mem a (hC (by simpa [hj] using hj')), mul_zero]
end Points
theorem scale_mul_add {n : ℕ} (c : Chal) (v w : Vec n Fq) (a : Fq) : scale c (fun i => v i * a + w i) = a • scale c v + scale c w := by
  funext i; simp only [scale, ringMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
theorem scale_mul {n : ℕ} (c : Chal) (v : Vec n Fq) (a : Fq) : scale c (fun i => v i * a) = a • scale c v := by
  funext i; simp only [scale, ringMul, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring
theorem scale_basis {S : Type} [CommRing S] {n : ℕ} (c : Chal) (s : Vec n S) (i) : ∑ k, (c k : S) * scale (Pi.single k 1) s i = scale c s i := by
  simp only [scale, ringMul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [← mul_assoc, ← sum_mul]
  congr 1
  split_ifs <;> simp [Pi.single_apply]

theorem term_split (c : Γ.Crew) (j : Γ.Party) (N : Named R) (s k W) (x : Draw p) (l : Label p) :
    term C' c j N (shared s k N.theta W x) l = term C' c j {} (shared s k 0 W x) l + term C' c j N { zeta := -N.theta } l := by
  have pt {n : ℕ} (v : Vec n Fq) (y : Fin (n * 256) → Γ.Party → Fq) : (fun i => R.res.fill R.atRes C' (v i) (y i) j) =
      fun i => v i * R.res.phi R.atRes C' (R.res.x j) + R.res.fill R.atRes C' 0 (y i) j := funext fun i => by rw [← fill_split, add_zero]
  cases l with
  | top =>
    funext e
    simp only [term, shared, Pi.add_apply, Pi.zero_apply, fill_zero, ← map_add, ← mul_add, ← fill_split, add_zero]
  | block a b v =>
    funext i
    simp only [term, shared, Pi.add_apply, Pi.zero_apply, fill_zero, onSlot, pt x.xi' N.core, pt (modq s.2) N.s₂, scale_mul_add, scale_mul]
    split_ifs
    · simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
    · simp
  | nonce a v =>
    refine Prod.ext (funext fun i => ?_) (funext fun t => ?_)
    · simp only [term, shared, Prod.fst_add, Pi.add_apply, Pi.zero_apply, fill_zero, pt x.items.1.xi N.nonce, pt (modq s.1) N.s₁,
        scale_mul_add, scale_mul, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [term, shared, Prod.snd_add, Pi.add_apply, Pi.zero_apply]
      split_ifs
      · have z₁ : (fun _ : Γ.Party => (0 : Tag R).1) = 0 := rfl
        have z₂ : (fun _ : Γ.Party => (0 : Tag R).2) = 0 := rfl
        have σ (n) (v : R.F) : R.low.fill R.atLow C' v (N.sigma t n) j = v * R.low.phi R.atLow C' (R.low.x j) +
          R.low.fill R.atLow C' 0 (N.sigma t n) j := by rw [← fill_split, add_zero]
        simp only [z₁, z₂, fill_zero, sub_eq_add_neg, Prod.fst_add, Prod.snd_add, fill_split, Prod.mk_add_mk, neg_zero, add_zero, Pi.neg_apply]
        rw [sum_congr rfl fun n _ => congrArg _ (σ n _)]
        simp only [mul_add, sum_add_distrib]
        congr 1; ring
      · simp
  | release =>
    funext i
    simp only [term, shared, Pi.add_apply, Pi.zero_apply]
    split_ifs <;> simp

/-- The true values under the challenge `c`, in the form that the tags read. -/
def trueValues (s : Pair) (W : Bits) (x : Draw p) (c : Chal) : Tagged := (W, x.xi' - (16 : Fq) • scale c (modq s.2), x.resp s c)
/-- The sum of all terms under a label, less their named parts. -/
def total (c : Γ.Crew) (s : Pair) (k : Γ.Party → R.Keys) (W : Bits) (x : Draw p) : (l : Label p) → l.Msg R
  | .top .. => W
  | .block _ b v => onSlot b (trueValues s W x v.chal).2.1
  | .nonce _ v => ((trueValues s W x v.chal).2.2, fun t => if t ∈ Γ.signers c then R.tag (k t) (trueValues s W x v.chal) else 0)
  | .release .. => fun i => (x.release i : ZMod R.modulus)
theorem tag_shift (k : R.Keys) (s : Pair) (W : Bits) (x : Draw p) (c : Chal) :
    (R.tag k (W, x.xi', x.items.1.xi)).1 + ∑ n, c n * (R.tag k (0, (-16 : Fq) • scale (Pi.single n 1) (modq s.2),
      (8 : Fq) • scale (Pi.single n 1) (modq s.1))).1 = (R.tag k (trueValues s W x c)).1 := by
  have one {n : ℕ} (w : Vec n R.F) (a : Fq) (v : Vec n Fq) : ∑ e, (c e : R.F) * ∑ i, w i * R.upLow ((a • scale (Pi.single e 1) v) i) =
      ∑ i, w i * R.upLow ((a • scale c v) i) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← scale_basis c v i, mul_sum, map_sum, map_mul, map_intCast]
    exact sum_congr rfl fun _ _ => by ring
  simp only [Rings.tag, mul_add, sum_add_distrib, one, trueValues, Draw.resp, Pi.sub_apply, Pi.add_apply, map_add, map_sub, mul_sub,
    sum_sub_distrib, neg_smul, Pi.neg_apply, map_neg, mul_neg, sum_neg_distrib]
  ring
theorem sum_terms (ok : Γ.Ok) (rings : R.Ok ε) (hC : Γ.C ⊆ C') (hf : #C' = Γ.f) (c : Γ.Crew) (s k W) (x : Draw p) (l : Label p) :
    ∑ j ∈ Γ.honest c, term C' c j {} (shared s k 0 W x) l = total (R := R) c s k W x l := by
  have hS : #C' < #(Γ.signers c) := by rw [hf, ok.size.2 c]; exact ok.size.1
  have one {Λ : Type} [CommRing Λ] {π : Points Γ.Party Λ} {a : Λ} (h : π.Slot a) (v : Λ) :
      ∑ j ∈ Γ.honest c, π.weight a (Γ.signers c) j * (v * π.phi a C' (π.x j)) = v := by
    simp only [mul_left_comm _ v, ← mul_sum, Parties.honest, sum_factors h hC hS, mul_one]
  cases l with
  | top =>
    funext e
    simp only [term, shared, total, Finset.sum_apply, Pi.zero_apply, fill_zero, ← map_sum, one (rings.slots.1 _), rings.back]
  | block a b v =>
    funext i
    simp only [term, shared, total, trueValues, Finset.sum_apply, Pi.zero_apply, fill_zero, onSlot, scale_mul]
    split_ifs
    · refine Eq.trans (sum_congr rfl fun j _ => ?_) (one rings.slots.2.1 _)
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    · simp
  | nonce a v =>
    refine Prod.ext (funext fun i => ?_) (funext fun t => ?_)
    · simp only [term, shared, total, trueValues, Draw.resp, Prod.fst_sum, Finset.sum_apply, Pi.zero_apply, fill_zero, scale_mul]
      refine Eq.trans (sum_congr rfl fun j _ => ?_) (one rings.slots.2.1 _)
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    · simp only [term, shared, total, Prod.snd_sum, Finset.sum_apply, Pi.zero_apply]
      split_ifs
      · have z₁ : (fun _ : Γ.Party => (0 : Tag R).1) = 0 := rfl
        have z₂ : (fun _ : Γ.Party => (0 : Tag R).2) = 0 := rfl
        refine Prod.ext ?_ ?_
        · simp only [z₁, fill_zero, Prod.fst_sum, sub_zero, ← tag_shift]
          refine Eq.trans (sum_congr rfl fun j _ => ?_) (one rings.slots.2.2.1 _)
          simp only [add_mul, sum_mul, mul_assoc]
        · simp only [z₂, fill_zero, Prod.snd_sum, sub_zero]
          exact one rings.slots.2.2.2 _
      · simp
  | release =>
    funext i
    simp only [term, shared, total, Finset.sum_apply, Pi.zero_apply]
    rw [sum_eq_single_of_mem _ (ok.hidden c) fun j _ h => by simp [h], if_pos rfl]

theorem bitsOf_injective (J : Vec 6 ℕ) : Injective (bitsOf p J) := fun w w' h => funext fun i =>
  sub_left_injective (b := ((J i / 2 ^ (p.r - 4) : ℕ) : ZMod 16)) ((by decide : Injective fun (v : ZMod 16) (e : Fin 4) => ((v.val / 2 ^ e.val : ℕ) : ZMod 2))
    (funext fun e => congrFun h (i, e)))
end NunatakCores.Wire
