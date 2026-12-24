import RobustTables.Proof.Sound.Steps
import RobustTables.Proof.After.Values

/-! # Progress: three facts on values -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)

theorem rowsZero : RowsZero := fun p X d ω r => by
  refine ⟨fun t dl ψ sym rows => ?_, fun j t π => After.row_zero d ω j t π r⟩
  let w : Sym2 p.Party → X.Both := Sym2.lift ⟨fun j l => if j < l then ψ j l else ψ l j, fun j l => by
    dsimp only
    rcases lt_trichotomy j l with h | rfl | h
    · rw [if_pos h, if_neg h.not_gt]
    · rfl
    · rw [if_neg h.not_gt, if_pos h]⟩
  have e : ∑ j ∈ d.view.list.signers, ∑ l ∈ d.view.list.signers.erase j, signed j l (ψ j l + r s(j, l)) = 0 := by
    rw [← SeedEngine.Proof.Pad.sum_signed d.view.list.signers fun e => w e + r e]
    refine sum_congr rfl fun j hj => sum_congr rfl fun l hl => congrArg (fun x => signed j l (x + r s(j, l))) ?_
    show _ = if j < l then ψ j l else ψ l j
    split_ifs
    exacts [rfl, sym j hj l (mem_of_mem_erase hl) (ne_of_mem_erase hl).symm]
  have := sum_eq_zero rows
  simp only [rowSum, sum_add_distrib] at this
  rw [After.below_sum, After.dot_sum, ← this, e, add_zero]

theorem fitsTrue : FitsTrue := fun p R _ π S H y y' sub big => by
  refine ⟨fun ⟨_, g', d', _, h'⟩ ⟨_, g, d, _, h⟩ e j hj => ?_, fun a v h e => ?_⟩
  · rw [← h j hj, ← h' j (mem_coe.2 (mem_univ _)), Interp.ext π.x H (π.apart_on H) g g' (by omega) (by omega)
      fun i hi => by rw [h i (sub hi), h' i (mem_coe.2 (mem_univ _)), e i hi]]
  · rw [← h.interpolate (Set.subset_univ (S : Set p.Party)) (big.trans_le (card_le_card sub))]
    exact sum_congr rfl fun j hj => by rw [e j hj]

namespace Lanes
variable {p : Profile} {X : Firm p} {ε : ℝ} {C' : Finset p.Party} (k m : Named X.R) (s₁ μ : Vec 5 Fq) (c : Chal)
variable (C') in
/-- The point of `j` of place `i` of the response, in the lane `s`. -/
def point (s : Fin (p.T - p.f)) (i : Fin (5 * 256)) (j : p.Party) : Fq :=
  X.R.ptsQ.fill (X.R.lanes.x s) C' (μ i) (m.μ · i) j + scale c (fun l => X.R.ptsQ.fill (X.R.lanes.x s) C' (s₁ l) (k.s₁ s · l) j) i
theorem shares_point (hR : X.R.Ok ε) (s i) :
    X.R.ptsQ.Shares (X.R.lanes.x s) Set.univ #C' (point C' k m s₁ μ c s i) (μ i + scale c s₁ i) := by
  have f (x y) := Points.shares_fill (hR.lanes s) Set.univ C' x y
  have h := (f (μ i) (m.μ · i)).add (Points.Shares.sum univ fun e : Fin 256 => fun _ =>
    (f (s₁ (finProdFinEquiv (i.divNat, e))) (k.s₁ s · (finProdFinEquiv (i.divNat, e)))).const_mul
      (if e ≤ i.modNat then (c (i.modNat - e) : Fq) else -(c (i.modNat - e) : Fq)))
  refine h.congr (fun j _ => ?_) ?_ <;> simp only [point, scale, ringMul]
/-- The lane of a place. -/
def lane (hR : X.R.Ok ε) (i : Fin (5 * 256)) : Fin (p.T - p.f) := ⟨i % (p.T - p.f), Nat.mod_lt _ (by have := hR.majority; omega)⟩
theorem sum_lane {A : Type} [AddCommMonoid A] (hR : X.R.Ok ε) (i : Fin (5 * 256)) (f : Fin (p.T - p.f) → A) :
    ∑ s with s.val = i.val % (p.T - p.f), f s = f (lane hR i) :=
  sum_eq_single_of_mem (lane hR i) (by simp [lane]) fun s hs ne => (ne (Fin.ext (mem_filter.1 hs).2)).elim
theorem places_eq (hR : X.R.Ok ε) (j i) : places C' k m s₁ μ c j i = point C' k m s₁ μ c (lane hR i) i j :=
  sum_lane hR i fun s => point C' k m s₁ μ c s i j
theorem response_eq (j t) : response C' k m s₁ μ c j t = ∑ s, X.R.lanes.weight (X.R.ptsQ.x j) univ s *
    ∑ i with i.val / (p.T - p.f) = t.val ∧ i.val % (p.T - p.f) = s.val, point C' k m s₁ μ c s i j := rfl
theorem places_at_zero (hR : X.R.Ok ε) (i) : ∃ v, X.R.ptsQ.Shares 0 Set.univ #C' (places C' k m s₁ μ c · i) v := by
  obtain ⟨g, h1, -, h3⟩ := shares_point (C' := C') k m s₁ μ c hR (lane hR i) i
  exact ⟨_, g, h1, rfl, fun j hj => (h3 j hj).trans (places_eq k m s₁ μ c hR j i).symm⟩

theorem decode_response (hR : X.R.Ok ε) (hf : #C' = p.f) {S : Finset p.Party} (hS : #S = p.T) :
    Clerk.decode (R := X.R) ∅ S (response C' k m s₁ μ c) = μ + scale c s₁ := funext fun i => by
  have maj := hR.majority
  let s₀ := lane hR i
  let a := X.R.lanes.x s₀
  rw [Clerk.decode, sum_lane hR, sdiff_empty]
  have one (s : Fin (p.T - p.f)) :
      X.R.ptsQ.Shares a Set.univ (p.T - p.f - 1) (fun j => X.R.lanes.weight (X.R.ptsQ.x j) univ s) (if s = s₀ then 1 else 0) := by
    refine ⟨Interp.zeros X.R.lanes.x (X.R.lanes.x s) (univ.erase s), (Interp.natDegree_zeros _ _ _).trans (by simp), ?_,
      fun j _ => by rw [Interp.eval_zeros]; unfold Points.weight; congr!⟩
    have := X.R.lanes.weight_point (mem_univ s) (mem_univ s₀)
    rw [Interp.eval_zeros]; unfold Points.weight at this; convert this
  have all (l : Fin (p.T - p.f)) : ∃ v, X.R.ptsQ.Shares a Set.univ #C' (fun j => ∑ n with n.val / (p.T - p.f) = i.val / (p.T - p.f) ∧ n.val % (p.T - p.f) = l.val,
      point C' k m s₁ μ c l n j) v ∧ (l = s₀ → v = μ i + scale c s₁ i) := by
    obtain ⟨q, h1, h2, h3⟩ := Points.Shares.sum (univ.filter fun n : Fin (5 * 256) =>
      n.val / (p.T - p.f) = i.val / (p.T - p.f) ∧ n.val % (p.T - p.f) = l.val) fun n _ => shares_point (C' := C') k m s₁ μ c hR l n
    refine ⟨_, ⟨q, h1, rfl, h3⟩, fun e => ?_⟩
    subst e
    rw [h2, sum_eq_single_of_mem i (by simp [s₀, lane]) fun n hn ne => (ne (Fin.ext ?_)).elim]
    rw [← Nat.div_add_mod n (p.T - p.f), (mem_filter.1 hn).2.1, (mem_filter.1 hn).2.2]; exact Nat.div_add_mod ..
  choose v hv using all
  refine ((Points.Shares.sum univ fun l _ => (one l).mul (hv l).1).interpolate (Set.subset_univ _) (by omega)).trans ?_
  simp [(hv s₀).2 rfl]

/-- A sum over the places of a lane, bundle by bundle. -/
theorem sum_bundles (χ : Vec 5 X.F) (s : Fin (p.T - p.f)) (f : Fin (5 * 256) → X.F) :
    ∑ t, χ t * ∑ i : Fin (5 * 256) with i.val / (p.T - p.f) = t.val ∧ i.val % (p.T - p.f) = s.val, f i =
      ∑ i : Fin (5 * 256) with i.val % (p.T - p.f) = s.val, χ ⟨i.val / (p.T - p.f), (Nat.div_le_self _ _).trans_lt i.2⟩ * f i := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (⟨i.val / (p.T - p.f), (Nat.div_le_self _ _).trans_lt i.2⟩ : Fin (5 * 256)) (fun t _ ne => if_neg fun h => ne (Fin.ext h.1.symm))
    fun h => (h (mem_univ _)).elim]
  simp only [true_and]
end Lanes
open Lanes

theorem decodes : Decodes := fun p X ε C' k m s₁ μ c ok hf => by
  have hR := ok.rings
  refine ⟨fun S hS => decode_response k m s₁ μ c hR hf hS, fun t => ?_, fun S hS => funext fun t => ?_, fun χ => ⟨fun s => ?_, fun j => ?_⟩⟩
  · obtain ⟨v, h⟩ := places_at_zero (C' := C') k m s₁ μ c hR t
    exact ⟨v, hf ▸ h.of_univ _⟩
  · rw [sum_lane hR, valueAt]
    simp only [places_eq k m s₁ μ c hR]
    exact (shares_point (C' := C') k m s₁ μ c hR _ t).interpolate (Set.subset_univ _) (by omega)
  · choose v hv using places_at_zero (C' := C') k m s₁ μ c hR
    have e (i) : X.ptsF.Shares 0 Set.univ #C' (fun j => X.emb (places C' k m s₁ μ c j i)) (X.emb (v i)) :=
      Points.Shares.map_add X.emb.toAddMonoidHom (fun j z => map_mul X.emb _ z) (fun z => by simp) (hv i)
    exact ⟨_, hf ▸ (Points.Shares.sum _ fun i _ => (e i).const_mul _).of_univ _⟩
  · simp only [response_eq, map_sum, map_mul]
    rw [sum_congr rfl fun t _ => mul_sum univ _ (χ t), sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_congr rfl fun t _ => mul_left_comm (χ t) _ _, ← mul_sum, sum_bundles, laneSums]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    rw [places_eq k m s₁ μ c hR, show lane hR i = s from Fin.ext (mem_filter.1 hi).2]

end RobustTables.Sound
