import Freshet.Dealing.Proof.RealLazy.Steps
import Freshet.Dealing.Proof.DealLaw
/-! # An honest dealer's scores go through their values at 0 and at the corrupt parties

At each repeat, the scores of the test at degree `f` lie on the polynomial whose value at 0 is the mask's value at 0 plus
the weighted sum of the dealt values at 0, and the packed scores on the packed polynomial whose slots are the mask's slots
plus the weighted sum of the lots' slots. So each party's scores are interpolated from these values and the corrupt
parties' scores. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- Values at all parties of one polynomial of degree `f` with the value `v` at 0. -/
def PolyAt (v : Fq) (y : Party G → Fq) : Prop := ∃ coef : Fin G.f → Fq, ∀ j, y j = poly v coef j
/-- Values at all parties of one packed polynomial with the slots `sl`. -/
def PackedAt (sl : Fin G.ν → Fq) (y : Party G → Fq) : Prop := ∃ ex : Fin G.f → Fq, ∀ j, y j = packedAt (sl, ex) j

theorem PolyAt.add {v v' : Fq} {y y' : Party G → Fq} (h : PolyAt v y) (h' : PolyAt v' y') :
    PolyAt (v + v') fun j => y j + y' j := by
  obtain ⟨c, hc⟩ := h; obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', fun j => ?_⟩
  dsimp only; rw [hc, hc']; unfold poly
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]; ring
theorem PolyAt.mul {v : Fq} {y : Party G → Fq} (a : Fq) (h : PolyAt v y) : PolyAt (a * v) fun j => a * y j := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun k => a * c k, fun j => ?_⟩
  dsimp only; rw [hc]; unfold poly
  simp only [smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_; ring
theorem PolyAt.zero : PolyAt 0 (fun _ : Party G => (0 : Fq)) := ⟨0, fun j => by unfold poly; simp⟩
theorem PolyAt.sum {ι : Type} (s : Finset ι) (v : ι → Fq) (y : ι → Party G → Fq) (h : ∀ i ∈ s, PolyAt (v i) (y i)) :
    PolyAt (∑ i ∈ s, v i) fun j => ∑ i ∈ s, y i j := by
  induction s using Finset.induction_on with
  | empty => simpa using PolyAt.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem PolyAt.through (hG : G.Valid) {v : Fq} {y : Party G → Fq} (h : PolyAt v y) (j : Party G) :
    throughC v (fun c : G.C => y c.1) j = y j := by
  obtain ⟨c, hc⟩ := h
  simp only [hc]; exact poly_throughC hG v c j

theorem PackedAt.add {v v' : Fin G.ν → Fq} {y y' : Party G → Fq} (h : PackedAt v y) (h' : PackedAt v' y') :
    PackedAt (fun u => v u + v' u) fun j => y j + y' j := by
  obtain ⟨m, hm⟩ := h; obtain ⟨m', hm'⟩ := h'
  refine ⟨m + m', fun j => ?_⟩
  dsimp only; rw [hm, hm']; unfold packedAt
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
theorem PackedAt.mul {v : Fin G.ν → Fq} {y : Party G → Fq} (a : Fq) (h : PackedAt v y) :
    PackedAt (fun u => a * v u) fun j => a * y j := by
  obtain ⟨m, hm⟩ := h
  refine ⟨fun k => a * m k, fun j => ?_⟩
  dsimp only; rw [hm]; unfold packedAt
  simp only [mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring
theorem PackedAt.zero : PackedAt (fun _ => 0) (fun _ : Party G => (0 : Fq)) := ⟨0, fun j => by unfold packedAt; simp⟩
theorem PackedAt.sum {ι : Type} (s : Finset ι) (v : ι → Fin G.ν → Fq) (y : ι → Party G → Fq)
    (h : ∀ i ∈ s, PackedAt (v i) (y i)) : PackedAt (fun u => ∑ i ∈ s, v i u) fun j => ∑ i ∈ s, y i j := by
  induction s using Finset.induction_on with
  | empty => simpa using PackedAt.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem PackedAt.through (hG : G.Valid) {v : Fin G.ν → Fq} {y : Party G → Fq} (h : PackedAt v y) (j : Party G) :
    packedThroughC v (fun c : G.C => y c.1) j = y j := by
  obtain ⟨m, hm⟩ := h
  simp only [hm]; exact packedAt_through hG (v, m) j

/-- The values at 0 of what a dealer shares at degree `f`: seeds `σ`, openings of key lots, master `m` and rows `r0`. -/
def zeroHold (σ : Lot G → Op) (m : Op) (r0 : Fin G.V → Fin 4 → G.F) (y : Lot G → G.Bits × Op) : Holding G :=
  ⟨σ, fun a => if a.val < G.ks then (y a).2 else 0, m, r0, 0, []⟩
/-- The weighted sums of the values at 0, and of the lots' slots, at each repeat. -/
def shift (σ : Lot G → Op) (m : Op) (r0 : Fin G.V → Fin 4 → G.F) (y : Lot G → G.Bits × Op) (w : Weights G) :
    (Fin G.reps → Fq) × (Fin G.repsE → Fin G.ν → Fq) :=
  (fun r => ∑ x, (w.f r).1 x * ∑ k, (w.f r).2 k * (zeroHold σ m r0 y).low x k,
    fun r u => ∑ a, (w.e r).1 a * ∑ idx, (w.e r).2 idx *
      Views.slotVal (St := G.views) (modq (G.shape a (y a).1).1) idx.divNat u idx.modNat)

theorem polyAt_degF (c : Coins G) (y : Lot G → G.Bits × Op) (x) (k : Fin 17) :
    PolyAt ((zeroHold (fun a => (c.seed a).1) c.master.1 (fun v k => c.rows v k 0) y).degF x k)
      fun j => (fullHold c y j).degF x k := by
  rcases x with (⟨a, b⟩ | ⟨⟩) | ⟨v, kk⟩
  · cases b
    · exact ⟨fun i => (c.seed a).2 i k, fun j => poly_apply _ _ _ _⟩
    · by_cases ha : a.val < G.ks
      · refine ⟨fun i => c.opCoef a i k, fun j => ?_⟩
        simp only [Holding.degF, fullHold, zeroHold, if_pos ha]; exact poly_apply _ _ _ _
      · refine ⟨0, fun j => ?_⟩
        simp only [Holding.degF, fullHold, zeroHold, if_neg ha]; unfold poly; simp
  · exact ⟨fun i => c.master.2 i k, fun j => poly_apply _ _ _ _⟩
  · by_cases hk : k.val < 9
    · refine ⟨fun i => G.coords (c.rows v kk i.succ) ⟨k.val, hk⟩, fun j => ?_⟩
      simp only [Holding.degF, fullHold, zeroHold, dif_pos hk]
      exact coords_evalRow _ _ _
    · refine ⟨0, fun j => ?_⟩
      simp only [Holding.degF, dif_neg hk]; unfold poly; simp

theorem polyAt_low (c : Coins G) (y : Lot G → G.Bits × Op) (x : Fin G.chunks) (k : Fin 128) :
    PolyAt ((zeroHold (fun a => (c.seed a).1) c.master.1 (fun v k => c.rows v k 0) y).low x k)
      fun j => (fullHold c y j).low x k := by
  unfold Holding.low
  cases G.lay x k with
  | none => exact ⟨0, fun j => by unfold poly; simp⟩
  | some z => exact polyAt_degF c y z.1 z.2

/-- **The scores of an honest dealer**, at any party, from the corrupt parties' scores and the shifted masks. -/
theorem scores_through (hG : G.Valid) (c : Coins G) (y : Lot G → G.Bits × Op) (w : Weights G) (j : Party G) :
    let s := shift (fun a => (c.seed a).1) c.master.1 (fun v k => c.rows v k 0) y w
    (fullHold c y j).scores w (c.maskAt j) =
      (fun r => throughC ((c.maskF r).1 + s.1 r) (fun i : G.C => ((fullHold c y i).scores w (c.maskAt i)).1 r) j,
        fun r => packedThroughC (fun u => (c.maskE r).1 u + s.2 r u)
          (fun i : G.C => ((fullHold c y i).scores w (c.maskAt i)).2 r) j) := by
  intro s
  refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
  · have : PolyAt ((c.maskF r).1 + s.1 r) fun j => ((fullHold c y j).scores w (c.maskAt j)).1 r :=
      PolyAt.add ⟨(c.maskF r).2, fun _ => rfl⟩ (PolyAt.sum _ _ _ fun x _ => PolyAt.mul _
        (PolyAt.sum _ _ _ fun k _ => PolyAt.mul _ (polyAt_low c y x k)))
    exact (this.through hG j).symm
  · have : PackedAt (fun u => (c.maskE r).1 u + s.2 r u) fun j => ((fullHold c y j).scores w (c.maskAt j)).2 r :=
      PackedAt.add ⟨(c.maskE r).2, fun _ => rfl⟩ (PackedAt.sum _ _ _ fun a _ => PackedAt.mul _
        (PackedAt.sum _ _ _ fun idx _ => PackedAt.mul _ ⟨fun k => c.extra a k idx, fun _ => rfl⟩))
    exact (this.through hG j).symm
end Freshet.Dealing.RealLazy
