import MoulinHelped.Adaptive.Proof.PlainView
/-! # The move keeps the sums of the openings -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {D : Finset (Party G)} {j : Party G} {X : Scene G} (h : Due D j X)

include h in
/-- The old polynomial less the new one has degree f, and is 0 at 0 and on D. -/
theorem bend (v : Vals) : ∃ c : ℕ → Vals, curve X.d.task.f c 0 = 0 ∧ (∀ i ∈ G.members X.d.task.committee ∩ D, curve X.d.task.f c (G.point i) = 0) ∧
    ∀ i, curve X.d.task.f c (G.point i) = (zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i) • v := by
  obtain ⟨c, e⟩ := ((@zAt_deg (Bad.of D) G h.okD X.d.task.committee).sub (@zAt_deg (Bad.of (insert j D)) G h.okE X.d.task.committee)).map
    (LinearMap.toSpanSingleton Twin Vals v)
  have at' (i : Party G) : curve X.d.task.f c (G.point i) = (zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i) • v :=
    (e _).symm
  refine ⟨c, (e 0).symm.trans (by simp [zAt_zero]), fun i hi => ?_, at'⟩
  have z (E : Finset (Party G)) (hE : @Setup.Ok (Bad.of E) G) (s : D ⊆ E) : zeroOn E X.d.task.committee i = 0 := letI := Bad.of E
    Z_corrupt hE (mem_inter.2 ⟨(mem_inter.1 hi).1, by rw [corrupt_of]; exact s (mem_inter.1 hi).2⟩)
  rw [at', z D h.okD subset_rfl, z _ h.okE (subset_insert _ _), sub_self, zero_smul]
theorem curve_add (f : ℕ) (c c' : ℕ → Vals) (e : ℕ) : curve f (c + c') e = curve f c e + curve f c' e := by
  simp [curve, sum_add_distrib]
variable (hk : X.d.task.slots = 0)
include h hk in
theorem terms_kept {T : Table G} {e : Party G → Fin 64 → Pair} (hs : letI := Bad.of D; X.Sound (T, e)) (δ : Bool → Vals) (y : Course) (m k : ℕ) :
    let s := X.d.task.dealers.toFinset
    ∑ i ∈ s \ D, (weightIn s i).1 * y.term X.P m (X.P.vals X.d.task i (view D X.crew (T + shift D j X.d δ) i)) k =
      ∑ i ∈ s \ D, (weightIn s i).1 * y.term X.P m (X.P.vals X.d.task i (view D X.crew T i)) k := by
  intro s
  let := Bad.of D
  have hn := h.plan.2
  choose c hc using (hs.1 hk hn).1
  choose a a0 aD ha using fun b => bend h (cut (X.P.count X.d.task b) (δ b))
  have sub : s ⊆ G.members X.d.task.committee := (dealers_subset _).trans (old_subset (h.task hk))
  have seat {i} (hi : i ∈ s) (b) : i ∈ X.d.task.dealtTo b := (dealer_mem_seats (h.task hk) (List.mem_toFinset.1 hi) b).2 (.inr hn)
  have lies (b) (i) (hi : i ∈ s \ D) : X.P.points X.d.task i (view D X.crew T i) b = curve X.d.task.f (c b) (G.point i) := by
    have m := mem_sdiff.1 hi
    have hC : i ∉ G.corrupt := by rw [corrupt_of]; exact m.2
    rw [← hc b i (seat m.1 b) hC, Scene.points, Scene.points_eq (Scene.seats_honest hn (seat m.1 b) hC)]
  have all (U : Table G) (c : Bool → ℕ → Vals) (hc : ∀ b, ∀ i ∈ s \ D, X.P.points X.d.task i (view D X.crew U i) b = curve X.d.task.f (c b) (G.point i)) :
      ∑ i ∈ s ∩ D, (weight G.point s i 0).1 * y.term X.P m (fun b n => (curve X.d.task.f (c b) (G.point i) n).1) k +
      ∑ i ∈ s \ D, (weightIn s i).1 * y.term X.P m (X.P.vals X.d.task i (view D X.crew U i)) k =
        y.term X.P m (fun b n => (curve X.d.task.f (c b) 0 n).1) k := by
    have e := y.term_sum X.P ((point_injOn h.okD _).mono (coe_subset.2 sub)) (fun i _ => (point_le h.okD i).2) (f := X.d.task.f)
      (by rw [List.toFinset_card_of_nodup (dealers_nodup _)]; exact dealers_ge h.okD (h.task hk) h.plan.2) c m k
    simp only [curve_zero]
    rw [← e, ← sum_inter_add_sum_sdiff s D]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    rw [weightIn, if_pos (mem_sdiff.1 hi).1]
    congr 2; funext b n; exact congrArg (fun v : Vals => (v n).1) (hc b i hi)
  have e1 := all T c lies
  have e2 := all (T + shift D j X.d δ) (c + a) fun b i hi => by
    rw [(shift_moves h hk T δ b (mem_sdiff.1 hi).2).2 (seat (mem_sdiff.1 hi).1 b), lies b i hi, Pi.add_apply, curve_add, ha]
  simp only [Pi.add_apply c a, curve_add, a0, add_zero] at e2
  rw [sum_congr rfl fun i hi => by
    simp only [aD _ i (mem_inter.2 ⟨sub (mem_inter.1 hi).1, (mem_inter.1 hi).2⟩), add_zero]; rfl] at e2
  exact add_left_cancel (e2.trans e1.symm)
end MoulinHelped.Adaptive.Patch
