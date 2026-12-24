import MoulinMajority.Adaptive.Proof.WrapKitsReal
import MoulinMajority.Adaptive.Proof.WrapKitsLate
/-! # The payoffs of the two games -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {C : Finset (Party G)} {z : Stand G} {h : Held G} {o : Win}

theorem filter_place {α : Type} (p : α → Bool) : ∀ (l : List α) (n : ℕ), (∀ y ∈ l[n]?, p y = true) → (l.filter p)[(l.take n).countP p]? = l[n]?
  | [], n, _ => by simp
  | a :: l, 0, e => by simp [e a rfl]
  | a :: l, n + 1, e => by
    have := filter_place p l n e
    by_cases ha : p a = true <;> simp [ha, this]
theorem Far.place (far : Far C z.s z.opened h) (e : z.fallen = C) (cnt : z.Counts o) :
    h.s.stored[(z.s.stored.take o.place).countP (·.1 ∉ C)]? = z.s.stored[o.place]? := by
  rw [far.stored]
  exact filter_place _ _ _ fun y hy => decide_eq_true (e ▸ cnt.2 y hy)
theorem counts_congr {w : World G} (e : w.runs.map (fun a => (a.party, a.transcript.task)) = z.w.runs.map fun a => (a.party, a.transcript.task)) :
    Stand.Counts { z with w := w } o ↔ z.Counts o := by
  refine and_congr (and_congr (forall_congr' fun t => ?_) Iff.rfl) Iff.rfl
  have := congrArg (List.countP fun y : Party G × Task G => leads z.fallen y.2 y.1 ∧ y.2.cap.1 = t.cap.1) e
  rw [List.countP_map, List.countP_map] at this
  exact this ▸ Iff.rfl
theorem bind_true_le {α : Type} {p : X α} {f f' : α → X Bool} (e : ∀ a, fixed g (f a) true ≤ fixed g (f' a) true) :
    fixed g (p >>= f) true ≤ fixed g (p >>= f') true := by
  rw [fixed_bind, fixed_bind, PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (e a) _
theorem ite_le {p q : Prop} {_ : Decidable p} {_ : Decidable q} (e : p → q) : (if p then 1 else 0 : ℝ≥0∞) ≤ if q then 1 else 0 := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (e hp)]
  · rw [if_neg hp]; exact zero_le
theorem Far.wins (far : Far C z.s z.opened h) (e : z.fallen = C) (cnt : z.Counts o) : letI := Bad.of C
    fixed g (adversaryWins true o z.s) true ≤ fixed g (adversaryWins true (moved C z.s o) h.s) true := by
  letI := Bad.of C
  have pl := far.place e cnt
  cases o with
  | forged no m σ =>
    simp only [adversaryWins, moved, pl]
    simp only [Win.place]
    rcases z.s.stored[no]? with _ | y
    · exact le_rfl
    refine bind_true_le fun A => bind_true_le fun ok => bind_true_le fun mu => ?_
    simp only [fixed_pure, PMF.pure_apply]
    refine ite_le fun h1 => (decide_eq_true ?_).symm
    have h1 := of_decide_eq_true h1.symm
    refine ⟨h1.1, fun x hx hk sg => h1.2 x (far.sessions hx) hk fun j hj => ?_⟩
    obtain ⟨τ, hτ, e⟩ := sg j hj
    exact ⟨τ, List.mem_of_mem_filter (far.tags ▸ hτ), e⟩
  | _ => simp only [adversaryWins, moved, pl]; exact le_rfl
theorem Far.last (far : Far C z.s z.opened h) (e : z.fallen = C) (cnt : z.Counts o) :
    @Sim.last (Bad.of C) G (moved C z.s o) h.s = @Sim.last (Bad.of C) G o z.s := by
  have pl := far.place e cnt
  cases o <;> simp only [Sim.last, moved, pl] <;> rfl
theorem Far.unsplit (far : Far C z.s z.opened h) (e : ¬ @State.Split (Bad.of C) G z.s) : ¬ @State.Split (Bad.of C) G h.s := by
  letI := Bad.of C
  rintro ⟨of, hof⟩
  refine e ⟨of, fun ⟨v, hv⟩ => hof ⟨v, fun x hx hk => ?_⟩⟩
  obtain ⟨c, c0, hc⟩ := hv x (List.mem_of_mem_filter (far.stored ▸ hx)) hk
  exact ⟨c, c0, fun j hj y hy => hc j hj y (List.mem_of_mem_filter (far.stored ▸ hy))⟩
theorem far_range : ¬ InRange (fun _ => 16, 0) := fun h => by
  have := (Finset.le_sup (f := fun i : Fin (5 * 256) => (16 : ℤ).natAbs) (mem_univ 0)).trans h.1
  omega
theorem free_junk [Bad] (y : (freeOn G g).σ) : freePay g junk y = 0 := by
  unfold freePay
  split_ifs
  · rfl
  refine (avg_pure ..).trans ?_
  simp only [verdict, pure_bind, fixed_pure, Bool.false_or, PMF.pure_apply]
  refine if_neg fun e => ?_
  obtain ⟨x, hx, k, -, l, -, f⟩ := of_decide_eq_true e.symm
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hx)
  exact far_range f.1
theorem realPay_counts (e : realPay g o z ≠ 0) : z.Counts o := by
  by_contra hn
  refine e ?_
  simp only [realPay, Stand.wins, if_neg hn, fixed_pure, PMF.pure_apply]
  exact if_neg nofun
end MoulinMajority.Adaptive.Wrap
