import MoulinHelped.Adaptive.Proof.WrapKitsReal
import MoulinHelped.Adaptive.Proof.WrapKitsLate
import MoulinHelped.Adaptive.Proof.WrapBothPlan
/-! # The payoffs of the two games -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C : Finset (Party G)} {z : Stand G} {h : Held G} {o : Win}

theorem Far.place (far : Far K C z.s z.links z.opened h) (e : z.fallen = C) (cnt : z.Counts o) :
    h.s.stored[(z.s.stored.take o.place).countP (·.1 ∉ C)]? = z.s.stored[o.place]? := by
  rw [far.stored]
  exact filter_place _ _ _ fun y hy => decide_eq_true (e ▸ cnt.2 y hy)
theorem bind_true_le {α : Type} {p : X α} {f f' : α → X Bool} (e : ∀ a, fixed g (f a) true ≤ fixed g (f' a) true) :
    fixed g (p >>= f) true ≤ fixed g (p >>= f') true := by
  rw [fixed_bind, fixed_bind, PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (e a) _
theorem ite_le {p q : Prop} {_ : Decidable p} {_ : Decidable q} (e : p → q) : (if p then 1 else 0 : ℝ≥0∞) ≤ if q then 1 else 0 := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (e hp)]
  · rw [if_neg hp]; exact zero_le
theorem Far.wins (far : Far K C z.s z.links z.opened h) (e : z.fallen = C) (cnt : z.Counts o) : letI := Bad.of C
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
    refine (sg j hj).imp (fun ⟨τ, hτ, e⟩ => ⟨τ, List.mem_of_mem_filter (far.tags ▸ hτ), e⟩) fun e => ?_
    exact (marks_cut C far.fast.marks (by simpa using (mem_sdiff.1 hj).2) _).1 e
  | _ => simp only [adversaryWins, moved, pl]; exact le_rfl
theorem Far.last (far : Far K C z.s z.links z.opened h) (e : z.fallen = C) (cnt : z.Counts o) :
    @Sim.last (Bad.of C) G (moved C z.s o) h.s = @Sim.last (Bad.of C) G o z.s := by
  have pl := far.place e cnt
  cases o <;> simp only [Sim.last, moved, pl] <;> rfl
theorem Far.unsplit (far : Far K C z.s z.links z.opened h) (e : ¬ @State.Torn (Bad.of C) G (z.s.outside C)) : ¬ @State.Torn (Bad.of C) G h.s := by
  simpa only [State.SplitShares, State.Anchored, State.SharesAgree, far.runs, far.stored, State.outside] using e
theorem Far.unguessed (far : Far K C z.s z.links z.opened h) (e : ¬ @State.Guessed G (Bad.of C) (z.s.outside C)) :
    ¬ @State.Guessed G (Bad.of C) h.s := mt (@State.guessed_runs G (Bad.of C) (z.s.outside C) h.s far.runs far.stored).1 e
theorem Far.unlied (far : Far K C z.s z.links z.opened h) (e : @State.Lied G g (Bad.of C) h.s) : @State.Lied G g (Bad.of C) z.s := by
  let _ := Bad.of C
  obtain ⟨a, ha, hC, S, key, k, ht, r, hr, d, hd, hp, hm, hn, y, hy, e⟩ := e
  refine ⟨a, List.mem_of_mem_filter (far.runs ▸ ha), hC, S, key, k, ht, r, hr, d, hd, hp, fun n hn =>
    (marks_cut C far.fast.marks (by simpa using hC) _).1 (hm n hn),
    mt (marks_cut C far.fast.marks (by simpa using hC) _).2 hn, y, hy, ?_⟩
  rw [secretOf_congr (v := z.s.sharesOf a.own.1) fun j hj => shares_cut C far.runs _ (by simpa using hj)] at e
  obtain ⟨n, hn, e⟩ := e
  refine ⟨n, hn, ?_⟩
  generalize y.1.step = x at e ⊢
  cases x with
  | release v =>
    refine ⟨e.1, e.2.1, e.2.2.imp_right fun ⟨e0, y', hy', c, hc, b, hb, e⟩ => ⟨e0, y', hy', c, hc, b, ?_, e⟩⟩
    exact List.mem_of_mem_filter (far.runs ▸ hb)
  | _ => exact e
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
end MoulinHelped.Adaptive.Wrap
