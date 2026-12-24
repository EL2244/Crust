import MoulinHelped.Adaptive.Proof.CheckGood
import MoulinHelped.Adaptive.Proof.CheckTopB
/-! # From the flag to the events -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}

/-- The bound for one session and one set. -/
def Rare : Prop := ∀ (G : Setup) (α : Type) (g : Oracles) (A : Prog (Act G) Act.Reply α) (k i : ℕ), G.Fit →
  Stop.reach (Host g) (fun z => EvAt z k i) A Stand.init ≤ .ofReal (2 ^ (-329.2 : ℝ))
/-- All parties that have not fallen run a task of a kind whose cap is 0. -/
def Over (z : Stand G) : Prop := ∃ t : Task G, t.Ok ∧ t.cap.2 = 0 ∧ ∀ j ∈ t.parties \ z.fallen, ∃ a ∈ z.w.runs, a.party = j ∧ a.transcript.task = t
theorem host_over (hz : z.Tidy) (h : Over z) : ∀ y ∈ (Host g x z).support, Over y.2 := by
  let _ := Bad.of z.fallen
  obtain ⟨t, ht, hc, h⟩ := h
  refine Sure.fixed (p := fun y : x.Reply × Stand G => Over y.2) ?_ g
  cases x with
  | move x =>
    refine (z.move_steps _ _ _ x).mono fun y s => ⟨t, ht, hc, fun j hj => ?_⟩
    rw [show y.2.fallen = z.fallen from congrArg List.toFinset s.1] at hj
    obtain ⟨a, ha, e1, e2⟩ := h j hj
    obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
    obtain ⟨b, hb, e3, e4, -⟩ := (hz.grows s).runs c a hc
    exact ⟨b, List.mem_of_getElem? hb, e3.trans e1, e4.trans e2⟩
  | fall j =>
    refine .pure ?_
    split_ifs with may
    swap
    · exact ⟨t, ht, hc, h⟩
    refine ⟨t, ht, hc, fun i hi => ?_⟩
    rw [Stand.fallen_without, mem_sdiff, mem_insert, not_or] at hi
    obtain ⟨a, ha, e1, e2⟩ := h i (mem_sdiff.2 ⟨hi.1, hi.2.2⟩)
    exact ⟨z.leave j a, List.mem_map_of_mem (f := z.leave j) ha, e1, e2⟩
theorem over_capped (fit : G.Fit) (hz : z.Sane) (h : Over z) : ¬ z.Capped := by
  let _ := Bad.of z.fallen
  obtain ⟨t, ht, hc, h⟩ := h
  intro cap
  obtain ⟨j, hj⟩ := min_of_nonempty (honest_holder (hz.toTidy.ok fit) ht)
  obtain ⟨a, ha, e1, e2⟩ := h j (by simpa only [corrupt_of] using sdiff_subset_sdiff (Task.holders_subset _) subset_rfl (mem_of_min hj))
  have := cap.last.1 t
  rw [hc, Nat.le_zero, List.countP_eq_zero] at this
  exact this a ha (decide_eq_true (by rw [e1, e2]; exact ⟨hj, rfl⟩))
/-- A move that sets the flag starts from an event, or breaks a cap. -/
theorem spoils_event (fit : G.Fit) (h : Good z) : ∀ y ∈ (Host g x z).support, z.Spoils y.2 →
    (∃ k ∈ range G.maxRuns, ∃ i ∈ range G.sets, EvAt z k i) ∨ Over y.2 := by
  intro y hy ⟨hl, J, hJ, b, hb, sb, rb, bad⟩
  have hy' := host_sane fit h.1 y hy
  obtain ⟨c, r, p, a, κ, I, o, u, rfl, tk, hn, hc, hf, hu, htab, hr⟩ := Top.commit_form y hy hl
  have eF : y.2.fallen = z.fallen := congrArg List.toFinset hf
  have hG := h.1.toTidy.ok fit
  have ty := hy'.tidy
  rw [eF] at bad ty
  let _ := Bad.of z.fallen
  rw [hc, List.getLast?_concat] at hJ
  obtain rfl : (I, o) = J := Option.some.inj hJ
  have lt := (List.getElem?_eq_some_iff.1 tk.1).1
  have eb : b = { heard a r (z.names c p) u with result := some κ } := by
    rw [hr] at hb
    refine (List.mem_or_eq_of_mem_set hb).resolve_left fun m => ?_
    exact Stop.lookup_ne_none' ((h.1.tidy.passed.2 I).2 ⟨b, m, sb, rb⟩) hn
  have kept : b.result = some κ := by rw [eb]
  have dg : b.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩ := by rw [eb]; rfl
  obtain ⟨c', -, fb⟩ := Fallen.fine_of_mem ty hb
  have long := Fallen.kept_long hG fb kept
  rw [dg] at long bad
  simp only [List.length_cons] at long
  have ne : a.transcript.past ≠ [] := List.ne_nil_of_length_pos (by omega)
  have sa : a.transcript.sid = some I := (Stop.rid_append [r] ne).symm.trans tk.2.1
  have task : I.1 = a.transcript.task := Stop.task_of_rid sa
  have ht := tame_of h.1
  obtain ⟨⟨ok, seat⟩, sess, -⟩ := ht c a tk.1
  have hT := (sess I sa).2
  have plain : a.transcript.task.receivers = ∅ := by
    by_contra q
    refine bad ⟨fun _ e => absurd e q, fun e => absurd ?_ q⟩
    exact Task.new_packed e
  by_cases cap : I.1.cap.2 = 0
  · refine .inr ⟨a.transcript.task, ok, task ▸ cap, fun j hj => ?_⟩
    obtain ⟨m, M⟩ := ty.locked hG hb kept (j := j) (Later.honest_old (by rw [dg, corrupt_of, ← eF]; exact hj))
    obtain ⟨mm, pm, -⟩ := mate_spec M.mate
    exact ⟨m, mm, pm, M.task.trans (by rw [dg])⟩
  left
  rw [plain, union_empty] at seat
  have sub : I.1.parties ⊆ G.members I.1.committee := task ▸ ok.1
  have bears : G.Bears (G.members I.1.committee ∩ z.fallen) := h.1.bears.mono inter_subset_right
  obtain ⟨i, hi, pk⟩ := Top.pick_all (C := G.members I.1.committee ∩ z.fallen) ⟨_, sub (task ▸ seat)⟩ inter_subset_left (h.1.bears _)
  obtain ⟨k, hk, rid⟩ := Top.table_no h.1 hT
  let S : Spot G := ⟨I, G.members I.1.committee ∩ z.fallen⟩
  have hS : S.Ok := ⟨fit.ok bears, task ▸ ok, task ▸ plain, Nat.pos_of_ne_zero cap⟩
  have crew {j} (hj : j ∈ I.1.parties) : j ∈ S.crew ↔ j ∉ z.fallen := by
    simp only [S, Spot.crew, mem_sdiff, mem_inter, hj, sub hj, true_and]
  have live : Live S z := ⟨disjoint_left.2 fun j hj q => (crew (mem_sdiff.1 q).1).1 q hj, hn⟩
  have ha : a.party ∈ S.crew := (crew (task ▸ seat)).2 fun q => by
    obtain ⟨a', e, tk', -⟩ := hears_inr.1 tk.2.2
    cases tk.1.symm.trans e
    obtain ⟨k', -, -, wt, -⟩ := take_inr.1 tk'
    rw [h.1.idle a (List.mem_of_getElem? tk.1) (by rw [corrupt_of]; exact q)] at wt
    cases wt
  have hv := h.2 S hS live
  obtain ⟨a', p', T, -, e', H⟩ := view_on hS ht live hv hT ha tk
  have F := (H 0 inner_zero).1
  rw [World.bump_zero] at F
  obtain ⟨v, hv4, hit⟩ := feeds_hit hS F hv rfl fun sound => bad (by
    rw [e'] at sound
    refine Top.sound_congr (B' := Bad.of S.C) plain (fun j hj => ?_) (fun j hj hC => ?_) sound
    · rw [corrupt_of, corrupt_of]
      exact ⟨fun q => mem_inter.2 ⟨sub (task ▸ hj), q⟩, fun q => (mem_inter.1 q).2⟩
    rw [corrupt_of] at hC
    rw [Top.view_holds ht live tk.2.1 ((crew (task ▸ hj)).2 hC)]
    have nd : ¬ Draws a := fun d => by have := d.1; omega
    have same := Stop.holds_set z.w c a b tk.1 (by rw [eb]; rfl) (by rw [sb, sa]) (by
      rw [eb]; exact if_neg (by omega)) (by
      rw [eb]
      show a.transcript.task.receives _ _ _ = _
      by_cases hk : a.transcript.task.slots = 0
      · rw [Task.hands_plain hk, if_neg (by omega)]
      · exact Packed.Halt.hands_late hk (by have := long.2.2 hk; omega) _ _) (by rw [eb]; exact hu nd)
      ⟨a.transcript.task, r :: a.transcript.past⟩ j
    rw [← same]
    have own : y.2.w.own = z.w.own := funext fun m => by simp only [World.own, htab hT]
    simp only [World.holds, World.peerRun, hr, own, eb]
    rfl)
  exact ⟨k, mem_range.2 hk, i, mem_range.2 hi, I, rid, v, hv4, by rw [pk]; exact ⟨hS, live, hit⟩⟩
theorem flag_le {α : Type} (fit : G.Fit) (A : Prog (Act G) Act.Reply α) : ∀ (z : Stand G) (b : Bool), Good z → (b = true → Over z) →
    Hop.val (flagged (realHost g)) (fun _ z => if z.2 = true ∧ z.1.1.Capped then 1 else 0) A ((z, ()), b) ≤
      Stop.reach (Host g) (fun z => ∃ k ∈ range G.maxRuns, ∃ i ∈ range G.sets, EvAt z k i) A z := by
  induction A with
  | ret a =>
    intro z b hz hb
    rw [Hop.val_ret, if_neg fun q => over_capped fit hz.1 (hb q.1) q.2]
    exact zero_le
  | draw p k ih => intro z b hz hb; rw [Hop.val_draw]; exact Moulin.Base.mean_mono _ fun a _ => ih a z b hz hb
  | ask x k ih =>
    intro z b hz hb
    by_cases e : ∃ k ∈ range G.maxRuns, ∃ i ∈ range G.sets, EvAt z k i
    · rw [Stop.reach_of _ z e]
      exact Hop.val_le_falls (fun _ => 1) (fun _ _ => by split_ifs <;> simp) (fun _ _ => (Moulin.Base.mean_const _ 1).le) _ _
    rw [Hop.val_ask]
    simp only [Stop.reach, if_neg e, flagged, realHost, PMF.map_comp, Hop.avg_map]
    refine Moulin.Base.mean_mono _ fun y hy => ih y.1 y.2 _ (host_good fit hz y hy).1 fun q => ?_
    rcases Bool.or_eq_true_iff.1 q with q | q
    · exact host_over hz.1.toTidy (hb q) y hy
    · exact (spoils_event fit hz y hy (of_decide_eq_true q)).resolve_left e
theorem checks_of (rare : Rare) : Checks := by
  intro G α g A fit
  refine (flag_le fit A .init false (good_init fit) nofun).trans ((Stop.reach_sum (range G.maxRuns)
    (fun k (z : Stand G) => ∃ i ∈ range G.sets, EvAt z k i) A _).trans ?_)
  refine (sum_le_card_nsmul _ _ ((G.sets : ℝ≥0∞) * .ofReal (2 ^ (-329.2 : ℝ))) fun k _ => ?_).trans_eq (by rw [card_range, nsmul_eq_mul, mul_assoc])
  refine (Stop.reach_sum (range G.sets) (fun i (z : Stand G) => EvAt z k i) A _).trans ?_
  exact (sum_le_card_nsmul _ _ _ fun i _ => rare G α g A k i fit).trans_eq (by rw [card_range, nsmul_eq_mul])
end MoulinHelped.Adaptive.Chk
