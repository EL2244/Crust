import ExactSeeds.Robust.Proof.ProgressSureTrace
import ExactSeeds.Robust.Proof.ProgressSureIdeal
import ExactSeeds.Robust.Proof.ProgressSureAudit
import ExactSeeds.Robust.Proof.StepReplyTest
import ExactSeeds.Robust.Proof.Luck
import ExactSeeds.Robust.Proof.TopJoin
/-! Progress: off bad steps of the second middle game the trace is sure. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open scoped ENNReal

variable {X : Setup} {μ : X.G.Streams} {L : Trace X} {s : X.LeftSt} {t : X.RightSt}
theorem note_started (L : Trace X) (q y) : L.started ⊆ (L.note q y).started := by
  unfold Trace.note
  split <;> first | exact List.Subset.refl _ | exact List.subset_cons_self ..
theorem note_passed {q y a} (h : a ∈ (L.note q y).passed) :
    a ∈ L.passed ∨ ∃ i n e root list, q = .reply i true n e root list ∧ y = .plain .done ∧ a ∈ (L.opened i).getD n [] := by
  unfold Trace.note at h
  split at h
  all_goals first | exact .inl h | exact (List.mem_append.1 h).symm.imp_right fun h => ⟨_, _, _, _, _, rfl, rfl, h⟩
/-- The attempt belongs to a batch that went on and to a started request, and it is turned down. -/
def Down (L : Trace X) (st : X.St) (a : Name) : Prop := Live st a ∧ ∃ r ∈ L.started, a ∈ r.attempts ∧ Turned X r.msg (st.values.nonce a)
theorem Down.mono {L' : Trace X} {st st' : X.St} {a} (h : Down L st a) (s : L.started ⊆ L'.started) (k : Lasts st st') : Down L' st' a :=
  let ⟨l, r, hr, m, d⟩ := h; ⟨(k a l).1, r, s hr, m, (k a l).2 ▸ d⟩
/-- The invariant of the trace and of two states. -/
structure Tight (μ : X.G.Streams) (L : Trace X) (s : X.LeftSt) (t : X.RightSt) : Prop where
  inv : Inv μ none s t
  ideal : Ideal t.2.1.1
  told : Told L s.1.1
  passed : ∀ a ∈ L.passed, Down L t.2.1.1 a

variable (k₁ : size X.s.1 ≤ 4) (k₂ : size X.s.2 ≤ 4)
include k₁ k₂
/-- A party passes the list of an audit only on attempts that are turned down. -/
theorem Tight.pass (h : Tight μ L s t) {i n e root list r} (hr : r ∈ (X.mid μ (.inr (.reply i true n e root list)) s).support)
    (d : r.1 = .plain .done) : ∀ a ∈ (L.opened i).getD n [], Down L t.2.1.1 a := by
  obtain ⟨⟨m, s⟩, B, T⟩ := s
  obtain ⟨⟨m', x⟩, ⟨st', W⟩, T'⟩ := t
  have I := h.inv
  obtain rfl : m' = m := I.mem
  obtain rfl : T' = T := I.table
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have shut {y : X.Party} {b} (hz : z ∈ (lawWith X.leftHost (closes (X.boxed μ) m' i true n y) b).support) : False :=
    (lawWith_leaves h.told.closes _ z hz).1.2 _ d
  rcases run : (m'.tasks true i)[n]? with _ | _ | u
  · simp only [leftFront, front, run] at hz
    rw [mem_lawWith_pure.1 hz] at d
    cases d
  · simp only [leftFront, front, run] at hz
    rw [mem_lawWith_pure.1 hz] at d
    cases d
  have kn := h.told.tasks true i n u run
  simp only [leftFront, front, run] at hz
  by_cases q : u.Reveals X.t
  swap
  · rw [if_neg q] at hz
    exact ((lawWith_leaves (h.told.takes kn _ _) _ z hz).1.2 _ d).elim
  rw [if_pos q] at hz
  obtain ⟨w, hw, hz⟩ := mem_lawWith_seq.1 hz
  rcases list with _ | E
  · obtain rfl := mem_lawWith_pure.1 hw
    rw [if_pos (by simp)] at hz
    exact (shut hz).elim
  obtain ⟨-, -, ok, s₁, x₁, T₁, rfl, -, -, I₁, c⟩ := Taking.coupled_pick (Taking.both_test I run q E) hw
  by_cases ok' : ok = some True
  swap
  · rw [if_pos ok'] at hz
    exact (shut hz).elim
  obtain ⟨-, -, ld, -⟩ := I₁.order.tasks true i n u run nofun
  rcases e : u.task with _ | l
  · rw [e] at kn
    cases kn.1
  rw [e] at kn
  intro a ha
  rw [List.getD_eq_getElem?_getD, kn.2.2] at ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  obtain ⟨b₁, b₂, b₃⟩ := audit_turned k₁ k₂ I₁.order I₁.tied h.ideal ld (Sched.key_inr.2 e) q (c ok') y hy
  exact ⟨b₁, y.req, kn.2.1 y hy, b₂, b₃⟩
/-- One step that is not bad keeps the invariant. -/
theorem Tight.step (step : Proof.Steps) (h : Tight μ L s t) {x r} (hr : r ∈ (X.mid μ x s).support) (n : ¬ X.Breaks μ x s r) {L' : Trace X}
    (told : Told L' r.2.1.1) (sub : L.started ⊆ L'.started) (new : ∀ a ∈ L'.passed, Down L t.2.1.1 a) : ∃ t', Tight μ L' r.2 t' := by
  obtain ⟨r', hr', e⟩ := Taking.coupled_pick (step X μ x s t h.inv) hr
  obtain ⟨i, l⟩ := h.ideal.shown k₁ k₂ μ x r' hr'
  exact ⟨r'.2, (e.resolve_left n).2, i, told, fun a ha => (new a ha).mono sub l⟩
/-- Off the flag the invariant holds at the end of each run. -/
theorem tight_run (step : Proof.Steps) {α : Type} (B : Planner X α) :
    ∀ r ∈ (lawWith (X.midFlag μ) (traced X B) (False, X.leftStart)).support, ¬ r.2.1 → ∃ t, Tight μ r.1.2 r.2.2 t := by
  refine lawWith_serve_inv (Inv := fun L (s : Prop × X.LeftSt) => ¬ s.1 → ∃ t, Tight μ L s.2 t) (fun x L s h r hr n => ?_) B
    fun _ => ⟨_, Luck.inv_start, .start, .start, nofun⟩
  rcases x with (z | q) | p
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
    rw [lawWith_call] at hw
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    obtain ⟨t, k⟩ := h (not_or.1 n).1
    refine k.step k₁ k₂ step hv (not_or.1 n).2 ?_ (List.Subset.refl _) k.passed
    obtain ⟨z', hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    rcases z with z | z
    · exact z.elim
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hz
      exact k.told
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
    rw [lawWith_call] at hw
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    obtain ⟨t, k⟩ := h (not_or.1 n).1
    refine k.step k₁ k₂ step hv (not_or.1 n).2 ?_ (note_started ..) fun a ha => ?_
    · obtain ⟨z', hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
      exact lawWith_leaves (k.told.front q) _ z' hz
    · obtain ha | ⟨i, n, e, root, list, rfl, d, ha⟩ := note_passed ha
      exacts [k.passed a ha, k.pass k₁ k₂ hv d a ha]
  · obtain rfl := mem_lawWith_pure.1 hr
    obtain ⟨t, k⟩ := h n
    exact ⟨t, k.inv, k.ideal, k.told.more (List.Subset.refl _) rfl, k.passed⟩
omit k₁ k₂ in
theorem Tight.sure (h : Tight μ L s t) : ¬ s.2.1.foul ∧ L.Sure s.1.2.1.1.given s.1.2.1.1.values := by
  rw [h.inv.tied.same]
  exact ⟨h.inv.tied.fair.1, h.ideal.given, fun a ha => (h.passed a ha).2⟩
theorem sure_le (acc : HopAccounts) (box : HopBox) (step : Proof.Steps) (E : Rho → Mat) {α : Type} (B : Planner X α) (n : Counts)
    (hn : n.Bound (W := .plain X.H E) (traced X B)) :
    mean ((World.plain X.H E).env.law (X.G.onPoints X.ρ _ X.cap X.a X.s (traced X B))) (fun y => ind (¬ y.1.2.Sure y.2.2.1 y.2.2.2)) ≤
      .ofReal (X.G.bound n) := by
  let F (y : Ends X.ρ (α × Trace X)) : ℝ≥0∞ := ind (¬ y.1.2.Sure y.2.2.1 y.2.2.2)
  have hF (y) : F y ≤ 1 := ind_le_one _
  have mid (μ) : mean (lawWith (X.mid μ) (traced X B) X.leftStart) (fun r =>
      if r.2.2.1.foul then 1 else F (r.1, r.2.1.2.1.1.signed, r.2.1.2.1.1.given, r.2.1.2.1.1.values)) ≤
      3 * (((11 + 2 * X.G.most) * n.calls + n.offers : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card X.G.Dg + n.calls * .ofReal X.G.perCall := by
    refine le_trans ?_ (breaks_rare step X E μ _ (traced X B) n hn)
    rw [← midFlag_forget X μ (traced X B) (False, X.leftStart), mean_map]
    refine mean_mono _ fun r hr => ?_
    by_cases c : r.2.1
    · rw [ind_pos c]
      split_ifs
      exacts [le_rfl, hF _]
    · obtain ⟨t, k⟩ := tight_run k₁ k₂ step B r hr c
      rw [if_neg k.sure.1]
      exact (ind_neg (not_not.2 k.sure.2)).le.trans zero_le
  rw [ofReal_bound X.G n]
  have one := box X E _ (traced X B) n hn F hF
  rw [tallies_bound X.G n] at one
  refine ((acc X E _ (traced X B) n hn F hF).trans (add_le_add (one.trans (add_le_add (mean_le _ fun μ _ => mid μ) le_rfl)) le_rfl)).trans ?_
  have sq := squares_le ((11 + 2 * X.G.most) * n.calls + n.offers) (tries (Γ := X.Γ) n + n.steps + (X.Γ.N + 1) * (n.tops + n.lists) + n.roots)
    (n.summaries + n.accounts + n.answers) (Fintype.card X.G.Dg)
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (add_le_add sq le_rfl) le_rfl) le_rfl)
  ring
end ExactSeeds.Robust.Proof.Progress
