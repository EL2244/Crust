-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.FrontMove`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Grow
import MoulinMajority.Adaptive.Static.Proof.Simulation.FrontBase
import MoulinMajority.Adaptive.Static.Proof.Simulation.FrontParts
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {w w' : World G} {tk : Task G → Party G → Bool} {x : Move G}

def World.Sets (w w' : World G) (c : ℕ) (a b : PrepRun G) : Prop :=
  w.runs[c]? = some a ∧ w'.runs = w.runs.set c b ∧ b.party = a.party ∧ b.transcript.task = a.transcript.task
def MoveOutcome.Shaped (w : World G) (tk : Task G → Party G → Bool) : MoveOutcome x → Prop
  | said _ w' => w'.committed = w.committed ∧ (w'.runs = w.runs ∨ (∃ b, w'.runs = w.runs ++ [b] ∧ tk b.transcript.task b.party ∧ b.result = none) ∨
      ∃ c a b, w.Sets w' c a b ∧ b.result = a.result)
  | pass w' b κ _ => w'.committed = w.committed ∧ ∃ c a, w.Sets w' c a b ∧ a.wait.isSome ∧ b.result = some κ ∧ b.transcript.past ≠ []
  | late .. => True
theorem draw_keeps {d : Transcript G} {w₁ : World G} (h : w₁ ∈ (w.draw d).support) : w₁.runs = w.runs ∧ w₁.committed = w.committed := by
  unfold World.draw at h
  cases hd : d.sid with
  | none => rw [hd] at h; obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact ⟨rfl, rfl⟩
  | some I =>
    rw [hd] at h
    dsimp only at h
    split_ifs at h
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact ⟨rfl, rfl⟩
    · obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact ⟨rfl, rfl⟩
theorem hears_wait {c r p a k} (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inr k)) : a.wait.isSome := by
  rcases e : a.wait with _ | k'
  · simp [World.hears, ha, Run.take, e] at h
  · rfl
theorem ahead_shaped {y : MoveOutcome x} (h : y ∈ (w.ahead tk x).support) : y.Shaped w tk := by
  cases x with
  | online z => obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; trivial
  | look => obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact ⟨rfl, .inl rfl⟩
  | start j t =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    split_ifs with hs
    · exact ⟨rfl, .inr (.inl ⟨_, rfl, hs.2.2.2.1, rfl⟩)⟩
    · exact ⟨rfl, .inl rfl⟩
  | abort c =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    cases hc : w.runs[c]? with
    | none => exact ⟨rfl, .inl rfl⟩
    | some a => exact ⟨rfl, .inr (.inr ⟨c, a, _, ⟨hc, rfl, rfl, rfl⟩, rfl⟩)⟩
  | reply c r p =>
    simp only [World.ahead] at h
    split at h
    · rename_i a k ha hk
      have land (w₁ : World G) (e : w₁.runs = w.runs ∧ w₁.committed = w.committed) (v) :
          (w₁.land c r p (heard a r p v) k).Shaped w tk := by
        cases k with
        | send s k => exact ⟨e.2, .inr (.inr ⟨c, a, { heard a r p v with wait := some k, log := (s, s.body (w₁.own (heard a r p v))) :: a.log },
            ⟨ha, by rw [← e.1]; rfl, rfl, rfl⟩, rfl⟩)⟩
        | done κ => exact ⟨e.2, c, a, ⟨ha, by rw [← e.1], rfl, rfl⟩, hears_wait ha hk, rfl, List.cons_ne_nil _ _⟩
        | fail => exact ⟨e.2, .inr (.inr ⟨c, a, heard a r p v, ⟨ha, by rw [← e.1], rfl, rfl⟩, rfl⟩)⟩
        | ask x _ => exact x.elim
      obtain ⟨w₁, h₁, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      split_ifs at h <;>
      · obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
        exact land w₁ (draw_keeps h₁) v
    · rename_i a x ha _
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
      exact ⟨rfl, .inr (.inr ⟨c, a, _, ⟨ha, rfl, rfl, rfl⟩, rfl⟩)⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
      exact ⟨rfl, .inl rfl⟩

theorem oracles_nonempty : Nonempty Oracles := ⟨fun z => Classical.choice (by cases z <;> infer_instance)⟩
def upBare (tk : Task G → Party G → Bool) : Above G where
  σ := Unit
  takes t j _ := tk t j
  enter _ _ := pure (.quiet, ())
  after x _ := (fixed (Classical.choice oracles_nonempty) (State.answer realHooks x GameState.init.2)).map fun r => (r.1, ())
  lose := id
  Lost _ := False
theorem ahead_moves (keeps : Keeps) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {y : MoveOutcome x} (h : y ∈ (w.ahead tk x).support)
    (v : Party G → OutputShares) : match y with
    | .said r w' => Moves Task.plan w x (r, w')
    | .pass w' a _ f => ∀ I, a.transcript.sid = some I →
      Moves Task.plan w x (f .quiet, if (w'.committed.lookup I).isSome then w' else w'.with I v)
    | .late .. => True := by
  let μ : Mode G (Laws (upBare tk)) := { mode' Task.plan (upBare tk) false World.ideal 0 with firstCommit := fun _ _ _ => pure v }
  have plain : μ.Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  have mv (r) (hr : r ∈ (MoveOutcome.rest w μ () y).support) : Moves Task.plan w x (r.1, r.2.1) :=
    (keeps G _ hG hρ).2.2 (upBare tk) μ x (w, ()) r
      ((step_parts plain x w ()).symm ▸ (PMF.mem_support_bind_iff _ _ _).2 ⟨y, h, hr⟩)
  cases y with
  | late => trivial
  | said r w' => exact mv (r, w', ()) ((PMF.mem_support_pure_iff _ _).2 rfl)
  | pass w' a κ f =>
    intro I hI
    refine mv (f .quiet, if (w'.committed.lookup I).isSome then w' else w'.with I v, ()) ?_
    simp only [MoveOutcome.rest, hI, Option.elim]
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(if (w'.committed.lookup I).isSome then w' else w'.with I v, ()), ?_,
      (PMF.mem_support_map_iff _ _ _).2 ⟨(.quiet, ()), (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩⟩
    split_ifs
    · exact (PMF.mem_support_pure_iff _ _).2 rfl
    · exact (PMF.mem_support_map_iff _ _ _).2 ⟨(v, ()), (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩

theorem mem_sets {c : ℕ} {a b e : PrepRun G} (h : w.Sets w' c a b) (he : e ∈ w'.runs) : e = b ∨ e ∈ w.runs := by
  rw [h.2.1] at he
  exact (List.mem_or_eq_of_mem_set he).symm
theorem sets_get {c : ℕ} {a b : PrepRun G} (h : w.Sets w' c a b) : w'.runs[c]? = some b := by
  rw [h.2.1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h.1).1]
theorem keyed_eq (w : World G) : w.keyed =
    w.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 0 ∧ a.result.isSome :=
  List.countP_congr fun a _ => by generalize a.transcript.task = t; cases t <;> simp [Task.cap]
theorem countP_set_add {α : Type} (p : α → Bool) {l : List α} {c : ℕ} {a : α} (h : l[c]? = some a) (b : α) :
    (l.set c b).countP p + (if p a then 1 else 0) = l.countP p + if p b then 1 else 0 := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have m := List.boole_getElem_le_countP (p := p) hc
  rw [List.countP_set hc]
  omega
theorem keyed_sets {c : ℕ} {a b : PrepRun G} (h : w.Sets w' c a b) : w'.keyed +
    (if a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 0 ∧ a.result.isSome then 1 else 0) =
    w.keyed + if b.transcript.task.IsLeader b.party ∧ b.transcript.task.cap.1 = 0 ∧ b.result.isSome then 1 else 0 := by
  rw [keyed_eq, keyed_eq, h.2.1]
  simpa only [decide_eq_true_eq] using countP_set_add (fun a : PrepRun G =>
    decide (a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 0 ∧ a.result.isSome)) h.1 b
theorem goes_of (hG : G.Ok) {w₂ : World G} (hw : w.Tidy Task.plan) (h₂ : w₂.Tidy Task.plan) (g : w.Grows w₂) (e : w' = { w₂ with committed := w.committed })
    (runs : ∀ b ∈ w'.runs, tk b.transcript.task b.party ∨ ∃ a ∈ w.runs, a.party = b.party ∧ a.transcript.task = b.transcript.task) : w.Goes tk w' := by
  subst e
  refine ⟨rfl, fun D h => ?_, fun d j h => entered_grows (w' := w₂) h₂ g h, fun d j h => barred_grows (w' := w₂) h₂ g h, runs⟩
  have := pays_grows hw h₂ g hG h
  exact ⟨this.ok, this.long, this.told, this.seats, this.packed⟩
theorem entered_old (hw : w.Tidy Task.plan) {d : Transcript G} {j : Party G} {b : PrepRun G} (hb : w'.peerRun d j = some b)
    (hm : b ∈ w.runs) (hk : b.result.isSome) : w.Entered d j :=
  ⟨b, mate_eq hw hm (mate_spec hb).2.1 (mate_spec hb).2.2.1 (mate_spec hb).2.2.2, hk⟩

theorem fronts_of (keeps : Keeps) (planned : Planned) : Fronts := by
  intro G w tk x hG hw
  have hρ := planned G hG
  have tidy := hw.toTidy
  refine ⟨(keyed_eq w).trans_le (le_trans (List.countP_mono_left fun a _ h => ?_) (tidy.count.2.2 (.keygen 0))), fun y hy => ?_⟩
  · simp only [decide_eq_true_eq] at h ⊢
    exact ⟨h.1, h.2.1⟩
  have shaped := ahead_shaped hy
  have moves := ahead_moves keeps hG hρ hy
  cases y with
  | late => trivial
  | said r w' =>
    have sane := (keeps G _ hG hρ).2.1 x w _ hw (moves 0)
    have g := grows_move hG hρ hw (moves 0)
    obtain ⟨hp, sh⟩ := shaped
    refine ⟨sane, goes_of hG tidy sane.toTidy g (by rw [← hp]) fun b hb => ?_, ?_, fun d j ⟨b, hb, hk⟩ => ?_⟩
    · rcases sh with e | ⟨n, e, ht, -⟩ | ⟨c, a, n, hs, -⟩
      · exact .inr ⟨b, e ▸ hb, rfl, rfl⟩
      · rw [e, List.mem_append, List.mem_singleton] at hb
        exact hb.elim (fun h => .inr ⟨b, h, rfl, rfl⟩) fun h => .inl (h ▸ ht)
      · exact .inr ((mem_sets hs hb).elim (fun h => ⟨a, List.mem_of_getElem? hs.1, h ▸ hs.2.2.1.symm, h ▸ hs.2.2.2.symm⟩)
          fun h => ⟨b, h, rfl, rfl⟩)
    · rcases sh with e | ⟨n, e, -, hn⟩ | ⟨c, a, n, hs, hk⟩
      · simp only [World.keyed, e]
      · simp [World.keyed, e, hn]
      · have := keyed_sets hs
        rw [hs.2.2.1, hs.2.2.2, hk] at this
        omega
    · refine entered_old tidy hb ?_ hk
      have hm := (mate_spec hb).1
      rcases sh with e | ⟨n, e, -, hn⟩ | ⟨c, a, n, hs, hn⟩
      · exact e ▸ hm
      · rw [e, List.mem_append, List.mem_singleton] at hm
        exact hm.resolve_right fun h => by rw [h, hn] at hk; cases hk
      · refine (mem_sets hs hm).elim (fun h => ?_) id
        obtain ⟨b', hb', o⟩ := g.runs c a hs.1
        obtain rfl : n = b' := Option.some.inj ((sets_get hs).symm.trans hb')
        rw [h, o.2.2.2.2.2.2.2 (kept_wait tidy hs.1 (by rw [← hn, ← h]; exact hk))]
        exact List.mem_of_getElem? hs.1
  | pass w' b κ f =>
    obtain ⟨hp, c, a, hs, hwait, hκ, hne⟩ := shaped
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 hne)
    have sane (v) := (keeps G _ hG hρ).2.1 x w _ hw (moves v I hI)
    have g := grows_move hG hρ hw (moves 0 I hI)
    have t₂ := (sane 0).toTidy
    have er : (if (w'.committed.lookup I).isSome then w' else w'.with I 0).runs = w'.runs := by split_ifs <;> rfl
    have none : a.result = none := by
      rcases e : a.result with _ | κ'
      · rfl
      · rw [kept_wait tidy hs.1 (by rw [e]; rfl)] at hwait; cases hwait
    have hb := sets_get hs
    refine ⟨I, goes_of hG tidy t₂ g (by rw [← hp]; split_ifs <;> rfl) fun e he => .inr ((mem_sets hs he).elim
        (fun h => ⟨a, List.mem_of_getElem? hs.1, h ▸ hs.2.2.1.symm, h ▸ hs.2.2.2.symm⟩) fun h => ⟨e, h, rfl, rfl⟩),
      ⟨List.mem_of_getElem? hb, hκ, hI⟩, ⟨fun ⟨e, he, hk⟩ => ?_, fun d j ⟨e, he, hk⟩ => ?_⟩, ?_, ?_⟩
    · obtain ⟨hm, h1, h2, h3⟩ := mate_spec he
      obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 hm
      obtain ⟨e', he', o⟩ := g.runs c' e hc'
      obtain rfl := o.2.2.2.2.2.2.2 (kept_wait tidy hc' hk)
      obtain rfl := mate_unique t₂ (List.mem_of_getElem? he') (er ▸ List.mem_of_getElem? hb) h1 h2 h3
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 hne)
      have n1 := ((t₂.runs c' _ he').nonce r hr).1
      have n2 := ((t₂.runs c _ (er ▸ hb)).nonce r hr).1
      obtain rfl : c' = c := Sum.inl.inj (n1.symm.trans n2)
      obtain rfl := Option.some.inj (hc'.symm.trans hs.1)
      rw [none] at hk; cases hk
    · refine (mem_sets hs (mate_spec he).1).elim (fun h => .inr ?_) fun h => .inl (entered_old tidy he h hk)
      exact ⟨by rw [← (mate_spec he).2.2.2, h, hI], by rw [← (mate_spec he).2.1, h]⟩
    · rw [← hp]
      split_ifs with hl
      · simpa only [hl, if_true] using sane 0
      · intro v; simpa only [hl, if_false, Bool.false_eq_true] using sane v
    · have := keyed_sets hs
      simp only [none, hκ, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, and_false, if_false, add_zero,
        and_true] at this
      rw [this]
      generalize b.transcript.task = t
      cases t <;> simp [Task.cap]
end MoulinMajority.Adaptive
