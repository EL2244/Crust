import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFirstC
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.First
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (sendP begun)
variable {w w' : Both W} {m : ℕ} {g : Fix G} {K : Lens G} {i j : Party G} {t : Task G} {o : Origin G} {b : Books W} {σ : Under G} {κ : Ring G}

/-! ## The state after round 2 -/
theorem opened_form (y : Streams G) (t : Task G) (i : Party G) : ∃ s k, (opened y t i).2 = { batch := some ⟨i, ⟨t, [{}]⟩, ⟨y, 0, 0⟩, [(s, s.body ⟨y, 0, 0⟩)], some k, none⟩ } ∧
    s.echo = ∅ ∧ s.step = .other ∧ ∀ y', (opened y' t i).2 = { batch := some ⟨i, ⟨t, [{}]⟩, ⟨y', 0, 0⟩, [(s, s.body ⟨y', 0, 0⟩)], some k, none⟩ } := by
  obtain ⟨b, k, e⟩ := second_deal t i
  exact ⟨{ body := b }, k, by simp only [opened, e]; rfl, rfl, rfl, fun _ => by simp only [opened, e]; rfl⟩
theorem opened_shade (y y' : Streams G) : Shade (opened y t i).2 (opened y' t i).2 := by
  obtain ⟨s, k, e, -, -, e'⟩ := opened_form y t i
  rw [e, e' y']; exact ⟨.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩
theorem opened_facts (y : Streams G) : echoOf (opened y t i).2 = ∅ ∧ ¬ commits (opened y t i).2 ∧ (opened y t i).2.batch.isSome ∧
    ∀ c ∈ (opened y t i).2.batch, c.own.streams = y := by
  obtain ⟨s, k, e, a, b, -⟩ := opened_form y t i
  rw [e]; exact ⟨a, by simp [commits, b], rfl, fun c u => by cases u; rfl⟩
theorem batch_iff : isBatch t ↔ (t matches .batch ..) = true := by cases t <;> rfl
theorem admitted {share} (ok : t.Ok) (mem : i ∈ everyone t) (bt : isBatch t) : Admits i ((keyIn t).toList.map (i, ·, share)) t := by
  cases t with
  | batch S key K =>
    have mi : i ∈ (Task.batch S key K : Task G).parties := by simpa [everyone, Task.receivers] using mem
    exact ⟨ok, rfl, mi, by simp [Sessions.share, State.share, keyIn, mi]⟩
  | _ => cases bt
theorem run_nil (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) : runAt W g K o [] = opened (streams g K o) o.t o.x.i := by
  unfold runAt streams
  split_ifs with c
  · show Hop.eval _ (Sessions.step (V := Unit) _ o.x.i (mine o.recs o.x.i) 0 {} 0 _) = _
    rw [show mine o.recs o.x.i = o.recs by simp [mine, Origin.recs, List.map_map, comp_def], begin_deal (l := o.recs) (admitted ok mem (batch_iff.2 c))]
    exact dealt_eval _
  · simp only [keyRun, dealt_eval]
theorem dealt_nil (kb : ¬ isBatch o.t) : dealtAt W g K o = bodyOf (opened (early K o.x.i o.x.rid) o.t o.x.i).1.1 := by
  refine (if_neg fun c => kb (batch_iff.2 c)).trans ?_; simp only [keyRun, dealt_eval]
theorem deal_add (kb : ¬ isBatch t) (x y : Streams G) :
    bodyOf (opened (x + y) t i).1.1 = { deal := (bodyOf (opened x t i).1.1).deal + (bodyOf (opened y t i).1.1).deal } := by
  obtain ⟨k, e⟩ := party_deal (i := i) kb
  replace e : OnBytes.Core.second t i = _ := e
  simp only [opened, e]
  show ({ deal := fun b => t.plan.entry t i ⟨x + y, 0, 0⟩ b } : Message G) = { deal := fun b => t.plan.entry t i ⟨x, 0, 0⟩ b + t.plan.entry t i ⟨y, 0, 0⟩ b }
  simp only [entry_add t.plan x y 0 0 0 0 0 0]
theorem deal_new (kb : ¬ isBatch t) (new : i ∉ t.parties) (x : Streams G) : (bodyOf (opened x t i).1.1).deal = 0 := by
  obtain ⟨k, e⟩ := party_deal (i := i) kb
  replace e : OnBytes.Core.second t i = _ := e
  simp only [opened, e]
  refine funext fun b => entry_new _ (fun c => new ?_) _ b
  cases t with
  | batch => exact (kb rfl).elim
  | keygen => exact (Finset.mem_sort _).1 (List.mem_of_mem_take c)
  | reshare => exact (Finset.mem_sort _).1 c
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.First
