import Refine.MoulinSealedBound.ChosenMoves.Proof.Wishes
import Refine.MoulinSealedBound.Keys.Proof.UsingFeeds
import MoulinMajority.Sealed.OnBytes.Proof.CoreRead
/-! # Later calls on batches and online phases -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinSealedBound.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Refine.MoulinSealedBound.Keys (signs batches take_free reads_free printed_free admits_one)
open MoulinMajority.Sealed.OnBytes (Form Input Admits)
variable {G : Setup} {α : Type}
theorem using_after {β γ : Type} {r : Aeneas.Std.Result β} {f : β → Option γ} {z} (h : after r f = some z) : ∃ x, f x = some z := by
  unfold after at h; split at h; exacts [⟨_, h⟩, by cases h]
/-- A later call keeps the task. -/
theorem using_task {N : Setting G Unit} {X store armed p y z} {e : MoulinSealedBound.Seat G}
    (h : MoulinSealedBound.feeds N X store ⟨armed, fun _ => some e⟩ p e y = some z) : ∀ s ∈ z.2.procs p, s.t = e.t := by
  have keep {w : Sealed.OnBytes.Said G} {r n st}
      (h : some (w, (⟨armed, update (fun _ => some e) p (some ⟨e.t, r, n, st⟩)⟩ : MoulinSealedBound.Bench G Unit)) = some z) : ∀ s ∈ z.2.procs p, s.t = e.t := by
    cases h; intro s' m; simp only [Option.mem_def, update_self] at m; cases m; rfl
  have same {w : Sealed.OnBytes.Said G} (h : some (w, (⟨armed, fun _ => some e⟩ : MoulinSealedBound.Bench G Unit)) = some z) : ∀ s ∈ z.2.procs p, s.t = e.t := by
    cases h; intro s' m; cases m; rfl
  unfold MoulinSealedBound.feeds at h
  dsimp only at h
  split at h
  · obtain ⟨⟨r, s⟩, h⟩ := using_after h
    dsimp only at h; split at h <;> exact keep h
  · obtain ⟨_, h⟩ := using_after h; exact keep h
  · obtain ⟨_, h⟩ := using_after h; exact keep h
  · split at h
    · split at h
      · obtain ⟨_, h⟩ := using_after h; split at h <;> exact keep h
      · exact same h
    · exact same h
  · next phases k _ _ =>
    rcases u : (phases k).join with _ | s <;> rw [u] at h
    · exact same h
    · rw [Option.elim_some] at h
      obtain ⟨_, h⟩ := using_after h; split at h <;> exact keep h
  · exact same h
namespace Machine
variable {M : Machine G} {b : Wallet G} {MakingAt MovingAt}
theorem under_form (z κ nm l) : (M.under b z κ nm l).D =
    ⟨(M.under b z κ nm l).D.driver, (formOf M.W).level, { (formOf M.W).wire with task := (M.under b z κ nm l).D.wire.task }⟩ := rfl
theorem takes_filed (hM : M.Ok) {z} (hz : M.Listed z M.home) {a : Held G} {S key K} (ht : a.proc.t = .batch S key K) (hκ : a.ring.new = ∅) (nm armed y) : let F := M.under b z a.ring nm [(M.i, key, a.share)]
    M.takes b armed a y = (F.runs (a.proc.take F.i F.D F.store.1 armed (filed M.W a.proc y (F.runs (a.proc.reads F.i F.D F.store.1 y))))).map fun z => (z.1, { a with proc := z.2 }, none) := by
  dsimp only
  have e₁ : a.reads M.i M.W y = (.layer <| filed M.W a.proc y ·) <$> old a.ring (a.proc.reads M.i (formOf M.W) [(M.i, key, a.share)] y) := by
    unfold Seat.reads; dsimp only; rw [ht]; rfl
  have e₂ (x) : a.take M.i M.W armed (.layer x) = Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$>
      old a.ring (a.proc.take M.i (formOf M.W) [(M.i, key, a.share)] armed x) := by
    unfold Seat.take; dsimp only; rw [ht]; rfl
  rw [takes, e₁, Hop.eval_map, e₂, Hop.eval_map, eval_fair (nm := nm) (l := [(M.i, key, a.share)]) hM hz hκ (fair_take ..), eval_fair (nm := nm) (l := [(M.i, key, a.share)]) hM hz hκ (fair_reads ..),
    under_form, take_free, reads_free]; rfl
theorem filed_plain {y} (h : Plain y) (a : Proc G) (x) : filed M.W a y x = x := by
  cases y <;> try rfl
  simp only [filed]; split
  · next e _ => exact absurd (by rw [e]; rfl) (h _ _ rfl)
  · rfl
theorem takes_batch (hM : M.Ok) {z} (hz : M.Listed z M.home) {a : Held G} {S key K} (ht : a.proc.t = .batch S key K) (hκ : a.ring.new = ∅) (nm armed) {y} (h : Plain y) :
    M.takes b armed a y = ((M.under b z a.ring nm [(M.i, key, a.share)]).takes armed a.proc y).map fun z => (z.1, { a with proc := z.2 }, none) := by
  rw [takes_filed hM hz ht hκ nm, filed_plain h]; rfl
theorem parts_kept {F : Fixed G Unit} {a : Proc G} {armed x z} (h : F.runs (a.take F.i F.D F.store.1 armed x) = some z) : z.2.parts = a.parts := by
  have ev {β : Type} {P : β → Prop} {p : Steps G β} (u : Common.Leaves P p) : P (F.runs p) := by
    induction p with
    | ret => exact u
    | draw q k ih => exact ih _ (u _)
    | ask x k ih => exact ih _ (u _)
  exact (ev (Sealed.OnBytes.Core.take_keeps armed x) z h).2
theorem take_dead {a : Held G} (h : a.proc.live = false) (armed x) : a.take M.i M.W armed x = pure none := by
  cases x with
  | greet => simp only [Seat.take, h, Bool.false_eq_true, false_and, if_false]
  | layer x =>
    simp only [Seat.take, Proc.take, h, Bool.false_eq_true, false_and, if_false, not_false_eq_true, if_true]
    split_ifs
    · rfl
    · split <;> rfl
theorem steps_dead (w : WishPart) {a : Held G} (h : a.proc.live = false) (armed y) : M.steps b armed a y = (none, b) := by
  have dead := take_dead (M := M) h armed
  by_cases c : a.proc.t matches .batch ..
  · rw [(w G M b).2.2.2.2 armed a y (.inl (by revert c; cases a.proc.t <;> simp)), takes, dead]; rfl
  · have : ∃ g, a.reads M.i M.W y = pure g := by unfold Seat.reads; dsimp only; rw [if_neg (by revert c; cases a.proc.t <;> simp)]; exact ⟨_, rfl⟩
    obtain ⟨g, e⟩ := this
    rw [steps, e, show (pure g >>= a.take M.i M.W armed) = a.take M.i M.W armed g from rfl, dead]; rfl
theorem placing_batch {c : Held G} {S key K} (h : c.proc.t = .batch S key K) (x) : M.placing c x = x := by
  cases x <;> first | rfl | (simp only [placing, Desk.byPlace, Option.elim_some, h]; rfl)
theorem using_feeds (w : WishPart) (hM : M.Ok) : M.Fed MakingAt MovingAt 0 := by
  intro b d p s a y sh _ hp hs pl S
  rcases s with _ | _ | ⟨e, kept⟩
  · cases hs
  · cases hs
  have same : update d.procs p (some (.using e kept)) = d.procs := by rw [← hp, update_eq_self]
  rcases S with ⟨dr, S⟩ | ⟨S, key, K, nm, z, ht, ow, hκ, hz, g, S', more⟩
  · have st : e.stands = .dropped := by revert dr; cases e.stands <;> simp
    have dead : a.proc.live = false := by have := S.2.2.2; rwa [st] at this
    rw [steps_dead w dead]
    dsimp only
    intro _
    simp only [Agrees, feeds, MoulinSealedBound.feeds, st, Option.map_some, same]
  rw [(w G M b).2.2.2.2 d.armed a y (.inl (by rw [ht]; simp))]
  dsimp only
  intro _
  obtain ⟨F, eF⟩ : ∃ F, F = M.under b z a.ring nm [(M.i, key, a.share)] := ⟨_, rfl⟩
  have et : e.t = .batch S key K := S'.1.trans ht
  have ef : feeds M.X M.i d p (.using e kept) y = (MoulinSealedBound.feeds F.N F.X F.store ⟨d.armed, fun _ => some e⟩ p e y).map fun z =>
      ({ word := z.1.1, mark := z.1.2 }, { d with procs := update d.procs p ((z.2.procs p).map (.using · kept)) }) := by
    obtain ⟨t, r, n, st⟩ := e
    cases et; subst eF; cases y <;> rfl
  rw [takes_batch hM hz ht hκ nm _ (pl rfl), ef, ← eF]
  rw [← eF] at g S'
  have A : F.Agrees F.BatchAt (Online.ReadyAt F) ⟨d.armed, fun _ => some e⟩ p a.proc y
      (MoulinSealedBound.feeds F.N F.X F.store ⟨d.armed, fun _ => some e⟩ p e y) (F.takes d.armed a.proc y) := by
    rcases st : e.stands with x | ⟨z, ph⟩ | _
    exacts [batches F g _ p e x _ y sh rfl st S', signs F g _ _ p e z ph _ y sh rfl st S', F.agrees_dropped (d := ⟨d.armed, fun _ => some e⟩) st S']
  have pk {z} (u : F.takes d.armed a.proc y = some z) : z.2.parts = a.proc.parts := parts_kept u
  generalize F.takes d.armed a.proc y = o at A pk
  rcases o with _ | ⟨x, c⟩
  · rw [show MoulinSealedBound.feeds F.N F.X F.store _ p e y = _ from A]
    simp only [Agrees, Option.map_some, Option.map_none, same]
  obtain ⟨s, es, v⟩ := A
  have ct : c.t = .batch S key K := v.1.symm.trans ((using_task es s (update_self ..)).trans et)
  refine ⟨.using s kept, [], ?_, ?_, .nil, nofun⟩
  · rw [es, Option.map_some, placing_batch (c := { a with proc := c }) ct]; dsimp only
    rw [update_self, List.append_nil, eF, under_form, printed_free]; rfl
  · subst eF; exact .inr ⟨S, key, K, nm, z, ct, ow, hκ, hz, g, v, more.1, (show c.parts = _ from pk rfl) ▸ more.2⟩
end Machine
end Refine.MoulinSealedBound.ChosenMoves
