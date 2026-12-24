import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Wishes
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Named
import MoulinHelped.Sealed.OnBytes.Proof.CoreRead
import Refine.MoulinHelpedSealed.Keys.Proof.UsingFeeds
/-! # Later calls on batches and online phases -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Refine.MoulinHelpedSealed.Keys (readyAt signs batches feeds_task take_free reads_free printed_free falls_free)
open MoulinHelped.Sealed.OnBytes (Form Input Admits)
variable {G : Setup} {α : Type}
namespace Machine
variable {M : Machine G} {b : Wallet G} {MakingAt MovingAt}
theorem under_form (z κ nm l) : (M.under b z κ nm l).D =
    ⟨(M.under b z κ nm l).D.driver, (formOf M.W).level, { (formOf M.W).wire with task := (M.under b z κ nm l).D.wire.task }⟩ := rfl
theorem reads_batch {a : Held G} {S key K} (ht : a.proc.t = .batch S key K) (y) :
    a.reads M.i M.W y = (.layer <| filed M.W a.proc y ·) <$> old a.ring (a.proc.reads M.i (formOf M.W) [(M.i, key, a.share)] y) := by
  unfold Seat.reads; dsimp only; rw [ht]; rfl
theorem takes_filed (hM : M.Ok) {z} (hz : M.Listed z M.home) {a : Held G} {S key K} (ht : a.proc.t = .batch S key K) (hκ : a.ring.new = ∅) (nm armed y) : let F := M.under b z a.ring nm [(M.i, key, a.share)]
    M.takes b armed a y = (F.runs (a.proc.take F.i F.D F.store.1 armed (filed M.W a.proc y (F.runs (a.proc.reads F.i F.D F.store.1 y))))).map fun z => (z.1, { a with proc := z.2 }, none) := by
  dsimp only
  have e₂ (x) : a.take M.i M.W armed (.layer x) = Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$>
      old a.ring (a.proc.take M.i (formOf M.W) [(M.i, key, a.share)] armed x) := by
    unfold Seat.take; dsimp only; rw [ht]; rfl
  rw [takes, reads_batch ht, Hop.eval_map, e₂, Hop.eval_map, eval_fair (nm := nm) (l := [(M.i, key, a.share)]) hM hz hκ (fair_take ..),
    eval_fair (nm := nm) (l := [(M.i, key, a.share)]) hM hz hκ (fair_reads ..), under_form, take_free, reads_free]; rfl
theorem filed_plain {y} (h : Plain y) (a : Proc G) (x) : filed M.W a y x = x := by
  cases y <;> try rfl
  simp only [filed]; split
  · next e _ => exact absurd (by rw [e]; rfl) (h _ _ rfl)
  · rfl
theorem takes_batch (hM : M.Ok) {z} (hz : M.Listed z M.home) {a : Held G} {S key K} (ht : a.proc.t = .batch S key K) (hκ : a.ring.new = ∅) (nm armed) {y} (h : Plain y) :
    M.takes b armed a y = ((M.under b z a.ring nm [(M.i, key, a.share)]).takes armed a.proc y).map fun z => (z.1, { a with proc := z.2 }, none) := by
  rw [takes_filed hM hz ht hκ nm, filed_plain h]; rfl
theorem falls_filed (hM : M.Ok) {z} (hz : M.Listed z M.home) {a : Held G} {S key K} (ht : a.proc.t = .batch S key K) (hκ : a.ring.new = ∅) (nm y x) :
    a.falls M.i M.W (Hop.eval (M.asks b) (a.reads M.i M.W y)) x = let F := M.under b z a.ring nm [(M.i, key, a.share)]
      a.proc.falls F.i F.D (filed M.W a.proc y (F.runs (a.proc.reads F.i F.D F.store.1 y))) x := by
  rw [reads_batch ht, Hop.eval_map, eval_fair (nm := nm) (l := [(M.i, key, a.share)]) hM hz hκ (fair_reads ..)]
  dsimp only
  rw [under_form, falls_free, reads_free]; rfl
theorem parts_kept {F : Fixed G Unit} {a : Proc G} {armed x z} (h : F.runs (a.take F.i F.D F.store.1 armed x) = some z) : z.2.parts = a.parts := by
  have ev {β : Type} {P : β → Prop} {p : Steps G β} (u : Common.Leaves P p) : P (F.runs p) := by
    induction p with
    | ret => exact u
    | draw q k ih => exact ih _ (u _)
    | ask x k ih => exact ih _ (u _)
  exact (ev (Sealed.OnBytes.Core.take_keeps armed x) z h).2
/-- A batch that a call has erased keeps its group. -/
theorem feeds_group {N : Setting G Unit} {X i store} {d : MoulinHelpedSealed.Bench G Unit} {p e y w s} (ep : d.procs p = some e)
    (h : MoulinHelpedSealed.feeds N X i store d p e y = some w) (hs : w.2.procs p = some s) {z' ph'} (e' : s.stands = .ready z' ph') (dr : z'.dropped = true) :
    ∃ z ph, e.stands = .ready z ph ∧ (z'.batch.ch.group = z.batch.ch.group ∨ z.dropped = true ∧ ∃ k y', y = .sign k y') := by
  have aft {β : Type} {r : Result β} {f : β → Option (Sealed.OnBytes.Said G × MoulinHelpedSealed.Bench G Unit)} (u : MoulinHelpedSealed.after r f = some w) : ∃ x, r = .ok x ∧ f x = some w := by
    unfold MoulinHelpedSealed.after at u; split at u
    · next v => exact ⟨_, v.choose_spec, u⟩
    · cases u
  have fin {z : Sealed.OnBytes.Said G} {s' : MoulinHelpedSealed.Seat G} (u : some (z, { d with procs := update d.procs p (some s') }) = some w) : s = s' := by
    cases u; simp only [update_self] at hs; cases hs; rfl
  have no {z : Sealed.OnBytes.Said G} (u : some (z, d) = some w) : ∃ z ph, e.stands = .ready z ph ∧ (z'.batch.ch.group = z.batch.ch.group ∨ z.dropped = true ∧ ∃ k y', y = .sign k y') := by
    cases u; rw [ep] at hs; cases hs; exact ⟨_, _, e', .inl rfl⟩
  unfold MoulinHelpedSealed.feeds at h
  dsimp only at h
  split at h
  · obtain ⟨⟨r, q⟩, er, h⟩ := aft h
    rcases r with (_ | ⟨_ | _, _⟩) | _ <;> cases fin h <;> cases e'
    rw [Refine.Helped.Sign.round_live er] at dr; cases dr
  · obtain ⟨_, er, h⟩ := aft h
    cases fin h; cases e'
  · obtain ⟨_, er, h⟩ := aft h
    cases fin h; cases e'
  · next z ph k y' st =>
    have sg (u : z'.dropped = z.dropped) : ∃ z₀ ph₀, e.stands = .ready z₀ ph₀ ∧ (z'.batch.ch.group = z₀.batch.ch.group ∨ z₀.dropped = true ∧ ∃ k₀ y₀, Feed.sign k y' = .sign k₀ y₀) :=
      ⟨z, ph, st, .inr ⟨u ▸ dr, _, _, rfl⟩⟩
    split at h
    swap; · exact no h
    split at h
    swap; · exact no h
    split at h
    · obtain ⟨⟨r, q⟩, er, h⟩ := aft h
      rcases r with ⟨_, _⟩ | _ <;> cases fin h <;> cases e' <;> exact sg (Refine.Helped.Sign.short_kept er).1
    · obtain ⟨⟨r, q⟩, er, h⟩ := aft h
      have : q.dropped = z.dropped := by split at er; exacts [(Refine.Helped.Sign.long_kept er).1, (Refine.Helped.Sign.help_kept er).1]
      rcases r with ⟨_, _⟩ | _ <;> cases fin h <;> cases e' <;> exact sg this
  · next z ph k y' st =>
    split at h
    · obtain ⟨⟨r, q, u⟩, er, h⟩ := aft h
      refine ⟨z, ph, st, .inl ?_⟩
      rw [← (Refine.Helped.Sign.long_round_kept er).1]
      rcases r with (_ | _) | a
      · cases fin h; cases e'; rfl
      · cases fin h; cases e'; rfl
      · cases a <;> cases fin h <;> cases e' <;> rfl
    · obtain ⟨⟨r, q, u⟩, er, h⟩ := aft h
      refine ⟨z, ph, st, .inl ?_⟩
      rw [← (Refine.Helped.Sign.short_round_kept er).1]
      rcases r with (_ | _) | a
      · cases fin h; cases e'; rfl
      · cases fin h; cases e'; rfl
      · cases a <;> cases fin h <;> cases e' <;> rfl
    · exact no h
  · exact no h
/-- The group of a batch that is erased after the call. -/
theorem group_next {F : Fixed G Unit} (g : F.Good) {e : MoulinHelpedSealed.Seat G} {a : Proc G} {armed p y w s} (S : Fixed.Seated F.BatchAt (readyAt F) e a)
    (sh : MoulinHelpedSealed.Short (G := G) (V := Unit) (.inr (.feed p y)))
    (old : ∀ z ph, e.stands = .ready z ph → z.dropped = true → Refine.Helped.GroupIs z.batch.ch.group a.t.afterCommit)
    (h : MoulinHelpedSealed.feeds F.N F.X F.i F.store ⟨armed, fun _ => some e⟩ p e y = some w) (hs : w.2.procs p = some s) :
    ∀ z ph, s.stands = .ready z ph → z.dropped = true → Refine.Helped.GroupIs z.batch.ch.group a.t.afterCommit := by
  intro z' ph' e' dr
  obtain ⟨z, ph, st, u⟩ := feeds_group (d := ⟨armed, fun _ => some e⟩) rfl h hs e' dr
  have R : readyAt F z ph a := by have := S.2.2.2; rwa [st] at this
  rcases R with ⟨H, c, pl, hd, -⟩ | ⟨-, er⟩
  · obtain ⟨pub, rd, -⟩ := hd.code
    rcases u with u | ⟨u, -⟩
    · rw [u, ← hd.task.2]; exact rd.batch.ch.group
    · rw [rd.live] at u; cases u
  rcases u with u | ⟨u, k, y', rfl⟩
  · rw [u]; exact old z ph st er.1
  have l1 : (slice y').val.length < 2 ^ 60 := by rw [← bytes_length, Online.slice_eq' g sh]; exact sh
  have l2 : (slice (part y' 2)).val.length < 2 ^ 60 := by rw [← bytes_length, Online.slice_eq' g (Online.part_lt sh 2)]; exact Online.part_lt sh 2
  obtain ⟨e1, e2, -⟩ := Refine.Helped.Sign.erased_spec (X := F.X) er
  obtain rfl : z' = z := by
    simp only [MoulinHelpedSealed.feeds, st] at h
    have no {x : Sealed.OnBytes.Said G} (u : some (x, (⟨armed, fun _ => some e⟩ : MoulinHelpedSealed.Bench G Unit)) = some w) : z' = z := by
      cases u; cases hs; rw [st] at e'; cases e'; rfl
    split at h
    swap; · exact no h
    split at h
    swap; · exact no h
    split at h
    · obtain ⟨_, v, rfl⟩ := Aeneas.Std.WP.spec_imp_exists (e2 _ _ l1 l2)
      rw [Online.after_ok' v] at h; cases h; simp only [update_self] at hs; cases hs; cases e'; rfl
    · obtain ⟨_, v, rfl⟩ := Aeneas.Std.WP.spec_imp_exists (e1 _ _ (decide (F.i ∈ e.t.signers)) l1 l2)
      simp only [decide_eq_true_eq] at v
      rw [Online.after_ok' v] at h; cases h; simp only [update_self] at hs; cases hs; cases e'; rfl
  exact old _ ph st u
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
  rcases S with ⟨dr, S⟩ | ⟨S, key, K, nm, z, ht, ow, hκ, hz, g, S', m₁, m₂, m₃, m₄, m₅, m₆⟩
  · have st : e.stands = .dropped := by revert dr; cases e.stands <;> simp
    have dead : a.proc.live = false := by have := S.2.2.2; rwa [st] at this
    rw [steps_dead w dead]
    dsimp only
    intro _
    refine ⟨.using e kept, ?_, .inl ⟨dr, S⟩, fun l => by simp [dead] at l⟩
    simp only [feeds, MoulinHelpedSealed.feeds, st, Option.map_some, same]
  rw [(w G M b).2.2.2.2 d.armed a y (.inl (by rw [ht]; simp))]
  dsimp only
  intro _
  obtain ⟨F, eF⟩ : ∃ F, F = M.under b z a.ring nm [(M.i, key, a.share)] := ⟨_, rfl⟩
  have et : e.t = .batch S key K := S'.1.trans ht
  have ef : feeds M.X M.i d p (.using e kept) y = (MoulinHelpedSealed.feeds F.N F.X F.i F.store ⟨d.armed, fun _ => some e⟩ p e y).map fun z =>
      ({ word := z.1.1, mark := z.1.2 }, { d with procs := update d.procs p ((z.2.procs p).map (.using · kept)) }) := by
    obtain ⟨t, r, n, st⟩ := e
    cases et; subst eF; cases y <;> rfl
  have fb (x) := falls_filed (M := M) (b := b) hM hz ht hκ nm y x
  simp only [filed_plain (pl rfl)] at fb
  rw [takes_batch hM hz ht hκ nm _ (pl rfl), ef, ← eF]
  rw [← eF] at g S' fb
  have A : F.Agrees F.BatchAt (readyAt F) ⟨d.armed, fun _ => some e⟩ p a.proc y
      (MoulinHelpedSealed.feeds F.N F.X F.i F.store ⟨d.armed, fun _ => some e⟩ p e y) (F.takes d.armed a.proc y) := by
    rcases st : e.stands with x | ⟨z, ph⟩ | _
    exacts [batches F g _ p e x _ y sh rfl st S', signs F g _ _ p e z ph _ y sh rfl st S', F.agrees_dropped (d := ⟨d.armed, fun _ => some e⟩) rfl st S']
  have pk {z} (u : F.takes d.armed a.proc y = some z) : z.2.parts = a.proc.parts := parts_kept u
  have gr {w s} := group_next (armed := d.armed) (w := w) (s := s) g S' sh m₅
  have nn {w s} (h : MoulinHelpedSealed.feeds F.N F.X F.i F.store ⟨d.armed, fun _ => some e⟩ p e y = some w) (hs : w.2.procs p = some s) := feeds_named rfl h hs m₆
  generalize F.takes d.armed a.proc y = o at A pk
  rcases o with _ | ⟨x, c⟩
  · obtain ⟨s, es, v, nf⟩ := A
    refine ⟨.using s kept, ?_, .inr ⟨S, key, K, nm, z, ht, ow, hκ, hz, eF ▸ ⟨g, v, eF ▸ m₁, m₂, m₃, m₄, gr es (update_self ..), nn es (update_self ..)⟩⟩, fun l => by rw [fb]; exact nf l⟩
    rw [es, Option.map_some]; dsimp only; rw [update_self]; rfl
  obtain ⟨s, es, v⟩ := A
  have ct : c.t = .batch S key K := v.1.symm.trans ((feeds_task (d := ⟨d.armed, fun _ => some e⟩) rfl es (update_self ..)).trans et)
  refine ⟨.using s kept, [], ?_, ?_, .nil, nofun⟩
  · rw [es, Option.map_some, placing_batch (c := { a with proc := c }) ct]; dsimp only
    rw [update_self, List.append_nil, eF, under_form, printed_free]; rfl
  rw [fb]
  subst eF
  have pc : c.parts = a.proc.parts := pk rfl
  exact .inr ⟨S, key, K, nm, z, ct, ow, hκ, hz, g, v, m₁, pc ▸ m₂, pc ▸ m₃, pc ▸ m₄, (by
    have := gr es (update_self ..); rw [ht] at this; show ∀ z ph, _ → _ → Refine.Helped.GroupIs _ c.t.afterCommit; rw [ct]; exact this), nn es (update_self ..)⟩
end Machine
end Refine.MoulinHelpedSealed.ChosenMoves
