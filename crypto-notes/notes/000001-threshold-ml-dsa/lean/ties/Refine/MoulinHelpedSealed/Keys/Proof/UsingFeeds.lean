import Refine.MoulinHelpedSealed.Keys.Proof.Plan
import Refine.MoulinHelpedSealed.Proof.Batch
import Refine.MoulinHelpedSealed.Proof.Online
import Refine.MoulinHelpedSealed.Proof.Transfer
/-! # Later calls on batches and online phases -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.Keys MoulinHelped.Sealed.OnBytes.Keys.Making
open MoulinHelped.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open MoulinHelped.Sealed.OnBytes (Form Input Admits)
variable {G : Setup} {α : Type}
/-- The relation on ready batches. -/
abbrev readyAt (F : Fixed G Unit) := Online.ReadyAt F (Online.Quick F)
theorem signs (F : Fixed G Unit) (g : F.Good) (B) : F.Signs B (readyAt F) := fun d q s b phases a y hy hq e ⟨s1, s2, s3, hr⟩ => by
  have hB := Online.briefly g
  rw [e] at hr
  have st : Online.Sits s a := ⟨s1, s2, s3⟩
  obtain ⟨H, c, p, h, hs⟩ | ⟨lv, gone⟩ := hr
  swap
  · exact Online.erased_runs g lv gone hq st e y hy
  have pass {y} (u : F.runs (a.reads F.i F.D F.store.1 y) = .pass) (v : MoulinHelpedSealed.feeds F.N F.X F.i F.store d q s y = some ((.nothing, none), d)) :
      F.Agrees B (readyAt F) d q a y (MoulinHelpedSealed.feeds F.N F.X F.i F.store d q s y) (F.takes d.armed a y) := by
    rw [Online.takes_pass _ u, v]; exact Online.agrees_refused st hq e (.inl ⟨H, c, p, h, hs⟩) fun _ => by rw [u]; simp [Proc.falls]
  have r := Online.is_ready h
  cases y with
  | reply y => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [MoulinHelpedSealed.feeds, e])
  | handed y => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [MoulinHelpedSealed.feeds, e])
  | stop => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [MoulinHelpedSealed.feeds, e])
  | sign k y =>
    by_cases kind : part y 3 = [1]
    exacts [hB.opens _ _ _ _ _ _ _ _ _ _ _ _ h hs hy hq st e kind, Online.sign_runs g h hs hy hq st e kind]
  | online k y =>
    rcases u : phases k with _ | _ | sg | sg
    exacts [Online.idle_runs h hs hq st e (by rw [u]; rfl), Online.idle_runs h hs hq st e (by rw [u]; rfl), Online.long_runs g h hs hy st e u,
      hB.turns _ _ _ _ _ _ _ _ _ _ _ _ _ h hs hy hq st e u]
theorem batches (F : Fixed G Unit) (g : F.Good) : F.Batches F.BatchAt (readyAt F) := fun d p e s a y sh ep st S => by
  have I := Refine.Helped.Shut.inner_holds G F.X g.suits.laid g.suits.wide
  obtain ⟨o, key, v, H, pl, n, h⟩ : F.BatchAt s a := by have := S.2.2.2; rwa [st] at this
  cases y with
  | reply y => exact Fixed.batch_reply g I S st o h (replies G Unit F g) n sh fun b a H c p h e => .inl ⟨H, c, p, Online.held_of h, fun k => ⟨e k, h.quick k⟩⟩
  | handed y => exact Fixed.batch_handed g S st o h sh
  | stop => exact Fixed.batch_stop g I S st o n h
  | sign k y => rw [Fixed.batch_sign h]; simp only [MoulinHelpedSealed.feeds, st]; exact Fixed.agrees_none h.stands.2.2.1 ep S
  | online k y => rw [Fixed.batch_online h]; simp only [MoulinHelpedSealed.feeds, st]; exact Fixed.agrees_none h.stands.2.2.1 ep S
/-- A call keeps the task of its seat. -/
theorem feeds_task {N : Setting G Unit} {X i store} {d : MoulinHelpedSealed.Bench G Unit} {p e y w s} (ep : d.procs p = some e)
    (h : MoulinHelpedSealed.feeds N X i store d p e y = some w) (hs : w.2.procs p = some s) : s.t = e.t := by
  have aft {β : Type} {r : Result β} {f : β → Option (Sealed.OnBytes.Said G × MoulinHelpedSealed.Bench G Unit)} (u : MoulinHelpedSealed.after r f = some w) : ∃ x, f x = some w := by
    unfold MoulinHelpedSealed.after at u; split at u
    exacts [⟨_, u⟩, nomatch u]
  have fin {z : Sealed.OnBytes.Said G} {s' : MoulinHelpedSealed.Seat G} (u : some (z, { d with procs := update d.procs p (some s') }) = some w) (v : s'.t = e.t) : s.t = e.t := by
    cases u; simp only [update_self] at hs; cases hs; exact v
  have no {z : Sealed.OnBytes.Said G} (u : some (z, d) = some w) : s.t = e.t := by cases u; rw [ep] at hs; cases hs; rfl
  unfold MoulinHelpedSealed.feeds at h
  dsimp only at h
  repeat' first | exact no h | exact fin h rfl | (replace h := aft h; obtain ⟨_, h⟩ := h) | split at h
/-- The steps of a process read neither the set-up nor the parser of tasks. -/
theorem take_free (D : Form G Unit) (p τ) (a : Proc G) (i l armed x) : a.take i ⟨p, D.level, { D.wire with task := τ }⟩ l armed x = a.take i D l armed x := by
  cases x <;> rfl
theorem reads_free (D : Form G Unit) (p τ) (a : Proc G) (i l y) : a.reads i ⟨p, D.level, { D.wire with task := τ }⟩ l y = a.reads i D l y := by
  cases y <;> rfl
theorem printed_free (D : Form G Unit) (p τ) (i f w) : printed (V := Unit) i ⟨p, D.level, { D.wire with task := τ }⟩ f w = printed i D f w := by
  cases w <;> rfl
theorem falls_free (D : Form G Unit) (p τ) (a : Proc G) (i x w) : a.falls i ⟨p, D.level, { D.wire with task := τ }⟩ x w = a.falls i D x w := by
  cases x <;> rfl
namespace Machine
variable {M : Machine G} {b : Purse G} {MakingAt}
theorem under_form (κ nm l) : (M.under b κ nm l).D = ⟨(M.under b κ nm l).D.driver, (formOf M.W).level, { (formOf M.W).wire with task := (M.under b κ nm l).D.wire.task }⟩ := rfl
theorem eval_named (w : WishPart) (κ nm l) (p : Steps G α) : Hop.eval (M.asks b) (old κ p) = (M.under b κ nm l).runs p := by
  rw [old, Hop.eval_via]
  exact congrArg (Hop.eval · p) (funext fun x => (w G M b).2.2.1 κ nm l x)
theorem takes_batch (w : WishPart) {a : Sealed.OnBytes.Keys.Seat G} {S key K} (ht : a.proc.t = .batch S key K) (nm armed y) :
    M.takes b armed a y = ((M.under b a.ring nm [(M.i, key, a.share)]).takes armed a.proc y).map fun z => (z.1, { a with proc := z.2 }, none) := by
  have e₁ : a.reads M.i M.W y = .layer <$> old a.ring (a.proc.reads M.i (formOf M.W) [(M.i, key, a.share)] y) := by
    unfold Seat.reads; dsimp only; rw [ht]; rfl
  have e₂ (x) : a.take M.i M.W armed (.layer x) = Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$>
      old a.ring (a.proc.take M.i (formOf M.W) [(M.i, key, a.share)] armed x) := by
    unfold Seat.take; dsimp only; rw [ht]; rfl
  rw [takes, e₁, Hop.eval_map, e₂, Hop.eval_map, eval_named w a.ring nm [(M.i, key, a.share)], eval_named w a.ring nm [(M.i, key, a.share)], Fixed.takes,
    under_form, take_free, reads_free]; rfl
theorem falls_batch (w : WishPart) {a : Sealed.OnBytes.Keys.Seat G} {S key K} (ht : a.proc.t = .batch S key K) (nm y x) :
    a.falls M.i M.W (Hop.eval (M.asks b) (a.reads M.i M.W y)) x = let F := M.under b a.ring nm [(M.i, key, a.share)]
      a.proc.falls F.i F.D (F.runs (a.proc.reads F.i F.D F.store.1 y)) x := by
  have e₁ : a.reads M.i M.W y = .layer <$> old a.ring (a.proc.reads M.i (formOf M.W) [(M.i, key, a.share)] y) := by
    unfold Seat.reads; dsimp only; rw [ht]; rfl
  rw [e₁, Hop.eval_map, eval_named w a.ring nm [(M.i, key, a.share)]]
  dsimp only
  rw [under_form, falls_free, reads_free]; rfl
theorem takes_dead {a : Sealed.OnBytes.Keys.Seat G} (h : a.proc.live = false) (armed y) : M.takes b armed a y = none := by
  unfold takes
  generalize Hop.eval (M.asks b) (a.reads M.i M.W y) = x
  cases x with
  | greet => simp only [Seat.take, h, Bool.false_eq_true, false_and, if_false]; rfl
  | layer x =>
    simp only [Seat.take, Proc.take, h, Bool.false_eq_true, false_and, if_false, not_false_eq_true, if_true]
    split_ifs
    · rfl
    · split <;> rfl
theorem using_feeds (w : WishPart) : M.Feeds MakingAt false := by
  intro b d p s a y sh _ _ hp hs S
  rcases s with _ | e
  · cases hs
  have same : update d.procs p (some (.using e)) = d.procs := by rw [← hp, update_eq_self]
  rcases S with ⟨dr, S⟩ | ⟨S, key, K, nm, ht, ow, g, S'⟩
  · have st : e.stands = .dropped := by revert dr; cases e.stands <;> simp
    have dead : a.proc.live = false := by have := S.2.2.2; rwa [st] at this
    rw [takes_dead dead]
    refine ⟨.using e, ?_, .inl ⟨dr, S⟩, fun l => by simp [dead] at l⟩
    simp only [feeds, MoulinHelpedSealed.feeds, st, Option.map_some, same]
  obtain ⟨F, eF⟩ : ∃ F, F = M.under b a.ring nm [(M.i, key, a.share)] := ⟨_, rfl⟩
  have et : e.t = .batch S key K := S'.1.trans ht
  have ef : feeds M.T M.X M.pk M.i d p (.using e) y = (MoulinHelpedSealed.feeds F.N F.X F.i F.store ⟨d.armed, fun _ => some e⟩ p e y).map fun z =>
      ({ word := z.1.1, mark := z.1.2 }, { d with procs := update d.procs p ((z.2.procs p).map .using) }) := by
    obtain ⟨t, r, n, st⟩ := e
    cases et; subst eF; rfl
  have fb (x) := falls_batch (M := M) (b := b) w ht nm y x
  rw [takes_batch w ht nm, ef, ← eF]
  rw [← eF] at g S' fb
  have A : F.Agrees F.BatchAt (readyAt F) ⟨d.armed, fun _ => some e⟩ p a.proc y
      (MoulinHelpedSealed.feeds F.N F.X F.i F.store ⟨d.armed, fun _ => some e⟩ p e y) (F.takes d.armed a.proc y) := by
    rcases st : e.stands with x | ⟨z, ph⟩ | _
    exacts [batches F g _ p e x _ y sh rfl st S', signs F g _ _ p e z ph _ y sh rfl st S', F.agrees_dropped (d := ⟨d.armed, fun _ => some e⟩) rfl st S']
  generalize F.takes d.armed a.proc y = o at A
  rcases o with _ | ⟨x, c⟩
  · obtain ⟨s, es, v, nf⟩ := A
    refine ⟨.using s, ?_, .inr ⟨S, key, K, nm, ht, ow, eF ▸ ⟨g, v⟩⟩, fun l => by rw [fb]; exact nf l⟩
    rw [es, Option.map_some]; dsimp only; rw [update_self]; rfl
  obtain ⟨s, es, v⟩ := A
  have st : s.t = e.t := feeds_task (d := ⟨d.armed, fun _ => some e⟩) rfl es (update_self ..)
  refine ⟨.using s, [], ?_, ?_, .nil⟩
  · rw [es, Option.map_some]; dsimp only
    rw [update_self, List.append_nil, eF, under_form, printed_free]; rfl
  rw [fb]
  subst eF
  exact .inr ⟨S, key, K, nm, v.1.symm.trans (st.trans et), ow, g, v⟩
end Machine
end Refine.MoulinHelpedSealed.Keys
