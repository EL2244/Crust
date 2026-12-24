import Refine.MoulinSealedBound.Chosen.Proof.Committee
import Refine.MoulinSealedBound.Chosen.Proof.Same
import Refine.MoulinSealedBound.Proof.Batch
import Refine.MoulinSealedBound.Proof.Online
import Refine.MoulinSealedBound.Proof.Transfer
/-! # Later calls on batches and online phases -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open MoulinMajority.Sealed.OnBytes (Form Input Admits)
variable {G : Setup} {α : Type}
theorem signs (F : Fixed G Unit) (g : F.Good) (B) : F.Signs B (Online.ReadyAt F) := fun d q s b phases a y hy hq e ⟨s1, s2, s3, hr⟩ => by
  rw [e] at hr
  obtain ⟨H, c, p, h, hs⟩ := hr
  have pass {y} (u : F.runs (a.reads F.i F.D F.store.1 y) = .pass) (v : MoulinSealedBound.feeds F.N F.X F.store d q s y = some ((.nothing, none), d)) :
      F.Agrees B (Online.ReadyAt F) d q a y (MoulinSealedBound.feeds F.N F.X F.store d q s y) (F.takes d.armed a y) := by rw [Online.takes_pass _ u, v]; rfl
  have r := Online.is_ready h
  cases y with
  | reply y => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [MoulinSealedBound.feeds, e])
  | handed y => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [MoulinSealedBound.feeds, e])
  | stop => exact pass (by simp only [Proc.reads, r, if_true]; rfl) (by simp only [MoulinSealedBound.feeds, e])
  | sign k y => exact Online.sign_runs g h hs hy hq ⟨s1, s2, s3⟩ e
  | online k y => exact Online.online_runs g h hs hy ⟨s1, s2, s3⟩ e
theorem batches (F : Fixed G Unit) (g : F.Good) : F.Batches F.BatchAt (Online.ReadyAt F) := fun d p e s a y sh _ st S => by
  have I := Refine.Moulin.Shut.inner_holds G F.X g.suits.laid g.suits.wide
  obtain ⟨o, key, v, H, pl, n, h⟩ : F.BatchAt s a := by have := S.2.2.2; rwa [st] at this
  cases y with
  | reply y => exact Fixed.batch_reply g I S st o h (replies G Unit F g) n sh fun b a H c p h e => ⟨H, c, p, h, e⟩
  | handed y => exact Fixed.batch_handed g S st o h sh
  | stop => exact Fixed.batch_stop g I S st o n h
  | sign k y => rw [Fixed.batch_sign h]; simp only [Fixed.Agrees, MoulinSealedBound.feeds, st]
  | online k y => rw [Fixed.batch_online h]; simp only [Fixed.Agrees, MoulinSealedBound.feeds, st]
/-- The steps of a process read neither the set-up nor the parser of tasks. -/
theorem take_free (D : Form G Unit) (p τ) (a : Proc G) (i l armed x) : a.take i ⟨p, D.level, { D.wire with task := τ }⟩ l armed x = a.take i D l armed x := by
  cases x <;> rfl
theorem reads_free (D : Form G Unit) (p τ) (a : Proc G) (i l y) : a.reads i ⟨p, D.level, { D.wire with task := τ }⟩ l y = a.reads i D l y := by
  cases y <;> rfl
theorem printed_free (D : Form G Unit) (p τ) (i f w) : printed (V := Unit) i ⟨p, D.level, { D.wire with task := τ }⟩ f w = printed i D f w := by
  cases w <;> rfl
theorem admits_one {i : Party G} {key v} {t : MoulinMajority.Task G} (h : Admits i [(i, key, v)] t) : ∃ S K, t = .batch S key K := by
  obtain ⟨-, b, m, s⟩ := h
  rcases t with _ | ⟨S, key', K⟩ | _ <;> try cases b
  refine ⟨S, K, ?_⟩
  by_contra n
  have : key ≠ key' := fun e => n (by rw [e])
  simp [Sessions.share, State.share, m, this] at s
namespace Machine
variable {M : Machine G} {b : Purse G} {MakingAt}
theorem under_form (z κ nm l) : (M.inside b z κ nm l).D = ⟨(M.inside b z κ nm l).D.driver, (formOf M.W).level, { (formOf M.W).wire with task := (M.inside b z κ nm l).D.wire.task }⟩ := rfl
/-- The committee counts only for the labels of nonces and secrets, and the machine's own label is its key. -/
theorem inside_asks (hS : Suits M.T G M.X.K) {z} (hz : M.Lists z) (κ nm l) (x : Want G) (h : Mild x) : (M.under b κ nm l).asks x = (M.inside b z κ nm l).asks x := by
  have k : (M.under b κ nm l).N.key M.i = (M.inside b z κ nm l).N.key M.i := (hz.own hS).trans (hz.keys _ hz.member).symm
  have n (d p) : (M.under b κ nm l).point (.nonce d M.i p) = (M.inside b z κ nm l).point (.nonce d M.i p) := by
    simp only [Fixed.point, Setting.value, Setting.input]; rw [k]; rfl
  have s (d p) : (M.under b κ nm l).point (.secret d M.i p) = (M.inside b z κ nm l).point (.secret d M.i p) := by
    simp only [Fixed.point, Setting.value, Setting.input]; rw [k]; rfl
  have o (x : Point G) (h : Mild (.pub x)) : (M.under b κ nm l).point x = (M.inside b z κ nm l).point x := by
    rcases x with (_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, _, _ | _⟩ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact h.elim
  cases x with
  | pub x => exact o x h
  | nonce u => exact (congrArg (fun d => (M.under b κ nm l).point (.nonce d M.i _)) (o (.draw ..) trivial)).trans (n ..)
  | seeds u th =>
    exact (congrArg (fun d => (M.under b κ nm l).point (.seeds d th M.i)) ((congrArg (fun d => (M.under b κ nm l).point (.secret d M.i _)) (o (.draw ..) trivial)).trans (s ..))).trans (o (.seeds ..) trivial)
  | ora => rfl
  | hash x => exact o (.hash _) trivial
  | runKey => exact o (.keyed ..) trivial
  | tag => exact o (.keyed ..) trivial
  | check j th e y => exact congrArg (fun v => decide (y = v)) (o (.keyed _ (.echo j M.i th e)) trivial)
  | expects => rfl
  | due => rw [Fixed.asks_due, Fixed.asks_due]; rfl
  | close => rw [Fixed.asks_close, Fixed.asks_close]; rfl
theorem eval_named (w : WishPart) (κ nm l) (p : Steps G α) : Hop.eval (M.asks b) (old κ p) = (M.under b κ nm l).runs p := by
  rw [old, Hop.eval_via]
  exact congrArg (Hop.eval · p) (funext fun x => (w G M b).2.2.1 κ nm l x)
theorem takes_batch (w : WishPart) (hS : Suits M.T G M.X.K) {z} (hz : M.Lists z) {a : Sealed.OnBytes.Chosen.Seat G} {S key K} (ht : a.proc.t = .batch S key K) (nm armed y) :
    M.takes b armed a y = ((M.inside b z a.ring nm [(M.i, key, a.share)]).takes armed a.proc y).map fun z => (z.1, { a with proc := z.2 }, none) := by
  have e₁ : a.reads M.i M.W y = .layer <$> old a.ring (a.proc.reads M.i (formOf M.W) [(M.i, key, a.share)] y) := by
    unfold Seat.reads; dsimp only; rw [ht]; rfl
  have e₂ (x) : a.take M.i M.W armed (.layer x) = Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$>
      old a.ring (a.proc.take M.i (formOf M.W) [(M.i, key, a.share)] armed x) := by
    unfold Seat.take; dsimp only; rw [ht]; rfl
  rw [takes, e₁, Hop.eval_map, e₂, Hop.eval_map, eval_named w a.ring nm [(M.i, key, a.share)], eval_named w a.ring nm [(M.i, key, a.share)], Fixed.takes,
    under_form, take_free, reads_free, Fixed.runs, Fixed.runs, (same_reads (inside_asks hS hz _ nm _) ..).1, (same_take (inside_asks hS hz _ nm _) ..).1]; rfl
theorem takes_dead {a : Sealed.OnBytes.Chosen.Seat G} (h : a.proc.live = false) (armed y) : M.takes b armed a y = none := by
  unfold takes
  generalize Hop.eval (M.asks b) (a.reads M.i M.W y) = x
  cases x with
  | greet => simp only [Seat.take, h, Bool.false_eq_true, false_and, if_false]; rfl
  | layer x =>
    simp only [Seat.take, Proc.take, h, Bool.false_eq_true, false_and, if_false, not_false_eq_true, if_true]
    split_ifs
    · rfl
    · split <;> rfl
theorem using_feeds (w : WishPart) (hS : Suits M.T G M.X.K) : M.Feeds MakingAt false := by
  intro b d p s a y sh _ _ hp hs S
  rcases s with _ | e
  · cases hs
  have same : update d.procs p (some (.using e)) = d.procs := by rw [← hp, update_eq_self]
  rcases S with ⟨dr, S⟩ | ⟨S, key, K, nm, z, ht, ow, hz, g, S'⟩
  · have st : e.stands = .dropped := by revert dr; cases e.stands <;> simp
    have dead : a.proc.live = false := by have := S.2.2.2; rwa [st] at this
    rw [takes_dead dead]
    simp only [Agrees, feeds, MoulinSealedBound.feeds, st, Option.map_some, same]
  obtain ⟨F, eF⟩ : ∃ F, F = M.inside b z a.ring nm [(M.i, key, a.share)] := ⟨_, rfl⟩
  have et : e.t = .batch S key K := S'.1.trans ht
  have ef : feeds M.T M.X M.pk M.i d p (.using e) y = (MoulinSealedBound.feeds F.N F.X F.store ⟨d.armed, fun _ => some e⟩ p e y).map fun z =>
      ({ word := z.1.1, mark := z.1.2 }, { d with procs := update d.procs p ((z.2.procs p).map .using) }) := by
    obtain ⟨t, r, n, st⟩ := e
    cases et; subst eF; rfl
  rw [takes_batch w hS hz ht nm, ef, ← eF]
  rw [← eF] at g S'
  have A : F.Agrees F.BatchAt (Online.ReadyAt F) ⟨d.armed, fun _ => some e⟩ p a.proc y
      (MoulinSealedBound.feeds F.N F.X F.store ⟨d.armed, fun _ => some e⟩ p e y) (F.takes d.armed a.proc y) := by
    rcases st : e.stands with x | ⟨z, ph⟩ | _
    exacts [batches F g _ p e x _ y sh rfl st S', signs F g _ _ p e z ph _ y sh rfl st S', F.agrees_dropped (d := ⟨d.armed, fun _ => some e⟩) st S']
  generalize F.takes d.armed a.proc y = o at A
  rcases o with _ | ⟨x, c⟩
  · rw [show MoulinSealedBound.feeds F.N F.X F.store _ p e y = _ from A]
    simp only [Agrees, Option.map_some, Option.map_none, same]
  obtain ⟨s, es, v⟩ := A
  refine ⟨.using s, [], ?_, ?_, .nil, nofun⟩
  · rw [es, Option.map_some]; dsimp only
    rw [update_self, List.append_nil, eF, under_form, printed_free]; rfl
  have goes (ad : Admits F.i F.store.1 c.t) : M.Seated b MakingAt (.using s) { { a with proc := c } with proc.age := if c.depth = 0 then 0 else a.proc.age + 1 } := by
    subst eF
    obtain ⟨S₁, K₁, e₁⟩ := admits_one ad
    exact .inr ⟨S₁, key, K₁, nm, z, e₁, ow, hz, g, v⟩
  have v4 := v.2.2.2
  rcases st : s.stands with x | ⟨z, ph⟩ | _ <;> rw [st] at v4
  · obtain ⟨-, _, _, _, _, -, h⟩ := v4; exact goes h.ok
  · obtain ⟨_, _, _, h, -⟩ := v4; exact goes h.ok
  · exact .inl ⟨by rw [st], v.1, v.2.1, v.2.2.1, by rw [st]; exact v4⟩
end Machine
end Refine.MoulinSealedBound.Chosen
