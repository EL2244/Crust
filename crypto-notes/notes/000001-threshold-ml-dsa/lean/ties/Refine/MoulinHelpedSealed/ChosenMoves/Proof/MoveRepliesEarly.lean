import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveRepliesLate
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Wishes
import Refine.MoulinHelpedSealed.Proof.RepliesEarly
/-! # Resharing: the replies up to the commit point -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le number nums
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here taskParts Sound RoundOk isTagged partyList greeted afterFirst)
open Refine.Helped.ShutKey (keyAfter greeting)
open Refine.Helped.ShutMove (InnerAt Shown listedKey)
open Refine.Helped.Reshare (Pos kept summing afterSum afterGreet afterDeal afterLock dealing locking moved storing' afterStore)
open MoulinHelped.Sealed.OnBytes (unframe total Mark Face tagIn Listing lastEntry commits faceAt others bytesOf hashIn xofIn prfIn Label want)
open MoulinHelped.ByteBlame.Road.Sight (Alike KeysAlike)
open MoulinHelped.Sessions (Memory Mac pairOf)
open Refine.MoulinHelpedSealed.Ev (sendP tookLate)
open Refine.HelpedLayer (first)
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}
open Rounds
open MoulinHelped.ByteBlame.Road.Sight (Reads Outs)
namespace Machine.Move
variable {M : Machine G} {b b' : Wallet G} {p : Refine.Helped.Reshare.Fixed G} {a : Held G} {H : Here G} {pos : Pos G} {y inner : Bytes} {l : List Dig} {seed : Dig} {s}
/-- The steps up to the commit point read what is alike. -/
theorem reads_move (hG : G.Ok) (ok : p.t.Ok) (i : Party G) : (∀ o o', Alike p.t i o o' → (dealing p.t i).body o = (dealing p.t i).body o') ∧ Outs p.t i (kept p.t) := by
  have := reads_second (i := i) hG ok
  rw [Refine.Helped.Reshare.first_eq (h := ok.2.2.2.2.2.ne_empty)] at this
  exact ⟨this.1, (this.2 {} 0).2 {} 0⟩
theorem Early.waiting {c k} (e : Early M a H c) (g : Given M b p a H pos s y inner l) (w : c.wait = some k) (n : H.l.n < 3) : Waiting M b p a H c k := by
  have st := g.beside.1
  have tk : H.l.task = a.proc.t := g.shown.task.trans st.task.symm
  have n0 : H.l.n ≠ 0 := by have := e.count; omega
  obtain ⟨pa, u, v, hl, r⟩ := e.last
  exact ⟨st, g.beside.2.1 (st.depth ▸ n0), tk, tk ▸ g.shown.sound, g.shown.plain.2.1, by simp only [faceOf, e.phases, e.batch, if_true],
    by simp only [lastEntry, e.phases, e.batch, hl]; rfl, w, ⟨pa, u, v, hl, r⟩, .inl n, by rw [e.transcript], by rw [e.transcript, e.count]; simp,
    by rw [e.transcript]; exact Fixed.quiet_snoc e.quiet, n0⟩
theorem replies_early (fp : FurtherPart) {k lock} (g : Given M b p a H (.early k lock) s y inner l) (n0 : H.l.n ≠ 0) (armed) :
    RepliesAt M b p a H (.early k lock) (M.takes b armed a (.reply y)) inner l seed := by
  obtain ⟨c, e, wt, rs⟩ := (if_neg n0).mp g.beside.2.2
  have w := e.waiting g wt (by omega)
  have st := w.standing; have hG := g.suits.laid.ok; have tp := st.task
  have mi : M.i ∈ a.proc.t.parties ∪ a.proc.t.receivers := tp ▸ st.member
  refine w.split fp hG g.shown.back g.shown.quiet g.passes g.short armed (fun r u tags z q => by rw [stepped_early e.batch (e.phases 0), q]; exact ⟨rfl, by simp only [confirmed, e.phases 0]; rfl⟩) fun x hx q₀ => ?_
  have eo := (stepped_early e.batch (e.phases 0) _ _ _).trans (by rw [q₀])
  dsimp only at eo
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, t₁₀⟩ := Keys.Machine.key_later (X := M.X) n0 p.kem seed x (unframe inner).1 (l.flatMap List.ofFn)
  have tf := (key_fast (X := M.X) (H := H) p.kem seed x (unframe inner).1 (l.flatMap List.ofFn)).trans g.shown.plain.2.2
  rw [w.digest g.passes g.short] at t₆
  have rq : (heard M a H x inner).request.1 = [] := rfl
  have sends := @w.sends _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fp hG g.passes g.short hx armed
  have late := @w.sends_late _ _ _ _ _ _ _ _ _ _ _ fp _ _ _ _ _ _ _ g hx armed
  unfold Goes
  dsimp only
  generalize keyAfter M.X H p.kem seed x (unframe inner).1 (l.flatMap List.ofFn) = H' at *
  generalize hc₁ : ({ c with
    transcript := ⟨a.proc.t, heard M a H x inner :: c.transcript.past⟩, wait := none
    own := ⟨c.own.streams, a.proc.t.receives c.transcript.past.length c.own.received ((H.linkAt M.X x (unframe inner).1).received x), c.own.dither⟩ } : Sessions.Batch G) = c₁ at eo
  have tr₁ : c₁.transcript = ⟨a.proc.t, (heard M a H x inner :: a.proc.past) ++ [({} : Broadcast G)]⟩ := by rw [← hc₁, e.transcript]; rfl
  have pa₁ : c₁.party = M.i := by rw [← hc₁]; exact e.last.1
  have len₁ : c₁.transcript.past.length = H.l.n + 1 := by rw [tr₁, e.count]; simp
  have str : c₁.own.streams = c.own.streams := by rw [← hc₁]
  have al : Alike a.proc.t M.i c₁.own H'.own := ⟨by rw [str, t₉]; exact e.own.keys, by rw [← hc₁, t₁₀, w.count, w.task, e.own.handed]; rfl,
    fun n hn => by rw [tp] at hn; simp [Linking.Step.seedCount, Task.candidates, Task.attempts, Task.audits, Task.slots] at hn⟩
  have qt : ∀ r ∈ c₁.transcript.past, r.request.1 = [] := tr₁ ▸ Fixed.quiet_snoc (List.forall_mem_cons.2 ⟨rq, e.quiet⟩)
  rcases rs with ⟨n1, rfl⟩ | ⟨n2, rfl⟩
  · let m := locking p.t
    have el := Fixed.sent_facts H' (m := m) (.inr rfl)
    have tk' : (H'.sent' m).l.task = a.proc.t := by rw [el]; exact t₁.trans w.task
    have pt' : (H'.sent' m).l.party = M.i := by rw [el]; exact t₂.trans st.party
    have n' : (H'.sent' m).l.n = H.l.n + 1 := by rw [el]; exact t₃
    have z' : (H'.sent' m).l.attempts = 0 := by rw [el]; exact t₄.trans w.zero
    have pk : (H'.sent' m).l.picks = [] := by rw [el]
    have la : (H'.sent' m).l.last = m.body c₁.own := by rw [el]; rfl
    let c₂ := Sessions.next c₁ c₁.own (.send m (afterLock p.t)); let mem : Memory G := { a.proc.memory with batch := some c₂ }
    have last : Last M c₂ (H'.sent' m) := ⟨pa₁, m, _, by rw [la]; rfl, rfl, rfl, rfl, pk, rfl, by rw [tk', pt', n', n1, la, tp]; exact fit_lock (tp ▸ mi) _⟩
    obtain ⟨sn, sd⟩ := sends (c₂ := c₂) (m := mem) (H₂ := H'.sent' m) (v := none) (eo.trans (by rw [la]; rfl)) rfl e.count.symm
      (by simp only [Proc.waits, movedTo, mem, e.phases]; rfl) (tk'.trans w.task.symm) z' pt' n' (by rw [el]; exact t₅) (by rw [el]; exact t₆) t₇
      (by simp only [faceOf, mem, e.phases, if_true]) last (congrArg (·.task) tr₁) (len₁.trans n'.symm) qt
    dsimp only at sn sd
    refine ⟨_, sn, sd, fun _ => w.paired, (if_neg (show (H'.sent' m).l.n ≠ 0 by omega)).mpr ⟨c₂, ⟨rfl, e.phases, tr₁, by rw [n', e.count]; rfl, last, al, List.forall_mem_cons.2 ⟨rq, e.quiet⟩,
      fun j u v => ?_⟩, rfl, .inr ⟨n'.trans (by rw [n1]), rfl⟩⟩⟩
    show (c₁.own.streams j).1 .online = (H'.own.streams j).1 .online ∧ (c₁.own.streams j).2 .online = (H'.own.streams j).2 .online
    rw [str, t₉]; exact e.pads j u v
  · intro _
    have pad : padOver M.i (p.t.padSet M.i) c₁.own.streams .online = padOver M.i (p.t.padSet M.i) H'.own.streams .online := by
      unfold padOver
      refine if_congr Iff.rfl (sum_congr rfl fun j u => ?_) rfl
      have := e.pads j (tp ▸ (show p.t.padSet M.i ⊆ everyone p.t by unfold Task.padSet; split; exacts [subset_union_right, subset_union_left]) (mem_of_mem_erase u)) (ne_of_mem_erase u)
      rw [str, t₉, this.1, this.2]
    have tw : H'.l.task = p.t := t₁.trans (w.task.trans tp)
    have pw : H'.l.party = M.i := t₂.trans st.party
    have en : entered M.i a.proc.t a.proc.memory a.share a.proc.rid 0 c₁ (kept p.t) =
        onward a.proc.t { a.proc.memory with batch := some c₁ } ⟨M.i, c₁.transcript, Refine.Helped.Reshare.keepAt H' p.share, [], none, none⟩
          ((fun _ => none) <$> resharing p.t M.i p.key p.ρ (code a.proc.rid)) := by
      rw [Refine.Helped.Reshare.keepAt, tw, pw, ← (reads_move hG st.ok M.i).2 _ _ (tp ▸ al), ← pad, st.fixed.2.2, tp]; rfl
    dsimp only [afterLock] at eo
    rw [en, eval_onward, moving_renum] at eo
    obtain ⟨u, c₂, sn, dg, sd, el, lg, pr, L₂, o₂, w₂, ur⟩ := late (c₁ := ⟨M.i, c₁.transcript, Refine.Helped.Reshare.keepAt H' p.share, [], none, none⟩) (v := none)
      (m₀ := { a.proc.memory with batch := some c₁ }) (H₁ := Refine.Helped.Reshare.passed H') eo rfl e.count.symm rfl rfl (congrArg (·.task) tr₁) len₁ qt trivial rfl
      (by rw [n2]; exact fit_plain 3 (.inr rfl) _) t₁ (t₄.trans w.zero) pw t₃ t₅ t₆ t₇ rfl
    unfold GoesLate
    dsimp only
    rw [tw, pw]
    refine ⟨u, sn, dg, ?_⟩
    generalize (Refine.Helped.Reshare.passed H').sending _ _ _ _ _ = H₂ at sd el L₂ ⊢
    have n₂ : H₂.l.n = 3 := by rw [el]; exact t₃.trans (by rw [n2])
    have t₂' : H₂.l.task = p.t := by rw [el]; exact tw
    have li := last_iff (H := H₂) t₂' (by rw [el]; exact t₄.trans w.zero) (by rw [el]; exact tf) (by rw [t₂', ← tp]; exact st.some) n₂.ge fun v => (v n₂).elim
    rw [t₂', sd.party] at li
    have d₃ : u.proc.depth = 3 := sd.depth.trans n₂
    split_ifs with v
    · obtain ⟨lx, ls⟩ : ∃ ls, c₂.log = (summing p.t M.i p.ρ, (summing p.t M.i p.ρ).body (Refine.Helped.Reshare.keepAt H' p.share)) :: ls := List.head?_eq_some_iff.1 lg
      exact ⟨⟨sd.task, sd.ok, (li.1 v).2, tp ▸ w.sound, sd.live, .inl d₃, sd.owns, sd.new, pr, L₂.batch, c₂, _, _, _, _, L₂.load, L₂.last.1, w₂, ls, rfl, rfl,
        L₂.count.1.trans (n₂.trans d₃.symm)⟩, d₃⟩
    · exact ⟨sd, fun _ => pr, ⟨(mem_union.1 st.member).resolve_left fun o => v (li.2 ⟨n₂, o⟩), .inl ⟨n₂, rfl⟩⟩, c₂, L₂, o₂, ur ▸ w₂⟩

/-! ## An age, a larger wallet, and inputs that are refused -/
theorem Beside.aged (h : Beside M b p a H pos) (n : ℕ) : Beside M b p { a with proc.age := n } H pos := by
  obtain ⟨s, pr, q⟩ := h
  refine ⟨⟨s.task, s.ok, s.member, s.fixed, s.listed, s.live, s.depth, s.waits, s.party, s.owns, s.new, s.self, s.begun⟩, pr, ?_⟩
  have lt {c} (e : Late M a H c) : Late M { a with proc.age := n } H c := ⟨e.batch, e.load, e.task, e.count, e.last, e.quiet, e.fresh⟩
  cases pos with
  | early k =>
    by_cases z : H.l.n = 0
    · obtain ⟨e, r⟩ := (if_pos z).mp q
      exact (if_pos z).mpr ⟨⟨e.batch, e.phases, e.past, e.parts, e.knows, e.state, e.fresh, e.keys, e.sent⟩, r⟩
    · obtain ⟨c, e, r⟩ := (if_neg z).mp q
      exact (if_neg z).mpr ⟨c, ⟨e.batch, e.phases, e.transcript, e.count, e.last, e.own, e.quiet, e.pads⟩, r⟩
  | late keep k => obtain ⟨u, c, e, r⟩ := q; exact ⟨u, c, lt e, r⟩
  | stored => obtain ⟨u, v, c, e, r⟩ := q; exact ⟨u, v, c, lt e, r⟩
theorem Beside.lasts (wp : WishPart) (h : Beside M b p a H pos) (gr : Grows b b') : Beside M b' p a H pos := by
  obtain ⟨s, pr, q⟩ := h
  obtain ⟨ow, ky, -⟩ := (wp G M b).2.2.2.1 b' a.ring gr s.owns
  refine ⟨⟨s.task, s.ok, s.member, s.fixed, s.listed, s.live, s.depth, s.waits, s.party, ow, s.new, s.self, fun z => by simpa only [ky] using s.begun z⟩, pr, ?_⟩
  cases pos with
  | early k =>
    by_cases z : H.l.n = 0
    · obtain ⟨e, r⟩ := (if_pos z).mp q
      exact (if_pos z).mpr ⟨⟨e.batch, e.phases, e.past, e.parts, ⟨M.knows_grows gr e.knows.1, M.knows_grows gr e.knows.2⟩, e.state, e.fresh, by simpa only [ky] using e.keys,
        fun j m => ⟨(e.sent j m).1, by have := (e.sent j m).2; split_ifs at this ⊢; exacts [this, gr.2.1.subset this]⟩⟩, r⟩
    · exact (if_neg z).mpr ((if_neg z).mp q)
  | late keep k => exact q
  | stored => exact q
theorem steps_other {S key ρ} (ht : a.proc.t = .reshare S key ρ) (armed) {y : Feed} (h : ¬ (y matches .reply _)) : M.steps b armed a y = (none, b) := by
  have e : a.reads M.i M.W y = pure (.layer .pass) := by
    unfold Sealed.OnBytes.ChosenMoves.Seat.reads
    dsimp only
    rw [if_neg (by rw [ht]; simp)]
    cases y <;> first | rfl | exact (h rfl).elim
  have t : a.take M.i M.W armed (.layer .pass) = pure none := by
    unfold Sealed.OnBytes.ChosenMoves.Seat.take
    dsimp only
    rw [if_neg (by rw [ht]; simp)]
  rw [steps, e, pure_bind, t]; rfl
end Machine.Move
end Refine.MoulinHelpedSealed.ChosenMoves
