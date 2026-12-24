import Refine.MoulinHelpedSealed.ChosenMoves.Proof.MoveRepliesTurn
import Refine.MoulinHelpedSealed.Keys.Proof.RepliesLate
/-! # Resharing: the replies past the commit point -/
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
namespace Machine.Move
variable {M : Machine G} {b : Wallet G} {p : Refine.Helped.Reshare.Fixed G} {a : Held G} {H : Here G} {pos : Pos G} {y inner : Bytes} {l : List Dig} {seed : Dig} {s}
theorem Late.waiting {c k} (L : Late M a H c) (g : Given M b p a H pos s y inner l) (w : c.wait = some k) (go : M.i ∈ a.proc.t.receivers) : Waiting M b p a H c k := by
  have st := g.beside.1
  have tk : H.l.task = a.proc.t := g.shown.task.trans st.task.symm
  have n0 : H.l.n ≠ 0 := by have := L.count.2; omega
  obtain ⟨pa, u, v, hl, r⟩ := L.last
  exact ⟨st, g.beside.2.1 (st.depth ▸ n0), tk, tk ▸ g.shown.sound, g.shown.plain.2.1, by simp only [faceOf, L.load], by simp only [lastEntry, L.load, hl]; rfl, w,
    ⟨pa, u, v, hl, r⟩, .inr go, L.task, L.count.1, L.quiet, n0⟩
theorem Late.bad {c} (L : Late M a H c) (r u tags z) (e : (Sessions.took c r u fun j e => tests M b a a.proc.th (faceOf a.proc.memory 0) j e (tags j)) = some (.inl z)) :
    (stepped M b a r u tags).1.1 = .quiet ∧ confirmed (stepped M b a r u tags).2.1 = .nothing := by
  rw [stepped_late L.load, e]; exact ⟨rfl, by simp only [confirmed, L.load, Option.any_some, L.fresh]; rfl⟩
theorem last_iff {H : Here G} {S key ρ} (ht : H.l.task = .reshare S key ρ) (hz : H.l.attempts = 0) (nf : H.l.fast = false) (ne : H.l.task.receivers ≠ ∅) (n3 : 3 ≤ H.l.n)
    (n4 : H.l.n ≠ 3 → H.l.party ∈ H.l.task.receivers) : H.IsLast ↔ H.l.n = 3 ∧ H.l.party ∈ H.l.task.parties := by
  rw [Here.IsLast, fields_move ht hz]
  generalize H.l.n = n at n3 n4
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | omega | simp [fieldsAt, nf, ne, Refine.Helped.mem_news, n4]
theorem key_fast {X : Tables} (kem seed : Dig) (x : MoulinHelped.Cut G) (c tail : Bytes) : (keyAfter X H kem seed x c tail).l.fast = H.l.fast := by
  have T := Helped.took_afterAt X H (Refine.Helped.ShutKey.host kem seed) x c
  show (H.afterAt X _ x c).l.fast = _
  rw [T.link]; rfl
variable (fp : FurtherPart)
include fp
/-- A step S that fits its round leaves from a run c₁ on the points keep, in the state H₁. -/
theorem Waiting.sends_late {O Q β : Type} {R : Q → Type} {c₀ : MoulinHelped.Run G O O Q R β} {k x} (w : Waiting M b p a H c₀ k)
    (g : Given M b p a H pos s y inner l) (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed) {c₁ : Sessions.Phase G} {S kk v keep} {m₀ : Memory G} {H₁ : Here G}
    (e : onCut M b a H x inner = ((sendP (fun _ _ => 0) c₁ (.send S kk)).1, { m₀ with phases := update m₀.phases 0 (some (sendP (fun _ _ => 0) c₁ (.send S kk)).2) }, v))
    (bs : m₀.batch.isSome) (pn : a.proc.past.length + 1 = H.l.n) (own : c₁.own = keep) (pc : c₁.party = M.i) (tc : c₁.transcript.task = a.proc.t)
    (nc : c₁.transcript.past.length = H.l.n + 1) (q : ∀ r ∈ c₁.transcript.past, r.request.1 = []) (so : Refine.Helped.Key.Quiet S.step) (sp : S.spread = false)
    (ft : Fit a.proc.t M.i (H.l.n + 1) S.echo S.lists (S.body keep))
    (tk : H₁.l.task = H.l.task) (hz : H₁.l.attempts = 0) (pa : H₁.l.party = M.i) (hn : H₁.l.n = H.l.n + 1) (sid : H₁.l.sid = H.l.sid)
    (dg : H₁.l.digest = List.ofFn (nextHash M a inner l)) (ks : H₁.keys = H.keys) (rs : c₁.result = none) :
    let H₂ := H₁.sending (S.body keep) S.echo S.lists S.spread S.step
    ∃ u c₂, Sends M b a u false (H₂.messageAt M.X (S.body keep)) (v.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩))
      (M.takes b armed a (.reply y)) ∧ H₁.l.digest = List.ofFn u.proc.th ∧ Standing M b p u H₂ ∧ H₂.l = { H₁.l with last := S.body keep, picks := [] } ∧ c₂.log.head? = some (S, S.body keep) ∧ Paired M u ∧ Late M u H₂ c₂ ∧
      c₂.own = keep ∧ c₂.wait = some kk ∧ u.proc.rid = a.proc.rid := by
  intro H₂
  have el : H₂.l = { H₁.l with last := S.body keep, picks := [] } := Keys.Machine.sending_quiet H₁ _ _ _ _ so
  have t₂ : H₂.l.task = a.proc.t := by rw [el]; exact tk.trans w.task
  have p₂ : H₂.l.party = M.i := by rw [el]; exact pa
  have z₂ : H₂.l.attempts = 0 := by rw [el]; exact hz
  have n₂ : H₂.l.n = H.l.n + 1 := by rw [el]; exact hn
  have la : H₂.l.last = S.body keep := by rw [el]
  have pk : H₂.l.picks = [] := by rw [el]
  have st := w.standing
  let c₂ := (sendP (fun _ _ => 0) c₁ (.send S kk)).2
  have last : Last M c₂ H₂ := ⟨pc, S, c₁.log, by rw [la, ← own]; rfl, rfl, rfl, rfl, pk, sp, by rw [t₂, p₂, n₂, la]; exact ft⟩
  let m : Memory G := { m₀ with phases := update m₀.phases 0 (some c₂) }
  have ld : m.phases 0 = some c₂ := by simp only [m, update_self]
  obtain ⟨sn, sd⟩ := w.sends fp g.suits.laid.ok g.passes g.short hx armed (c₂ := c₂) (m := m) (H₂ := H₂) (v := v) (e.trans (by rw [la, ← own]; rfl)) bs pn
    (by simp only [Proc.waits, movedTo, ld]; rfl) (t₂.trans w.task.symm) z₂ p₂ n₂ (by rw [el]; exact sid) (by rw [el]; exact dg) ks (by simp only [faceOf, ld]) last tc
    (nc.trans n₂.symm) q
  dsimp only at sn sd
  rw [la] at sn
  exact ⟨_, c₂, sn, dg, sd, el, by rw [← own]; rfl, w.paired, ⟨bs, ld, tc, ⟨nc.trans n₂.symm, by rw [n₂, ← pn]; rfl⟩, last, q, rs⟩, own, rfl, rfl⟩
theorem replies_stored {keep} (g : Given M b p a H (.stored keep) s y inner l) (armed) : RepliesAt M b p a H (.stored keep) (M.takes b armed a (.reply y)) inner l seed := by
  obtain ⟨n8, hn, c, L, wt⟩ := g.beside.2.2
  have w := L.waiting g wt (g.beside.1.task ▸ hn)
  refine w.split fp g.suits.laid.ok g.shown.back g.shown.quiet g.passes g.short armed L.bad fun x hx e => w.dead fp g.suits.laid.ok g.passes g.short hx armed ?_
  rw [onCut, stepped_late L.load, e]; dsimp only; rw [if_neg fun u : Departs M.i a.proc.t => u.2 (g.beside.1.task ▸ hn)]; exact ⟨rfl, by simp only [confirmed, update_self]; rfl⟩
omit fp in
theorem heard_same {O Q β : Type} {R : Q → Type} {c : MoulinHelped.Run G O O Q R β} {k x} (w : Waiting M b p a H c k) (n : 3 ≤ H.l.n) : heard M a H x inner = (H.landingAt M.X x (unframe inner).1).r := by
  have d := w.standing.depth
  rw [heard, if_neg (by omega), if_neg (by omega), ← landing_sid (X := M.X) w.n0 (w.standing.begun w.d0).1 x (unframe inner).1]
theorem replies_late {keep k} (g : Given M b p a H (.late keep k) s y inner l) (armed) : RepliesAt M b p a H (.late keep k) (M.takes b armed a (.reply y)) inner l seed := by
  obtain ⟨⟨hn, rs⟩, c, L, ow, wt⟩ := g.beside.2.2
  have st := g.beside.1
  have hn' : M.i ∈ a.proc.t.receivers := st.task ▸ hn
  have w := L.waiting g wt hn'
  have hG := g.suits.laid.ok
  refine w.split fp hG g.shown.back g.shown.quiet g.passes g.short armed L.bad fun x hx e => ?_
  have eo := (stepped_late L.load _ _ _).trans (by rw [e])
  dsimp only at eo
  rw [if_neg fun u : Departs M.i a.proc.t => u.2 hn'] at eo
  have n3 := g.shown.count.1
  have hr := heard_same (x := x) (inner := inner) w n3
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇, -⟩ := Keys.Machine.key_later (X := M.X) w.n0 p.kem seed x (unframe inner).1 (l.flatMap List.ofFn)
  have tf := (key_fast (X := M.X) (H := H) p.kem seed x (unframe inner).1 (l.flatMap List.ofFn)).trans g.shown.plain.2.2
  rw [w.digest g.passes g.short] at t₆
  have go {S kk v} (e : Hop.eval M.X.ora (asking c.own (renumMove (code a.proc.rid) (k (heard M a H x inner) (H.landingAt M.X x (unframe inner).1).lst))) = (.send S kk, v))
      (so : Refine.Helped.Key.Quiet S.step) (sp : S.spread = false) (ft : Fit a.proc.t M.i (H.l.n + 1) S.echo S.lists (S.body keep)) :=
    w.sends_late fp g hx armed (c₁ := { c with transcript := ⟨a.proc.t, heard M a H x inner :: c.transcript.past⟩, wait := none }) (S := S) (kk := kk) (v := v)
      (m₀ := a.proc.memory) (eo.trans (by rw [e])) L.batch L.count.2 ow L.last.1 rfl (congrArg (· + 1) L.count.1)
      (List.forall_mem_cons.2 ⟨rfl, L.quiet⟩) so sp ft t₁ (t₄.trans w.zero) (t₂.trans st.party) t₃ t₅ t₆ t₇ L.fresh
  have dead (e : k (heard M a H x inner) (H.landingAt M.X x (unframe inner).1).lst = .fail) : Drops a (M.takes b armed a (.reply y)) :=
    w.dead fp hG g.passes g.short hx armed ⟨(congrArg (·.1.1) eo).trans (by rw [e]; rfl), (congrArg (confirmed ·.2.1) eo).trans (by
      rw [e]; simp only [confirmed, update_self, Option.any_some]; exact if_neg (by show ¬ c.result.isSome; rw [L.fresh]; nofun))⟩
  have tp := st.task
  have fwd {S kk} (e : k (heard M a H x inner) (H.landingAt M.X x (unframe inner).1).lst = .send S kk) (so : Refine.Helped.Key.Quiet S.step) (sp : S.spread = false)
      (ft : Fit a.proc.t M.i (H.l.n + 1) S.echo S.lists (S.body keep)) (rs : Rests M p (H.l.n + 1) kk) :
      let H₁ := keyAfter M.X H p.kem seed x (unframe inner).1 (l.flatMap List.ofFn); let H₂ := H₁.sending (S.body keep) S.echo S.lists S.spread S.step
      ∃ c, Sends M b a c false (H₂.messageAt M.X (S.body keep)) none (M.takes b armed a (.reply y)) ∧ H₁.l.digest = List.ofFn c.proc.th ∧
        if H₂.IsLast then Resting M b p c ∧ c.proc.depth = 3 else Beside M b p c H₂ (.late keep kk) := by
    intro H₁ H₂
    obtain ⟨u, c₂, sn, dg, sd, el, -, pr, L₂, o₂, w₂, ur⟩ := go (by rw [e]; rfl) so sp ft
    have n₂ : H₂.l.n = H.l.n + 1 := by rw [el]; exact t₃
    have t₂' : H₂.l.task = a.proc.t := by rw [el]; exact t₁.trans w.task
    have li := last_iff (H := H₂) (t₂'.trans st.ht) (by rw [el]; exact t₄.trans w.zero) (by rw [el]; exact tf) (t₂' ▸ st.some) (by omega) fun _ => by rw [t₂', sd.party]; exact hn'
    refine ⟨u, sn, dg, (if_neg fun v => ?_).mpr ⟨sd, fun _ => pr, n₂ ▸ rs, c₂, L₂, o₂, ur ▸ w₂⟩⟩
    have := (li.1 v).1; omega
  have nx {S : Outgoing G OutputShares} : ((keyAfter M.X H p.kem seed x (unframe inner).1 (l.flatMap List.ofFn)).sending (S.body keep) S.echo S.lists S.spread .other).l.n =
    H.l.n + 1 := t₃
  have tw := w.task
  unfold Goes GoesLate
  dsimp only at fwd ⊢
  rw [← hr]
  generalize heard M a H x inner = r at go dead fwd ⊢
  generalize (H.landingAt M.X x (unframe inner).1).lst = v at go dead fwd ⊢
  generalize keyAfter M.X H p.kem seed x (unframe inner).1 (l.flatMap List.ofFn) = H' at go nx t₁ fwd ⊢
  rw [tp] at go tw fwd
  rcases rs with ⟨n, rfl⟩ | ⟨j, d, z, hj, n, rfl⟩
  · unfold afterSum at fwd ⊢
    rw [if_pos hn, Refine.Helped.Reshare.tested, Refine.Helped.Tags.tagTest_eq] at fwd ⊢
    exact fwd rfl trivial rfl (by rw [n]; exact fit_test hn (k := 1) (by omega) ..) ⟨hn, .inr ⟨1, _, [], by omega, by rw [n], rfl⟩⟩
  · unfold Refine.Helped.Reshare.afterList at go dead fwd ⊢
    rw [Refine.Helped.Tags.rest_eq _ _ _ _ _ _ _ _ hj] at go dead fwd ⊢
    cases hf : fit G.point p.t.testers (p.t.degree true) v <;> rw [hf] at go dead fwd
    · exact dead rfl
    simp only [Option.elim_some] at go dead fwd ⊢
    split_ifs at go dead fwd ⊢ with c₁ c₂
    · exact fwd rfl trivial rfl (by rw [n, Nat.add_assoc]; exact fit_test hn (k := j + 1) (by omega) ..) ⟨hn, .inr ⟨j + 1, _, _, by omega, by omega, rfl⟩⟩
    swap; · exact dead rfl
    intro _ _
    have n7 : H.l.n = 7 := by omega
    obtain ⟨u, c₂, sn, dg, sd, -, -, pr, L₂, o₂, w₂, ur⟩ := go rfl trivial rfl (n7 ▸ fit_store hn keep)
    rw [t₁, tw]
    rw [ow] at sn
    exact ⟨(cut_cut ..).symm, hn, u, sn, sd, fun _ => pr, (nx (S := storing' p.t)).trans (by rw [n7]), hn, c₂, L₂, ur ▸ w₂⟩
end Machine.Move
end Refine.MoulinHelpedSealed.ChosenMoves
