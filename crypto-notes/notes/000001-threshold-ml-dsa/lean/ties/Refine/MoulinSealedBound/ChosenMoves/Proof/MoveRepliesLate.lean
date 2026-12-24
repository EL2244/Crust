import Refine.MoulinSealedBound.ChosenMoves.Proof.MoveRepliesTurn
import Refine.MoulinSealedBound.Keys.Proof.RepliesBase
/-! # Resharing: the replies past the commit point -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le number nums
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinSealedBound.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Refine.Moulin (Here taskParts Sound RoundOk isTagged partyList greeted afterFirst)
open Refine.Moulin.ShutKey (keyAfter greeting)
open Refine.Moulin.ShutMove (InnerAt Shown listedKey)
open Refine.Moulin.Reshare (Pos kept summing afterSum afterGreet afterDeal afterLock afterCoin afterRows dealing locking coining rowing moved storing' afterStore)
open MoulinMajority.Sealed.OnBytes (unframe total Mark Face tagIn Listing lastEntry commits faceAt others bytesOf hashIn xofIn prfIn Label want)
open MoulinMajority.ByteBlame.Road.Sight (Alike KeysAlike)
open MoulinMajority.Sessions (Memory Mac pairOf)
open MoulinMajority.Sealed.Core (sendP)
open Refine.MoulinSealed (first)
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}
open Rounds
namespace Machine.Move
variable {M : Machine G} {b : Wallet G} {p : Refine.Moulin.Reshare.Fixed G} {a : Held G} {H : Here G} {pos : Pos G} {y inner : Bytes} {l : List Dig} {seed : Dig} {s}
theorem Late.waiting {c k} (L : Late M a H c) (g : Given M b p a H pos s y inner l) (w : c.wait = some k) (go : H.l.n ≠ 5 ∨ M.i ∈ a.proc.t.receivers) : Waiting M b p a H c k := by
  have st := g.beside.1
  have tk : H.l.task = a.proc.t := g.shown.task.trans st.task.symm
  have n0 : H.l.n ≠ 0 := by have := L.count.2; omega
  obtain ⟨pa, u, v, hl, r⟩ := L.last
  exact ⟨st, g.beside.2.1 (st.depth ▸ n0), tk, tk ▸ g.shown.flies.ok.sound, g.shown.plain.2, by simp only [faceOf, L.load], by simp only [lastEntry, L.load, hl]; rfl, w,
    ⟨pa, u, v, hl, r⟩, go, L.task, L.count.1, L.quiet, n0⟩
theorem Late.bad {c} (L : Late M a H c) (r u tags z) (e : (Sessions.took c r u fun j e => tests M b a a.proc.th (faceOf a.proc.memory 0) j e (tags j)) = some (.inl z)) :
    (stepped M b a r u tags).1.1 = .quiet ∧ confirmed (stepped M b a r u tags).2.1 = .nothing := by
  rw [stepped_late L.load, e]; exact ⟨rfl, by simp only [confirmed, L.load, Option.any_some, L.fresh]; rfl⟩
theorem last_iff {H : Here G} {S key ρ} (ht : H.l.task = .reshare S key ρ) (hz : H.l.attempts = 0) (hi : H.l.party ∈ everyone H.l.task) (n6 : H.l.n = 6 → H.l.party ∈ H.l.task.receivers) :
    H.IsLast ↔ H.l.party ∉ H.l.task.receivers ∧ H.l.n = 5 := by
  have k : H.l.task.slots = 0 := by rw [ht]; rfl
  have m := all_mem.2 hi
  rw [Here.IsLast, fields_move ht hz]
  generalize H.l.n = n at n6
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [fieldsAt, m, k, hz, Refine.Moulin.mem_news]
  exact n6 rfl
variable (fp : FurtherPart)
include fp
/-- A step S that fits its round leaves from a run c₁ on the points keep, in the state H₁. -/
theorem Waiting.sends_late {O Q β : Type} {R : Q → Type} {c₀ : MoulinMajority.Run G O O Q R β} {k x} (w : Waiting M b p a H c₀ k)
    (g : Given M b p a H pos s y inner l) (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed) {c₁ : Sessions.Phase G} {S kk v keep} {m₀ : Memory G} {H₁ : Here G}
    (e : onCut M b a H x inner = ((sendP (fun _ _ => 0) c₁ (.send S kk)).1, { m₀ with phases := update m₀.phases 0 (some (sendP (fun _ _ => 0) c₁ (.send S kk)).2) }, v))
    (bs : m₀.batch.isSome) (pn : a.proc.past.length + 1 = H.l.n) (own : c₁.own = keep) (pc : c₁.party = M.i) (tc : c₁.transcript.task = a.proc.t)
    (nc : c₁.transcript.past.length = H.l.n + 1) (q : ∀ r ∈ c₁.transcript.past, r.request.1 = []) (so : S.step = .other) (sp : S.spread = false)
    (ft : Fit a.proc.t M.i (H.l.n + 1) S.echo S.lists (S.body keep)) (n6 : H.l.n = 5 → M.i ∈ a.proc.t.receivers)
    (tk : H₁.l.task = H.l.task) (hz : H₁.l.attempts = 0) (pa : H₁.l.party = M.i) (hn : H₁.l.n = H.l.n + 1) (sid : H₁.l.sid = H.l.sid)
    (dg : H₁.l.digest = List.ofFn (nextHash M a inner l)) (ks : H₁.keys = H.keys) (rs : c₁.result = none) :
    let H₂ := H₁.sending (S.body keep) S.echo S.lists S.spread S.step
    ∃ u c₂, Sends M b a u H₂.IsLast (H₂.messageAt M.X (S.body keep)) (v.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩))
      (M.takes b armed a (.reply y)) ∧ H₁.l.digest = List.ofFn u.proc.th ∧ (¬ H₂.IsLast → Standing M b p u H₂ ∧ (H.l.n = 4 → M.i ∈ p.t.receivers)) ∧ (H₂.IsLast → H.l.n = 4) ∧ Paired M u ∧ Late M u H₂ c₂ ∧
      c₂.own = keep ∧ c₂.wait = some kk ∧ u.proc.rid = a.proc.rid := by
  intro H₂
  have el : H₂.l = { H₁.l with last := S.body keep, picks := [] } := by simp only [H₂, so]; rfl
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
  have li := last_iff (t₂.trans st.ht) z₂ (by rw [t₂, p₂, st.task]; exact st.member) (by rw [t₂, p₂, n₂]; exact fun u => n6 (by omega))
  rw [t₂, p₂] at li
  dsimp only at sn sd
  rw [← decide_eq_decide.2 li] at sn sd
  rw [la] at sn
  exact ⟨_, c₂, sn, dg, fun n => ⟨sd fun u => n (li.2 u), fun u => st.task ▸ by_contra fun v => n (li.2 ⟨v, by omega⟩)⟩, fun u => by have := (li.1 u).2; omega, w.paired,
    ⟨bs, ld, tc, ⟨nc.trans n₂.symm, by rw [n₂, ← pn]; rfl⟩, last, q, rs⟩, own, rfl, rfl⟩
theorem replies_stored {keep} (g : Given M b p a H (.stored keep) s y inner l) (armed) : RepliesAt M b p a H (.stored keep) (M.takes b armed a (.reply y)) inner l seed := by
  obtain ⟨n6, c, L, wt⟩ := g.beside.2.2
  have w := L.waiting g wt (.inl (by omega))
  refine w.split fp g.suits.laid.ok g.shown.back g.passes g.short armed L.bad fun x hx e => w.dead fp g.suits.laid.ok g.passes g.short hx armed ?_
  rw [onCut, stepped_late L.load, e]; exact ⟨rfl, by simp only [confirmed, update_self]; rfl⟩
omit fp in
theorem heard_same {O Q β : Type} {R : Q → Type} {c : MoulinMajority.Run G O O Q R β} {k x} (w : Waiting M b p a H c k) (n : 3 ≤ H.l.n) : heard M a H x inner = (H.landingAt M.X x (unframe inner).1).r := by
  have d := w.standing.depth
  rw [heard, if_neg (by omega), if_neg (by omega), ← landing_sid (X := M.X) w.n0 (w.standing.begun w.d0).1 x (unframe inner).1]
theorem replies_late {keep k} (g : Given M b p a H (.late keep k) s y inner l) (armed) : RepliesAt M b p a H (.late keep k) (M.takes b armed a (.reply y)) inner l seed := by
  obtain ⟨rs, td, c, L, ow, wt⟩ := g.beside.2.2
  have st := g.beside.1
  have n5 : H.l.n = 5 → M.i ∈ a.proc.t.receivers := fun u => by rcases rs with v | v | v <;> first | omega | exact st.task ▸ v.2.1
  have w := L.waiting g wt ((ne_or_eq _ _).imp_right n5)
  have hG := g.suits.laid.ok
  refine w.split fp hG g.shown.back g.passes g.short armed L.bad fun x hx e => ?_
  have eo := (stepped_late L.load _ _ _).trans (by rw [e])
  have hr := heard_same (x := x) (inner := inner) w g.shown.count.1
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇, -⟩ := Keys.Machine.key_later (X := M.X) w.n0 p.kem seed x (unframe inner).1 (l.flatMap List.ofFn)
  rw [w.digest g.passes g.short] at t₆
  have mi : M.i ∈ a.proc.t.parties ∪ a.proc.t.receivers := st.task ▸ st.member
  have go {S kk v} (e : Hop.eval M.X.ora (asking c.own (renumMove (code a.proc.rid) (k (heard M a H x inner) (H.landingAt M.X x (unframe inner).1).lst))) = (.send S kk, v))
      (so : S.step = .other) (sp : S.spread = false) (ft : Fit a.proc.t M.i (H.l.n + 1) S.echo S.lists (S.body keep)) :=
    w.sends_late fp g hx armed (c₁ := { c with transcript := ⟨a.proc.t, heard M a H x inner :: c.transcript.past⟩, wait := none }) (S := S) (kk := kk) (v := v)
      (m₀ := a.proc.memory) (eo.trans (by dsimp only; rw [e])) L.batch L.count.2 ow L.last.1 rfl (congrArg (· + 1) L.count.1)
      (List.forall_mem_cons.2 ⟨rfl, L.quiet⟩) so sp ft n5 t₁ (t₄.trans w.zero) (t₂.trans st.party) t₃ t₅ t₆ t₇ L.fresh
  have dead (e : k (heard M a H x inner) (H.landingAt M.X x (unframe inner).1).lst = .fail) : Drops a (M.takes b armed a (.reply y)) :=
    w.dead fp hG g.passes g.short hx armed ⟨(congrArg (·.1.1) eo).trans (by dsimp only; rw [e]; rfl), (congrArg (confirmed ·.2.1) eo).trans (by
      dsimp only; rw [e]; simp only [confirmed, update_self, Option.any_some]; exact if_neg (by show ¬ c.result.isSome; rw [L.fresh]; nofun))⟩
  have nx {S : Outgoing G OutputShares} : ((keyAfter M.X H p.kem seed x (unframe inner).1 (l.flatMap List.ofFn)).sending (S.body keep) S.echo S.lists S.spread .other).l.n =
    H.l.n + 1 := t₃
  have tw := w.task
  unfold Goes GoesLate
  dsimp only
  rw [← hr]
  generalize heard M a H x inner = r at go dead ⊢
  generalize (H.landingAt M.X x (unframe inner).1).lst = v at go dead ⊢
  generalize keyAfter M.X H p.kem seed x (unframe inner).1 (l.flatMap List.ofFn) = H' at go nx t₁ ⊢
  have tp := st.task
  rw [tp] at go mi tw
  rcases rs with ⟨n, rfl⟩ | ⟨n, d, rfl⟩ | ⟨n, hn, d, r', rfl⟩
  · intro _
    obtain ⟨u, c₂, sn, dg, sd, il, pr, L₂, o₂, w₂, ur⟩ := go rfl rfl rfl (n ▸ fit_coin mi td)
    exact ⟨u, sn, dg, fun v => ⟨(sd v).1, fun _ => pr, .inr (.inl ⟨nx.trans (by rw [n]), _, rfl⟩), td, c₂, L₂, o₂, ur ▸ w₂⟩⟩
  · unfold afterCoin at go dead ⊢
    cases hf : fit G.point p.t.parties p.t.f v <;> rw [hf] at go dead
    · exact dead rfl
    intro _
    obtain ⟨u, c₂, sn, dg, sd, il, pr, L₂, o₂, w₂, ur⟩ := go rfl rfl rfl (n ▸ fit_rows mi ..)
    exact ⟨u, sn, dg, fun v => ⟨(sd v).1, fun _ => pr, .inr (.inr ⟨nx.trans (by rw [n]), (sd v).2 n, _, _, rfl⟩), td, c₂, L₂, o₂, ur ▸ w₂⟩⟩
  · unfold afterRows at go dead ⊢
    split_ifs at go dead ⊢
    swap; · exact dead rfl
    intro _ _
    obtain ⟨u, c₂, sn, dg, sd, il, pr, L₂, o₂, w₂, ur⟩ := go rfl rfl rfl (n ▸ fit_store hn keep)
    have nl : ¬ (H'.sending ((storing' p.t).body keep) (storing' p.t).echo (storing' p.t).lists (storing' p.t).spread (storing' p.t).step).IsLast := fun v => by have := il v; omega
    rw [t₁, tw]
    rw [ow, decide_eq_false nl] at sn
    exact ⟨(cut_cut ..).symm, hn, u, sn, (sd nl).1, fun _ => pr, (nx (S := storing' p.t)).trans (by rw [n]), c₂, L₂, ur ▸ w₂⟩
end Machine.Move
end Refine.MoulinSealedBound.ChosenMoves
