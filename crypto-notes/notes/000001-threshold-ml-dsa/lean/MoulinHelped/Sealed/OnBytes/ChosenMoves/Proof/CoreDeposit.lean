import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreReplyA
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CorePads
import MoulinHelped.Sealed.OnBytes.Proof.CoreDeposit
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt bodyAt Same)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (lockAt lookup_at lookup_ne lookup_mem mem_others ready_cases)
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v th : Dig} {H : Path G}

/-! # The deposit -/
namespace Both
/-- The last list of the load holds the open entries of the honest holders. -/
theorem Inv.listed (h : w.Inv m) (A : w.s.Good) {e} (a : w.At j o th (e :: H)) (ps : w.Passed j o (e :: H)) (bt : isBatch o.t) (rd : OnBytes.ready (w.A o (e :: H)).2) :
    H ≠ [] ∧ ∀ k ∈ o.t.holders \ G.corrupt, ∃ y, w.Spoke (before o (e :: H)) k y ∧ ∀ l, e.1.list k = y.entry l := by
  obtain ⟨-, -, sn, op, pv⟩ := ps e H rfl
  have au := a.tail.1
  have len := (ready_stage au.2.2.1 au.mem sn rd).1
  obtain ⟨ll, fl, -⟩ := last_load au.2.2.1 au.mem sn rd
  have ne : H ≠ [] := fun c => by rw [c] at len; unfold lockAt at len; split at len <;> simp at len
  obtain ⟨own, tags⟩ := pv _ ll
  refine ⟨ne, fun k mk => ?_⟩
  by_cases c : k = j
  · subst c
    refine ⟨_, (h.voiced A au ne op).1, fun l => ?_⟩
    rw [(au.word sn).1]
    exact (own rfl).trans (fl ..)
  have md := tags k (mem_erase.2 ⟨c, (mem_sdiff.1 mk).1⟩) (mem_sdiff.1 mk).2
  obtain ⟨y, s, ey⟩ | ⟨o₁, x, a₁, kb, -⟩ := h.tags.said _ _ _ _ _ md
  swap; · exact (kb ((a₁.across A.1 au).1 ▸ bt)).elim
  refine ⟨y, s, fun l => ((OnBytes.Core.back_said ..).symm.trans ey).trans ?_⟩
  rcases h.tags.true _ _ _ s with ⟨o', H', a', -, sn', rfl, -⟩ | ⟨v₀, o', th', H', _, ts, msg, X, bg, -, ld, -⟩
  swap; · exact (au.ne_led A.1 bg.seen ld).elim
  have sn' : w.Sent o' H' := sn'.resolve_right fun rd => by have := (h.tags.echo _ _ _ _ _ md _ _ a').1; rw [echoAt, if_pos rd] at this; cases this
  obtain ⟨et, -, -, -, eH, -⟩ := a'.across A.1 au
  have bt' : isBatch o'.t := et ▸ bt
  rw [(a'.word sn').1, Both.msg, msg_batch bt']
  exact OnBytes.Core.flat_load (a'.admits bt') ((sent_batch bt').1 sn') (by rw [flat_length, eH, et, len]) ..
/-- All processes that pass the last reply of one session hold one key less its mask. -/
theorem Inv.masked (hG : G.Ok) (h : w.Inv m) (A : w.s.Good) {e c} (a : w.At j o th (e :: H)) (ps : w.Passed j o (e :: H)) (bt : isBatch o.t) (rd : OnBytes.ready (w.A o (e :: H)).2)
    (ec : (w.A o (e :: H)).2.phases 0 = some c) (good : ∃ g ∈ o.t.signers \ G.corrupt, w.Line g o.x.rid) {j' o' th' H' c'} (a' : w.At j' o' th' H')
    (ps' : w.Passed j' o' H') (er : o'.x.rid = o.x.rid) (ec' : (w.A o' H').2.phases 0 = some c') (rd' : OnBytes.ready (w.A o' H').2) : maskedOf c' = maskedOf c := by
  have et := (a'.rid A.1 a er).1
  have bt' : isBatch o'.t := et ▸ bt
  obtain _ | ⟨e', H'⟩ := H'
  · exact ((Core.Sent.stage a'.2.2.1 a'.mem (sent_nil a'.2.2.1 a'.mem)).2.2.2.1 rd').elim
  obtain ⟨g, hg, ln⟩ := good
  obtain ⟨ne, l⟩ := h.listed A a ps bt rd
  obtain ⟨-, l'⟩ := h.listed A a' ps' bt' rd'
  have len := (ready_stage a.2.2.1 a.mem (ps _ _ rfl).2.2.1 rd).1
  have len' := (ready_stage a'.2.2.1 a'.mem (ps' _ _ rfl).2.2.1 rd').1
  rw [et] at len' l'
  have eu := h.chain A.1 (g := g) (mem_sdiff.2 ⟨tagging_batch bt _ ▸ OnBytes.Core.Both.signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩) ln a.tail.1 a'.tail.1 er
    (by omega) ne (ps _ _ rfl).2.2.2.1 (ps' _ _ rfl).2.2.2.1
  refine (masked_eq a.2.2.1 a.mem hG et (et ▸ a'.mem) (ps _ _ rfl).2.2.1 (ps' _ _ rfl).2.2.1 rd rd' (fun k u => ?_) _ ec _ ec').symm
  obtain ⟨y, s, p⟩ := l k u
  obtain ⟨y', s', p'⟩ := l' k u
  rw [eu] at s'; cases s.symm.trans s'
  exact (p k).trans (p' k).symm
/-- The deposit meets no other use of its context, its context is the first one of the session, and its names are the first ones. -/
theorem Inv.deposited (hG : G.Ok) (h : w.Inv m) (A : w.s.Good) {e c} (a : w.At j o th (e :: H)) (ps : w.Passed j o (e :: H)) (bt : isBatch o.t)
    (rd : OnBytes.ready (w.A o (e :: H)).2) (ec : (w.A o (e :: H)).2.phases 0 = some c) (good : ∃ g ∈ o.t.signers \ G.corrupt, w.Line g o.x.rid)
    (ev : v = base w.g (.hash (.deposit o.x.rid (slotted (maskedOf c))))) (r : (.inl (.deposit o.x.rid (slotted (maskedOf c))), v) ∈ w.s.seen) (S) :
    let s' := w.s.deposited j o.ring o.x.rid v S
    w.s.Serves v (.inl o.x.rid) ∧ s'.named.lookup o.x.rid = some v ∧ (∀ k ∈ others S j, s'.lanes.lookup (v, pairOf j k) = some (o.ring k)) ∧
      Inv { w with s := s' } m := by
  intro s'
  refine ⟨fun y my e => ?_, ?_, fun k mk => ?_, ?_⟩
  · rcases h.pads.uses y my with ⟨rid, k, u, q⟩ | ⟨k, f, S, n, own, -, q, -⟩
    · rw [e] at q; cases A.seen.eq q r; exact u
    · obtain ⟨v₀, _, _, _, _, _, _, _, _, bg, -, sm, -⟩ := h.pads.record _ _ f q
      rw [e] at sm; exact (sm.ne_deposit A.1 bg.seen r).elim
  · simp only [s', Mid.deposited]; split_ifs with n
    · obtain ⟨v₁, u⟩ := Option.isSome_iff_exists.1 n
      obtain ⟨j', o', th', H', c', a', ps', -, er, ec', rd', e₁⟩ := h.pads.named _ _ u
      rw [u, e₁, ev, h.masked hG A a ps bt rd ec good a' ps' er ec' rd']
    · exact lookup_at
  · exact h.lay_lookup A.1 a bt (.inl ⟨_, r⟩) mk
  refine h.lay (List.subset_cons_self ..) (fun y my => ?_) (fun rid v' u => ?_) fun y my => ?_
  · rcases List.mem_cons.1 my with rfl | my
    exacts [.inr (.inl ⟨_, _, rfl, r⟩), .inl my]
  · split_ifs at u with n
    · exact .inl u
    by_cases q : rid = o.x.rid
    · subst q; cases lookup_at.symm.trans u; exact .inr ⟨j, o, th, _, _, a, ps, bt, rfl, ec, rd, ev⟩
    · exact .inl ((lookup_ne q).symm.trans u)
  · refine (List.mem_append.1 my).imp_right fun u => ?_
    obtain ⟨l, ml, rfl⟩ := List.mem_map.1 u
    exact ⟨j, l, o, th, _, a, bt, (mem_others.1 ml).2, rfl, .inl ⟨_, r⟩⟩
/-- No phase of the session has opened at a party whose line still waits in its run. -/
theorem Inv.unopened (h : w.Inv m) (A : w.s.seen.Apart) {n} (a₀ : w.At i o v H) (top : ∀ v' o' H', w.B.Gave .view v' i → w.At i o' v' H' → o'.x.rid = o.x.rid → H'.length + 1 ≤ n)
    (short : isBatch o.t → n ≤ lockAt o.t + 2) {k v₀ o' H' c ts msg} (op : w.Opened k v₀ i) (a : w.At i o' th H')
    (q : (.inl (.opening th k ts msg), v₀) ∈ w.s.seen) (ea : ((w.A o' H').2.phases 0).map (armed w.g w.K o') = some c) (er : o'.x.rid = o.x.rid) : False := by
  have bg := began_of h.tags h.pads A h.static.seen op a q ea
  have et := (a.rid A a₀ er).1
  have := top _ _ _ bg.2.2.2.2.2.2.2.1 a er
  have := short (et ▸ bg.2.2.1)
  have rd := bg.2.2.2.2.2.2.1
  rw [Both.A, run_batch bg.2.2.1] at rd
  have := (ready_cases (a.admits bg.2.2.1) rd).1
  rw [flat_length, et] at this
  omega
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
