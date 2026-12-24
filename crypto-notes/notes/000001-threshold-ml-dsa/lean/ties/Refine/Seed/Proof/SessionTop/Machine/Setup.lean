import Refine.Seed.Proof.SessionTop.Machine.Defs
import Refine.Seed.Proof.Session

/-! # The listed keys do not bear on what a member holds -/

noncomputable section
namespace Refine.Seed.SessionTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed (through)
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Point Joins Dealing File dom members dealers missing
  nodes runOf pairs capsule streamTo sharing parts dealing checked receive said reopens share Whole column countedCtx
  echoCtx fileOf entries slices shownOf tableOf plain settle)
open Refine.Seed.Session.Proof
attribute [local irreducible] rising ofBlock toBlock List.ofFn lastingRing vec

variable {st : setup.Setup} {K : setup.Keyring} {E : alloc.vec.Vec (alloc.vec.Vec U8)} {H : Calls} {p : Process}
  {m : Member (model st) (types st)}

/-- The setup with other listed keys. -/
abbrev re (st : setup.Setup) (K : setup.Keyring) (E : alloc.vec.Vec (alloc.vec.Vec U8)) : setup.Setup :=
  { st with keys := K, encapsulation := E }

theorem partBytes_re : partBytes (st := re st K E) = partBytes (st := st) := funext fun x => by
  rcases x with _ | ⟨c, r⟩ <;> rfl
theorem plan_re (nd) : plan H (re st K E) nd = { plan H st nd with longKey := (plan H (re st K E) nd).longKey } := by
  unfold plan
  rw [partBytes_re]
  rfl
theorem via {α : Type} (f : Plan (model st) (types st) → α) (h : ∀ q l, f { q with longKey := l } = f q) :
    f (planOf H (re st K E) p m) = f (planOf H st p m) := (congrArg f (plan_re (K := K) (E := E) (H := H) _)).trans (h _ _)
theorem context_re : _root_.Seed.Session.context (planOf H (re st K E) p m) (env H (re st K E) p) m =
    _root_.Seed.Session.context (planOf H st p m) (env H st p) m :=
  via (fun q => _root_.Seed.Session.context q (env H st p) m) fun _ _ => rfl
theorem run_re : runOf (planOf H (re st K E) p m) (env H (re st K E) p) m = runOf (planOf H st p m) (env H st p) m :=
  via (fun q => runOf q (env H st p) m) fun _ _ => rfl
theorem dealing_re : dealing (planOf H (re st K E) p m) (env H (re st K E) p) m = dealing (planOf H st p m) (env H st p) m :=
  via (fun q => dealing q (env H st p) m) fun _ _ => rfl
theorem parts_re : parts (planOf H (re st K E) p m) (env H (re st K E) p) m = parts (planOf H st p m) (env H st p) m :=
  via (fun q => parts q (env H st p) m) fun _ _ => rfl
theorem sharing_re : sharing (planOf H (re st K E) p m) (env H (re st K E) p) m = sharing (planOf H st p m) (env H st p) m :=
  via (fun q => sharing q (env H st p) m) fun _ _ => rfl
theorem table_re : _root_.Seed.Session.tableOf (planOf H (re st K E) p m) (env H (re st K E) p) m =
    _root_.Seed.Session.tableOf (planOf H st p m) (env H st p) m :=
  via (fun q => _root_.Seed.Session.tableOf q (env H st p) m) fun _ _ => rfl
theorem carry_re : _root_.Seed.Session.carry (planOf H (re st K E) p m) (env H (re st K E) p) m =
    _root_.Seed.Session.carry (planOf H st p m) (env H st p) m :=
  via (fun q => _root_.Seed.Session.carry q (env H st p) m) fun _ _ => rfl
theorem id_re : (planOf H (re st K E) p m).id = (planOf H st p m).id := via (fun q => q.id) fun _ _ => rfl
theorem contextOf_re : contextOf (re st K E) = contextOf st := funext fun c => by cases c <;> rfl
theorem carryIs_re : CarryIs H (re st K E) p m = CarryIs H st p m := by
  unfold CarryIs
  dsimp only
  rw [run_re, carry_re]
  rfl
theorem tableIs_re : TableIs (st := re st K E) H = TableIs (st := st) H := rfl

theorem holds_re {r} : Holds H (re st K E) p m r ↔ Holds H st p m r := by
  unfold Holds
  dsimp only
  rw [contextOf_re, context_re, run_re, dealing_re, parts_re, sharing_re, table_re, id_re, partBytes_re, carryIs_re, tableIs_re]
  obtain ⟨_, _, _, _, _, _, _, _, _, t⟩ := m
  cases t <;> exact Iff.rfl
theorem inv_re : Inv H (re st K E) p m ↔ Inv H st p m :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16, h.17,
    fun t ht => table_re ▸ h.18 t ht⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16, h.17,
    fun t ht => table_re ▸ h.18 t ht⟩⟩
theorem partOf_re : partOf (re st K E) = partOf st := funext fun P => funext fun b => by
  unfold partOf
  split <;> rename_i h <;> rw [show (if 1568 ≤ b.length then restOf st (b.drop 1568) else none) = _ from h] <;> rfl
theorem inbox_re (x) : inboxOf H (re st K E) p m x = inboxOf H st p m x := by
  unfold inboxOf bodyOf
  rw [partOf_re]
  rfl
theorem bodyBytes_re (b) : bodyBytes H (re st K E) p m b = bodyBytes H st p m b := by
  cases b <;> first | rfl | skip
  rename_i x
  exact congrArg (List.flatMap · _) (funext fun i => by rcases x i with _ | ⟨b, d⟩ <;> rfl)
theorem partsBytes_re (y) : partsBytes H (re st K E) p m y = partsBytes H st p m y := by
  obtain ⟨c, b, a, s⟩ := y
  cases b <;> first | rfl | skip
  · exact congrArg (fun f => (parties st).map fun j => f (a j)) partBytes_re
  · rename_i u
    cases u <;> rfl
theorem reply_re (a b o) : reply H (re st K E) p m a b o = reply H st p m a b o := by
  unfold reply
  rw [contextOf_re, bodyBytes_re, partsBytes_re]
  rfl
theorem refusal_re (x) : refusal H (re st K E) p m x = refusal H st p m x := by
  unfold refusal
  rw [inbox_re]
  rfl

variable (H st K E p m) in
def deliveredRe (r : session.Member) (b : List ℕ) : Option (F → Option Log.Message) := delivered H (re st K E) p m r b
variable (H st K E p m) in
def ClashesRe (r : session.Member) (b : List ℕ) : Prop := Clashes H (re st K E) p m r b
variable (H st K E) in
def planRe (nd : ℕ) : Plan (model st) (types st) := plan H (re st K E) nd

open Aeneas.Std.WP in
/-- Round under other listed keys, in the terms of the setup st. -/
theorem round_re [varve.Ext] {id signer v r} (b : Slice U8) (hH : CallsAre H) (hL : Laws H)
    (hr : Ready H (re st K E) p id) (hk : phaseKeys H st p = some (signer, v)) (I : Inv H st p m) (h : Holds H st p m r) :
    session.Member.step r (re st K E) id b ⦃ o => ClashesRe st K E H p m r (Rust.nats b.val) ∨
      match deliveredRe st K E H p m r (Rust.nats b.val) with
      | none => o = (.Err .Malformed, r)
      | some x => match _root_.Seed.Session.round (planRe st K E H #(dealers (env H st p) m)) (env H st p) m
          (inboxOf H st p m x) with
        | none => o = (.Err (refusal H st p m x), if number m.last = 3 ∨ number m.last = 4 then
            { r with dealt := none, held := alloc.vec.Vec.new _ } else r)
        | some (m', y) => Inv H st p m' ∧ Holds H st p m' o.2 ∧
            Log.outcome octets o.1 = (reply H st p m' id.signing signer y).elim (.inr .Signing) .inl ⦄ := by
  refine spec_mono (round_inv b ⟨hH, hL, hr, ⟨v, hk⟩, inv_re.2 I, holds_re.2 h⟩) fun o ho => ho.imp_right fun ho => ?_
  unfold deliveredRe
  generalize delivered H (re st K E) p m r (Rust.nats b.val) = d at ho ⊢
  rcases d with _ | x
  · exact ho
  have e : next H (re st K E) p m x = _root_.Seed.Session.round (planRe st K E H #(dealers (env H st p) m)) (env H st p) m
      (inboxOf H st p m x) :=
    congrArg (_root_.Seed.Session.round (planRe st K E H _) (env H st p) m) (inbox_re (K := K) (E := E) x)
  unfold Session.Proof.Outcome at ho
  dsimp only at ho ⊢
  generalize _root_.Seed.Session.round (planRe st K E H #(dealers (env H st p) m)) (env H st p) m (inboxOf H st p m x) = q at e
  rw [e] at ho
  rcases q with _ | ⟨m', y⟩
  · exact ho.trans (by rw [refusal_re])
  · have I' : Inv H (re st K E) p m' := inv_step (st := re st K E) (inv_re.2 I) e
    exact ⟨inv_re.1 I', holds_re.1 ho.1, ho.2.trans (congrArg (Option.elim · _ _) (reply_re (K := K) (E := E) (m := m') _ _ y))⟩

open Aeneas.Std.WP in
theorem new_re [varve.Ext] (hH : CallsAre H) (id me fresh) (h : me.val ≤ 128) :
    session.Member.new (re st K E) id me fresh ⦃ r =>
      Holds H st ⟨me.val, key id.own, H.process me.val (wide id.secret) (key fresh) (dig st.sid)⟩ {} r ⦄ :=
  spec_mono (Refine.Seed.Session.Proof.new H (re st K E) id me fresh hH h) fun _ h => (holds_re (m := {})).1 h

open Aeneas.Std.WP in
theorem stops_re [varve.Ext] {id r} (b) (hH : CallsAre H) (hL : Laws H) (hr : Ready H (re st K E) p id)
    (hk : phaseKeys H st p = none) (h : Holds H st p {} r) :
    session.Member.step r (re st K E) id b ⦃ o => o.1 = .Err .TooFew ⦄ :=
  spec_mono ((stops H (re st K E) p id r b hH hL).1 hr hk ((holds_re (m := {})).2 h)) fun _ h => h.1

end Refine.Seed.SessionTop.Proof.Machine
