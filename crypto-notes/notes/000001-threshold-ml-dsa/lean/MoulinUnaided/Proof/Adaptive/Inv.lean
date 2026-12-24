import MoulinUnaided.Proof.Adaptive.Draw
import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Eval
/-! # The invariants of a run, at fixed oracles -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open _root_.Adaptive.Lead (Match left)

abbrev Table := (z : Oracle) → z.Answer
abbrev CS := Core.Public × Core.Secrets
abbrev Plans := ℕ → Option (Weights × Finset ℕ)
/-- The core as a host, at the oracles `g`. -/
def core (Q : Caps) (g : Table) (x : Core.Call) (σ : CS) : PMF (x.Reply × CS) := fixed g (Core.answer Q x σ)
/-- The values that the key session `o` shares. -/
def shared (u : Core.Secrets) (o : ℕ) : Point := ((u.keying o).M, modq (u.keying o).wide.1)
def oldM (u : Core.Secrets) (o : Option ℕ) : Auth := o.elim 0 fun o => (u.keying o).M
/-- What a place holds of the oracles is true. -/
def Board.Picked (g : Table) (b : Board) : Place → Prop
  | .two r W p => ∀ x ∈ b.batch r.sid, ∀ h ∈ b.hold x.old,
      fixed g (Core.pickOn call h.key r.msg (unpack W + x.pub r.a)) = .pure (some p)
  | .opened r w A => w = g (.weights (label r.sid) r.sd) ∧ A = g (.expandA r.sd.rho)
  | _ => True

/-- Facts on the real board alone. -/
structure Tidy (Q : Caps) (g : Table) (bad : ℕ → Prop) (b : Board) : Prop where
  once : ∀ j p p', (j, p) ∈ b.sent → (j, p') ∈ b.sent → p'.ctx = p.ctx → p' = p
  before : ∀ j p, (j, p) ∈ b.sent → b.Before j p
  picked : ∀ j p, (j, p) ∈ b.sent → b.Picked g p
  there : ∀ j p, (j, p) ∈ b.sent → (b.set p.name).isSome
  counted : ∀ i c y, b.counted i c = some y → (b.set c.1).isSome ∧ b.honest bad c.1 ⊆ y.2
  passed : ∀ i p, (i, p) ∈ b.passed → (b.set p.name).isSome
  begun : ∀ j r, (j, Place.one r) ∈ b.sent → (r.sid, r.a) ∈ b.begun
  room : #b.begun ≤ Q.attempts
  keyed : ∀ s x, b.keyed s = some x → (x.c.T ≤ #x.c.parties ∧ #x.c.parties ≤ Q.names) ∧ (x.old = none → x.S = x.c.parties ∧ b.count.1 ≠ 0) ∧
    ∀ o, x.old = some o → ∃ h, b.hold o = some h ∧ Board.Acts h x.S
  batch : ∀ s x, b.batch s = some x → ∃ h, b.hold x.old = some h ∧ Board.Acts h x.S ∧ x.A = g (.expandA h.key.1)
  kept : ∀ s, (b.kept s).isSome → (b.keyed s).isSome ∧ ∃ s₀ x, b.keyed s₀ = some x ∧ x.old = none ∧ (b.kept s₀).isSome
  listed : ∀ s, (b.listed s).isSome → (b.keyed s).isSome
  alone : ∀ s s' x x', b.keyed s = some x → b.keyed s' = some x' → x.old = none → x'.old = none → s = s'

/-- The stage of an attempt at the core after its message for a place. -/
def Place.after : Place → Core.TryStage
  | .one r => .opened r.msg | .two _ W p => .tested W p.c | .three _ _ p _ => .masked p.c | _ => .done
/-- A started batch at the core and in the reduction's notes. `h` is the survivor, `H` the honest set and `cv` the core's message. -/
structure Notes (b' : Board) (n : Memo) (p' : Core.Public) (sid old h : ℕ) (H : Finset ℕ) (k : Size) (pub : Slot → Digits)
    (cv : Place → Val) : Prop where
  first : n.first (false, sid) = cv (.load sid)
  stage : ∃ st, p'.batch sid = some (old, k, pub, st) ∧ (n.got ((false, sid), none, 1) = none → st = .started) ∧
    (∀ y ∈ n.got ((false, sid), none, 1), ∃ D dw, (h, Place.check sid D dw) ∈ b'.sent ∧ y = cv (.check sid D dw) ∧
      ∀ i ∈ H, (b'.counted i ((false, sid), none, 1)).isSome ∧ (b'.tally i (.check sid D dw) + y .masked = 0 → st = .ready D.1 dw)) ∧
    ∀ i ∈ H, ∀ D dw, (i, Place.check sid D dw) ∈ b'.passed → st = .ready D.1 dw
  fresh : ∀ a, n.got ((false, sid), some a, 1) = none → p'.tries sid a = .fresh
  got : ∀ a r, ∀ y ∈ n.got ((false, sid), some a, r), ∃ p, p.ctx = ((false, sid), some a, r) ∧ (h, p) ∈ b'.sent ∧ y = cv p ∧
    (n.got ((false, sid), some a, r + 1) = none → p'.tries sid a = p.after)
  down : ∀ a r, n.got ((false, sid), some a, r + 1) = none → n.got ((false, sid), some a, r + 2) = none
/-- The core passed the seed check on `r`. -/
def Sown (g : Table) (n : Memo) (gen : Bool) (tot : KeyingShare) (w : Wide ℤ) (r : Seeded) (st : Core.KeyingStage) : Prop :=
  n.second r.sid = (tot.opened gen (g (.weights (label r.sid) r.sd)) (g (.expandA r.sd.rho)),
    listing (g (.weights (label r.sid) r.sd)) (Wide.cast w)) ∧ (n.got ((true, r.sid), none, 4) = none → st = .seeded r.sd)
/-- A started key session at the core and in the reduction's notes. -/
structure KNotes (g : Table) (b' : Board) (n : Memo) (p' : Core.Public) (sid h : ℕ) (H : Finset ℕ) (gen : Bool)
    (tot : KeyingShare) (w : Wide ℤ) (M : Auth) (st : Core.KeyingStage) : Prop where
  first : n.first (true, sid) = tot.first gen w M + tot.seed
  stage : p'.keying sid = some (gen, st)
  start : n.got ((true, sid), none, 2) = none → st = .started ∧ n.got ((true, sid), none, 4) = none
  seed : ∀ y ∈ n.got ((true, sid), none, 2), ∃ r : Seeded, r.sid = sid ∧ (h, Place.seedCheck r) ∈ b'.sent ∧
    y = Field.masked.of (tot.seedCheck gen r.sd r.D) ∧ ∀ i ∈ H, (b'.counted i ((true, sid), none, 2)).isSome ∧
      (b'.tally i (.seedCheck r) + y .masked = 0 → Sown g n gen tot w r st)
  passed : ∀ i ∈ H, ∀ r : Seeded, r.sid = sid → (i, Place.seedCheck r) ∈ b'.passed →
    n.got ((true, sid), none, 2) ≠ none ∧ Sown g n gen tot w r st
  last : ∀ y ∈ n.got ((true, sid), none, 4), ∃ r ws A X bits t, r.sid = sid ∧ (h, Place.lastCheck r ws A X bits t) ∈ b'.sent ∧
    y = Field.masked.of (tot.openedCheck gen ws A X bits t) ∧ ∀ i ∈ H, (b'.counted i ((true, sid), none, 4)).isSome ∧
      (b'.tally i (.lastCheck r ws A X bits t) + y .masked = 0 → (gen → Accepted bits t) →
        st = .kept ∧ (gen → p'.key = some (keyOf r.sd t)))

/-- One key session in both runs. -/
def KTwins (g : Table) (l rem : List ℕ) (plan : Plans) (bad : ℕ → Prop) (b b' : Board) (n : Memo) (σ' : CS) (sid : ℕ) : Prop :=
  match b.keyed sid with
  | none => b'.keyed sid = none ∧ σ'.1.keying sid = none ∧ ∀ r, n.got ((true, sid), none, r) = none
  | some x => ∃ x' st, b'.keyed sid = some x' ∧ Few x.c l ∧ (b.listed sid = none → Plan x.c l bad (plan sid)) ∧
      (∀ y, b.listed sid = some y → plan sid = some y) ∧
      KLink x x' (b.honest bad (true, sid)) rem ((σ'.2.keying sid).total σ'.2.s) (σ'.2.keying sid).wide ∧
      Dealts x.c l (plan sid) (b.listed sid).isSome (σ'.2.keying sid).M (Wide.cast (σ'.2.keying sid).wide) x.dealt x'.dealt ∧
      KNotes g b' n σ'.1 sid (lead (left (b.honest bad (true, sid)) rem)) (b.honest bad (true, sid)) x.old.isNone
        ((σ'.2.keying sid).total σ'.2.s) (σ'.2.keying sid).wide (oldM σ'.2 x.old) st
/-- One batch in both runs. -/
def Twins (rem : List ℕ) (bad : ℕ → Prop) (b b' : Board) (n : Memo) (σ' : CS) (sid : ℕ) : Prop :=
  match b.batch sid with
  | none => b'.batch sid = none ∧ σ'.1.batch sid = none ∧ (∀ a r, n.got ((false, sid), a, r) = none) ∧ ∀ a, σ'.1.tries sid a = .fresh
  | some x => ∃ x' top, b'.batch sid = some x' ∧
      Link (b.parties x.old) (b.point x.old) (b'.point x.old) x x' (b.honest bad (false, sid)) rem ((σ'.2.batch sid).total x.k.row) top ∧
      (∀ a, σ'.2.y sid a = lift x.k (top.1.1 a) (top.2 a.1 a.2)) ∧ top.1.2 = n.ks sid + (shared σ'.2 x.old).2 ∧
      Notes b' n σ'.1 sid x.old (lead (left (b.honest bad (false, sid)) rem)) (b.honest bad (false, sid)) x.k x.pub fun p =>
        lin x.k ((σ'.2.batch sid).total x.k.row) (shared σ'.2 x.old).1 p + x.own top.1 top.2 p

/-- The real run and the reduction's run in the cell of `l` and `plan`, with `rem` still to fall. -/
structure Twin (g : Table) (l rem : List ℕ) (plan : Plans) (bad : ℕ → Prop) (b : Board) (s : Pair) (b' : Board) (n : Memo)
    (σ' : CS) : Prop where
  cell : ∀ j, j ∈ l ↔ bad j ∨ j ∈ rem
  count : b'.count = b.count
  listed : b'.listed = b.listed
  kept : b'.kept = b.kept
  agreed : b'.agreed = b.agreed
  waits : b'.waits = b.waits
  stored : b'.stored = b.stored
  sent : b'.sent = b.sent
  counted : b'.counted = b.counted
  passed : b'.passed = b.passed
  begun : b'.begun = b.begun
  s : σ'.2.s = s
  made : b.count.1 = 0 → σ'.1.made = false
  caps : σ'.1.count = b.count.2
  key : ∀ o y, b.kept o = some y → σ'.1.key = some y.1 ∧ σ'.1.Kept o
  keyed : ∀ sid, KTwins g l rem plan bad b b' n σ' sid
  batch : ∀ sid, Twins rem bad b b' n σ' sid
  signed : ∀ m ∈ σ'.1.signed, ∃ r : Req, r.msg = m ∧ b.Full bad (.one r)
  spent : ∃ L ⊆ b.begun, σ'.1.signed.length = #L ∧ ∀ t ∈ L, n.got ((false, t.1), some t.2, 1) ≠ none

variable {Q : Caps} {g : Table} {l rem : List ℕ} {plan : Plans} {bad : ℕ → Prop} {b b' : Board} {s : Pair} {σ' : CS} {n : Memo}
theorem Twin.keyed_none (W : Twin g l rem plan bad b s b' n σ') {sid : ℕ} (e : b.keyed sid = none) :
    b'.keyed sid = none ∧ σ'.1.keying sid = none ∧ ∀ r, n.got ((true, sid), none, r) = none := by
  have := W.keyed sid; unfold KTwins at this; rwa [e] at this
theorem Twin.keyed_some (W : Twin g l rem plan bad b s b' n σ') {sid : ℕ} {x : Keyed} (e : b.keyed sid = some x) :
    ∃ x' st, b'.keyed sid = some x' ∧ Few x.c l ∧ (b.listed sid = none → Plan x.c l bad (plan sid)) ∧
      (∀ y, b.listed sid = some y → plan sid = some y) ∧
      KLink x x' (b.honest bad (true, sid)) rem ((σ'.2.keying sid).total σ'.2.s) (σ'.2.keying sid).wide ∧
      Dealts x.c l (plan sid) (b.listed sid).isSome (σ'.2.keying sid).M (Wide.cast (σ'.2.keying sid).wide) x.dealt x'.dealt ∧
      KNotes g b' n σ'.1 sid (lead (left (b.honest bad (true, sid)) rem)) (b.honest bad (true, sid)) x.old.isNone
        ((σ'.2.keying sid).total σ'.2.s) (σ'.2.keying sid).wide (oldM σ'.2 x.old) st := by
  have := W.keyed sid; unfold KTwins at this; rwa [e] at this
theorem Twin.batch_none (W : Twin g l rem plan bad b s b' n σ') {sid : ℕ} (e : b.batch sid = none) :
    b'.batch sid = none ∧ σ'.1.batch sid = none ∧ (∀ a r, n.got ((false, sid), a, r) = none) ∧ ∀ a, σ'.1.tries sid a = .fresh := by
  have := W.batch sid; unfold Twins at this; rwa [e] at this
theorem Twin.batch_some (W : Twin g l rem plan bad b s b' n σ') {sid : ℕ} {x : Session} (e : b.batch sid = some x) :
    ∃ x' top, b'.batch sid = some x' ∧
      Link (b.parties x.old) (b.point x.old) (b'.point x.old) x x' (b.honest bad (false, sid)) rem ((σ'.2.batch sid).total x.k.row) top ∧
      (∀ a, σ'.2.y sid a = lift x.k (top.1.1 a) (top.2 a.1 a.2)) ∧ top.1.2 = n.ks sid + (shared σ'.2 x.old).2 ∧
      Notes b' n σ'.1 sid x.old (lead (left (b.honest bad (false, sid)) rem)) (b.honest bad (false, sid)) x.k x.pub fun p =>
        lin x.k ((σ'.2.batch sid).total x.k.row) (shared σ'.2 x.old).1 p + x.own top.1 top.2 p := by
  have := W.batch sid; unfold Twins at this; rwa [e] at this
theorem Twin.set (W : Twin g l rem plan bad b s b' n σ') (m : Name) : b'.set m = b.set m := by
  obtain ⟨_ | _, sid⟩ := m
  · cases e : b.batch sid with
    | none => simp [Board.set, e, (W.batch_none e).1]
    | some x => obtain ⟨x', top, e', L, -⟩ := W.batch_some e; simp [Board.set, e, e', L.S]
  · cases e : b.keyed sid with
    | none => simp [Board.set, e, (W.keyed_none e).1]
    | some x => obtain ⟨x', st, e', -, -, -, L, -⟩ := W.keyed_some e; simp [Board.set, e, e', L.S]
theorem Twin.honest (W : Twin g l rem plan bad b s b' n σ') (m : Name) : b'.honest bad m = b.honest bad m := by
  simp only [Board.honest, W.set]
theorem Twin.hold (W : Twin g l rem plan bad b s b' n σ') (o : ℕ) : b'.hold o = b.hold o ∧ b'.parties o = b.parties o := by
  cases e : b.keyed o with
  | none => simp [Board.hold, Board.parties, e, (W.keyed_none e).1]
  | some x => obtain ⟨x', st, e', -, -, -, L, -⟩ := W.keyed_some e; simp [Board.hold, Board.parties, e, e', L.c, W.kept]
theorem hold_some {o : ℕ} {h : Holding τ} (e : b.hold o = some h) : ∃ x y, b.keyed o = some x ∧ b.kept o = some y ∧ h = ⟨y.1, x.c⟩ := by
  unfold Board.hold at e
  rcases hx : b.keyed o with _ | x <;> rcases hy : b.kept o with _ | y <;> simp [hx, hy] at e
  exact ⟨x, y, rfl, rfl, e.symm⟩
/-- The shares that a key session wrote, in both runs. -/
theorem Twin.points (W : Twin g l rem plan bad b s b' n σ') {o : ℕ} {h : Holding τ} (e : b.hold o = some h) :
    b.parties o = h.com.parties ∧ Few h.com l ∧ Points h.com l (shared σ'.2 o) (b.point o) (b'.point o) ∧
      σ'.1.key = some h.key ∧ σ'.1.Kept o := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hold_some e
  obtain ⟨x', st, e', few, -, -, -, D, -⟩ := W.keyed_some hx
  refine ⟨by simp [Board.parties, hx], few, ?_, W.key o y hy⟩
  have := D.points y.2.1 (modq y.2.2)
  intro j; simpa only [Board.point, hx, hy, e', W.kept, shared, Wide.cast] using this j
theorem set_of (W : Twin g l rem plan bad b s b' n σ') {c : Committee τ} {S : Finset ℕ} (sub : S ⊆ c.parties) (big : c.T ≤ #S) :
    Set' c l rem S (S.filter (¬ bad ·)) :=
  ⟨sub, big, filter_subset .., by ext j; simp only [left, mem_filter, W.cell j]; tauto⟩
/-- Each session has a survivor, and no more honest parties than a check may name. -/
theorem Twin.left (W : Twin g l rem plan bad b s b' n σ') (T : Tidy Q g bad b) {m : Name} (e : (b.set m).isSome) :
    (left (b.honest bad m) rem).Nonempty ∧ #(b.honest bad m) ≤ Q.names := by
  have of {c : Committee τ} {S : Finset ℕ} (few : Few c l) (sub : S ⊆ c.parties) (big : c.T ≤ #S) (cap : #c.parties ≤ Q.names)
      (e : b.set m = some S) :
      (_root_.Adaptive.Lead.left (b.honest bad m) rem).Nonempty ∧ #(b.honest bad m) ≤ Q.names := by
    simp only [Board.honest, e, Option.getD]
    exact ⟨(set_of W sub big).nonempty few, (card_le_card ((filter_subset ..).trans sub)).trans cap⟩
  have cap {o h} (hh : b.hold o = some h) : #h.com.parties ≤ Q.names := by
    obtain ⟨x, y, ex, -, rfl⟩ := hold_some hh; exact (T.keyed o x ex).1.2
  obtain ⟨_ | _, sid⟩ := m
  · cases ex : b.batch sid with
    | none => simp [Board.set, ex] at e
    | some x =>
      obtain ⟨h, hh, act, -⟩ := T.batch sid x ex
      exact of (W.points hh).2.1 act.1 act.2 (cap hh) (by simp [Board.set, ex])
  · cases ex : b.keyed sid with
    | none => simp [Board.set, ex] at e
    | some x =>
      obtain ⟨big, gen, re⟩ := T.keyed sid x ex
      cases eo : x.old with
      | none =>
        obtain ⟨_, _, -, few, -⟩ := W.keyed_some ex
        exact of few (gen eo).1.le ((gen eo).1 ▸ big.1) big.2 (by simp [Board.set, ex])
      | some o =>
        obtain ⟨h, hh, act⟩ := re o eo
        exact of (W.points hh).2.1 act.1 act.2 (cap hh) (by simp [Board.set, ex])
end MoulinUnaided.Adaptive
