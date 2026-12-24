import Sylvanite.Witness.TokDesk.TieGood
import Sylvanite.Witness.TokDesk.TieLaws
import Sylvanite.Proof.Impl.Tokens.DeskRefineBase
import Sylvanite.Proof.Impl.Tokens.IndRealRel
/-! The plain member and the simulator of Proof/Defs/Tokens/IndGame.lean over the toy OPRF: what is related. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind Tok.Client Function

def erW (w : Purse) : Stock := w.map (fun _ => ()) fun _ => ()
noncomputable def erP (p : Ps) : Pos := p.map (fun _ => ()) fun _ => ()
def erA (a : Act) : Client.Action Unit Unit Stock := a.map (fun _ => ()) (fun _ => ()) erW
def erE (e : Evt) : Ev := e.map (fun _ => ()) (fun _ => ()) erW
noncomputable def erN (y : Next L ℕ Unit Purse) : Next L Unit Unit Stock := y.map (fun _ => ()) (fun _ => ()) erW

def Outer (r : U8) : Prop := r = 0#u8 ∨ r = 1#u8 ∨ r = 3#u8

/-- The Rust value that shows of an action. -/
inductive Rep : Act → machine.Action → Prop
  | read {r} : Outer r → Rep (.read r.val) (.Read r)
  | swap {r} (u v) : Outer r → Rep (.swap r.val (vV u) (vV v)) (.Swap r u v)
  | readW : Rep .readW (.Read 2#u8)
  | swapW (x w) : Rep (.swapW x w) (.Swap 2#u8 (.new _) (.new _))
  | list : Rep .list .List
  | get (u n) : Rep (.get (vV u) n.val) (.Get u n)
  | post (u f b n) : f.val < 8 → Rep (.post (vV u) f.val (vV b) n.val) (.Post u f b n)
  | random {k n} : n.val = 32 * k → k ≤ 16 → Rep (.random k) (.Random n)
  | validate (u v) : Rep (.validate (vV u) (vV v)) (.Validate u v)
  | blind (xs) : Rep (.blind xs []) (.Blind (.new _) (.new _))
  | finalize (u) : Rep (.finalize (vV u)) (.Finalize u)
  | header (x) : Rep (.header x) (.Header (.new _))
  | count (n) : Rep (.count n.val) (.Count n)
  | fail (e) : Rep (.fail (errV e)) (.Fail e)

theorem Rep.rust {a r} (h : Rep a r) : rust (erA a) = r := Visits.rust_of <| by
  cases h
  case swap r u v o => rcases o with rfl | rfl | rfl <;> rfl
  case random k n e _ => simp [erA, Pub.seeB, Action.map, Action.bytes, Pub.redact, actionV, e]
  all_goals rfl

theorem Sm.vec {x} (h : Sm x) : ∃ v : Cl.V, vV v = x := ⟨.from (x.map fun y => ⟨y⟩) (by simpa [Sm] using h), by simpa using Un.bytesV_from x⟩
theorem usize {n} (h : n < 2 ^ 32) : ∃ v : Usize, v.val = n := ⟨Wit.size n h, rfl⟩
theorem sm_vV (v : Cl.V) : Sm (vV v) := by simp [Sm, bytesV]

theorem Good.rep {c o p a} (h : Set' c) (g : Good c o p a) : ∃ r, Rep a r := by
  have sw (r : U8) (q : Outer r) {x y} (u : Sm x) (v : Sm y) : ∃ z, Rep (.swap r.val x y) z := by
    obtain ⟨_, rfl⟩ := u.vec; obtain ⟨_, rfl⟩ := v.vec; exact ⟨_, .swap _ _ q⟩
  have va {x y} (u : Sm x) (v : Sm y) : ∃ z, Rep (.validate x y) z := by
    obtain ⟨_, rfl⟩ := u.vec; obtain ⟨_, rfl⟩ := v.vec; exact ⟨_, .validate ..⟩
  cases p
  case idle =>
    cases a <;> first | exact g.elim | exact ⟨_, .header _⟩ | skip
    · obtain ⟨_, rfl⟩ := usize (g.trans_lt (by decide)); exact ⟨_, .count _⟩
    · obtain ⟨_, rfl⟩ := g; exact ⟨_, .fail _⟩
  case keyCheck | keySeal => exact g.elim
  case dueRead => exact g.2.2 ▸ ⟨_, .read (r := 0#u8) (.inl rfl)⟩
  case list => exact g.2.2.2.2 ▸ ⟨_, .list⟩
  case dueSwap => obtain ⟨-, -, _, _, u, v, rfl⟩ := g; exact sw 0#u8 (.inl rfl) u v
  case takeRead | forgetRead => exact (g : a = _) ▸ ⟨_, .readW⟩
  case takeSwap | forgetSwap => obtain ⟨_, _, rfl, -⟩ := g; exact ⟨_, .swapW ..⟩
  case keyRead => exact g.2.2.2 ▸ ⟨_, .read (r := 1#u8) (.inr (.inl rfl))⟩
  case keyOld => obtain ⟨-, u, -, v, rfl⟩ := g; exact va (sm (u.trans (by decide))) v
  case keyGet _ e _ =>
    obtain ⟨-, u, -, -, rfl⟩ := g
    obtain ⟨_, x⟩ := (key_url h u).vec; obtain ⟨_, y⟩ := usize (n := K.maxPublicKey) (by decide)
    exact x ▸ y ▸ ⟨_, .get ..⟩
  case keyNew => obtain ⟨-, u, -, -, v, rfl⟩ := g; exact va (sm (u.trans (by decide))) v
  case keySwap => obtain ⟨-, -, _, _, u, v, rfl⟩ := g; exact sw 1#u8 (.inr (.inl rfl)) u v
  case beginRead => exact g.2.2 ▸ ⟨_, .read (r := 3#u8) (.inr (.inr rfl))⟩
  case beginSwap => obtain ⟨-, -, _, _, u, v, rfl⟩ := g; exact sw 3#u8 (.inr (.inr rfl)) u v
  case nonces =>
    obtain ⟨-, -, rfl⟩ := g; have := h.count.2.2.1
    obtain ⟨_, x⟩ := usize (n := 32 * c.count) (by omega); exact ⟨_, .random x this⟩
  case blind => obtain ⟨-, -, -, -, _, rfl⟩ := g; exact ⟨_, .blind _⟩
  case post =>
    obtain ⟨u, -, f, b, n, x, v, y, rfl⟩ := g
    obtain ⟨_, u⟩ := u.1.vec; obtain ⟨_, rfl⟩ := v.vec; obtain ⟨_, rfl⟩ := usize y
    obtain ⟨f', rfl⟩ : ∃ z : U8, z.val = f := ⟨.ofNatCore f (x.trans (by decide)), rfl⟩
    exact u ▸ ⟨_, .post _ _ _ _ x⟩
  case finalize => obtain ⟨-, -, -, _, v, rfl⟩ := g; obtain ⟨_, rfl⟩ := v.vec; exact ⟨_, .finalize _⟩
  case addRead => exact g.2.2 ▸ ⟨_, .readW⟩
  case addSwap => obtain ⟨-, -, _, _, rfl, -⟩ := g; exact ⟨_, .swapW ..⟩
  case refundRead => exact g.2 ▸ ⟨_, .read (r := 3#u8) (.inr (.inr rfl))⟩
  case refundSwap => obtain ⟨-, _, _, u, v, rfl⟩ := g; exact sw 3#u8 (.inr (.inr rfl)) u v

noncomputable abbrev Z (mac : Bytes → Bytes → Toy Bytes) (h : ∀ k m, mac k m = toyMac [] []) : Ctx toyS lists :=
  ⟨toyX, fun _ => (), feed, lim, 600, day, 604800, 0, K, fine, 3#u8, toyShort, mac, (lim.stores * lim.failures * lim.windows : ℕ),
    (funext₂ h : mac = toyMac) ▸ toy_keeps _, consistent⟩
abbrev Kernel := Blinded Bytes (ℕ × Bool)

/-- The records of a client. -/
structure Same (u : Holder) (a : Whole) : Prop where
  dir : a.dir = u.records 0
  key : a.key = u.records 1
  count : a.count = u.records 3
  stock : ∀ j, a.stock j = erW (u.stock j)
  small : ∀ r, Sm (u.records r)
  cfg : a.cfg = u.cfg.map fun c => (c.1, c.2.val)

/-- What all clients share. -/
structure Shares (w : St L) (σ : Ind.Notes) (c : Kernel) : Prop where
  time : σ.time = w.now
  users : σ.users = w.count
  starts : σ.starts = w.sessions.length
  reqs : ∀ j, σ.reqs j = []
  keys : c.keys = w.keys.map fun r => (r, r)
  sessions : c.sessions = w.sessions
  rejected : c.rejected = w.rejected

/-- What an action does to the state of the family. -/
structure Did (w : St L) (s : Seat L) (fault : Option Bool) (e : Evt) (w' : St L) (s' : Seat L) : Prop where
  seat : s' = { s with opened := s'.opened }
  fits : Fits' s.opened s'.opened s.todo e
  rest : w'.seats = w.seats ∧ w'.count = w.count ∧ w'.now = w.now ∧ w'.issued = w.issued ∧ w'.newest = w.newest
  others : ∀ n, n ≠ s.owner → w'.users n = w.users n
  clerk : let u := w.users s.owner; let u' := w'.users s.owner; u'.cfg = u.cfg ∧ u'.lease = u.lease ∧ u'.bar = u.bar
  nonces : drawnBy e = List.range' w.nonces (drawnBy e).length ∧ w'.nonces = w.nonces + (drawnBy e).length ∧ (drawnBy e).length ≤ 16
  stock : let u := w.users s.owner; let u' := w'.users s.owner
    u'.stock = u.stock ∧ (∀ x y, s.todo = .swapW x y → e ≠ .flag true) ∨
      ∃ y, s.todo = .swapW (u.stock s.shelf) y ∧ u'.stock = update u.stock s.shelf y
  read : ∀ x y, e = .wallet x y → x = (w.users s.owner).stock s.shelf
  key : let u := w.users s.owner; (w'.users s.owner).key = match s.pos, s.todo with
    | .keySwap _ k, .swap r x _ => if u.records r = x ∧ fault ≠ some false then some k.key else u.key
    | _, _ => u.key

theorem plain_event (ev) : Ind.plain ev = erE (event ev) := by cases ev <;> simp [Ind.plain, erE, event, eventV, BEvent.plain, Event.map]
theorem flat_event (ev) : Flat (event ev) := by
  cases ev <;> first | exact sm_vV _ | trivial | exact ⟨_, rfl⟩
theorem of_small {x} (h : Sm x) : Ind.plain (ofBytes (some x)) = .bytes x := by
  simp [ofBytes, toVec, dif_pos (show x.length ≤ Usize.max from h), Ind.plain, eventV, BEvent.plain, Event.map, bytesV, Function.comp_def]

/-- Where nonces that have not been shown are: on a shelf of a client, or in an object. -/
def places (w : St L) : (ℕ × ℕ) ⊕ ℕ → List ℕ
  | .inl x => nums ((w.users x.1).stock x.2).held
  | .inr h => (w.seats h).elim [] (own ·.pos)

structure Unshown (w : St L) (t : Tape) (N : ℕ) : Prop where
  nodup : ∀ p, (places w p).Nodup
  apart : ∀ p q j, j ∈ places w p → j ∈ places w q → p = q
  fresh : ∀ p, ∀ j ∈ places w p, j < w.nonces ∧ t j = none
  later : ∀ j, w.nonces ≤ j → t j = none
  bound : w.nonces ≤ N ∧ ∀ n j, ((w.users n).stock j).version ≤ N
  wo : ∀ n j, WO ((w.users n).stock j).held
  snap : ∀ h s, w.seats h = some s → ∀ x y, s.todo = .swapW x y → let z := (w.users s.owner).stock s.shelf
    x.version ≤ z.version ∧ (x.version = z.version → x = z)

end Sylvanite.Tok.Desk.Weak
