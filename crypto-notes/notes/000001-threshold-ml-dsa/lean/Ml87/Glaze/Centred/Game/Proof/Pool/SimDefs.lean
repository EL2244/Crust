import Ml87.Glaze.Centred.Game.Proof.Pool.Flat
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimDefs` at the constants of ML-DSA-87.
/-! # The last hybrid beside the simulator over the check: hosts and the relation between their states -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (k : Public)

/-! ## Hosts -/
/-- All that lies below the caller in the last hybrid: the table of `H` and the layers. -/
abbrev Below (Γ : Setting) := (Bytes → Option Out) × Up Γ × CoinSt Γ × BaseSt Γ
def topHost : (x : Mid Γ ⊕ Bytes) → Below Γ → PMF (Two Mid.Ans (fun _ => Out) x × Below Γ)
  | .inl x, s => (flat C Qa Qr true true true x s.2).map fun r => (r.1, s.1, r.2)
  | .inr x, s => (ro (V := fun _ => Out) (fun _ => Common.unif Out) x s.1).map fun r => (r.1, r.2, s.2)
abbrev Left (Γ : Setting) := (Log (scheme₂ Γ) × (Party Γ.ρ → Own Γ)) × Below Γ
def left : (x : Move (scheme₂ Γ)) → Left Γ → PMF (x.Reply × Left Γ) := under (topHost C Qa Qr) (calling C Qa Qs Qr k)
/-- The game over the check, with its oracles. -/
abbrev Game₁ (Γ : Setting) := Config (scheme Γ) × Tab (Hashes Γ)
def laws : (x : Bytes ⊕ Ora Γ) → PMF (Hashes Γ x) | .inl _ => Common.unif Out | .inr z => z.law
def envHost (Γ : Setting) : (x : Bytes ⊕ Ora Γ) → Tab (Hashes Γ) → PMF (Hashes Γ x × Tab (Hashes Γ)) := ro laws
def checkHost : (x : Move (scheme Γ)) → Game₁ Γ → PMF (x.Reply × Game₁ Γ) := under (envHost Γ) (model Γ Qa Qs).answer
abbrev Right (Γ : Setting) := (Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Stand Γ) × Game₁ Γ
def right : (x : Move (scheme₂ Γ)) → Right Γ → PMF (x.Reply × Right Γ) := under (checkHost Qa Qs) (standing C Qa Qs Qr k)

namespace Left
variable (s : Left Γ)
abbrev log := s.1.1
abbrev ledger (i : Party Γ.ρ) := (s.1.2 i).1
abbrev vault (i : Party Γ.ρ) := (s.1.2 i).2
abbrev hash := s.2.1
abbrev up := s.2.2.1
abbrev coin := s.2.2.2.1
abbrev key := s.2.2.2.2.1
abbrev sec := s.2.2.2.2.2.1
abbrev toss := s.2.2.2.2.2.2
def Bad : Prop := s.up.clash ∨ s.toss.early ∨ s.toss.reused ∨ s.toss.total ∨ s.toss.unready
end Left
namespace Right
variable (t : Right Γ)
abbrev log := t.1.1
abbrev st := t.1.2.1
abbrev stand := t.1.2.2
abbrev cfg := t.2.1
abbrev table := t.2.2
end Right

/-! ## Values that the relation reads -/
/-- The table of the oracles of the pool, from its three parts. -/
def joined (s : BaseSt Γ) : (z : Ora₂ Γ) → Option z.Ans
  | .tossCommit id i x => s.2.1.table ((0, id, i), 0, x)
  | .checkCommit id i x => s.2.1.table ((1, id, i), 0, x)
  | .shareCommit id i y x => s.2.1.table ((2, id, i), y, x)
  | .pads key id a b n => s.1.pub (.pads key id a b n)
  | .checkPad key id v a b => s.1.pub (.checkPad key id v a b)
  | z => s.2.2.table z
/-- The coin of an honest member with the seat `p`. -/
def coinOf (c : CoinSt Γ) (hidden : Tab (Ora₂.Ans (Γ := Γ))) (i : Party Γ.ρ) (id : B32) (p : Seat Γ) (n : ℕ) : Coin :=
  if n < p.size then ((c.coins id).bind (·.shares)).elim 0 (· n i) + p.known n +
    signed (p.set \ C) i fun l => (hidden (.pads 0 id (min i l) (max i l) n)).getD (0 : Coin) else 0
/-- The round that the simulator holds for a seat. -/
def roundOf (s : Left Γ) (i : Party Γ.ρ) (id : B32) (p : Seat Γ) : Round Γ :=
  { p.toRound with
    coins := coinOf C s.coin s.key.hidden i id p, secret := (s.sec.names (0, id, i)).getD 0
    checkSecret := (s.sec.names (1, id, i)).getD 0, salt := (s.sec.names (2, id, i)).getD 0 }
/-- What turns the shares of the split coins into those of the check. The sum over the members is zero. -/
def moved (u : Up Γ) (id : B32) (S : Finset (Party Γ.ρ)) (n : ℕ) (i : Party Γ.ρ) : Score :=
  let known (l) : Score := (u.seats l id).elim 0 fun p => (p.known n).1
  if i ∈ S \ C then known i - if (S \ C).min = i then ∑ l ∈ S \ C, known l else 0 else 0
/-- The value of `offsets`, once the cheaters' shares `E` in the check are read. -/
def shiftOf (id : B32) (S : Finset (Party Γ.ρ)) (n : ℕ) (g : Stand Γ) (E : Party Γ.ρ → Score) : Party Γ.ρ → Score :=
  let coin : Score := (g.ideal.coins id).elim 0 fun p => p.shares.elim 0 fun u => (p.named n p.last).1 + ∑ l ∈ S, (u n l).1
  let due := coin - ∑ l ∈ S \ C, g.held (id, l) n
  let entered (l) : Score := (g.leaf id l n).elim 0 (·.2.1)
  fun l => if l ∈ C then E l - entered l + if (S ∩ C).min = l then ∑ m ∈ S ∩ C, entered m - due else 0
    else if (S \ C).min = l then due - ∑ m ∈ S ∩ C, E m else 0
/-- The shifts of an attempt whose shares the check has drawn. -/
def Right.Shift (t : Right Γ) (id : B32) (n : ℕ) (x : Party Γ.ρ → Score) : Prop :=
  ∃ q ∈ t.cfg.shared id, ∃ u ∈ q.shares n, ∀ l ∈ q.set,
    x l = shiftOf C id q.set n t.stand (fun l => if l ∈ q.set ∩ C then u l else 0) l
def joins₂ (w : Log (scheme₂ Γ)) : List (B32 × Order Γ) :=
  w.events.filterMap fun | .step _ _ (.inr (.pool1 id _ B)) _ _ => some (id, B) | _ => none
def answers₂ (w : Log (scheme₂ Γ)) : List (B32 × ℕ) :=
  w.events.filterMap fun | .step _ _ (.inr (.answer id b _)) (.inner (.response _)) _ => some (id, b) | _ => none

/-! ## The relation, in parts -/
/-- The two logs give one verdict, and the caps of the game over the check do not bind. -/
structure Logs (w : Log (scheme₂ Γ)) (w₁ : Log (scheme Γ)) (u : Up Γ) : Prop where
  pub : w₁.pub = w.pub
  key : w.pub.1 = k
  corrupt : ∀ i, (w₁.Corrupt i ↔ i ∈ C) ∧ (w.Corrupt i ↔ i ∈ C)
  started : ∀ i run x, w₁.Started i run x ↔ w.Started i run x
  noted : ∀ i run y, ¬ w₁.Noted i run y ∧ ¬ w.Noted i run y
  joins : joins w₁ ⊆ (joins₂ w).toFinset
  answers : answers w₁ ⊆ (answers₂ w).toFinset
  upper : u.joins.Sublist (joins₂ w)
/-- Tables and resources agree. -/
structure Tables (s : Left Γ) (t : Right Γ) : Prop where
  hash : ∀ x, t.table (.inl x) = s.hash x
  ora : ∀ z, t.table (.inr z) = s.key.ora z
  pool : t.stand.table = joined s.2.2.2.2
  hidden : t.stand.hidden = s.key.hidden
  tossed : t.stand.tossed = s.toss.tossed
  lists : t.stand.lists = s.up.lists
  coins : t.stand.ideal.coins = s.coin.coins
  bound : t.stand.ideal.bound = s.up.board.bound
  proved : t.stand.ideal.proved = s.up.board.proved
  empty : s.up.board.coins = fun _ => none
  tr : ∀ x ∈ s.up.tr, ∃ o ∈ s.hash k.pk.encode, x = take 64 o
/-- Facts on the seats of the last hybrid alone. -/
structure Seats (s : Left Γ) : Prop where
  honest : ∀ i id p, s.up.seats i id = some p → i ∉ C ∧ i ∈ p.set ∧ p.step ≤ 8 ∧ ∃ c ∈ s.coin.coins id, c.set = p.set ∧
    c.order = p.order ∧ i ∈ c.taken ∧ c.shares ≠ none ∧ ∀ n < p.size, ∀ l ∈ (p.set \ C).erase i,
      s.key.hidden (.pads 0 id (min i l) (max i l) n) ≠ none
  taken : ∀ id, ∀ c ∈ s.coin.coins id, #c.set = (Γ.row c.order.row).T' ∧ c.order.size < 2 ^ 16 ∧ c.last ∈ c.set \ C ∧
    (∀ i ∈ c.taken, i ∉ C → s.up.seats i id ≠ none) ∧ ∀ u ∈ c.shares, ∀ n < c.order.size, ∀ l, l ≠ c.last → u n l = c.named n l
  blank : ∀ i id p, s.up.seats i id = some p → p.coins = 0 ∧ p.secret = 0 ∧ p.checkSecret = 0 ∧ p.salt = 0 ∧
    (∀ n, p.size ≤ n → p.known n = 0) ∧ (p.set ∩ C = ∅ → p.known = 0)
  /-- A name is drawn at the step that makes its commitment. -/
  names : ∀ (a : Fin 3) id i, let b := if a = 2 then 5 else 1
    (s.sec.names (a, id, i) ≠ none ↔ ∃ p ∈ s.up.seats i id, b ≤ p.step) ∧ ∀ p ∈ s.up.seats i id, b ≤ p.step →
      s.sec.made (a, id, i) = some (if a = 2 then p.share else 0, if a = 0 then p.own.2.1 else if a = 1 then p.own.2.2 else p.commit) ∧
      ∀ x ∈ s.sec.names (a, id, i), ∀ m ∈ s.sec.made (a, id, i), s.sec.table ((a, id, i), m.1, x) = some m.2
  seen : ∀ id i x, s.sec.seen ((0, id, i), 0, x) ≠ s.sec.table ((0, id, i), 0, x) →
    s.sec.names (0, id, i) = some x ∧ ∃ p ∈ s.up.seats i id, p.step = 1
  rooted : ∀ r x, s.up.board.proved (r, x) ≠ none → s.up.board.bound r ≠ none
  lam : ∀ id i, (∀ x ∈ s.coin.lam (id, i), ∃ p ∈ s.up.seats i id, 3 ≤ p.step) ∧ ∀ p ∈ s.up.seats i id, 3 ≤ p.step →
    s.coin.lam (id, i) = some p.lam ∧ s.toss.table (.link p.seed) = some p.lam ∧
    ∀ n, p.trip n = triple p.lam (coinOf C s.coin s.key.hidden i id p n)
  /-- An honest root is bound by its party, to nothing that a cheater could prove, and each listed root is frozen. -/
  roots : ∀ i id p, s.up.seats i id = some p → (1 ≤ p.step → s.up.board.bound (id, i, p.own.1) = some (some (some i, fun _ => none))) ∧
    (2 ≤ p.step → p.lines i = p.own ∧ ∀ l ∈ p.set, s.up.board.bound (id, l, (p.lines l).1) ≠ none)
  /-- A proved statement under a root in a cheater's name is true of the leaf. -/
  sound : ∀ r x y, s.up.board.proved (r, x) = some y → r.2.1 ∈ C →
    ∃ c e, s.up.board.bound r = some (some (c, e)) ∧ ∀ z : FullClaim Γ, z.shown = x → ∃ v ∈ e z.n, v.Proves z y
  /-- A complete list is held by all honest members, and its toss is set with the offsets of its leaves. -/
  lists : ∀ id, (s.up.lists id = none ↔ s.toss.tags id = none) ∧ ∀ L ∈ s.up.lists id, ∃ c ∈ s.coin.coins id,
    (∀ l ∈ c.set \ C, ∃ p ∈ s.up.seats l id, 2 ≤ p.step ∧ onSet c.set p.lines = onSet c.set L) ∧ s.toss.size id = c.order.size ∧
    (∀ tag ∈ s.toss.tags id, s.toss.tossed tag = some id ∧ ∀ lam ∈ s.toss.table (.link tag), ∀ n < s.toss.size id,
      ¬ ((s.toss.off id n).1 ≠ 0 ∧ ∀ j, (s.toss.off id n).2 j + (lam : Four) j * (s.toss.off id n).1 = 0)) ∧
    ∀ n < s.toss.size id, let due := s.up.due C id c.set (fun n => c.named n c.last + ∑ l ∈ c.set ∩ C, c.named n l) n
      s.toss.off id n = ∑ l ∈ c.set ∩ C, (s.up.leaf id l n).elim 0 (·.2) - (due.1, due.2.1)
  tossed : ∀ tag id, s.toss.tossed tag = some id → s.toss.tags id = some tag
  /-- A ready pool is sound. -/
  ready : ∀ i id p, s.up.seats i id = some p → p.step = 7 → s.toss.tags id = some p.seed ∧ ∀ c ∈ s.coin.coins id,
    s.up.Sound C id p fun n => if n < c.order.size then c.named n c.last + ∑ l ∈ c.set ∩ C, c.named n l else 0
  /-- Shares and twists are drawn for complete lists alone. -/
  drawn : ∀ id n, (s.coin.real (id, n) ≠ none ∨ s.toss.twists (id, n) ≠ none) → s.up.lists id ≠ none ∧ n < s.toss.size id
  /-- The ledger follows the seat. -/
  ledger : ∀ i ∉ C, ∀ id, ∀ h ∈ (s.ledger i).pools id, ∃ p ∈ s.up.seats i id, 1 ≤ p.step ∧ h.set = p.set ∧ h.order = p.order ∧
    (∀ x ∈ h.tag, p.step = 7 ∧ x = p.seed) ∧ ∀ b, h.stage b ≠ .fresh → h.tag ≠ none ∧ b < h.order.blocks
  entered : ∀ i id p, s.up.seats i id = some p → (1 ≤ p.step ↔ (s.ledger i).pools id ≠ none)
  vault : ∀ i ∉ C, ∀ id, ∀ h ∈ (s.ledger i).pools id, (∀ n < h.order.size, (s.vault i).listed (id, n) ≠ none) ∧
    ∀ b, h.stage b ≠ .fresh → ∀ n : Fin h.order.K, (s.vault i).drawn (id, h.order.number b n) ≠ none
/-- A block in the last hybrid, and the same block at the party over the check. -/
def Stages (t : Right Γ) (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) (b : ℕ) : Stage Γ → Stage Γ → Prop
  | .fresh, y => y = .fresh
  | .committed cm, y => y = .committed cm
  | .bound v ct, y => y = .bound v ct
  | .scored ct picks o, y => ∃ o₁, y = .scored ct picks o₁ ∧ ∀ n, picks n ≠ none →
      n < B.K ∧ ∃ x, t.Shift C id (B.number b n) x ∧ o₁ n = o n + x i
  | .proved ct n c os, y => n < B.K ∧ ∃ x, t.Shift C id (B.number b n) x ∧ y = .proved ct n c (os + x - gap S i x)
  | .used, y => ∀ v ct, y ≠ .bound v ct
/-- The honest parties on both sides. -/
structure Parties (s : Left Γ) (t : Right Γ) : Prop where
  stand : ∀ i ∉ C, t.st i = ((k, s.ledger i, { key := ⟨0, 0⟩, pair := fun l => if l ∈ C then s.key.pair i l else 0 }),
    fun id => (s.up.seats i id).map (roundOf C s i id))
  held : ∀ i id, ∀ p ∈ s.up.seats i id, t.stand.held (id, i) = fun n => (coinOf C s.coin s.key.hidden i id p n).1
  key : ∀ i ∉ C, (t.cfg.state i).1 = k ∧ (t.cfg.state i).2.2 = { s.vault i with pair := s.key.pair i }
  approved : ∀ i ∉ C, (t.cfg.state i).2.1.approved = (s.ledger i).approved
  pools : ∀ i ∉ C, ∀ id, Option.Rel (fun h h₁ : Held Γ => h₁.set = h.set ∧ h₁.order = h.order ∧ h₁.tag = h.tag ∧
    ∀ b, Stages C t i id h.set h.order b (h.stage b) (h₁.stage b)) ((s.ledger i).pools id) ((t.cfg.state i).2.1.pools id)
/-- The pools of the check. -/
structure Pools (s : Left Γ) (t : Right Γ) : Prop where
  absent : ∀ id, t.cfg.shared id = none ↔ ∀ i, s.up.seats i id = none
  present : ∀ id, ∀ q ∈ t.cfg.shared id, ∃ c ∈ s.coin.coins id, q.set = c.set ∧ q.order = c.order ∧ q.tag = s.toss.tags id ∧
    (∀ l, l ∈ q.joined ↔ s.up.seats l id ≠ none ∨ l ∈ c.set ∩ C ∧ s.up.lists id ≠ none) ∧
    (∀ l, q.entries l = if l ∈ C then (if l ∈ c.set ∧ s.up.lists id ≠ none then some fun n => (s.up.leaf id l n).map (·.1) else none)
      else (s.up.seats l id).bind fun p => if 1 ≤ p.step then some p.entries else none) ∧
    (∀ n, q.twists n = s.toss.twists (id, n)) ∧ (∀ n, q.shares n = (s.coin.real (id, n)).map (· + moved C s.up id c.set n)) ∧
    ∀ l ∉ C, ∀ p ∈ s.up.seats l id, 1 ≤ p.step → ∀ z : FullClaim Γ, s.up.board.proved ((id, l, p.own.1), z.shown) ≠ none →
      p.step = 7 ∧ z.link = (p.trip z.n).1 ∧ ∃ x, t.Shift C id z.n x ∧ q.proved (z.n, l, z.ct, z.c, z.o + x l) ≠ none
structure Rel (s : Left Γ) (t : Right Γ) : Prop where
  log : t.log = s.log
  logs : Logs C k s.log t.cfg.log s.up
  tables : Tables k s t
  seats : Seats C s
  parties : Parties C k s t
  pools : Pools C s t
  good : ¬ s.Bad

/-- After the move `x`, a flag is up, or the answers agree and the relation holds again. -/
def Follows (x : Move (scheme₂ Γ)) : Prop := ∀ s t, Rel C k s t →
  Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ Rel C k r.2 r'.2) 1 0 (left C Qa Qs Qr k x s) (right C Qa Qs Qr k x t)
theorem rows_two : ∀ ρ ∈ rows, 2 ≤ ρ.T' := by decide +kernel
/-- The set of a pool has a second member. -/
theorem Seats.other {s : Left Γ} (h : Seats C s) (row : Γ.Δ.OnRows) {id c i} (hc : c ∈ s.coin.coins id) (hi : i ∈ c.set) :
    (c.set.erase i).Nonempty := card_pos.1 (by
  have := (rows_two _ (row c.order.row)).trans_eq (h.taken id c hc).1.symm
  rw [card_erase_of_mem hi]; omega)
/-- A claim on all moves of one kind. -/
def Moves (P : ∀ Γ : Setting, Move (scheme₂ Γ) → Prop) : Prop :=
  ∀ (Γ : Setting) C Qa Qs Qr k x, Γ.Δ.OnRows → #C < Γ.ρ.T → P Γ x → Follows C Qa Qs Qr k x
def OnOracles : Prop := Moves fun _ x => x matches .oracle _ | .corrupt _ | .ideal .. | .step _ _ (.inl _)
def OnJoin : Prop := Moves fun _ x => x matches .step _ _ (.inr (.pool1 ..))
def OnList : Prop := Moves fun _ x => x matches .step _ _ (.inr (.pool2 ..))
def OnPool : Prop := Moves fun _ x => x matches .step _ _ (.inr (.pool3 ..)) | .step _ _ (.inr (.pool4 ..)) | .step _ _ (.inr (.pool5 ..))
  | .step _ _ (.inr (.pool6 ..)) | .step _ _ (.inr (.pool7 ..))
def OnCommit : Prop := Moves fun _ x => x matches .step _ _ (.inr (.commit ..)) | .step _ _ (.inr (.reveal ..))
def OnScore : Prop := Moves fun _ x => x matches .step _ _ (.inr (.score ..))
def OnProve : Prop := Moves fun _ x => x matches .step _ _ (.inr (.prove ..))
def OnAnswer : Prop := Moves fun _ x => x matches .step _ _ (.inr (.answer ..))

end Glaze.Game.Hybrid
