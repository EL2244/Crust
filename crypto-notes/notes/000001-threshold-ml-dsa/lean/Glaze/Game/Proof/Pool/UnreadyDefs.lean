import Glaze.Game.Proof.Pool.LateDefs
import Glaze.Game.Proof.Pool.Field
/-! # A pool that is ready is sound: definitions

The run with late secrets gets records that no step reads. A call is *stale* if a new digest meets one in use, or if a new secret was
tried before. An opening *hits* if the opened shares will sum to zero though the honest members have no common view on which the keys
cancel. A pool is *weak* if the weights hide a false link. A pool that is ready and not sound needs one of the three. -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} (C : Finset (Party Γ.ρ))

abbrev LowOp (Γ : Setting) := CoinOp Γ ⊕ Rest Γ
abbrev LowAns (Γ : Setting) : LowOp Γ → Type := Two CoinOp.Ans Rest.Ans
abbrev LowSt (Γ : Setting) := CoinSt Γ × BaseSt Γ
abbrev St (Γ : Setting) := Up Γ × LowSt Γ
abbrev LowSt.keys (t : LowSt Γ) : KeySt Γ := t.2.1
abbrev LowSt.sec (t : LowSt Γ) : SecSt Γ := t.2.2.1
abbrev LowSt.toss (t : LowSt Γ) : TossSt Γ := t.2.2.2
/-- The coins over the base, with late secrets. -/
def low : (y : LowOp Γ) → LowSt Γ → PMF (LowAns Γ y × LowSt Γ) := lateLower C true true true
theorem lateFlat_eq (Qa Qr : ℕ) (x : Mid Γ) (s : St Γ) : lateFlat C Qa Qr true true true x s =
    (lawWith (low C) (upper C Qa Qr x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
/-- The first state, for the pair keys `K`. -/
def start (K : Party Γ.ρ → Party Γ.ρ → B32) : St Γ := ({}, {}, { K := K }, {}, {})

/-! ## What holds in every state -/
/-- The private pad of coins between `i` and `l`. -/
def padAt (k : KeySt Γ) (id : B32) (i : Party Γ.ρ) (n : ℕ) (l : Party Γ.ρ) : Option Coin := k.hidden (.pads 0 id (min i l) (max i l) n)
/-- What the lower layers hold of the seat `p` of `i` in the pool `id` with the coins `P`. -/
structure Sits (s : St Γ) (i : Party Γ.ρ) (id : B32) (p : Seat Γ) (P : Coins Γ) : Prop where
  honest : i ∉ C
  set : p.set = P.set
  size : p.size = P.blocks * Γ.ρ.K
  mem : i ∈ P.set
  taken : i ∈ P.taken
  dealt : P.shares ≠ none
  joined : (id, P.blocks) ∈ s.1.joins
  pads : ∀ n < p.size, ∀ l ∈ (P.set \ C).erase i, padAt s.2.keys id i n l ≠ none
  made₀ : s.2.sec.made (0, id, i) = if 1 ≤ p.step then some (0, p.own.2.1) else none
  made₁ : s.2.sec.made (1, id, i) = if 1 ≤ p.step then some (0, p.own.2.2) else none
  made₂ : s.2.sec.made (2, id, i) = if 5 ≤ p.step then some (p.share, p.commit) else none
  names₀ : s.2.sec.names (0, id, i) = none ↔ p.step < 2
  names₁ : s.2.sec.names (1, id, i) = none ↔ p.step < 4
  names₂ : s.2.sec.names (2, id, i) = none ↔ p.step < 6
  lam : s.2.1.lam (id, i) = if 3 ≤ p.step then some p.lam else none
  lines : 2 ≤ p.step → p.lines i = p.own
  commits : 6 ≤ p.step → p.commits i = p.commit
  link : 3 ≤ p.step → s.2.toss.table (.link p.seed) = some p.lam
  trip : 3 ≤ p.step → ∀ n < p.size, (p.trip n).1 = Coin.link (P.shares.elim 0 (· n i) +
    signed (P.set \ C) i (fun l => (padAt s.2.keys id i n l).getD 0) + p.known n) p.lam
/-- What holds of the coins of a pool. -/
structure Dealt (P : Coins Γ) : Prop where
  last : P.last ∈ P.set
  honest : P.last ∉ C
  small : P.blocks * Γ.ρ.K < 2 ^ 16
  named : ∀ v ∈ P.shares, ∀ n < P.blocks * Γ.ρ.K, ∀ l ≠ P.last, v n l = P.named n l
structure Seated (s : St Γ) : Prop where
  seat : ∀ i id, ∀ p ∈ s.1.seats i id, ∃ P ∈ s.2.1.coins id, Sits C s i id p P
  empty : ∀ i id, s.1.seats i id = none → (∀ k, s.2.sec.made (k, id, i) = none ∧ s.2.sec.names (k, id, i) = none) ∧
    s.2.1.lam (id, i) = none
  coins : ∀ id, ∀ P ∈ s.2.1.coins id, Dealt C P
  seen : s.2.sec.seen = s.2.sec.table
  tags : ∀ id, s.1.lists id = none → s.2.toss.tags id = none

/-! ## Records of the views, and hits -/
structure Ghost (Γ : Setting) where
  (seed view : Party Γ.ρ → B32 → Dig := 0) (weights : Party Γ.ρ → B32 → ℕ → Fin 4 → Ext := 0) (hit : Prop := False)
/-- The 23 values of an attempt. -/
def total (P : Coins Γ) (n : ℕ) : Coin := P.named n P.last + ∑ l ∈ P.set, P.shares.elim 0 (· n l)
/-- The true link less the one that the seat `q` holds. -/
def gap (P : Coins Γ) (q : Seat Γ) (n : ℕ) : Four := (total P n).link q.lam - q.links n
def weigh (e : Four) (r : Fin 4 → Ext) : Ext := ∑ j, e j • r j
/-- All honest members have made their shares on the view of `i`, and no key is left in the sum of these shares. -/
def Common (s : St Γ) (g : Ghost Γ) (i : Party Γ.ρ) (id : B32) : Prop := ∃ P ∈ s.2.1.coins id,
  (∀ l ∈ P.set \ C, ∃ q ∈ s.1.seats l id, 5 ≤ q.step ∧ g.view l id = g.view i id) ∧
  ∀ q ∈ s.1.seats P.last id, ∀ n < q.size, weigh (gap P q n) (g.weights P.last id n) = 0
/-- The commitment `d` under the name `h` opens to `x`. -/
def Opens (t : SecSt Γ) (h : Name Γ) (d : Dig) (x : Ext) : Prop := t.made h = some (x, d) ∨ ∃ a, t.table (h, x, a) = some d
/-- The value to which a commitment opens. -/
def value (t : SecSt Γ) (h : Name Γ) (d : Dig) : Ext :=
  if (t.made h).map (·.2) = some d then (t.made h).elim 0 (·.1) else epsilon fun x => ∃ a, t.table (h, x, a) = some d
/-- The records after a call `x` that led from `s` to the table `T`. -/
def note (x : Mid Γ) (s : St Γ) (T : Tab (Ora₂.Ans (Γ := Γ))) (g : Ghost Γ) : Ghost Γ := match x with
  | .pool i _ id (.pool5 _ secrets) => (s.1.seats i id).elim g fun p => if p.step = 4 then
      let seed : Dig := (T (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, secrets l)))).getD 0
      { g with
        seed := update g.seed i (update (g.seed i) id seed)
        view := update g.view i (update (g.view i) id ((T (.view p.seed seed ((List.range p.size).map p.links))).getD 0))
        weights := update g.weights i (update (g.weights i) id fun n => (T (.weights seed n)).getD 0) } else g
  | .pool i _ id (.pool6 _ commits) =>
    { g with hit := g.hit ∨ ∃ p ∈ s.1.seats i id, p.step = 5 ∧ commits i = p.commit ∧ ¬ Common C s g i id ∧
                      ∑ l ∈ p.set, value s.2.sec (2, id, l) (commits l) = 0 }
  | _ => g
/-- All layers, with the records. -/
def noted (Qa Qr : ℕ) (x : Mid Γ) (s : St Γ × Ghost Γ) : PMF (x.Ans × St Γ × Ghost Γ) :=
  (lateFlat C Qa Qr true true true x s.1).map fun r => (r.1, r.2, note C x s.1 (LowSt.toss r.2.2).table s.2)

/-! ## Stale calls -/
/-- The digest in an answer. -/
def digestOf : (z : Ora₂ Γ) → z.Ans → Option Dig
  | .toss .., v | .checkSeed .., v | .view .., v => some v
  | _, _ => none
/-- The digests that the lower layers gave out, and the seeds under which weights were read. -/
def Digs (t : LowSt Γ) : Set Dig := {d | (∃ z, t.sec.table z = some d) ∨ (∃ h x, t.sec.made h = some (x, d)) ∨
  (∃ z v, t.toss.table z = some v ∧ digestOf z v = some d) ∨ ∃ n, t.toss.table (.weights d n) ≠ none}
/-- The commitments in the lists of the seats. -/
def Listed (u : Up Γ) : Set Dig := {d | ∃ i id, ∃ p ∈ u.seats i id, ∃ l,
  2 ≤ p.step ∧ (d = (p.lines l).2.1 ∨ d = (p.lines l).2.2) ∨ 6 ≤ p.step ∧ d = p.commits l}
/-- The secrets that were tried for the name `h`. -/
def Tried (t : LowSt Γ) (h : Name Γ) : Set B32 := {a | (∃ x, t.sec.table (h, x, a) ≠ none) ∨
  h.1 = 1 ∧ ∃ seed L d, L h.2.2 = some (d, a) ∧ t.toss.table (.checkSeed h.2.1 seed L) ≠ none}
def Stale (K : Set Dig) : (y : LowOp Γ) → LowSt Γ → LowAns Γ y × LowSt Γ → Prop
  | .inr (.inr (.inl (.ask z))), t, r => t.sec.table z = none ∧ r.1 ∈ K ∪ Digs t
  | .inr (.inr (.inl (.make ..))), t, r => r.1 ∈ K ∪ Digs t
  | .inr (.inr (.inl (.show h))), t, r => r.1 ∈ Tried t h
  | .inr (.inr (.inr (.ask z))), t, r => t.toss.table z = none ∧ ∃ d ∈ digestOf z r.1, d ∈ K ∪ Digs t
  | .inr (.inr (.inr (.fix id ..))), t, r => t.toss.tags id = none ∧ ∃ d ∈ r.2.toss.tags id, d ∈ K ∪ Digs t
  | _, _, _ => False
/-- The lower layers, with a flag for stale calls. -/
def watched (K : Set Dig) (y : LowOp Γ) (t : LowSt Γ × Prop) : PMF (LowAns Γ y × LowSt Γ × Prop) :=
  (low C y t.1).map fun r => (r.1, r.2, t.2 ∨ Stale K y t.1 r)
/-- All layers, with the records and the flag. -/
def full (Qa Qr : ℕ) (x : Mid Γ) (s : (St Γ × Ghost Γ) × Prop) : PMF (x.Ans × (St Γ × Ghost Γ) × Prop) :=
  (lawWith (watched C (Listed s.1.1.1)) (upper C Qa Qr x s.1.1.1) (s.1.1.2, s.2)).map fun r =>
    (r.1.1, ((r.1.2, r.2.1), note C x s.1.1 r.2.1.toss.table s.1.2), r.2.2)
/-- A secret is made once, and then shown once. -/
def Fits : LowOp Γ → LowSt Γ → Prop
  | .inr (.inr (.inl (.make h _))), t => t.sec.names h = none ∧ t.sec.made h = none
  | .inr (.inr (.inl (.show h))), t => t.sec.names h = none ∧ t.sec.made h ≠ none
  | _, _ => True
/-- A call costs 1 if it may add a digest. -/
def price : LowOp Γ → LowSt Γ → ℕ
  | .inr (.inr (.inl (.ask _))), _ | .inr (.inr (.inl (.make ..))), _ | .inr (.inr (.inr (.fix ..))), _ => 1
  | .inr (.inr (.inr (.ask (.weights d _)))), t => if d ∈ Digs t then 0 else 1
  | .inr (.inr (.inr (.ask (.toss ..)))), _ | .inr (.inr (.inr (.ask (.checkSeed ..)))), _
  | .inr (.inr (.inr (.ask (.view ..)))), _ => 1
  | _, _ => 0
/-- On each path from `t` the calls fit, and they cost at most `n`. -/
def Ok : Low Γ α → LowSt Γ → ℕ → Prop
  | .ret _, _, _ => True
  | .draw p k, t, n => ∀ b ∈ p.support, Ok (k b) t n
  | .ask y k, t, n => Fits y t ∧ price y t ≤ n ∧ ∀ r ∈ (low C y t).support, Ok (k r.1) r.2 (n - price y t)
/-- No two sources give one digest. -/
structure Apart (t : LowSt Γ) : Prop where
  table : ∀ h x a x' a' d, t.sec.table (h, x, a) = some d → t.sec.table (h, x', a') = some d → x = x' ∧ a = a'
  made : ∀ h x d x' a, t.sec.made h = some (x, d) → t.sec.table (h, x', a) = some d → x' = x ∧ t.sec.names h = some a
  toss : ∀ z z' v v' d, t.toss.table z = some v → t.toss.table z' = some v' → digestOf z v = some d → digestOf z' v' = some d → z = z'
/-- What calls that are not stale leave as it was. -/
structure Avoids (K : Set Dig) (t t' : LowSt Γ) : Prop where
  kept : ∀ z d, t.sec.table z = some d → t'.sec.table z = some d
  table : ∀ h x a, ∀ d ∈ K, t'.sec.table (h, x, a) = some d →
    t.sec.table (h, x, a) = some d ∨ t.sec.names h = none ∧ t.sec.made h = some (x, d)
  made : ∀ h x, ∀ d ∈ K, t'.sec.made h = some (x, d) → t.sec.made h = some (x, d)
  names : ∀ h a, t.sec.names h = some a → t'.sec.names h = some a
  seeds : ∀ id seed L v, t.toss.table (.checkSeed id seed L) = some v → t'.toss.table (.checkSeed id seed L) = some v
  tried : ∀ h a, t.sec.names h = none → t'.sec.names h = some a → a ∉ Tried t h

/-! ## Weak pools -/
/-- What fixes the weights that test a false link: toss seed, members, their commitments, the attempt and the error of its link. -/
structure Target (Γ : Setting) where (seed : Dig) (set : Finset (Party Γ.ρ)) (commits : Party Γ.ρ → Dig) (n : ℕ) (gap : Four)
/-- All honest members have shown the check secrets that the list of the last member holds, and a link of that member is false. -/
def Aims (u : Up Γ) (c : CoinSt Γ) (id : B32) (τ : Target Γ) : Prop := ∃ P ∈ c.coins id, ∃ q ∈ u.seats P.last id,
  (∀ l ∈ P.set \ C, ∃ q' ∈ u.seats l id, 4 ≤ q'.step ∧ q'.own.2.2 = (q.lines l).2.2) ∧ (∃ n < q.size, gap P q n ≠ 0) ∧
  let n := epsilon fun n => n < q.size ∧ gap P q n ≠ 0
  τ = ⟨q.seed, P.set, fun l => (q.lines l).2.2, n, gap P q n⟩
/-- The weights of the target have been read, and they are `r`. -/
def Reached (t : LowSt Γ) (id : B32) (τ : Target Γ) (r : Fin 4 → Ext) : Prop := ∃ (sd : Party Γ.ρ → B32) (seed : Dig),
  (∀ l ∈ τ.set, t.sec.table ((1, id, l), 0, sd l) = some (τ.commits l)) ∧
  t.toss.table (.checkSeed id τ.seed (onSet τ.set fun l => (τ.commits l, sd l))) = some seed ∧ t.toss.table (.weights seed τ.n) = some r
def Weak (s : St Γ) : Prop := ∃ id τ r, Aims C s.1 s.2.1 id τ ∧ Reached s.2 id τ r ∧ weigh τ.gap r = 0

/-! ## The shape of a step -/
/-- What calls that only read oracles leave as it was. -/
structure Reads (t t' : LowSt Γ) : Prop where
  coins : t'.1.coins = t.1.coins
  lam : t'.1.lam = t.1.lam
  hidden : ∀ z v, t.keys.hidden z = some v → t'.keys.hidden z = some v
  names : t'.sec.names = t.sec.names
  made : t'.sec.made = t.sec.made
  table : ∀ z d, t.sec.table z = some d → t'.sec.table z = some d
  seen : t.sec.seen = t.sec.table → t'.sec.seen = t'.sec.table
  toss : ∀ z v, t.toss.table z = some v → t'.toss.table z = some v
  tags : t'.toss.tags = t.toss.tags
  unready : t'.toss.unready → t.toss.unready
def LowSt.withCoins (t : LowSt Γ) (id : B32) (P : Coins Γ) : LowSt Γ := ({ t.1 with coins := update t.1.coins id (some P) }, t.2)
def LowSt.withLam (t : LowSt Γ) (id : B32) (i : Party Γ.ρ) (lam : Four) : LowSt Γ := ({ t.1 with lam := update t.1.lam (id, i) (some lam) }, t.2)
def LowSt.withMade (t : LowSt Γ) (h : Name Γ) (x : Ext) (d : Dig) : LowSt Γ :=
  (t.1, t.keys, { t.sec with made := update t.sec.made h (some (x, d)) }, t.toss)
/-- The state after the secret `a` of the commitment `d` to `x` was shown. -/
def LowSt.withName (t : LowSt Γ) (h : Name Γ) (x : Ext) (d : Dig) (a : B32) : LowSt Γ :=
  (t.1, t.keys, ⟨update t.sec.names h (some a), update t.sec.table (h, x, a) (some d), update t.sec.seen (h, x, a) (some d), t.sec.made⟩,
    t.toss)
/-- The coins after `i` took its shares. -/
def took (P : Coins Γ) (i : Party Γ.ρ) (v : ℕ → Party Γ.ρ → Coin) : Coins Γ := { P with taken := insert i P.taken, shares := some v }
/-- The cheaters' named shares. -/
def named (c : CoinSt Γ) (id : B32) : ℕ → Coin :=
  (c.coins id).elim 0 fun p n => if n < p.blocks * Γ.ρ.K then p.named n p.last + ∑ l ∈ p.set ∩ C, p.named n l else 0
/-- The seats are `seats`, and the lists, the joins and a hash of the key that was set are as before. -/
structure Seats (u u' : Up Γ) (seats : Party Γ.ρ → B32 → Option (Seat Γ)) : Prop where
  seats : u'.seats = seats
  lists : u'.lists = u.lists
  joins : u'.joins = u.joins
  tr : ∀ tr, u.tr = some tr → u'.tr = some tr
/-- A step, short of the test whether a list is complete. -/
inductive Step (Qr : ℕ) : Mid Γ → St Γ → St Γ → Prop
  | idle {x u t u' t'} : Seats u u' u.seats → Reads t t' → Step Qr x (u, t) (u', t')
  | make {x u t id P} : t.1.coins id = none → Dealt C P → Step Qr x (u, t) (u, t.withCoins id P)
  | take {x u t id P i v} : i ∈ C → t.1.coins id = some P → v ∈ (P.shares.elim P.deal pure).support →
      Step Qr x (u, t) (u, t.withCoins id (took P i v))
  | join {x u t id P i v known t'} : i ∉ C → t.1.coins id = some P → i ∈ P.set → i ∉ P.taken → v ∈ (P.shares.elim P.deal pure).support →
      u.joins.length < Qr → Reads (t.withCoins id (took P i v)) t' →
      (∀ n < P.blocks * Γ.ρ.K, ∀ l ∈ (P.set \ C).erase i, padAt t'.keys id i n l ≠ none) →
      Step Qr x (u, t) ({ u.sit i id { set := P.set, size := P.blocks * Γ.ρ.K, coins := 0, known } with
        joins := (id, P.blocks) :: u.joins }, t')
  | enter {x u t id i p own e u'} : u.seats i id = some p → p.step = 0 →
      Seats u u' (u.sit i id { p with step := 1, own, entries := e }).seats →
      Step Qr x (u, t) (u', (t.withMade (0, id, i) 0 own.2.1).withMade (1, id, i) 0 own.2.2)
  | pool2 {u t i tr id id' lines p a u'} : u.seats i id = some p → p.step = 1 → lines i = p.own →
      Seats u u' (u.sit i id { p with step := 2, lines }).seats →
      Step Qr (.pool i tr id (.pool2 id' lines)) (u, t) (u', t.withName (0, id, i) 0 p.own.2.1 a)
  | pool3 {x u t i tr id p seed lam trip u' t'} {sd : Party Γ.ρ → B32} : u.seats i id = some p → p.step = 2 → u'.tr = some tr →
      Seats u u' (u.sit i id { p with step := 3, seed, lam, trip }).seats → Reads (t.withLam id i lam) t' →
      (∀ l ∈ p.set, t'.sec.table ((0, id, l), 0, sd l) = some (p.lines l).2.1) →
      t'.toss.table (.toss tr id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, sd l))) = some seed →
      t'.toss.table (.link seed) = some lam →
      (∀ P ∈ t.1.coins id, ∀ n < p.size, (trip n).1 = Coin.link (P.shares.elim 0 (· n i) +
        signed (P.set \ C) i (fun l => (padAt t'.keys id i n l).getD 0) + p.known n) lam) →
      Step Qr x (u, t) (u', t')
  | pool4 {x u t i id links p a u'} : u.seats i id = some p → p.step = 3 → Seats u u' (u.sit i id { p with step := 4, links }).seats →
      Step Qr x (u, t) (u', t.withName (1, id, i) 0 p.own.2.2 a)
  | pool5 {u t i tr id id' sd p seed share commit u' t'} : u.seats i id = some p → p.step = 4 →
      Seats u u' (u.sit i id { p with step := 5, share, commit }).seats → Reads t t' →
      (∀ l ∈ p.set, t'.sec.table ((1, id, l), 0, sd l) = some (p.lines l).2.2) →
      t'.toss.table (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, sd l))) = some seed →
      (∀ n < p.size, t'.toss.table (.weights seed n) ≠ none) →
      t'.toss.table (.view p.seed seed ((List.range p.size).map p.links)) ≠ none →
      Step Qr (.pool i tr id (.pool5 id' sd)) (u, t) (u', t'.withMade (2, id, i) share commit)
  | pool6 {u t i tr id id' commits p a u'} : u.seats i id = some p → p.step = 5 → commits i = p.commit →
      Seats u u' (u.sit i id { p with step := 6, commits }).seats →
      Step Qr (.pool i tr id (.pool6 id' commits)) (u, t) (u', t.withName (2, id, i) p.share p.commit a)
  | pool7 {x u t i id p k u' t'} : u.seats i id = some p → p.step = 6 → 7 ≤ k → Seats u u' (u.sit i id { p with step := k }).seats →
      Reads t (t'.1, t'.keys, t'.sec, { t'.toss with unready := t.toss.unready }) →
      (t'.toss.unready → t.toss.unready ∨ ¬ (u.Sound C id p (named C t.1 id) ∧ t.toss.tags id = some p.seed) ∧
        ∃ o : Party Γ.ρ → Ext × B32, (∀ l ∈ p.set, t'.sec.table ((2, id, l), o l) = some (p.commits l)) ∧ ∑ l ∈ p.set, (o l).1 = 0) →
      Step Qr x (u, t) (u', t')
/-- All honest members hold the list `L`. -/
def Hold (u : Up Γ) (id : B32) (S : Finset (Party Γ.ρ)) (L : Party Γ.ρ → Line) : Prop :=
  ∀ l ∈ S \ C, ∃ p' ∈ u.seats l id, 2 ≤ p'.step ∧ onSet S p'.lines = onSet S L
/-- The test whether a list is complete. -/
inductive Closes : Mid Γ → St Γ → St Γ → Prop
  | other {x s} : (∀ i tr id id' lines, x = .pool i tr id (.pool2 id' lines) → s.1.seats i id = none) → Closes x s s
  | unmet {u t i tr id id' lines p} : u.seats i id = some p → ¬ (u.lists id = none ∧ Hold C u id p.set p.lines ∧
      ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set, t.sec.seen ((0, id, l), 0, sd l) = some (p.lines l).2.1) →
      Closes (.pool i tr id (.pool2 id' lines)) (u, t) (u, t)
  | met {u t i tr tr' id id' lines p tag T} {sd : Party Γ.ρ → B32} : u.seats i id = some p → u.lists id = none → Hold C u id p.set p.lines →
      (∀ l ∈ p.set, t.sec.seen ((0, id, l), 0, sd l) = some (p.lines l).2.1) → u.tr = some tr' →
      T.table = update t.toss.table (Ora₂.toss tr' id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, sd l))) (some tag) →
      T.tags = update t.toss.tags id (some tag) → (T.unready → t.toss.unready) →
      Closes (.pool i tr id (.pool2 id' lines)) (u, t) ({ u with lists := update u.lists id (some p.lines) }, t.1, t.keys, t.sec, T)

end Glaze.Game.Hybrid.Links
