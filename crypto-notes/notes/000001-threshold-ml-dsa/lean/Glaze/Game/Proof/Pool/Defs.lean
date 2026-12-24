import Glaze.Game.Statement.Realize
import Common.Tools.OracleTable
/-! # The pool in layers

The game with the pool is cut into layers. The *caller* holds the adversary, the log, the ledgers, the vaults and `H`. The *upper* layer
holds the rounds of the pools and the board, and names secrets, keys and coins only by handles. The *coins* hold the shares. The *base*
holds three independent parts: keys, secrets and tosses. The hybrids differ in three switches, one for keys, tosses and coins each. -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

/-- On each path inside the supports, the calls of the program cost at most `n` in all. -/
def Paid {Q α : Type} {R : Q → Type} (c : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Paid c (k b) n
  | .ask x k, n => c x ≤ n ∧ ∀ r, Paid c (k r) (n - c x)

/-! ## Keys -/
/-- The pad of coins of a pair, which only the coins read. -/
abbrev PadOp (Γ : Setting) := B32 × Party Γ.ρ × Party Γ.ρ × ℕ
inductive KeyOp (Γ : Setting)
  | ora (z : Ora Γ) | pub (z : Ora₂ Γ) | key (a b : Party Γ.ρ) | mask (a b : Party Γ.ρ) (ct : Dig) (n : ℕ)
  | check (id : B32) (v : Dig) (a b : Party Γ.ρ) | known (id : B32) (a b : Party Γ.ρ) (n : ℕ)
abbrev KeyOp.Ans : KeyOp Γ → Type
  | ora z => z.Ans | pub z => z.Ans | key .. => B32 | mask .. => Response | check .. => Ext | known .. => Coin
structure KeySt (Γ : Setting) where
  K : Party Γ.ρ → Party Γ.ρ → B32
  ora : Tab (Ora.Ans (Γ := Γ)) := fun _ => none
  (pub hidden : Tab (Ora₂.Ans (Γ := Γ)) := fun _ => none)
namespace KeySt
variable (s : KeySt Γ)
def pair (a b : Party Γ.ρ) : B32 := s.K (min a b) (max a b)
def readOra (z : Ora Γ) : PMF (z.Ans × KeySt Γ) := (ro Ora.law z s.ora).map fun r => (r.1, { s with ora := r.2 })
def readPub (z : Ora₂ Γ) : PMF (z.Ans × KeySt Γ) := (ro Ora₂.law z s.pub).map fun r => (r.1, { s with pub := r.2 })
def readHidden (z : Ora₂ Γ) : PMF (z.Ans × KeySt Γ) := (ro Ora₂.law z s.hidden).map fun r => (r.1, { s with hidden := r.2 })
end KeySt
variable (C : Finset (Party Γ.ρ))
/-- With `priv`, pads of honest pairs are private cells. A pair of equal parties gets zero. -/
def padHost (priv : Bool) (x : PadOp Γ) (s : KeySt Γ) : PMF (Coin × KeySt Γ) :=
  let a := x.2.1; let b := x.2.2.1
  if a = b then .pure (0, s) else if priv ∧ a ∉ C ∧ b ∉ C then s.readHidden (.pads 0 x.1 (min a b) (max a b) x.2.2.2)
  else s.readPub (.pads (s.pair a b) x.1 (min a b) (max a b) x.2.2.2)
def keyHost (priv : Bool) : (x : KeyOp Γ) → KeySt Γ → PMF (x.Ans × KeySt Γ)
  | .ora z, s => s.readOra z
  | .pub z, s => s.readPub z
  | .key a b, s => .pure (if a ∈ C ∨ b ∈ C then s.pair a b else 0, s)
  | .mask a b ct n, s => if a = b then .pure (0, s) else s.readOra (.mask (s.pair a b) ct n)
  | .check id v a b, s => if a = b then .pure (0, s) else
      if priv ∧ a ∉ C ∧ b ∉ C then s.readHidden (.checkPad 0 id v (min a b) (max a b))
      else s.readPub (.checkPad (s.pair a b) id v (min a b) (max a b))
  | .known id a b n, s => if a ∈ C ∨ b ∈ C then padHost C priv (id, a, b, n) s else .pure (0, s)

/-! ## Secrets and their commitments -/
/-- Kind (0 toss, 1 check, 2 share), pool and party. -/
abbrev Name (Γ : Setting) := Fin 3 × B32 × Party Γ.ρ
abbrev Point (Γ : Setting) := Name Γ × Ext × B32
inductive SecOp (Γ : Setting) | ask (z : Point Γ) | make (h : Name Γ) (x : Ext) | «show» (h : Name Γ) | seen
abbrev SecOp.Ans : SecOp Γ → Type | ask _ | make .. => Dig | «show» _ => B32 | seen => Point Γ → Option Dig
/-- `seen` holds the points that were asked in public, and those of shown secrets. -/
structure SecSt (Γ : Setting) where
  (names : Name Γ → Option B32 := fun _ => none) (table seen : Point Γ → Option Dig := fun _ => none)
  (made : Name Γ → Option (Ext × Dig) := fun _ => none)
def secHost : (x : SecOp Γ) → SecSt Γ → PMF (x.Ans × SecSt Γ)
  | .ask z, s => (ro (V := fun _ => Dig) (fun _ => Common.unif Dig) z s.table).map fun r =>
      (r.1, { s with table := r.2, seen := update s.seen z (some r.1) })
  | .make h x, s => (ro (V := fun _ => B32) (fun _ => Common.unif B32) h s.names).bind fun a =>
      (ro (V := fun _ => Dig) (fun _ => Common.unif Dig) (h, x, a.1) s.table).map fun r =>
        (r.1, { s with names := a.2, table := r.2, made := update s.made h (some (x, r.1)) })
  | .show h, s => (ro (V := fun _ => B32) (fun _ => Common.unif B32) h s.names).map fun a =>
      (a.1, { s with names := a.2, seen := (s.made h).elim s.seen fun m => update s.seen (h, m.1, a.1) (some m.2) })
  | .seen, s => .pure (s.seen, s)

/-! ## Tosses -/
inductive TossOp (Γ : Setting)
  | ask (z : Ora₂ Γ)
  | fix (id : B32) (tr : Bytes) (l : Party Γ.ρ → Option (Dig × Dig × B32)) (size : ℕ) (off : ℕ → Score × Four)
  | ready (id : B32) (seed : Dig) (ok : Prop)
abbrev TossOp.Ans : TossOp Γ → Type | ask z => z.Ans | fix .. | ready .. => Unit
structure TossSt (Γ : Setting) where
  table : Tab (Ora₂.Ans (Γ := Γ)) := fun _ => none
  (tags : B32 → Option Dig := fun _ => none) (tossed : Dig → Option B32 := fun _ => none) (size : B32 → ℕ := 0)
  (off : B32 → ℕ → Score × Four := 0) (twists : B32 × ℕ → Option (Party Γ.ρ → Twist Γ.R) := fun _ => none)
  /-- The input of a toss was read before it was set; a tag was in use; a challenge of links fits a false total; a pool was ready
  though it was not sound. -/
  (early reused total unready : Prop := False)
def TossSt.read (s : TossSt Γ) (z : Ora₂ Γ) : PMF (z.Ans × TossSt Γ) := (ro Ora₂.law z s.table).map fun r => (r.1, { s with table := r.2 })
/-- Without `set` the oracles are plain, and the other calls do nothing. -/
def tossHost (set : Bool) : (x : TossOp Γ) → TossSt Γ → PMF (x.Ans × TossSt Γ)
  | .ask (.tossOut seed l n), s => match s.tossed seed with
    | some id => if n < s.size id then (ro (V := fun _ => Party Γ.ρ → Twist Γ.R) (fun _ => tossed Γ.ρ Γ.R) (id, n) s.twists).map fun r =>
        (r.1 l, { s with twists := r.2 }) else s.read (.tossOut seed l n)
    | none => s.read (.tossOut seed l n)
  | .ask (.link seed), s => (s.read (.link seed)).map fun r => (r.1, { r.2 with
      total := s.total ∨ s.table (.link seed) = none ∧ ∃ id ∈ s.tossed seed, ∃ n < s.size id,
        (s.off id n).1 ≠ 0 ∧ ∀ j, (s.off id n).2 j + r.1 j * (s.off id n).1 = 0 })
  | .ask z, s => s.read z
  | .fix id tr l size off, s => if set ∧ s.tags id = none then (Common.unif Dig).map fun tag => ((), { s with
        table := update s.table (.toss tr id l) (some tag), tags := update s.tags id (some tag), tossed := update s.tossed tag (some id),
        size := update s.size id size, off := update s.off id off, early := s.early ∨ s.table (.toss tr id l) ≠ none,
        reused := s.reused ∨ s.tossed tag ≠ none ∨ s.table (.link tag) ≠ none ∨ ∃ i n, s.table (.tossOut tag i n) ≠ none })
      else .pure ((), s)
  | .ready id seed ok, s => .pure ((), if set then { s with unready := s.unready ∨ ¬ (ok ∧ s.tags id = some seed) } else s)

/-! ## The base -/
abbrev Rest (Γ : Setting) := KeyOp Γ ⊕ SecOp Γ ⊕ TossOp Γ
abbrev Rest.Ans : Rest Γ → Type := Two KeyOp.Ans (Two SecOp.Ans TossOp.Ans)
abbrev BaseSt (Γ : Setting) := KeySt Γ × SecSt Γ × TossSt Γ
def base (priv set : Bool) : (x : PadOp Γ ⊕ Rest Γ) → BaseSt Γ → PMF (Two (fun _ => Coin) Rest.Ans x × BaseSt Γ)
  | .inl x, s => (padHost C priv x s.1).map fun r => (r.1, r.2, s.2)
  | .inr (.inl x), s => (keyHost C priv x s.1).map fun r => (r.1, r.2, s.2)
  | .inr (.inr (.inl x)), s => (secHost x s.2.1).map fun r => (r.1, s.1, r.2, s.2.2)
  | .inr (.inr (.inr x)), s => (tossHost set x s.2.2).map fun r => (r.1, s.1, s.2.1, r.2)

/-! ## The coins -/
/-- What the steps of a pool read of a coin once `λ'` is known: the link, the MACs of the link, and `Δ`. -/
abbrev Triple := Four × (Fin 4 → Ext) × Ext
def triple (lam : Four) (x : Coin) : Triple := (x.link lam, fun j => x.2.2.2.2 j + lam j • x.2.2.2.1, x.2.2.1)
def Triple.check (t : Triple) (ℓ : Four) (r : Fin 4 → Ext) : Ext := ∑ j, (r j).mul (t.2.1 j - ℓ j • t.2.2)
inductive CoinOp (Γ : Setting)
  | make (id : B32) (S : Finset (Party Γ.ρ)) (B : ℕ) (last : Party Γ.ρ) (named : ℕ → Party Γ.ρ → Coin)
  | take (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (B : ℕ) | touch (i : Party Γ.ρ) (id : B32) (l : Party Γ.ρ) (n : ℕ)
  | share (i : Party Γ.ρ) (id : B32) (n : ℕ) | link (i : Party Γ.ρ) (id : B32) (lam : Four) | named (id : B32)
abbrev CoinOp.Ans : CoinOp Γ → Type
  | make .. | touch .. => Unit | take .. => Option (ℕ → Coin) | share .. => Score | link .. => ℕ → Triple | named _ => ℕ → Coin
/-- `real` holds the shares that the check would deal. -/
structure CoinSt (Γ : Setting) where
  (coins : B32 → Option (Coins Γ) := fun _ => none) (lam : B32 × Party Γ.ρ → Option Four := fun _ => none)
  (real : B32 × ℕ → Option (Party Γ.ρ → Score) := fun _ => none)
section
variable {Q : Type} {R : Q → Type}
def padCall (x : PadOp Γ) : Prog (PadOp Γ ⊕ Q) (Two (fun _ => Coin) R) Coin := call (R := Two (fun _ => Coin) R) (.inl x)
/-- The coin of the honest member `i`, short of the pads that it shares with cheaters. -/
def part (p : Coins Γ) (id : B32) (i : Party Γ.ρ) (n : ℕ) : Prog (PadOp Γ ⊕ Q) (Two (fun _ => Coin) R) Coin :=
  (fun r => p.shares.elim 0 (· n i) + signed (p.set \ C) i r) <$> forMembers ((p.set \ C).erase i) 0 fun l => padCall (id, i, l, n)
/-- With `split`, the shares of `E` that enter scores are dealt apart from the coins. -/
def coinLayer (split : Bool) : (x : CoinOp Γ ⊕ Q) → CoinSt Γ →
    Prog (PadOp Γ ⊕ Q) (Two (fun _ => Coin) R) (Two CoinOp.Ans R x × CoinSt Γ)
  | .inr x, s => (·, s) <$> call (R := Two (fun _ => Coin) R) (.inr x)
  | .inl (.make id S B last named), s => (fun r => ((), { s with coins := r.2.coins })) <$>
      sample (ideal₂ (· ∈ C) none (.make id S B last named) { coins := s.coins })
  | .inl (.take i id S B), s => (fun r => (r.1.map fun u => if i ∈ C then u else 0, { s with coins := r.2.coins })) <$>
      sample (ideal₂ (· ∈ C) (some i) (.take id S B) { coins := s.coins })
  | .inl (.touch i id l n), s => (fun _ => ((), s)) <$> padCall (id, i, l, n)
  | .inl (.share i id n), s => (s.coins id).elim (pure (0, s)) fun p =>
      if i ∉ C ∧ i ∈ p.taken ∧ n < p.blocks * Γ.ρ.K then
        if split then (fun r => (r.1 i - if (p.set \ C).min = i then (p.named n p.last).1 + ∑ l ∈ p.set ∩ C, ((p.named n l).1 - r.1 l) else 0,
          { s with real := r.2 })) <$> cell s.real (id, n) (sample (sharing p.set))
        else (fun c => (c.1, s)) <$> part C p id i n
      else pure (0, s)
  | .inl (.link i id lam), s => (s.coins id).elim (pure (0, s)) fun p =>
      if i ∉ C ∧ i ∈ p.taken ∧ (s.lam (id, i)).getD lam = lam then
        (fun c => (fun n => if h : n < p.blocks * Γ.ρ.K then triple lam (c ⟨n, h⟩) else 0,
          { s with lam := update s.lam (id, i) (some lam) })) <$> each (p.blocks * Γ.ρ.K) fun n => part C p id i n
      else pure (0, s)
  | .inl (.named id), s => pure ((s.coins id).elim 0 fun p n => if n < p.blocks * Γ.ρ.K then p.named n p.last + ∑ l ∈ p.set ∩ C, p.named n l else 0, s)
end

/-! ## The upper layer -/
abbrev Low (Γ : Setting) := Prog (CoinOp Γ ⊕ Rest Γ) (Two CoinOp.Ans Rest.Ans)
def coin (x : CoinOp Γ) : Low Γ x.Ans := call (R := Two CoinOp.Ans Rest.Ans) (.inl x)
def keyed (x : KeyOp Γ) : Low Γ x.Ans := call (R := Two CoinOp.Ans Rest.Ans) (.inr (.inl x))
def sec (x : SecOp Γ) : Low Γ x.Ans := call (R := Two CoinOp.Ans Rest.Ans) (.inr (.inr (.inl x)))
def toss (x : TossOp Γ) : Low Γ x.Ans := call (R := Two CoinOp.Ans Rest.Ans) (.inr (.inr (.inr x)))
/-- A public call of an oracle of the pool goes to the part that holds it. -/
def oracle : (z : Ora₂ Γ) → Low Γ z.Ans
  | .tossCommit id i s => sec (.ask ((0, id, i), 0, s))
  | .checkCommit id i s => sec (.ask ((1, id, i), 0, s))
  | .shareCommit id i x s => sec (.ask ((2, id, i), x, s))
  | .pads key id a b n => keyed (.pub (.pads key id a b n))
  | .checkPad key id v a b => keyed (.pub (.checkPad key id v a b))
  | z => toss (.ask z)
/-- A round with no coins and no secrets in it. It holds the pads shared with cheaters, the triples and the entries. -/
structure Seat (Γ : Setting) extends Round Γ where
  (known : ℕ → Coin := 0) (trip : ℕ → Triple := 0) (entries : ℕ → Option Entry := fun _ => none)
/-- The board has no coins in it. `clash` says that an honest root was bound before, and `tr` is the first hash of the key that came. -/
structure Up (Γ : Setting) where
  (seats : Party Γ.ρ → B32 → Option (Seat Γ) := fun _ _ => none) (board : Ideal Γ := {})
  (lists : B32 → Option (Party Γ.ρ → Line) := fun _ => none) (joins : List (B32 × ℕ) := []) (clash : Prop := False)
  (tr : Option Bytes := none)
def Up.sit (s : Up Γ) (i : Party Γ.ρ) (id : B32) (p : Seat Γ) : Up Γ := { s with seats := update s.seats i (update (s.seats i) id (some p)) }
def Up.leaf (s : Up Γ) (id : B32) (l : Party Γ.ρ) (n : ℕ) : Option Leaf := do
  (← (← s.board.bound (id, l, ((← s.lists id) l).1))).2 n
/-- The share of the 23 values that no honest member holds, from the sum of the shares named for cheaters and coordinator. -/
def Up.due (s : Up Γ) (id : B32) (S : Finset (Party Γ.ρ)) (named : ℕ → Coin) (n : ℕ) : Coin :=
  named n - ∑ l ∈ S \ C, (s.seats l id).elim 0 (·.known n)
inductive Mid (Γ : Setting)
  | ora (z : Ora Γ) | key (a b : Party Γ.ρ) | mask (a b : Party Γ.ρ) (ct : Dig) (n : ℕ) | ora₂ (z : Ora₂ Γ)
  | ideal (c : Option (Party Γ.ρ)) (x : Ask₂ Γ) | ask (i : Party Γ.ρ) (sent : Party Γ.ρ → Option Four) (x : Ask Γ)
  | pool (i : Party Γ.ρ) (tr : Bytes) (id : B32) (x : In₂ Γ) | look (i : Party Γ.ρ) (id : B32)
  | link (i : Party Γ.ρ) (id : B32) (n : ℕ) | gate (i : Party Γ.ρ) (id : B32) (n : ℕ) (ℓ : Four)
abbrev Mid.Ans : Mid Γ → Type
  | ora z => z.Ans | key .. => B32 | mask .. => Response | ora₂ z => z.Ans | ideal _ x => Option x.Ans | ask _ _ x => x.Ans
  | pool .. => Option (Said₂ Γ) | look .. => Option (Finset (Party Γ.ρ) × Line) | link .. => Four | gate .. => Bool
/-- The calls of the check at the honest party `i`. -/
def asking (Qa Qr : ℕ) (i : Party Γ.ρ) (sent : Party Γ.ρ → Option Four) : (x : Ask Γ) → Up Γ → Low Γ (x.Ans × Up Γ)
  | .join id S B, s => if ∑ p ∈ insert (id, B) s.joins.toFinset, p.2 * Γ.ρ.K ≤ Qa ∧ s.joins.length < Qr then do
      let some _ ← coin (.take i id S B) | pure (false, s)
      let r ← each (B * Γ.ρ.K) fun n => forMembers (S.erase i) 0 fun l =>
        if l ∈ C then keyed (.known id i l n) else (fun _ => 0) <$> coin (.touch i id l n)
      let known (n : ℕ) := if h : n < B * Γ.ρ.K then signed S i (r ⟨n, h⟩) else 0
      pure (true, { s.sit i id { set := S, size := B * Γ.ρ.K, coins := 0, known } with joins := (id, B) :: s.joins })
    else pure (false, s)
  | x, s => match x, s.seats i x.pool with
    | .enter id e, some p => if p.step = 0 then do
        let r ← sample (ideal₂ (· ∈ C) (some i) (.commit id fun _ => none) s.board)
        let own := (r.1, ← sec (.make (0, id, i) 0), ← sec (.make (1, id, i) 0))
        pure ((), { s.sit i id { p with step := 1, own, entries := e } with
          board := r.2, clash := s.clash ∨ s.board.bound (id, i, r.1) ≠ none })
      else pure ((), s)
    | .tag _, some p => pure (if p.step = 7 then some p.seed else none, s)
    | .twist _ n, some p => if p.step = 7 then (fun w => (some fun _ => w, s)) <$> oracle (.tossOut p.seed i n) else pure (none, s)
    | .share id n, some p => if p.step = 7 then (fun E => (some (E + (p.known n).1), s)) <$> coin (.share i id n) else pure (none, s)
    | .prove id n ct c o r, some p => if p.step = 7 then do
        let w ← oracle (.tossOut p.seed i n); let E ← coin (.share i id n)
        let ok := (∃ e, s.board.bound (id, i, p.own.1) = some (some (some i, e))) ∧
          ∃ x ∈ p.entries n, x.Proves Γ.ρ w c r (o - (E + (p.known n).1))
        let claim : FullClaim Γ := ⟨n, ct, c, w, p.lam, o, (p.trip n).1⟩
        pure (ok, if ok then { s with board := { s.board with proved := update s.board.proved ((id, i, p.own.1), claim.shown) (some 0) } }
          else s)
      else pure (false, s)
    | .check id (n, l, ct, c, o), some p => if p.step = 7 then (sent l).elim (pure (false, s)) fun ℓ => do
        let claim : FullClaim Γ := ⟨n, ct, c, ← oracle (.tossOut p.seed l n), p.lam, o, ℓ⟩
        pure (s.board.proved ((id, l, (p.lines l).1), claim.shown) ≠ none, s)
      else pure (false, s)
    | x, _ => pure (x.refuse, s)
/-- When a list is complete, its toss is set. -/
def completing (tr : Bytes) (id : B32) (p : Seat Γ) (s : Up Γ) : Low Γ (Up Γ) := do
  let seen ← sec .seen
  if h : s.lists id = none ∧ (∀ l ∈ p.set \ C, ∃ p' ∈ s.seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) ∧
      ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set, seen ((0, id, l), 0, sd l) = some (p.lines l).2.1 then do
    let s := { s with lists := update s.lists id (some p.lines) }
    let named ← coin (.named id)
    toss (.fix id tr (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, h.2.2.choose l)) p.size fun n =>
      ∑ l ∈ p.set ∩ C, (s.leaf id l n).elim 0 (·.2) - ((s.due C id p.set named n).1, (s.due C id p.set named n).2.1))
    pure s
  else pure s
/-- The pool of `p` is sound: its list is the complete one, all honest members hold its seed, and its links are true. -/
def Up.Sound (s : Up Γ) (id : B32) (p : Seat Γ) (named : ℕ → Coin) : Prop :=
  (∃ L ∈ s.lists id, onSet p.set L = onSet p.set p.lines) ∧ (∀ l ∈ p.set \ C, ∃ p' ∈ s.seats l id, 3 ≤ p'.step ∧ p'.seed = p.seed) ∧
  ∀ n < p.size, p.links n = ∑ l ∈ p.set \ C, (s.seats l id).elim 0 (fun p' => (p'.trip n).1) + (s.due C id p.set named n).link p.lam
/-- Steps 2 to 7 of the pool `id` at the honest party `i`. The name of the pool in the input is not read. -/
def pooling (i : Party Γ.ρ) (tr : Bytes) (id : B32) (p : Seat Γ) (s : Up Γ) : In₂ Γ → Low Γ (Option (Said₂ Γ) × Up Γ)
  | .pool2 _ lines => if p.step = 1 ∧ lines i = p.own then do
      let bound (r : Root Γ) := if r.1 = id ∧ r.2.1 ∈ p.set ∧ r.2.2 = (lines r.2.1).1 then (s.board.bound r).or (some none)
        else s.board.bound r
      let b := { s.board with bound }
      let secret ← sec (.show (0, id, i)); let p := { p with step := 2, lines }
      (some (.secret secret), ·) <$> completing C tr id p { s.sit i id p with board := b }
    else (none, ·) <$> completing C tr id p s
  | .pool3 _ secrets => do
    let cms ← forMembers p.set 0 fun l => oracle (.tossCommit id l (secrets l))
    if p.step = 2 ∧ ∀ l ∈ p.set, cms l = (p.lines l).2.1 then
      let seed ← oracle (.toss tr id (onSet p.set fun l => ((p.lines l).1, (p.lines l).2.1, secrets l))); let lam ← oracle (.link seed)
      let t ← coin (.link i id lam); let trip (n) := t n + triple lam (p.known n)
      pure (some (.links ((List.range p.size).map fun n => (trip n).1)), s.sit i id { p with step := 3, seed, lam, trip })
    else pure (none, s)
  | .pool4 _ links => if p.step = 3 then (fun x => (some (.secret x), s.sit i id { p with step := 4, links })) <$> sec (.show (1, id, i))
      else pure (none, s)
  | .pool5 _ secrets => do
    let cms ← forMembers p.set 0 fun l => oracle (.checkCommit id l (secrets l))
    if p.step = 4 ∧ ∀ l ∈ p.set, cms l = (p.lines l).2.2 then
      let seed' ← oracle (.checkSeed id p.seed (onSet p.set fun l => ((p.lines l).2.2, secrets l)))
      let r ← each p.size fun n => oracle (.weights seed' n)
      let view ← oracle (.view p.seed seed' ((List.range p.size).map p.links))
      let pads ← forMembers (p.set.erase i) 0 fun l => keyed (.check id view i l)
      let share := ∑ n : Fin p.size, (p.trip n).check (p.links n) (r n) + signed p.set i pads
      let commit ← sec (.make (2, id, i) share)
      pure (some (.commit commit), s.sit i id { p with step := 5, share, commit })
    else pure (none, s)
  | .pool6 _ commits => if p.step = 5 ∧ commits i = p.commit then
      (fun x => (some (.opening p.share x), s.sit i id { p with step := 6, commits })) <$> sec (.show (2, id, i)) else pure (none, s)
  | .pool7 _ openings => do
    let cms ← forMembers p.set 0 fun l => oracle (.shareCommit id l (openings l).1 (openings l).2)
    if p.step = 6 ∧ ∀ l ∈ p.set, cms l = p.commits l then
      if ∑ l ∈ p.set, (openings l).1 = 0 then
        toss (.ready id p.seed (s.Sound C id p (← coin (.named id))))
        pure (some (.inner .done), s.sit i id { p with step := 7 })
      else pure (some (.inner .done), s.sit i id { p with step := 8 })
    else pure (none, s)
  | _ => pure (none, s)
def upper (Qa Qr : ℕ) : (x : Mid Γ) → Up Γ → Low Γ (x.Ans × Up Γ)
  | .ora z, s => (·, s) <$> keyed (.ora z)
  | .key a b, s => (·, s) <$> keyed (.key a b)
  | .mask a b ct n, s => (·, s) <$> keyed (.mask a b ct n)
  | .ora₂ z, s => (·, s) <$> oracle z
  | .ideal c x, s => if ∀ i ∈ c, i ∈ C then match c, x with
      | none, .make id S B last named => (some ·, s) <$> coin (.make id S B last named)
      | some i, .take id S B => (some ·, s) <$> coin (.take i id S B)
      | c, x => (fun r => (some r.1, { s with board := r.2 })) <$> sample (ideal₂ (· ∈ C) c x s.board)
    else pure (none, s)
  | .ask i sent x, s => if i ∉ C then asking C Qa Qr i sent x s else pure (x.refuse, s)
  | .pool i tr id x, s => if i ∉ C then (s.seats i id).elim (pure (none, s)) fun p =>
      pooling C i (s.tr.getD tr) id p { s with tr := some (s.tr.getD tr) } x else pure (none, s)
  | .look i id, s => pure ((s.seats i id).map fun p => (p.set, p.own), s)
  | .link i id n, s => pure ((s.seats i id).elim 0 fun p => if p.step = 7 then (p.trip n).1 else 0, s)
  | .gate i id n ℓ, s => pure ((s.seats i id).elim false fun p => p.step = 7 ∧ (p.trip n).1 + ℓ = p.links n, s)
/-- What a call of the upper layer costs. The calls whose number grows with the size of a pool are bounded by the caps. -/
def cost : Mid Γ → ℕ
  | .ora (.mask ..) | .mask .. | .ora₂ _ | .ideal .. | .ask _ _ (.twist ..) | .ask _ _ (.prove ..) | .ask _ _ (.check ..) => 1
  | .ask _ _ (.join ..) | .ask _ _ (.enter ..) => 32
  | .pool .. => 64
  | _ => 0
/-- The end of a run: the result, and the states of the layers. -/
abbrev End (Γ : Setting) (α : Type) := ((α × Up Γ) × CoinSt Γ) × BaseSt Γ
/-- A run of `D` over the layers, with the three switches. -/
def run {α : Type} (Qa Qr : ℕ) (priv set split : Bool) (D : Prog (Mid Γ) Mid.Ans α) : PMF (End Γ α) :=
  (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)).bind fun K =>
    lawWith (base C priv set) ((D.serve (upper C Qa Qr) {}).serve (coinLayer C split) {}) ({ K := K }, {}, {})

/-! ## The caller -/
/-- A program on the upper layer and on `H`. -/
abbrev Top (Γ : Setting) := Prog (Mid Γ ⊕ Bytes) (Two Mid.Ans fun _ => Out)
def mid (x : Mid Γ) : Top Γ x.Ans := call (R := Two Mid.Ans fun _ => Out) (.inl x)
def hash (x : Bytes) : Top Γ Out := call (R := Two Mid.Ans fun _ => Out) (.inr x)
/-- `operate`, with masks under handles. The pair keys in the vault are not read. -/
def operating (k : Public) (i : Party Γ.ρ) (sent : Party Γ.ρ → Option Four) : (x : Op Γ) → Vault Γ → Top Γ (x.Ans × Vault Γ)
  | .respond id S n ct c _, s => (fun r => (modq ((s.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) c (s.key.share S i) + r, s)) <$>
      masks (fun l => mid (.mask i l ct n)) S i
  | x, s => (operate k i x s).via fun | .inl (.inl y) => hash y | .inl (.inr z) => mid (.ora z) | .inr a => mid (.ask i sent a)
abbrev Own (Γ : Setting) := Ledger Γ × Vault Γ
def within (k : Public) (i : Party Γ.ρ) (run : ℕ) (sent : Party Γ.ρ → Option Four) (x : Command (types Γ) ⊕ In Γ) (s : Own Γ) :
    Top Γ (Said Γ × Own Γ) := (fun r => (r.1.1, r.1.2, r.2)) <$> (control k i run x s.1).serve (operating k i sent) s.2
/-- `received`, through the upper layer. -/
def receiving (i : Party Γ.ρ) (s : Own Γ) (id : B32) (b : ℕ) (replies : Party Γ.ρ → Option ((Dig × Fin Γ.ρ.K × Score) × Four)) :
    Top Γ (Party Γ.ρ → Option Four) := do
  match ← mid (.look i id), (s.1.pools id).map fun p : Held Γ => p.stage b with
  | some (S, _), some (Stage.proved ct k _ os) => do
    let ok ← mid (.gate i id (number b k) (∑ m ∈ S.erase i, (replies m).elim 0 (·.2)))
    pure fun l => if (∀ m ∈ S.erase i, ∃ r ∈ replies m, r.1 = (ct, k, os m)) ∧ ok then (replies l).map (·.2) else none
  | _, _ => pure fun _ => none
/-- `step₂`, through the upper layer. -/
def stepping (k : Public) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : Own Γ) : Top Γ (Said₂ Γ × Own Γ) :=
  let plain (x) := (fun r => (Said₂.inner r.1, r.2)) <$> within k i run (fun _ => none) x s
  let pool (id : B32) (x : In₂ Γ) : Top Γ (Said₂ Γ × Own Γ) := do
    if (← mid (.look i id)) = none then pure (.inner .refused, s) else
      (·.getD (.inner .refused), s) <$> mid (.pool i (take 64 (← hash k.pk.encode)) id x)
  match x with
  | .inl t => plain (.inl t)
  | .inr (.pool1 id S B) => do
    let r ← within k i run (fun _ => none) (.inr (.join id S B)) s
    if r.1 = .done then (fun v => (.line (v.elim 0 (·.2)), r.2)) <$> mid (.look i id) else pure (.inner .refused, r.2)
  | .inr (.pool2 id x) => pool id (.pool2 id x) | .inr (.pool3 id x) => pool id (.pool3 id x) | .inr (.pool4 id x) => pool id (.pool4 id x)
  | .inr (.pool5 id x) => pool id (.pool5 id x) | .inr (.pool6 id x) => pool id (.pool6 id x)
  | .inr (.pool7 id x) => do let _ ← pool id (.pool7 id x); plain (.inr (.ready id))
  | .inr (.commit id b) => plain (.inr (.commit id b))
  | .inr (.reveal id b cms sums) => plain (.inr (.reveal id b cms sums))
  | .inr (.score id b seeds) => plain (.inr (.score id b seeds))
  | .inr (.prove id b n os) => do
    let r ← within k i run (fun _ => none) (.inr (.prove id b n os)) s
    if r.1 = .refused then pure (.inner .refused, r.2) else (fun ℓ => (.proved r.1 ℓ, r.2)) <$> mid (.link i id (number b n))
  | .inr (.answer id b replies) => do
    (fun r => (.inner r.1, r.2)) <$> within k i run (← receiving i s id b replies) (.inr (.answer id b)) s
def oracles : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → Top Γ (Hashes₂ Γ y)
  | .inl x => hash x | .inr (.inl z) => mid (.ora z) | .inr (.inr z) => mid (.ora₂ z)
def calling (Qa Qs Qr : ℕ) (k : Public) : (x : Move (scheme₂ Γ)) → Log (scheme₂ Γ) × (Party Γ.ρ → Own Γ) →
    Top Γ (x.Reply × Log (scheme₂ Γ) × (Party Γ.ρ → Own Γ))
  | .oracle y, g => (·, g) <$> oracles y
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => (·, g) <$> mid (.ideal c x)
  | .step i run x, g => if i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows g.1 i run x ∧ (x.isLeft → ∀ t, ¬ g.1.Started i run t) then
      (fun r => (some (r.1, []), g.1.add (.step i run x r.1 []), update g.2 i r.2)) <$> stepping k i run x (g.2 i)
    else pure (none, g)
/-- The game from the deal on, with its verdict. -/
def playing (Qa Qs Qr : ℕ) (A : Adversary (scheme₂ Γ) (Forgery (types Γ))) (a : Rho × Mat) (d : Deal Γ.ρ) : Top Γ Prop := do
  let k : Public := (a, image a.2 d.secret); let pub := (k, d.estimate ∅)
  let K ← each _ fun i => each _ fun l => mid (.key i l)
  let (f, g) ← (A (pub, fun i => if i ∈ C then some ((k, {}, { key := d.heldBy i, pair := K i }), fun _ => none) else none)).serve
    (calling C Qa Qs Qr k) (⟨pub, C.toList.map .corrupt⟩, fun i => ({}, { key := d.heldBy i, pair := 0 }))
  ((model₂ Γ Qa Qs Qr).unapproved 0 f ⟨g.1, fun i => (dealt k d 0 i, fun _ => none), {}⟩).via oracles
def caller (Qa Qs Qr : ℕ) (A : Adversary (scheme₂ Γ) (Forgery (types Γ))) : Prog (Mid Γ) Mid.Ans Prop :=
  aside (fun _ => Common.unif Out) do
    playing C Qa Qs Qr A (← sample (Common.unif (Rho × Mat))) (← sample (given (deal Γ.ρ) Γ.Δ.pass))

end Glaze.Game.Hybrid
