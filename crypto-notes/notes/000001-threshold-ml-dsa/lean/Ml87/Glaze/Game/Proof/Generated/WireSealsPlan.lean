import Ml87.Glaze.Game.Statement.WiredClaims
import Ml87.Glaze.Game.Proof.Pool.Defs
import Ml87.Glaze.Common.Tools.OracleTable
-- A copy of `Glaze.Game.Proof.Generated.WireSealsPlan` at the constants of ML-DSA-87.
/-! # The hops from the ideal service to ideal channels

`real` is the game over the ideal service, written flat. The *desk* plays the game of key generation beside the simulator of the channels, and it asks the host
`low` for all oracles, for the key of an honest and a corrupt party, and for the pads and masks of two honest parties. The desk does not read the uniform keys of the service.

Modes of the desk: 0 runs each step, 1 applies the rules of the inner log, and 2 uses ideal channels. Levels of the host: 0 reads public points, 1 keeps pairs
beyond a cap apart, 2 keeps hidden keys apart, 3 keeps pads and masks of honest pairs apart, and 4 reads the keys of mixed pairs at their public points again. -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {α : Type} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ))

/-! ## Keys of the service -/
/-- The distribution of the stock. -/
def stocks (π : Suite Γ.ρ) (R₀ : ℕ) : PMF (Stock π R₀) := Env.closed.law (stock π R₀)
/-- The stock with the uniform keys `u`. -/
def rekey (z : Stock π R₀) (u : Link Γ R₀ → Shared32) : Stock π R₀ := { z with key x := if x.2.1 < x.2.2 then u x else (z.link x).2 }
/-- What the honest party `l` gets from a ciphertext. -/
def got (z : Stock π R₀) (l : Party Γ.ρ) (c : Bytes) : Shared32 := (z.listed C True l (π.ofBytes c)).getD (π.opens (z.kem l).2 (π.ofBytes c))
/-- The ciphertext is that of a lesser honest party to `l`. -/
def Lesser (z : Stock π R₀) (l : Party Γ.ρ) (c : Bytes) : Prop := ∃ x : Link Γ R₀, x.2.1 ∉ C ∧ x.2.1 < l ∧ x.2.2 = l ∧ (z.link x).1 = π.ofBytes c
/-- A view of step 1 and a pair. -/
abbrev Name (Γ : Setting) := Entries Γ.ρ × Party Γ.ρ × Party Γ.ρ
def named (v : Entries Γ.ρ) (i l : Party Γ.ρ) : Name Γ := (v, min i l, max i l)
/-- The point of the key of a pair. The key that went to a corrupt party is `s`. -/
def point (z : Stock π R₀) (x : Name Γ) (s : Shared32) : Ora₆ Γ.ρ := .link x.1 x.2.1 x.2.2
  (if x.2.2 ∈ C then s else got C z x.2.2 ((x.1 x.2.1).tag.1 x.2.2)) (if x.2.1 ∈ C then s else got C z x.2.1 ((x.1 x.2.2).tag.1 x.2.1))
/-- The point holds a uniform key. -/
def Hidden (z : Stock π R₀) (x : Name Γ) : Prop :=
  x.2.2 ∉ C ∧ Lesser C z x.2.2 ((x.1 x.2.1).tag.1 x.2.2) ∨ x.2.1 ∉ C ∧ Lesser C z x.2.1 ((x.1 x.2.2).tag.1 x.2.1)

/-! ## The game over the ideal service -/
abbrev On₆ (Γ : Setting) := Prog (Hash₆ Γ) (Hashes₆ Γ)
structure Real (π : Suite Γ.ρ) (test : ℕ → Pair → Prop) where
  (log : Log (scheme₆ π test)) (state : Party Γ.ρ → Inner₆ π test) (register : Register π) (signed : List (Party Γ.ρ × Bytes) := [])
/-- How the calls of the honest party `i` are answered. -/
def lower (z : Stock π R₀) (i : Party Γ.ρ) : (y : (Hash₆ Γ ⊕ Ask₆ π) ⊕ Crypt π) → Register π × List (Party Γ.ρ × Bytes) →
    On₆ Γ (Two (Two (Hashes₆ Γ) Ask₆.Ans) Crypt.Ans y × Register π × List (Party Γ.ρ × Bytes))
  | .inl (.inl y), s => (·, s) <$> call y
  | .inl (.inr x), s => (fun r => (r.1, r.2, s.2)) <$> register (· ∈ C) (some i) x s.1
  | .inr (.sign m), s => (·, s.1, (i, m) :: s.2) <$> closed (π.sig.sign (z.id i).2 m)
  | .inr (.verify l vk m t), s => pure (if l ∈ C then π.checks vk m t else π.checks (z.id l).1 m t ∧ (l, m) ∈ s.2, s)
  | .inr (.encaps k l ek), s => (·, s) <$> if h : l ∉ C ∧ k < R₀ then
      let y := z.link (⟨k, h.2⟩, i, l); pure (y.1, (z.listed C True l y.1).getD y.2) else closed (π.kem.encaps ek)
  | .inr (.decaps c), s => pure ((z.listed C True i c).getD (π.opens (z.kem i).2 c), s)
variable (test : ℕ → Pair → Prop) (n : Numbers) (Qr R : ℕ)
/-- The rules for a step. -/
def Admits (R₀ : ℕ) (w : Log (scheme₆ π test)) (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₆ π) : Prop :=
  i ∉ C ∧ (modelOn test _ _ _ R₀ n.Qa n.Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
def really (z : Stock π R₀) : (x : Move (scheme₆ π test)) → Real π test → On₆ Γ (x.Reply × Real π test)
  | .oracle y, g => (·, g) <$> call y
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ C then (fun r => (some r.1, { g with register := r.2 })) <$> register (· ∈ C) c x g.register else pure (none, g)
  | .step i run x, g => if Admits C test n Qr R₀ g.log i run x then
      (fun r => (some r.1.1, ⟨g.log.add (.step i run x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2.1, r.2.2⟩)) <$>
        (wired test i run x (g.state i)).serve (lower C z i) (g.register, g.signed)
    else pure (none, g)
/-- What the adversary gets at the start. -/
def given₆ (z : Stock π R₀) : Unit × (Party Γ.ρ → Option (scheme₆ π test).State) :=
  ((), fun i => if i ∈ C then some (((z.id i).2, (z.kem i).2), (fun _ => (none, {}), fun _ => none), fun _ => {}, 0) else none)
/-- The clauses of the goal on a log. -/
def Fresh (w : Log (scheme₅ Γ test)) (x : Ident Γ.ρ) (M : Bytes) : Prop :=
  #(numbered w) ≤ R ∧ ∀ i run r, w.Started i run (.sign r) → (plainRequest r).share = holding x.k → r.msg ≠ M
variable (A : Adversary (scheme₆ π test) (Claimed π))
def real (z : Stock π R₀) : On₆ Γ Prop := do
  let ((x, _, M, σ), g) ← (A (given₆ C test z)).serve (really C test n Qr z)
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => ((fun _ => (none, {}), fun _ => none), fun _ => {}, 0), { keys := z.public }, []⟩
  pure ((← accepts (fun b => call (R := Hashes₆ Γ) (.inl (.inl (.inl b)))) 75 x.k.pk M σ) ∧ (∀ l ∉ C, (l, π.text (l, .inr x)) ∈ g.signed) ∧
    Fresh test R (unsigned g.log) x M)
variable (R₀) in
def realChance : ℝ≥0∞ := mean (stocks π R₀) fun z => mean (Common.unif _) fun u =>
  mean (lawWith (ro laws₆) (real C test n Qr R A (rekey z u)) fun _ => none) fun r => ind r.1

/-! ## The host below the desk -/
abbrev Hash₅ (Γ : Setting) := (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ.ρ
def laws₅ (y : Hash₅ Γ) : PMF (Hashes₅ Γ y) := laws₆ (.inl y)
/-- The pad for a piece, or the mask. -/
abbrev Use (Γ : Setting) := Option (PieceSet Γ.ρ)
abbrev Use.Ans : Use Γ → Type | some _ => B32 | none => Part
def Use.law : (j : Use Γ) → PMF j.Ans | some _ | none => Common.unif _
def Use.zero : (j : Use Γ) → j.Ans | some _ | none => 0
inductive Chan (Γ : Setting) | hash (y : Hash₅ Γ) | pub (y : Ora₆ Γ.ρ) | key (x : Name Γ) (s : Shared32) | hid (x : Name Γ) (j : Use Γ)
abbrev Chan.Ans : Chan Γ → Type | hash y => Hashes₅ Γ y | pub y => y.Ans | key .. => B32 | hid _ j => j.Ans
abbrev OnChan (Γ : Setting) := Prog (Chan Γ) Chan.Ans
/-- The points of the table of channels that a call can read. -/
def cost : Chan Γ → ℕ | .hash _ => 0 | .pub _ | .key .. => 1 | .hid .. => 2
structure Tabs (Γ : Setting) where
  (five : Tab (Hashes₅ Γ) := fun _ => none) (six : Tab (Ora₆.Ans (ρ := Γ.ρ)) := fun _ => none)
  (keys : Tab fun _ : Name Γ × Shared32 => B32 := fun _ => none) (apart : Tab fun y : Name Γ × Use Γ => y.2.Ans := fun _ => none)
  (names : Finset (Name Γ) := ∅)
namespace Tabs
variable (t : Tabs Γ)
def read (y : Ora₆ Γ.ρ) : PMF (y.Ans × Tabs Γ) := (ro Ora₆.law y t.six).map fun r => (r.1, { t with six := r.2 })
def keyAt (k : ℕ) (z : Stock π R₀) (x : Name Γ) (s : Shared32) : PMF (B32 × Tabs Γ) :=
  if (k = 2 ∨ k = 3) ∧ Hidden C z x then (ro (fun _ => Common.unif B32) (x, s) t.keys).map fun r => (r.1, { t with keys := r.2 })
  else t.read (point C z x s)
def under (κ : B32) (x : Name Γ) : (j : Use Γ) → PMF (j.Ans × Tabs Γ)
  | some U => t.read (.pad κ U) | none => t.read (.mask κ x.1 x.2.1 x.2.2)
end Tabs
/-- The number of pairs of honest parties on views of their runs. -/
def cap (Γ : Setting) (R₀ : ℕ) : ℕ := Γ.ρ.N ^ 2 * R₀
/-- The host at level `k`. -/
def low (k : ℕ) (z : Stock π R₀) : (y : Chan Γ) → Tabs Γ → PMF (y.Ans × Tabs Γ)
  | .hash y, t => (ro laws₅ y t.five).map fun r => (r.1, { t with five := r.2 })
  | .pub y, t => t.read y
  | .key x s, t => if x.2.1 ∉ C ∧ x.2.2 ∉ C then pure (0, t) else t.keyAt C k z x s
  | .hid x j, t => if x.2.1 ∈ C ∨ x.2.2 ∈ C then pure (j.zero, t) else
      let full := x ∉ t.names ∧ cap Γ R₀ ≤ #t.names
      let t' := if Hidden C z x ∧ ¬ full then { t with names := insert x t.names } else t
      if Hidden C z x ∧ (3 ≤ k ∨ 1 ≤ k ∧ full) then (ro (fun y : Name Γ × Use Γ => y.2.law) (x, j) t'.apart).map fun r => (r.1, { t' with apart := r.2 })
      else (t'.keyAt C k z x 0).bind fun r => r.2.under r.1 x j
/-- The chance of a true result at level `k`, over the uniform keys. -/
def value (k : ℕ) (z : Stock π R₀) (D : OnChan Γ Prop) : ℝ≥0∞ :=
  mean (Common.unif _) fun u => mean (lawWith (low C k (rekey z u)) D {}) fun r => ind r.1

/-! ## The desk -/
/-- The log of the outer game, the inner game, the notes of the simulator, the sealed seeds between honest parties, and the digests of first messages that were sent or
named. `clash` says that a first message repeats or was named before, and `odd` that a call came out of order. -/
structure Desk (π : Suite Γ.ρ) (test : ℕ → Pair → Prop) where
  (log : Log (scheme₆ π test)) (game : Config (scheme₅ Γ test)) (register : Register π) (count : Party Γ.ρ → ℕ := 0)
  (first : Party Γ.ρ × ℕ → Option (Body Γ.ρ × (Party Γ.ρ → Shared32)) := fun _ => none)
  (view : Party Γ.ρ × ℕ → Option (Trail Γ.ρ × Option (Ident Γ.ρ)) := fun _ => none)
  (dealt : Entries Γ.ρ × PieceSet Γ.ρ × Party Γ.ρ → Option B32 := fun _ => none) (seen : Finset (Party Γ.ρ × Dig) := ∅) (clash odd : Prop := False)
def ask (y : Chan Γ) : OnChan Γ y.Ans := call y
variable {test}
namespace Desk
variable (d : Desk π test)
def board : Board Γ := d.game.shared
def setBoard (b : Board Γ) : Desk π test := { d with game := { d.game with shared := b } }
def flag (P : Prop) : Desk π test := { d with odd := d.odd ∨ P }
/-- A call of the ideal resources. -/
def ideal (c : Option (Party Γ.ρ)) (x : Ask₅ Γ) : OnChan Γ (x.Ans × Desk π test) := (fun r => (r.1, d.setBoard r.2)) <$> Generated.board (· ∈ C) c x d.board
/-- The key of the honest party `i` with the corrupt party `l`. -/
def mixed (v : Entries Γ.ρ) (i l : Party Γ.ρ) : OnChan Γ (Option B32) :=
  (anyOf fun y : Body Γ.ρ × (Party Γ.ρ → Shared32) => y.1 = v i ∧ ∃ run, d.first (i, run) = some y).elim (pure none) fun y =>
    some <$> ask (.key (named v i l) (y.2 l))
/-- The pads of `i` with corrupt parties. -/
def pads (v : Entries Γ.ρ) (i : Party Γ.ρ) (P : PieceSet Γ.ρ × Party Γ.ρ → Prop) : OnChan Γ (PieceSet Γ.ρ × Party Γ.ρ → B32) :=
  across fun x => if x.2 ∈ C ∧ P x then do ask (.pub (.pad ((← d.mixed v i x.2).getD 0) x.1)) else pure 0
/-- The signatures of corrupt parties enter the board. -/
def enter (a : Party Γ.ρ → Item Γ.ρ) : Desk π test :=
  d.setBoard { d.board with signed l := if l ∈ C then insert (a l) (d.board.signed l) else d.board.signed l }
/-- The seeds for `i` from the dealers that `P` names enter the board. -/
def mail (v : Entries Γ.ρ) (i : Party Γ.ρ) (P : PieceSet Γ.ρ × Party Γ.ρ → Prop) (s : PieceSet Γ.ρ × Party Γ.ρ → B32) : Desk π test :=
  d.setBoard { d.board with mail y := ((anyOf (Deals · y.2.1)).filter fun l => y.1 = v ∧ y.2.2 = i ∧ P (y.2.1, l)).elim (d.board.mail y) fun l => some (s (y.2.1, l)) }
end Desk
variable (k : ℕ) (z : Stock π R₀)
/-- How the calls in a step of the honest party `i` are answered. -/
def hosting (i : Party Γ.ρ) : (y : Hash₅ Γ ⊕ Ask₅ Γ) → Desk π test → OnChan Γ (Two (Hashes₅ Γ) Ask₅.Ans y × Desk π test)
  | .inl y, d => (·, d) <$> ask (.hash y)
  | .inr (.send v U l s), d => (d.flag (d.dealt (v, U, l) ≠ none)).ideal C (some i) (.send v U l s)
  | .inr (.mask v l), d => if l ∈ C then do
        let κ ← d.mixed v i l
        if 2 ≤ k then d.ideal C (some i) (.mask v l) else
          κ.elim (pure (0, d.flag True)) fun κ => (·, d) <$> ask (.pub (.mask κ v (min i l) (max i l)))
      else if 2 ≤ k then d.ideal C (some i) (.mask v l) else (·, d.flag (¬ Hidden C z (named v i l))) <$> ask (.hid (named v i l) none)
  | .inr x, d => d.ideal C (some i) x
/-- A step in the inner game. -/
def play (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ Γ) (d : Desk π test) :
    OnChan Γ (Option (Said₅ Γ × List (Note (types₅ Γ))) × Desk π test) :=
  if 1 ≤ k → (model₅ Γ test True R₀ n.Qa n.Qs Qr).allows d.game.log i run x ∧ (x.isLeft → ∀ t, ¬ d.game.log.Started i run t) then
    (fun r => (some r.1.1, { r.2 with game := ⟨d.game.log.add (.step i run x r.1.1.1 r.1.1.2), update d.game.state i r.1.2, r.2.board⟩ })) <$>
      ((scheme₅ Γ test).step i run x () (d.game.state i)).serve (hosting C k z i) d
  else pure (none, d)
abbrev Reply₆ (π : Suite Γ.ρ) := (Said₅ Γ × Option π.sig.Sig) × List (Note (types₅ Γ))
/-- `stepping`, on the desk. -/
def acting (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ Γ) (t : Trail Γ.ρ) (d : Desk π test) : OnChan Γ (Reply₆ π × Desk π test) := do
  let (o, d) ← play C n Qr k z i run x d
  let (y, notes) := o.getD (.quiet, [])
  match y with
  | .signed a => do
    pure (((y, ← closed (π.sig.sign (z.id i).2 (π.text (i, a)))), notes), { d with view := update d.view (i, run) (some (a.elim (·.1) fun _ => t, a.getRight?)) })
  | .inner _ => pure (((y, none), notes), d)
  | .loaded a => pure (((y, none), notes), { d with view := update d.view (i, run) none, register.live := insert a d.register.live })
  | .quiet => pure (((y, none), notes), if x matches .inl (.keygen ..) | .inr (.next _) | .inr (.seal _) | .inr .last then
      { d with view := update d.view (i, run) none } else d)
/-- Step 2, on the messages `v` of step 1. -/
def dealing (i : Party Γ.ρ) (run : ℕ) (v : Entries Γ.ρ) (d : Desk π test) : OnChan Γ (Reply₆ π × Desk π test) := do
  let (_, d) ← play C n Qr k z i run (.inr (.next v)) d
  let ok := ∃ r ∈ ((d.game.state i).1 run).1, r.dealt
  let seed (x : PieceSet Γ.ρ × Party Γ.ρ) := d.board.mail (v, x)
  let p ← d.pads C v i fun x => Deals i x.1 ∧ x.2 ∉ x.1.1
  let sealed ← across fun x : PieceSet Γ.ρ × Party Γ.ρ => if ¬ Deals i x.1 ∨ x.2 ∈ x.1.1 ∨ x.2 = i then pure 0 else
    if x.2 ∈ C then pure ((seed x).getD 0 + p x) else
    if k < 2 ∧ ok then ((seed x).getD 0 + ·) <$> ask (.hid (named v i x.2) (some x.1)) else sample (Common.unif B32)
  let P (x : PieceSet Γ.ρ × Party Γ.ρ) := ok ∧ Deals i x.1 ∧ x.2 ∉ x.1.1 ∧ x.2 ≠ i ∧ x.2 ∉ C
  acting C n Qr k z i run (.inr (.seal (fun _ => [], sealed))) []
    ({ d with dealt y := if y.1 = v ∧ P y.2 then some (sealed y.2) else d.dealt y }.flag
      (∃ x, P x ∧ (d.dealt (v, x) ≠ none ∨ seed x = none ∨ ¬ Hidden C z (named v i x.2))))
/-- Step 3, on the view `t` of step 1 and the messages `es` of step 2. -/
def reading (i : Party Γ.ρ) (run : ℕ) (t : Trail Γ.ρ) (es : Entries Γ.ρ) (d : Desk π test) : OnChan Γ (Reply₆ π × Desk π test) := do
  let v := t.step 1
  let opened (p : PieceSet Γ.ρ × Party Γ.ρ → B32) (x : PieceSet Γ.ρ × Party Γ.ρ) := (es x.2).tag.2 (x.1, i) - p x
  let p ← d.pads C v i fun x => Deals x.2 x.1 ∧ i ∉ x.1.1
  let d := d.mail v i (fun x => x.2 ∈ C ∧ i ∉ x.1.1) (opened p)
  let P (x : PieceSet Γ.ρ × Party Γ.ρ) := k < 2 ∧ (∀ l, .inl (t, es l) ∈ d.board.signed l) ∧ Deals x.2 x.1 ∧ i ∉ x.1.1 ∧ x.2 ≠ i ∧ x.2 ∉ C
  let q ← across fun x => if P x then ask (.hid (named v i x.2) (some x.1)) else pure 0
  acting C n Qr k z i run (.inr (.next es)) t ((d.mail v i P (opened q)).flag
    (∃ x, P x ∧ (d.dealt (v, x.1, i) ≠ some ((es x.2).tag.2 (x.1, i)) ∨ ¬ Hidden C z (named v i x.2))))
/-- `wiringStep`, on the desk. -/
def working (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₆ π) (d : Desk π test) : OnChan Γ (Reply₆ π × Desk π test) :=
  let d := { d with register.fixed := True }; let keys := d.register.keys
  let checked (a : Party Γ.ρ → Item Γ.ρ) (sigs : Party Γ.ρ → Option π.sig.Sig) (go : Desk π test → OnChan Γ (Reply₆ π × Desk π test)) :=
    if ∀ l, ∃ s ∈ sigs l, π.checks (keys l).1 (π.text (l, a l)) s then go (d.enter C a) else acting C n Qr k z i run (.inr (.seal (fun _ => [], 0))) [] d
  match x with
  | .inl (.keygen c a) =>
    if Injective (keys · |>.1) ∧ Injective (keys · |>.2) then do
      let e ← each _ fun l => if l = i then pure ([], 0) else if h : l ∉ C ∧ d.count i < R₀ then
        pure (π.toBytes (z.link (⟨_, h.2⟩, i, l)).1, 0) else Prod.map π.toBytes id <$> closed (π.kem.encaps (keys l).2)
      let (y, d) ← acting C n Qr k z i run (.inl (.keygen c (a.1, (e · |>.1), 0))) [] { d with count := update d.count i (d.count i + 1) }
      pure (y, match y.1.1 with
        | .signed (.inl b) => { d with
            first := update d.first (i, run) (some (b.2, (e · |>.2))), seen := insert (i, b.2.digest) d.seen, clash := d.clash ∨ (i, b.2.digest) ∈ d.seen }
        | _ => d)
    else pure (((.quiet, none), []), d)
  | .inl t => acting C n Qr k z i run (.inl t) [] d
  | .inr (.session a y) => acting C n Qr k z i run (.inr (.session a y)) [] d
  | .inr (.last sigs) =>
    let go := acting C n Qr k z i run (.inr .last) []
    ((d.view (i, run)).bind (·.2)).elim (go d) fun a => checked (fun _ => .inr a) sigs go
  | .inr (.next es sigs) => (d.view (i, run)).elim (pure (((.quiet, none), []), d)) fun (t, _) =>
    checked (fun l => .inl (t, es l)) sigs (if t.length = 0 then dealing C n Qr k z i run es else if t.length = 1 then reading C n Qr k z i run t es
      else acting C n Qr k z i run (.inr (.next es)) (t ++ [es]))
/-- How the desk answers the moves of the adversary. -/
def desk : (x : Move (scheme₆ π test)) → Desk π test → OnChan Γ (x.Reply × Desk π test)
  | .oracle (.inl y), d => (·, d) <$> ask (.hash y)
  | .oracle (.inr (.mask κ v a b)), d => do
    let (i, l) := if a ∈ C then (b, a) else (a, b)
    let κ' ← if a < b ∧ i ∉ C ∧ l ∈ C then d.mixed v i l else pure none
    let d := { d with seen := insert (i, (v i).digest) d.seen }
    if 2 ≤ k ∧ κ' = some κ then d.ideal C (some l) (.mask v i) else (·, d) <$> ask (.pub (.mask κ v a b))
  | .oracle (.inr y), d => (·, d) <$> ask (.pub y)
  | .corrupt _, d => pure (none, d)
  | .ideal c x, d => if ∀ i ∈ c, i ∈ C then
      let own (x : Ask₆ π) := (fun r => (some r.1, { d with register := r.2 })) <$> register (· ∈ C) c x d.register
      match x with
      | .coins a y => if a ∈ d.register.live then Prod.map some id <$> d.ideal C c (.coins a y) else own (.coins a y)
      | x => own x
    else pure (none, d)
  | .step i run x, d => if Admits C test n Qr R₀ d.log i run x then
      (fun r => (some r.1, { r.2 with log := d.log.add (.step i run x r.1.1 r.1.2) })) <$> working C n Qr k z i run x d
    else pure (none, d)
def start : Desk π test :=
  { log := ⟨(), C.toList.map .corrupt⟩, game := ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (fun _ => (none, {}), fun _ => none), {}⟩, register := { keys := z.public } }
/-- The run of the adversary at the desk. The verdict `f` reads the win and the two flags. -/
def run (f : (won clash odd : Prop) → Prop) : OnChan Γ Prop := do
  let ((x, _, M, σ), d) ← (A (given₆ C test z)).serve (desk C n Qr k z) (start C z)
  let ok ← accepts (fun b => ask (.hash (.inl (.inl b)))) 75 x.k.pk M σ
  pure (f (ok ∧ (∀ l ∉ C, .inr x ∈ d.board.signed l) ∧ Fresh test R (if k = 0 then unsigned d.log else d.game.log) x M) d.clash d.odd)
variable (R₀) in
/-- The chance of the verdict in mode `k` over level `j`. -/
def chance (j : ℕ) (f : (won clash odd : Prop) → Prop) : ℝ≥0∞ := mean (stocks π R₀) fun z => value C j z (run C n Qr R A k z f)
def clean (won clash odd : Prop) : Prop := won ∧ ¬ clash ∧ ¬ odd

/-! ## The hops -/
/-- The bound on all calls. -/
def reads (n : Numbers) (N : ℕ) : ℕ := 2 * n.q + 2 ^ (N + 6) * n.qM
/-- A claim for the game itself. -/
def Games (claim : ∀ (Γ : Setting) (π : Suite Γ.ρ) (test : ℕ → Pair → Prop) (_ : Finset (Party Γ.ρ)) (_ : Numbers) (_Qr _R _R₀ : ℕ)
    (_ : Adversary (scheme₆ π test) (Claimed π)), Prop) : Prop :=
  ∀ Γ π test C n Qr R R₀ A, Γ.ρ ∈ rows → Counted₆ n A → claim Γ π test C n Qr R R₀ A
/-- From level `j` to the next, for all programs that cost at most `Q`. -/
def Hop (j : ℕ) (loss : (N R₀ : ℕ) → ℕ) : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) R₀ (C : Finset (Party Γ.ρ)) (z : Stock π R₀) D (Q : ℕ), Hybrid.Paid cost D Q →
  value C j z D ≤ value C (j + 1) z D + (loss Γ.ρ.N R₀ * Q : ℕ) / 2 ^ 256
/-- The client of the ideal service, written flat. -/
def Unfolds : Prop := Games fun _ _ test C n Qr R R₀ A => served C True (client R₀ C test n Qr R A) ≤ (realChance R₀ C test n Qr R A).toReal
/-- The desk follows the game until a first message clashes. -/
def Follows : Prop := Games fun _ _ test C n Qr R R₀ A => realChance R₀ C test n Qr R A ≤ chance R₀ C n Qr R A 0 0 fun won clash _ => won ∨ clash
def Watches : Prop := Games fun Γ _ _ C n Qr R R₀ A =>
  chance R₀ C n Qr R A 0 0 (fun _ clash _ => clash) ≤ (2 * Γ.ρ.N * R₀ * reads n Γ.ρ.N : ℕ) / 2 ^ 256
/-- Without a clash, calls come in order and the cap is not reached. -/
def Guards : Prop := Games fun _ _ _ C n Qr R R₀ A => chance R₀ C n Qr R A 0 0 (fun won clash _ => won ∧ ¬ clash) ≤ chance R₀ C n Qr R A 0 1 clean
/-- The rules of the inner log refuse no step. -/
def Logs : Prop := Games fun _ _ _ C n Qr R R₀ A => chance R₀ C n Qr R A 0 1 clean ≤ chance R₀ C n Qr R A 1 1 clean
def Costs : Prop := Games fun Γ _ test C n Qr R R₀ A =>
  (∀ z : Stock _ R₀, Hybrid.Paid cost (run C n Qr R A 1 z clean) (reads n Γ.ρ.N)) ∧ Counted₅ (doubled n) (wiring R₀ C test n Qr A)
def Hides : Prop := Hop 1 fun _ R₀ => R₀
def Parts : Prop := Hop 2 fun N R₀ => 2 * N ^ 2 * R₀
def Shows : Prop := Hop 3 fun _ R₀ => R₀
/-- Pads and masks that lie apart act as ideal channels. -/
def Channels : Prop := Games fun _ _ _ C n Qr R R₀ A => chance R₀ C n Qr R A 1 4 clean ≤ chance R₀ C n Qr R A 2 4 fun won clash _ => won ∧ ¬ clash
/-- The last mode is the simulator beside the inner game. -/
def Folds : Prop := Games fun _ _ test C n Qr R R₀ A =>
  (chance R₀ C n Qr R A 2 4 fun won clash _ => won ∧ ¬ clash).toReal ≤ generated test C n Qr R R₀ (wiring R₀ C test n Qr A)

end Glaze.Game.Generated.Seal
