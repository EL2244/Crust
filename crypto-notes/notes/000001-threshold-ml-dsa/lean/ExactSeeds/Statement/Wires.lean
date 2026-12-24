import ExactSeeds.Statement.Online
/-! # The wires that a batch hands over, and the forms that a run opens on them

The engine holds wires as values. A batch gives each part of an attempt its slots. Slot `j` holds the near place of rank `j`.
It has two vectors modulo `p` that fetch a coefficient, a uniform mask `ζ`, and two vectors of bits that read a table. After the
message, three forms run on a slot: Fetch, which is kept and may take an error, Shift and Mark, which open. -/
noncomputable section
namespace ExactSeeds
open Classical Finset Common
open scoped BigOperators

/-- The three parts of an attempt. -/
inductive Part | low | kept | fresh
  deriving DecidableEq
/-- A value for each slot of each part. Entries beyond the slots that a step reads are 0. -/
abbrev PerSlot (α : Type) := Part → ℕ → α
/-- A place is a pair `(h, ι)`, with `ι` below 64 in the low part and below 32 in the nonce. -/
def Part.width : Part → ℕ | .low => 64 | _ => 32
/-- The number of values of `h`. -/
def Part.height : Part → ℕ | .fresh => 16 | _ => 24
def Slots.count (σ : Slots) : Part → ℕ | .low => σ.low.slots | .kept => σ.kept.slots | .fresh => σ.fresh.slots
/-- The wires of a slot. -/
structure Slot where (a b : ℕ → Fp) (zeta : Fp) (A B : ℕ → ZMod 2) (lam : ZMod 2)
/-- What the functionality leaves open at a slot: where its two vectors modulo `p` have a 1 if it is not live, and its number
`n < 34 · 32`. -/
abbrev Choice := (Option ℕ × Option ℕ) × Fin 1088
/-- The vector with a 1 at the given entry, or the zero vector. -/
def unit {α : Type} [Zero α] [One α] (x : Option ℕ) : ℕ → α := fun i => if x = some i then 1 else 0
/-- Slot `j` of a part whose places have the kinds and distances `x`, with the mask `ζ`. A live slot has the one-hot vectors of
its place, and a number `n ≡ a - ζ` under either of its names. -/
def slotOf {n : ℕ} (σ : Sorting n) (width : ℕ) (x : Vec n (Kind × ℤ)) (j : ℕ) (ζ : Fp) (o : Choice) : Slot :=
  let S : Finset (Fin (n * 256)) := {i | (x i).1 ≠ .far}
  let idle (lam : Prop) : Slot := ⟨unit o.1.1, unit o.1.2, ζ, 0, unit (some (o.2.val % 32)), if lam then 1 else 0⟩
  if σ.Over S then idle (j = 0) else
    match (S.sort (· ≤ ·))[j]? with
    | none => idle False
    | some i => if (x i).1 = .live then
        let m : ℕ := if (o.2.val : Fp) = (x i).2 - ζ then o.2.val else (((x i).2 : Fp) - ζ).val
        ⟨unit (some (i.val / width)), unit (some (i.val % width)), ζ, unit (some (m / 32)), unit (some (m % 32)), 0⟩
      else idle ((x i).1 = .lone)
def spotsW (w : Vec 6 Fq) : Vec 6 (Kind × ℤ) := fun k => (kindW (w k), distW (w k))
def spotsY {n : ℕ} (y : Vec n ℤ) : Vec n (Kind × ℤ) := fun i => (kindY (y i), distY (y i))
/-- The entry of `e` at the place `(h, ι)`, modulo `p`. -/
def entry {n : ℕ} (e : Vec n ℤ) (width h i : ℕ) : Fp := if k : width * h + i < n * 256 then e ⟨_, k⟩ else 0
/-- Fetch, with the errors `δ` that the adversary names: `Y[h] = Σ_ι b[ι] e[h, ι] + δ[h]`. -/
def Slot.fetch (x : Slot) (P : Part) (e : ℕ → ℕ → Fp) (δ : ℕ → Fp) (h : ℕ) : Fp := ∑ i ∈ range P.width, x.b i * e h i + δ h
/-- Shift: `v = ζ + Σ_h a[h] Y[h]`. -/
def Slot.shift (x : Slot) (P : Part) (e : ℕ → ℕ → Fp) (δ : ℕ → Fp) : Fp :=
  x.zeta + ∑ h ∈ range P.height, x.a h * x.fetch P e δ h
/-- Mark, on the reply `v` to Shift: `φ = λ + Σ_{h,l} A[h] B[l] [(32 h + l + v + 196) mod p < 393]`. -/
def Slot.mark (x : Slot) (v : Fp) : ZMod 2 :=
  x.lam + ∑ h ∈ range 34, ∑ l ∈ range 32, x.A h * x.B l * if Table (((32 * h + l : ℕ) : Fp) + v) then 1 else 0

/-- The name of an attempt or an item: the batch that makes it, and its index there. -/
abbrev Name := ℕ × ℕ
/-- What a batch names: its preparers, an online set if the profile asks for one, the numbers of new kept parts, fresh
parts and gates, and for each attempt its kept and its fresh part. A part is new if it bears the batch's own index, and
carried otherwise. New parts that no attempt names are made ahead. -/
structure BatchReq (N : ℕ) where
  (prep : Finset (Fin N)) (online : Option (Finset (Fin N))) (kept fresh gates : ℕ) (attempts : List (Name × Name))
/-- The values that a batch reads or makes: new kept and fresh parts, the nonce of each attempt, and the hidden summands of
gates. -/
structure Made where (kept : ℕ → Vec 3 ℤ) (fresh : ℕ → Vec 2 ℤ) (nonces : ℕ → Vec 5 ℤ) (gates : ℕ → Gate)
/-- The rule for what the functionality leaves open. The hidden coins of a batch may read the adversary's values and all
values of the batch but the masks `ζ`. The places of slots that are not live follow from the coins. The numbers may read the
masks too. Slots are listed by the index of their part, or attempt, in the batch. The matrix and the request reach the rule
through the adversary's values. The claims hold for every rule, and the coins may come from any sampler. The rule for the batch of `Statement.Batch`, in which
each attempt opens its difference, is
`Dealing.rule` in `Statement.Rounds`, whose coins are a conditional draw. `Statement.Redraw` writes it out line by line, with no count of steps. The reductions sample the coins, at a spoil and for the keys that they make themselves, so their cost includes
that of the sampler. A bound says nothing for a rule whose sampler solves a hard problem. -/
structure Rule where
  (Z Coins : Type) (coins : Z → Made → PMF Coins) (place : Coins → ℕ → PerSlot (Option ℕ × Option ℕ))
  (number : Coins → (ℕ → PerSlot Fp) → ℕ → PerSlot (Fin 1088))
/-- All that a spoiled batch shows: its values, its masks and its coins. Its slots follow from these. -/
abbrev Rule.Spoils (ρ : Rule) := Made × (ℕ → PerSlot Fp) × ρ.Coins

section Draws
variable {Q α : Type} {R : Q → Type}
/-- `n` independent draws, and a fixed value at the other indices. -/
def several (n : ℕ) (p : PMF α) (d : α) : Prog Q R (ℕ → α) :=
  (fun v i => if h : i < n then v ⟨i, h⟩ else d) <$> each n fun _ => sample p
/-- Uniform values modulo `p` for the slots of the parts that `on` marks. -/
def uniformSlots (σ : Slots) (on : Part → Prop) : Prog Q R (PerSlot Fp) := do
  let l ← several σ.low.slots (unif Fp) 0; let k ← several σ.kept.slots (unif Fp) 0; let f ← several σ.fresh.slots (unif Fp) 0
  pure fun P => if on P then (match P with | .low => l | .kept => k | .fresh => f) else 0
/-- The masks of a batch: for each attempt on its low part, and for each new part of a nonce. -/
def masks {N : ℕ} (σ : Slots) (r : BatchReq N) : Prog Q R (ℕ → PerSlot Fp) :=
  let n := max r.attempts.length (max r.kept r.fresh)
  (fun v i => if h : i < n then v ⟨i, h⟩ else 0) <$> each n fun i => uniformSlots σ fun
    | .low => i.val < r.attempts.length | .kept => i.val < r.kept | .fresh => i.val < r.fresh
end Draws
/-- The parts that a step reads: the low part, or the two parts of the nonce. -/
def OnSide (nonceSide : Bool) (P : Part) : Prop := (P = .low ↔ nonceSide = false)

/-! ## The values behind the engine -/

/-- How the places of batches and runs get their values, from a state of type `τ`. The parties and the functionalities call
these at the moments that `Statement.Protocol` gives. `c` is the challenge of the view on which a place runs. -/
structure Values (Q : Type) (R : Q → Type) (N : ℕ) (ρ : Rule) (τ : Type) where
  /-- Batch `b` goes on, with the adversary's values and its summands of the gates. -/
  go : ℕ → BatchReq N → ρ.Z → (ℕ → Vec 6 ℤ) → τ → Prog Q R τ
  spoil : ℕ → BatchReq N → τ → Prog Q R (Option ρ.Spoils × τ)
  /-- An attempt settles on a message. -/
  settle : Name → Bytes → τ → Prog Q R τ
  top : Name → τ → Tops
  /-- Fetch and Shift on one side of an attempt, with the errors at Fetch by part, slot and `h`. -/
  shift : Name → Bool → Chal → PerSlot (ℕ → Fp) → τ → Prog Q R (PerSlot Fp × τ)
  mark : Name → Bool → Tops → Chal → PerSlot Fp → τ → Prog Q R (PerSlot (ZMod 2) × τ)
  /-- Low, on the reply to Top and under a gate. -/
  low : Name → Name → Tops → Chal → τ → Prog Q R (Vec 6 Fq × τ)
  /-- Band: the gate on a set of places, and 0 elsewhere. -/
  band : Name → Name → Finset (Fin (6 * 256)) → τ → Vec 6 Fq
  release : Name → Chal → τ → Prog Q R (Vec 5 Fq × τ)

/-- The wires that the functionalities hold: parts of nonces and their slots, gates with both summands, the parts and the
slots of each attempt, and what each batch would show. -/
structure Held (ρ : Rule) where
  (kept : Name → Vec 3 ℤ) (fresh : Name → Vec 2 ℤ) (gate : Name → Vec 6 ℤ) (parts : Name → Name × Name)
  (slot : Name → PerSlot Slot) (spoils : ℕ → Option ρ.Spoils)
def Held.empty (ρ : Rule) : Held ρ := ⟨0, 0, 0, default, fun _ _ _ => ⟨0, 0, 0, 0, 0, 0⟩, fun _ => none⟩
/-- The nonce of an attempt. -/
def Held.nonce {ρ : Rule} (h : Held ρ) (a : Name) : Vec 5 ℤ := join (h.kept (h.parts a).1) (h.fresh (h.parts a).2)
/-- The slots of an attempt: its own on the low part, and those of its two parts. -/
def Held.slots {ρ : Rule} (h : Held ρ) (a : Name) : PerSlot Slot
  | .low => h.slot a .low | .kept => h.slot (h.parts a).1 .kept | .fresh => h.slot (h.parts a).2 .fresh
/-- `c s₂` on the low part and `c s₁` on the parts of the nonce, modulo `p`. -/
def shiftsOf (s : Pair) (c : Chal) : Part → ℕ → ℕ → Fp
  | .low => entry (scale c s.2) 64 | .kept => entry (keptOf (scale c s.1)) 32 | .fresh => entry (freshOf (scale c s.1)) 32
/-- A value for each slot on one side, and 0 elsewhere. -/
def onSlots {α : Type} [Zero α] (σ : Slots) (side : Bool) (g : PerSlot α) : PerSlot α :=
  fun P j => if OnSide side P ∧ j < σ.count P then g P j else 0

/-- The true values, under the matrix `A` and the key `s`: the preparation and the forms of a run. -/
def trueValues {Q : Type} {R : Q → Type} (N : ℕ) (ρ : Rule) (σ : Slots) (A : Mat) (s : Pair) :
    Values Q R N ρ (Held ρ) where
  go b r z named h := do
    let k ← several r.kept (nonce 3) 0; let f ← several r.fresh (nonce 2) 0; let g ← several r.gates (unif Gate) 0
    let here {α : Type} (new : ℕ → α) (old : Name → α) : Name → α := fun x => if x.1 = b then new x.2 else old x
    let h := { h with
      kept := here k h.kept, fresh := here f h.fresh, parts := here (r.attempts.getD · default) h.parts
      gate := here (fun i p => (g i p).val + named i p) h.gate }
    let made : Made := ⟨k, f, fun i => if i < r.attempts.length then h.nonce (b, i) else 0, g⟩
    let ω ← sample (ρ.coins z made)
    let ζ ← masks σ r
    let o (i : ℕ) (P : Part) (j : ℕ) : Choice := (ρ.place ω i P j, ρ.number ω ζ i P j)
    let slot (i : ℕ) : PerSlot Slot
      | .low, j => slotOf σ.low 64 (spotsW (A.app (modq (made.nonces i)))) j (ζ i .low j) (o i .low j)
      | .kept, j => slotOf σ.kept 32 (spotsY (k i)) j (ζ i .kept j) (o i .kept j)
      | .fresh, j => slotOf σ.fresh 32 (spotsY (f i)) j (ζ i .fresh j) (o i .fresh j)
    pure { h with slot := here slot h.slot, spoils := Function.update h.spoils b (some (made, ζ, ω)) }
  spoil b _ h := pure (h.spoils b, h)
  settle _ _ h := pure h
  top a h := tops (A.app (modq (h.nonce a)))
  shift a side c δ h := pure (onSlots σ side fun P j => (h.slots a P j).shift P (shiftsOf s c P) (δ P j), h)
  mark a side _ _ v h := pure (onSlots σ side fun P j => (h.slots a P j).mark (v P j), h)
  low a g w1 c h := pure (fun k =>
    ((both (A.app (modq (h.nonce a)) k) : Fq) - (w1 k).val) * (16 : Fq)⁻¹ + (scale c s.2 k : ℤ) + (h.gate g k : ℤ), h)
  band _ g D h := fun k => if k ∈ D then (h.gate g k : ℤ) else 0
  release a c h := pure (modq (h.nonce a) + scale c (modq s.1), h)
end ExactSeeds
