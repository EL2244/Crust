import Rep3.Spec.Listing
import Faest.Spec.AES
/-!
# Writing a listing down

A circuit names its products one after another, and gives each its round. A scheduler turns them into instructions.
Nothing here has to be trusted for security, since the theorems conclude `Listing.Valid`; it says *which* listings they are about.
-/
namespace Faest.Rep3
variable {α β ι : Type}

/-- A value that linear instructions compute. -/
abbrev Sec (V : Type) := State → V

/-- A product that has no name yet. Rounds count from 0. -/
structure Gate where
  round : Nat
  field : Subfield
  (x y a : Lin)
  masked : Bool
  /-- below 16; among the masked products of a round, those of lower order come first -/
  order : Nat

def Gate.rank (g : Gate) : Nat := 16 * g.round + g.order
def Gate.product (g : Gate) (n : Name) : Product := ⟨n, g.field, g.x, g.y, g.a, g.masked⟩
/-- What each party sends for it. -/
def Gate.bits (g : Gate) : Nat := if g.masked then 2 * g.field.size else g.field.size

abbrev Netlist := List (Name × Gate)

def Netlist.rounds (N : Netlist) : Nat := N.foldr (fun g r => max (g.2.round + 1) r) 0
def Netlist.bits (N : Netlist) : Nat := (N.map (·.2.bits)).sum

inductive Build (α : Type) where
  | pure (a : α)
  | gate (g : Gate) (k : Name → Build α)

namespace Build

def bind : Build α → (α → Build β) → Build β
  | pure a, f => f a
  | gate g k, f => gate g fun n => (k n).bind f

instance : Monad Build where
  pure := Build.pure
  bind := Build.bind

/-- Name the products `[stage, i]`, `[stage, i + 1]` and so on. -/
def run (stage : Nat) : Build α → (i : Nat) → α × Netlist
  | pure a, _ => (a, [])
  | gate g k, i => let r := (k [stage, i]).run stage (i + 1); (r.1, ([stage, i], g) :: r.2)

/-- `f i` for each listed `i`, side by side. The other results are `other`. -/
def each [DecidableEq ι] (other : ι → α) (f : ι → Build α) : List ι → Build (ι → α)
  | [] => pure other
  | i :: is => (f i).bind fun a => (each other f is).bind fun r => pure fun j => if j = i then a else r j

end Build

/-! ## Schedules -/

abbrev Scheduler := Netlist → List Instr

/-- Draw all masks, and then do one layer for each round. -/
def byRound : Scheduler := fun N =>
  ((N.filter (·.2.masked)).map fun g => .mask g.1 g.2.field) ++ (List.range N.rounds).map fun t =>
    .layer <| (List.range 16).flatMap fun o => (N.filter fun g => g.2.round = t ∧ g.2.order = o).map fun g => g.2.product g.1

/-- `body` does the products of `N`, cut into layers in any way and with checks anywhere. The masked ones keep their order, and
nothing that `body` makes is read before it is made. Neither (L1) nor (L3) is assumed. -/
structure Arranges (N : Netlist) (body : List Instr) : Prop where
  same : ∃ M : Netlist, M.Perm N ∧ products body = M.map (fun g => g.2.product g.1) ∧
    (M.filter (·.2.masked)).Pairwise fun g g' => g.2.rank ≤ g'.2.rank
  steps : ∀ before i after, body = before ++ i :: after → match i with
    | .mask n F => (∃ g, (n, g) ∈ N ∧ g.masked = true ∧ g.field = F) ∧ .mask n F ∉ before
    | .layer ps => ∀ p ∈ ps, (p.masked = true → .mask p.name p.field ∈ before) ∧ ∀ l ∈ p.operands,
      l.ReadsOnly (fun w => Defined (fun _ => 0) body w → Defined (fun _ => 0) before w)
        fun n => Publishes (products body) n → Publishes (products before) n
    | .check => True
    | _ => False

/-- `byRound` is sound, and so is any scheduler that differs from it only by returning other arrangements. -/
def Scheduler.Sound (sched : Scheduler) : Prop := ∀ N, Arranges N (byRound N) → Arranges N (sched N)

def Listing.seq (l : List Instr) (next : Listing) : Listing := l.foldr (fun i L => .step i fun _ => L) next

def Listing.draw (coins : List Nat) : Listing → Listing := .seq (coins.map .coin)

/-- Do the products of `b`, and then a check. The stages of a branch have increasing numbers. -/
def Listing.compute (sched : Scheduler) (stage : Nat) (b : Build α) (next : α → Listing) : Listing :=
  .seq (sched (b.run stage 0).2 ++ [.check]) (next (b.run stage 0).1)

/-- The bits of a secret string. Its length is read off any state. -/
def wiresOf (x : Sec Bits) : List Lin :=
  (List.range (x ⟨fun _ => 0, fun _ => 0⟩).length).map fun j s => .ofBool ((x s).getD j false)

def Listing.reveal (x : Sec Bits) (next : Bits → Listing) : Listing := .step (.opening (wiresOf x)) next

def inputBit (i : Party) (j : Nat) : Sec Bool := fun s => K.bit (s.val (.input i j))
def coinBit (j : Nat) : Sec Bool := fun s => K.bit (s.val (.coin j))
def inputElement (n : Nat) (i : Party) (j : Nat) : Sec (GF n) := fun s => ⟨bvOfFn n fun c => inputBit i (n * j + c) s⟩
def coinElement (n j : Nat) : Sec (GF n) := fun s => ⟨bvOfFn n fun c => coinBit (n * j + c) s⟩
def Listing.drawElements (n : Nat) (js : List Nat) : Listing → Listing := .draw (js.flatMap fun j => tab n (n * j + ·))

/-! ## Products -/

/-- The value `m + r`, where `m` is public. -/
structure Held (V : Type) where
  (m r : Sec V)

/-- `x y + a` in round `t`. -/
def mul (t : Nat) (F : Subfield) (x y : Lin) (a : Lin := fun _ => 0) : Build Lin :=
  .gate ⟨t, F, x, y, a, false, 0⟩ fun n => .pure (·.val (.result n))

/-- `x y + a` in round `t`, as the published value and its mask. The mask may feed products of earlier rounds. -/
def maskedMul (t order : Nat) (F : Subfield) (x y a : Lin) : Build (Held K) :=
  .gate ⟨t, F, x, y, a, true, order⟩ fun n => .pure ⟨(·.pub n), (·.val (.mask n))⟩

/-- A product in the field of FAEST, which is `K` if `n = 128`. -/
def mulField {n : Nat} (t : Nat) (x y : Sec (GF n)) : Build (Sec (GF n)) := do
  let z ← mul t .big (fun s => ⟨(x s).val.setWidth 128⟩) fun s => ⟨(y s).val.setWidth 128⟩
  pure fun s => ⟨(z s).val.setWidth n⟩

def mulBits (t : Nat) (x y : Sec Bool) (a : Sec Bool := fun _ => false) : Build (Sec Bool) := do
  let z ← mul t .F2 (fun s => .ofBool (x s)) (fun s => .ofBool (y s)) fun s => .ofBool (a s)
  pure fun s => K.bit (z s)

def maskedBits (t : Nat) (x y a : Sec Bool) : Build (Held Bool) := do
  let z ← maskedMul t 0 .F2 (fun s => .ofBool (x s)) (fun s => .ofBool (y s)) fun s => .ofBool (a s)
  pure ⟨fun s => K.bit (z.m s), fun s => K.bit (z.r s)⟩

/-! ## The tower `F₄ ⊂ F₁₆ ⊂ F₂₅₆` in the AES field -/
namespace Tower

/-- `g² = g + 1` -/
def g : B8 := byte 0xbc
/-- `w² = w + g` -/
def w : B8 := byte 0x5c
/-- `Y² = Y + g w` -/
def Y : B8 := byte 0xf2

/-- `x = lo x + hi x · Y`, with both in `F₁₆`. -/
def hi (x : B8) : B8 := x + x ^ 16
def lo (x : B8) : B8 := x + hi x * Y
/-- For `x` in `F₁₆`, `x = lo' x + hi' x · w`, with both in `F₄`. -/
def hi' (x : B8) : B8 := x + x ^ 4
def lo' (x : B8) : B8 := x + hi' x * w

/-- Linear maps that identify the copies of `F₁₆` in the two fields. -/
def up (x : B8) : K := Subfield.F16.decode ([0x1, 0x34, 0x30, 0x14].map (dot x.val))
def down (x : K) : B8 :=
  .ofBool (K.coord x 0) + .ofBool (K.coord x 1) * g + .ofBool (K.coord x 2) * w + .ofBool (K.coord x 3) * (g * w)

end Tower
open Tower (up down)

/-- One product, of bytes that lie in `F`. -/
def mulBytes (t : Nat) (F : Subfield) (x y : Sec B8) (a : Sec B8 := fun _ => 0) : Build (Sec B8) := do
  let z ← mul t F (fun s => up (x s)) (fun s => up (y s)) fun s => up (a s)
  pure fun s => down (z s)

def maskedBytes (t order : Nat) (F : Subfield) (x y a : Sec B8) : Build (Held B8) := do
  let z ← maskedMul t order F (fun s => up (x s)) (fun s => up (y s)) fun s => up (a s)
  pure ⟨fun s => down (z.m s), fun s => down (z.r s)⟩

/-! ## Circuits of S-boxes -/

/-- Apply an affine map to the bytes, which are indexed by `κ`, and then invert those that are listed. -/
structure Layer (κ : Type) where
  mix : (κ → B8) → κ → B8
  boxes : List κ

namespace Layer
variable {κ : Type} (l : Layer κ)

def Affine : Prop := ∀ u v i, l.mix (fun j => u j + v j) i = l.mix u i + l.mix v i + l.mix (fun _ => 0) i

def eval [DecidableEq κ] (v : κ → B8) : κ → B8 := fun i => if i ∈ l.boxes then l.mix v i ^ 254 else l.mix v i

/-- The affine map on held bytes. Its constant goes to the public part. -/
def onHeld (h : κ → Held B8) (i : κ) : Held B8 :=
  ⟨fun s => l.mix (fun j => (h j).m s) i, fun s => l.mix (fun j => (h j).r s) i + l.mix (fun _ => 0) i⟩

end Layer

/-- The bytes after the first `n` layers of `c`. -/
def evalLayers {κ : Type} [DecidableEq κ] (c : Nat → Layer κ) (v : κ → B8) : Nat → κ → B8
  | 0 => v
  | n + 1 => (c n).eval (evalLayers c v n)

/-- How to do the next layers: one in four rounds, or several with masks that are all prepared at the start. Each entry of
`paired` takes one round, for two layers if it is `true` and otherwise for one. -/
inductive Stretch where
  | direct
  | masked (paired : List Bool)

def Stretch.depth : Stretch → Nat | .direct => 1 | .masked p => p.length + p.count true
/-- The preparation takes two rounds, or three if there is a pair. -/
def Stretch.rounds : Stretch → Nat | .direct => 4 | .masked p => (if true ∈ p then 3 else 2) + p.length

end Faest.Rep3
