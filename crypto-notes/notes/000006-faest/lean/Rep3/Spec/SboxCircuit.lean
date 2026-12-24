import Rep3.Spec.Sboxes
import Rep3.Spec.TwoLayers
/-! # A circuit of S-boxes, with any choice of gadget for each layer (`app:mpc-listing`) -/
namespace Faest.Rep3
variable {κ : Type} [DecidableEq κ]

namespace Sbox

def directLayer (t : Nat) (l : Layer κ) (x : Sec (κ → B8)) : Build (Sec (κ → B8)) := do
  let y ← Build.each (fun i s => l.mix (x s) i) (fun i => direct t fun s => l.mix (x s) i) l.boxes
  pure fun s i => y i s

def maskedLayer (t₀ t : Nat) (l : Layer κ) (h : κ → Held B8) : Build (κ → Held B8) :=
  Build.each (l.onHeld h) (fun i => oneRound t₀ t (l.onHeld h i)) l.boxes

/-- The layers of `c` from `n` on, one or two in each round from `t` on. All of them are prepared together, from round `t₀` on. -/
def maskedLayers (c : Nat → Layer κ) (t₀ : Nat) : (paired : List Bool) → (n t : Nat) → (κ → Held B8) → Build (κ → Held B8)
  | [], _, _, h => pure h
  | false :: rest, n, t, h => maskedLayer t₀ t (c n) h >>= maskedLayers c t₀ rest (n + 1) (t + 1)
  | true :: rest, n, t, h => twoLayers t₀ t (c n) (c (n + 1)) h >>= maskedLayers c t₀ rest (n + 2) (t + 1)

/-- A wire that enters the masked gadgets is its own `r`, with `m = 0`. -/
def stretch (c : Nat → Layer κ) (n t : Nat) (x : Sec (κ → B8)) : Stretch → Build (Sec (κ → B8))
  | .direct => directLayer t (c n) x
  | .masked paired => do
    let h ← maskedLayers c t paired n (t + if true ∈ paired then 3 else 2) fun i => ⟨fun _ => 0, fun s => x s i⟩
    pure fun s i => (h i).m s + (h i).r s

def stretches (c : Nat → Layer κ) : List Stretch → (n t : Nat) → Sec (κ → B8) → Build (Sec (κ → B8))
  | [], _, _, x => pure x
  | p :: plan, n, t, x => stretch c n t x p >>= stretches c plan (n + p.depth) (t + p.rounds)

end Sbox

/-- The first layers of `c` on the bytes `x`, from round `t` on, with the gadgets that `plan` names. -/
def sboxCircuit (c : Nat → Layer κ) (plan : List Stretch) (t : Nat) (x : Sec (κ → B8)) : Build (Sec (κ → B8)) :=
  Sbox.stretches c plan 0 t x

end Faest.Rep3
