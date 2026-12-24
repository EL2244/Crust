import Seed.Statement.PhaseKeys
/-! # The simulated keys phase beside a sealed message, on tails that the caller hands in

A middle step of Seed.Statement.EpochReal. The simulator of Seed.Statement.Phase runs with the maps of Varve keys,
beside the sender of Seed.Statement.Timelock. Step 9 opens any list that the premise Keyish admits, the specification's
among them (Seed.Statement.KeyLayout). No session is played: the caller names the parties off the join list,
those that hold tails and one view, and hands in the tails with each call. If hide holds, a uniform value that the
caller does not see stands for the named view's tail at 0. The phase's calls, random oracles among them, are answered
from the call begin on. If more than f parties are left out or exposed when the phase goes on, no further round runs
and no key is served. One view named at the start, one message. The reduction draws its tables whole and reads the
frame's fixed seeds as advice. It runs the frame's maps at no counted cost: the maps that give the list, the simulator's
solver and cover, checks, orders, places of extraction, decoders, the root, the expansion of the matrix and the schemes.
So the claim has content only where these are cheap, and a solver that finds the planted secret by search meets Ok.
Adversaries are classical. -/
noncomputable section
namespace Seed.KeysSim
open Classical Finset Common Seed.Keys Seed.Phase
variable {A : Kinds} {K G Col I Root R C Lb α : Type} {k f : ℕ}

structure Frame (A : Kinds) (K G Col I Root R : Type) (k f : ℕ) (C : Type) where
  keys : KeyCore A K G Col I Root R k f
  slots : SquareSlots R Col f
  kem : Timelock.Kem C
abbrev Tails (R : Type) := Zp → R × Fin 205 → Zp
/-- The parties off the join list, the points of the tails, and the parties that hold theirs. -/
abbrev Left (R : Type) := Finset Zp × Tails R × Finset Zp
/-- The sender's message for Encaps, the bit and the tables. -/
abbrev Sealed (Lb C : Type) := Timelock.Word × Bool × Timelock.Tables Lb C
/-- The sender's and the readers' answers under the key that the values a give, if they give one. -/
def sealAt (m : Timelock.Kem C) (s : Sealed Lb C) (a : Option Setup.Vals) (h : Timelock.Held Lb) :
    (x : Timelock.Call Lb C) → x.Reply × Timelock.Held Lb
  | .start => ((0, none), h)
  | x => let a := a.getD 0; let ek := (((secret a.1).map (m.keyOf (rho a.2))).map (·.1)).getD 0
    (Timelock.answer m a.1 a.2 ek.2 (m.encaps ek s.1) s.2.1 s.2.2 h x, if (secret a.1).isSome then x.step h else h)

variable (w : Frame A K G Col I Root R k f C)
namespace Frame
abbrev game (θ : Left R) : KeyGame A K G Col I Root R k f := ⟨w.keys, θ.1, θ.2.1, θ.2.2⟩
variable (Lb) in
inductive Call
  | begin (first holds : Finset Zp) (u : R) | keys (T : Tails R) (x : w.keys.Call) | seal (x : Timelock.Call Lb C)
variable {w} in
abbrev Call.Reply : w.Call Lb → Type | .begin .. => Unit | .keys _ x => Option x.Reply | .seal x => x.Reply
variable (Lb) in
structure State where
  named : Option (Finset Zp × Finset Zp × R) := none
  keys : w.keys.State := {}
  held : Timelock.Held Lb := none

variable {w} [Fintype R] [Fintype Col] (σ : w.State Lb)
/-- The tails T with o at 0 for the view u. -/
def withTail (T : Tails R) (u : R) (o : Fin 205 → Zp) : Tails R := fun x q => if x = 0 ∧ q.1 = u then o q.2 else T x q
def Taken : w.keys.Call → Prop | .secret => False | .round .. => σ.keys.secret ≠ some none | _ => True
def values : Option Setup.Vals := σ.named.bind fun n => σ.keys.secret.join.map (valsOf · n.2.2)
def begin (a b : Finset Zp) (u : R) : w.State Lb :=
  if σ.named = none then { σ with named := some (a, b, u), keys := (w.game (a, 0, b)).init } else σ
variable (w Lb) in
abbrev Draws := w.keys.Draws × Sealed Lb C × (Fin 205 → Zp)
def host (hide : Bool) (d : w.Draws Lb) : (x : w.Call Lb) → w.State Lb → x.Reply × w.State Lb
  | .begin a b u, σ => ((), begin σ a b u)
  | .keys T x, σ => match σ.named with
    | some (a, b, u) => let θ : Left R := (a, if hide then withTail T u d.2.2 else T, b)
      if Taken σ x then (some (Game.reply (w := w.game θ) d.1 σ.keys false x),
        { σ with keys := Game.step (w := w.game θ) d.1 σ.keys false x }) else (none, σ)
    | none => (none, σ)
  | .seal x, σ => let a := sealAt w.kem d.2.1 (values σ) σ.held x; (a.1, { σ with held := a.2 })

/-! ## The reduction to one key's game -/
/-- The state on which a round runs. When the phase goes on with true squares, the simulator gets the digits ω for the
view u and the list of values whose entry at u is the vector t with the offset o. Its own target gives the rest. -/
def plant (θ : Left R) (e : w.keys.Draws) (τ : w.keys.State) (u : R) (ω : Fin 44 → Zp) (t : Keys.Vec)
    (o : Fin 205 → Zp) (j : Zp) (x : Inbox Zp w.keys.τ) : w.keys.State :=
  match Game.out (w := w.game θ) e τ j x with
  | some (m, _) => if m.went ∧ τ.secret = none ∧ #(m.out ∪ τ.exposed) ≤ f ∧
      m.squares.getD 0 = (w.game θ).squaresOf (Game.family (w := w.game θ) τ m 0) then
      let a := Game.target (w := w.game θ) e (Game.family (w := w.game θ) τ m 0); let y := m.squares.getD 0
      let ω' (l : R × Fin 44) := if l.1 = u then ω l.2 else a (l.1, .inr l.2)
      { Game.moveTo (w := w.game θ) τ m ω' (w.keys.base.lin y ω' (aimAt w.slots y (a, θ.2.1 0) u (t, o))) with
        secret := some (some a) }
    else Game.before (w := w.game θ) e τ false j x
  | none => τ
/-- The simulator has moved on true squares, and the named view has a key. -/
def Served : Prop := σ.keys.shift.m.squares.getD 0 = (w.game (∅, 0, ∅)).squaresOf (σ.keys.shift.own 0) ∧
  (secret ((values σ).getD 0).1).isSome

variable [Fintype K] [Fintype G] [Nonempty G] [Fintype I] [Fintype C] [Fintype Lb]
instance : Fintype (Sealed Lb C) :=
  have : Finite (Timelock.Tables Lb C) := inferInstance
  .ofFinite _
instance : Fintype (w.Draws Lb) := .ofFinite _
abbrev Adversary (w : Frame A K G Col I Root R k f C) (Lb α : Type) := Prog (w.Call Lb) Call.Reply α
/-- The chance of an event on the output and the sender's bit. -/
def play (hide : Bool) (𝒜 : w.Adversary Lb α) (E : α → Bool → Prop) : ℝ :=
  chance (host hide) {} 𝒜 fun a d _ => E a d.2.1.2.1
/-- One answer of the reduction, with the key's digits ω and vector t and the offset o. -/
def keyHost (e : w.keys.Draws) (ω : Fin 44 → Zp) (t : Keys.Vec) (o : Fin 205 → Zp) :
    (x : w.Call Lb) → w.State Lb → Prog (Timelock.Call Lb C) Timelock.Call.Reply (x.Reply × w.State Lb)
  | .begin a b u, σ => pure ((), begin σ a b u)
  | .keys T x, σ => pure (match σ.named with
    | some (a, b, u) => let θ : Left R := (a, withTail T u o, b)
      if Taken σ x then match x with
        | .round j y => let τ := plant θ e σ.keys u ω t o j y
          (some ((Game.out (w := w.game θ) e τ j y).map (·.2)), { σ with keys := Game.record (w := w.game θ) e τ j y })
        | x => (some (Game.reply (w := w.game θ) e σ.keys false x),
            { σ with keys := Game.step (w := w.game θ) e σ.keys false x })
      else (none, σ)
    | none => (none, σ))
  | .seal x, σ => (·, σ) <$> match x with
    | .start => pure (0, none)
    | .challenge l M₀ M₁ => if Served σ then call (Timelock.Call.challenge l M₀ M₁) else pure none
    | .verdict l b => if Served σ then call (Timelock.Call.verdict l b) else pure none
    | x => call x
/-- The adversary of one key's game. If the game has no key, it answers with a coin. -/
def toKey (𝒜 : w.Adversary Lb Bool) : Prog (Timelock.Call Lb C) Timelock.Call.Reply Bool := do
  let e ← sample (unif (w.keys.Draws × (Fin 205 → Zp) × Bool))
  let first : (Fin 8224 → Zp) × Option ((Fin 44 → Zp) × Keys.Vec) ←
    call (Q := Timelock.Call Lb C) (R := Timelock.Call.Reply) .start
  match first.2 with
  | none => pure e.2.2
  | some (ω, t) => Prod.fst <$> 𝒜.serve (keyHost e.1 ω t e.2.1) {}

variable (w)
structure Ok (N B : ℕ) (η : ℝ) : Prop where
  keys : ∀ θ, Low f θ.2.1 → (w.game θ).Ok N B η
  maps : Keyish w.slots w.kem w.keys
  limit : w.keys.limit = f
/-- The chance that uniform values give no key. -/
def noKey : ℝ := share fun a : Fin 8224 → Zp => secret a = none
variable (Lb)
/-- With the tail hidden, the advantage is that of toKey, grown by the inverse of the chance of a key, up to Split. The
reduction passes on hashes and verdicts one for one. -/
def Claim : Prop := ∀ N B η, w.Ok N B η → ∀ 𝒜 : w.Adversary Lb Bool,
  (∀ l n, 𝒜.Calls (· matches .keys _ (.hashWeigh ..)) l → 𝒜.Calls (· matches .keys _ (.round ..)) n →
    |play true 𝒜 (· = ·) - 1 / 2 - (Timelock.win w.kem (toKey 𝒜) - 1 / 2) / (1 - noKey)| ≤ Game.split N B η l n) ∧
  ∀ (o : Timelock.Call Lb C → Bool) n, o .start = false →
    𝒜.Calls (fun | .seal x => o x | _ => false) n → (toKey 𝒜).Calls o n
end Frame
end Seed.KeysSim
