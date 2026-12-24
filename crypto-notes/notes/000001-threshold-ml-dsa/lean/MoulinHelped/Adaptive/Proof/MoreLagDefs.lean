import MoulinHelped.Adaptive.Proof.MoreLevel
import MoulinHelped.Adaptive.Proof.MoreSeen
/-! # Two states of the ideal signer, of which one lags on some attempts -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {l l' l₁ l₁' : List KeyState} {τ : Calls} {S Sp : ℕ → Fin 4 → Prop} {α : Type}

/-- The calls that draw nothing: oracles, and the three calls on an attempt. -/
def Quiet : IdealSigner.Call → Prop
  | .ora _ | .under _ (.use (.commit ..)) | .under _ (.use (.test ..)) | .under _ (.use (.release ..)) => True
  | _ => False
/-- A key with all attempts as they were made. A block is read by its number, so that of two blocks with one number the first counts. -/
def bareKey (k : KeyState) : KeyState :=
  { k with tries := ⟨k.tries.blocks.map fun b => (b.1, fun i => { (k.tries.get b.1 i).getD (b.2 i) with stage := .made }), []⟩ }
/-- The same for all keys. -/
def bare (l : List KeyState) : List KeyState := l.map bareKey
/-- The calls that draw. -/
abbrev seen (τ : Calls) : Calls := Talk.seen Quiet bare τ
/-- An attempt with the parameters, the secret and the public key under which it stands. -/
abbrev Try := Row × Pair × PK × Attempt
/-- Attempt i of block b under a key that is live. -/
def tryAt (l : List KeyState) (key b : ℕ) (i : Fin 4) : Option Try :=
  l[key]?.bind fun k => k.live.bind fun pk => (k.tries.get b i).map fun T => (k.cls.row, k.s, pk.1, T)
/-- The μ of the spent attempts of a key. -/
def musAt (l : List KeyState) (key : ℕ) : List Bytes := l[key]?.elim [] (·.tries.mus)
/-- A call on an attempt meets S. -/
def Touch (S : ℕ → Fin 4 → Prop) : IdealSigner.Call → Prop
  | .under _ (.use (.commit b i ..)) | .under _ (.use (.test b i _)) | .under _ (.use (.release b i)) => S b i
  | _ => True
/-- A new block has the number m or more. -/
def New (m : ℕ) : IdealSigner.Call → Prop | .under _ (.use (.block b _)) => m ≤ b | _ => True
variable (G) in
/-- The cap on attempts bounds each set of attempts that meet Sp. -/
def Few (Sp : ℕ → Fin 4 → Prop) : Prop := ∀ O : Finset (ℕ × Fin 4), (∀ x ∈ O, Sp x.1 x.2) → #O ≤ G.maxAttempts
/-- Each key has one μ for each spent attempt, and spent attempts meet Sp. -/
structure Tame (Sp : ℕ → Fin 4 → Prop) (l : List KeyState) : Prop where
  signer : Signer l
  keys : ∀ k ∈ l, (k.tries.blocks.map (·.1)).Nodup ∧
    k.tries.mus.length = (k.tries.blocks.map fun b => #{i : Fin 4 | (b.2 i).stage ≠ .made}).sum
  spent : ∀ key b i, ∀ y ∈ tryAt l key b i, y.2.2.2.stage ≠ .made → Sp b i
/-- The states agree but for the stages of attempts outside S, and the right one has spent no other μ. -/
structure Lag (S : ℕ → Fin 4 → Prop) (l l' : List KeyState) : Prop where
  bare : bare l' = bare l
  same : ∀ key b i, S b i → tryAt l' key b i = tryAt l key b i
  mus : ∀ key, musAt l' key ⊆ musAt l key
/-- The states agree but for the lists of μ, which have one length. -/
def Alike (l l' : List KeyState) : Prop := List.Forall₂ (fun k k' : KeyState => k' = { k with tries := ⟨k.tries.blocks, k'.tries.mus⟩ } ∧
  k'.tries.mus.length = k.tries.mus.length ∧ k'.tries.mus ⊆ k.tries.mus) l l'
variable (g) in
/-- The call for attempt τ before the step x, under the request req and the secrets σ: the move and the attempt after it. -/
def one (row : Row) (M : Mat) (req : List ℕ × Bytes) (σ : OutputShares) (τ : ℕ) (x : Step) (y : Try) : OutputShares × Try :=
  let (r, s, pk, T) := y
  match x, T.stage with
  | .w A img, .made => if τ ∈ req.1 then let w := Common.image pk.A T.y; let mu := Up.Table.mu g pk req.2
      (Pi.single (.nonce τ) (ofQ (flat (0, w))),
        r, s, pk, { T with stage := .opened mu w (Up.Table.pick g r pk.A mu (enc' 14 (w + (imageOf A (fun n => (σ (.nonce τ) n).2) + img τ)))) })
    else (0, y)
  | .testValue c, .opened mu w p => (c τ).elim (0, y) fun c => let v : Moulin.Fp := logRatio r T.x s c + T.gn + T.gr
      (Pi.single (.noise τ) (ofP (Pi.single 0 v)), r, s, pk, { T with stage := .gated mu w p c v })
  | .accept tv, .gated _ _ (some p) c v => (tv τ).elim (0, y) fun tv => if p.c = c then
      (if Accepts r v T.gr then let z := modq (T.y.1 + scale c s.1)
        Pi.single (.nonce τ) (ofQ (flat (z, -M.app z))) +
          ((List.range 120).find? (Admitted row tv ·)).elim 0 fun n => Pi.single (.noise τ) (ofP (Pi.single (1 + n) 1)) else 0,
        r, s, pk, { T with stage := .done })
    else (0, y)
  | _, _ => (0, y)
end MoulinHelped.Adaptive.More
