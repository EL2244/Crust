import Rime.Estimates.Proof.Guarded.Signer
import Rime.Estimates.Repair.Model.Signing
import Rime.Estimates.Repair.Proof.Dealt
/-! # Suites 7 and 11: the signer with checks against faults -/
noncomputable section
namespace Rime.Estimates.Repair
open Classical Finset Function Shared.Games Common
variable {G : Setting}
/-- The signer T with other states of a link and another step. -/
abbrev Signer.redo (T : Signer G) (L : Type) (empty : L)
    (step : Group G → Share G → Room → (x : T.Req) → L → Prog (Ask G T.P) (Ask.Reply T.A) (Option (T.Rep x) × L × List (Note G))) :
    Signer G := { T with Link := L, empty := empty, step := step }
namespace Strict
open Rime.Estimates.Strict

namespace Masked
open Rime.Estimates.Strict Rime.Estimates.Strict.Masked
open Rime.Estimates.Masked
open Rime.Estimates.Repair.Masked
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W)) (a : Share (setting ρ W))
export Rime.Estimates.Strict.Masked (offer high Hidden)
/-- Offer and Commit with the checks. Reveal, Sign and Respond gain none. -/
def step (room : Room) : (x : Req ρ W) → Link ρ W × Dig →
    Z ρ W (Option x.Rep × (Link ρ W × Dig) × List (Note (setting ρ W)))
  | .offer, (s, last) => if room.offer then do
      pure ((← offer last).elim (none, (s, last), [.offer]) fun u => (some u, ({ s with offer := u }, u), [.offer]))
    else pure (none, (s, last), [])
  | .commit u salt, (s, last) => if s.offer = some u ∧ room.offer ∧ room.commit then do
      let v ← values g a u salt
      if (∀ k, (v.nonce k).isSome) ∧ Hidden g.toGroup v then do
        pure ((← offer u).elim (none, ({ s with offer := none }, last), [.offer, .commit]) fun u' =>
          (some (v.commit, fun k => (high g.toGroup v k).wrap + v.pad k, u'), (⟨u', some ((u, salt), .committed)⟩, u'), [.offer, .commit]))
      else pure (none, ({ s with offer := none }, last), [.commit])
    else pure (none, (s, last), [])
  | x, (s, last) => (fun r => (r.1, (r.2.1, last), r.2.2)) <$> Repair.Masked.step g a room x s
variable (ρ W)
/-- The signer with these checks. A link also keeps the last handle that Offer or Commit returned on it, which is zero
before the first. -/
abbrev signer : Signer (setting ρ W) := (Repair.Masked.signer ρ W).redo (Link ρ W × Dig) (⟨none, none⟩, 0) step
end Masked

variable {T : Signer G} {L : Type} {e : L} {st}
/-- A call of the game after key generation, as the same call for the signer T. -/
def lax : Dealt.Call (T.redo L e st) → Dealt.Call T
  | .s x => .s x | .f y => .f y | .tries => .tries | .deal i => .deal i | .load i E k => .load i E k
  | .name g sid v => .name g sid v | .request i l b x => .request i l b x
/-- The reply to that call, unchanged. -/
def back : (x : Dealt.Call (T.redo L e st)) → (lax x).Reply → x.Reply
  | .s _, r | .f _, r | .tries, r | .deal _, r | .load .., r | .name .., r | .request .., r => r
variable (T L e st) in
/-- The layer that passes each call on as it is, to the signer with no such checks. -/
def toLax : Layer (Dealt.Input G) (Dealt.Call.Reply (T := T.redo L e st)) Dealt.Output (Dealt.Input G)
    (Dealt.Call.Reply (T := T)) Dealt.Output where
  σ := Unit
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := pure (i, ())
  host x _ := .ask (.inl (lax x)) fun r => .ret (back x r, ())
  last o _ := pure o
end Strict
end Rime.Estimates.Repair
