import Stateless.Steps.Statement.Game
/-! # Honest sessions sign

The bounds of `Statement.Game` would hold for parties that never answer. These claims show that the parties of the model answer.
`Completes` is on one session with any list that follows the rules. It runs the rounds of each party up to reply `E + 4`, with the true
`g` given by hand, so it reads neither the start of a session, nor facts, nor steps 7 to 9. `HonestRunSigns` runs two sessions through
the game's own host, from no state to a signature. The second session starts on the cookies and directed MACs that the first
reported.

In both claims `J` is any party. If it is a member of a session, it follows the steps, so honest parties also answer a corrupt
member that follows the steps. Its code here is that of an honest party. That this code reads only what `J` holds is
`Stateless.Held.playable'`.

Not stated: a session that starts on facts about failed attempts or failed nonces, a signature on a later nonce, the chance
that a message has a signature, and progress beside a party that departs from the steps (Theorem 2). -/
noncomputable section
namespace Stateless.Steps
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Index Item TagKey KeyPiece Pieces label send6 trueValues IsSignature)

/-- An honest coordinator (Algorithm 23) on one session. In each round it sends each place its request by `ask`, with the facts for
that place and the deliveries so far, fills the slots from the replies by `slot` and delivers them. A party that has finished
refuses, and sends nothing. The result is reply `n` of each place. -/
def coordinate {P : Setup} {m : Type → Type 1} [Monad m] (ask : Place → Request P → m (Option (Reply P)))
    (slot : Option (Wire P) → m (Option B64)) (s : Sess) (facts : Place → List Given) (n : ℕ) : m (Place → Option (Reply P)) := do
  let askAll (ds : Place → List (Delivery P)) := each 3 fun y => ask y ⟨s.party y, s, facts y, ds y⟩
  let ds ← (List.range n).foldlM (fun (ds : Place → List (Delivery P)) _ => do
    let r ← askAll ds
    let out (x y : Place) := (r x).bind fun m => m.out y
    let slots ← each 3 fun x => each 3 fun y => slot (out x y)
    pure fun y => ds y ++ [⟨fun x => out x y, slots⟩]) fun _ => []
  askAll ds
/-- The coordinator on the rounds alone, with `g` given and no fact. -/
def carry {P : Setup} {Q Memo : Type} {R : Q → Type} (h : Hook P Q R Memo) (A : Mat) (l : Dig) (s : Sess)
    (g : Index → Vec 5 (ZMod 8)) (n : ℕ) : Prog Q R (Place → Option (Reply P)) :=
  coordinate (fun y rq => (rounds h A l rq y g).run) (slotOf h) s (fun _ => []) n
/-- **Completes.** Let a session follow the rules, let the key pieces add up to the key, and let the evaluators hold the true `g`.
Whatever `J` names, in reply `E + 4` both evaluators of a session for nonces report the true `g` of each nonce, and in a session for
attempts `E₂` sends the message of step 6 on the true values. -/
def Completes : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (a : Rho × Mat) (sk : Pair) (J : Party)
    (held : Held P) (key : Party → KeyPiece) (F : Pieces) (κ : Party → Party → TagKey) (s : Sess),
  s.Valid → ∑ j, key j = (modq sk.1, modq sk.2) →
  let t := image a.2 sk; let pk := PK.of a t; let mu := muOf H pk s.S.msg
  let v := trueValues H a.2 sk key F κ mu
  (World.plain H expandA).Pr (aside (Own.law P) do
    let r ← carry (Hook.real H a.2 pk t J held key F κ) a.2 (label mu) s v.g (s.C.E + 4)
    pure (match s.kind with
      | .nonces => ∀ y ≠ 0, ∃ m ∈ r y, m.reports.map Prod.fst = s.list.map fun i => Known.rounded i.1 (v.g i.1)
      | .attempts => ∃ m ∈ r 2, ∃ w ∈ m.out 1, w.1 = .six (send6 v s.S))) = 1

/-- One request in a run of the game: the game's host answers it, and notes it. If the party is `J`, which the host does not play,
`J` follows the steps itself. -/
def answer {P : Setup} {Z Memo : Type} {V : Z → Type} (H : Bytes → Out) (A : Mat) (pk : PK) (J : Party)
    (h : Hook P (Z ⊕ Own P) (Two V (Own.Reply P)) Memo) (rq : Request P) :
    StateT Notes (Prog (Z ⊕ Own P) (Two V (Own.Reply P))) (Option (Reply P)) := fun z =>
  if rq.party = J then (·, z) <$> OptionT.run do
    let l := label (muOf H pk rq.sess.S.msg)
    let (y, g) ← start h l rq
    rounds h A l rq y g
  else host H A pk J h (.inr rq) z
/-- The facts that the coordinator gives the party in place `y` of a session `s`, from the replies `r` of an earlier session `s₀`: the
party's own reports with their cookies, or if it made none, those of the two other members with their directed MACs for it. -/
def factsFrom {P : Setup} (s₀ : Sess) (r : Place → Option (Reply P)) (s : Sess) (y : Place) : List Given :=
  let reports (j : Party) := (List.finRange 3).flatMap fun x => if s₀.party x = j then (r x).elim [] (·.reports) else []
  let e := s.party y
  if reports e ≠ [] then (reports e).map fun f => (f.1, .inl f.2.1)
  else ((reports s.S.D).zip (reports (s.party (across y)))).map fun f => (f.1.1, .inr (f.1.2.2 e, f.2.2.2 e))
/-- **An honest run signs.** Let the key be short and its pieces add up to it. Take three parties, a session for nonces that lists
nonce 0, and a session for attempts on the same message that lists the attempts below `hi ≤ 16` of nonce 0, each in any roles and
on any plan. Let a listed attempt `x` be the first that passes (T1) and (T2), and let it pass (T3). The coordinator runs the first session,
gives its reports as facts and runs the second. Then reply `E + 7` of `E₁` holds the signature of `μ`, the stock verifier accepts it,
and the game counts the message as approved. -/
def HonestRunSigns : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (a : Rho × Mat) (sk : Pair) (J : Party)
    (held : Held P) (key : Party → KeyPiece) (F : Pieces) (κ : Party → Party → TagKey) (s₀ s : Sess) (hi : ℕ) (x : Index),
  size sk.1 ≤ 4 → size sk.2 ≤ 4 → ∑ j, key j = (modq sk.1, modq sk.2) →
  s₀.kind = .nonces → s.kind = .attempts → s₀.S.Distinct → s.S.Distinct → Set.range s₀.party = Set.range s.party →
  s₀.S.msg = s.S.msg → (∀ ν, s₀.S.items ν = if ν = 0 then some (0, 1) else none) →
  (∀ ν, s.S.items ν = if ν = 0 then some (0, hi) else none) → (x : ℕ) < hi → hi ≤ 16 →
  let t := image a.2 sk; let pk := PK.of a t; let mu := muOf H pk s.S.msg
  let h := Hook.real H a.2 pk t J held key F κ
  let run (s : Sess) := coordinate (fun _ => answer H a.2 pk J h) (fun w => StateT.lift (slotOf h w)) s
  Sessions.Signs H a.2 sk F mu (0, x) →
  (World.plain H expandA).Pr (aside (Own.law P) do
    let (r₀, z) ← run s₀ (fun _ => []) (s₀.C.E + 4) ⟨∅, ∅, ∅⟩
    let (r, z) ← run s (factsFrom s₀ r₀ s) (s.C.E + 7) z
    pure (∃ m ∈ r 1, ∃ σ ∈ m.sig (0, x), IsSignature H a.2 sk J F mu σ ∧
      LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash H) 55 pk s.S.msg σ) True = 1 ∧
      z.Approved (label mu) ∧ s.S.msg ∈ z.asked)) = 1
end Stateless.Steps
