import Refine.Seed.Statement.SessionTop
import Refine.Seed.Statement.Setup

/-!
# The session's bounds hold for the calls that callers make

The game of Refine.Seed.SessionTop plays the inner calls Member::new and Member::step. Here the same game starts a
member by Member::at and plays Member::round, which test that both keys of the identity stand at the member's place
and, in the round of statements, run the guard before a complaint. The claims say what the guard gives on a member that
holds the machine's state, that a written-out wrapper turns each adversary of this game into one of the inner game with
no more calls, and that the bounds follow with one more term for inputs of digests or keys that meet.

All that Refine.Seed.SessionTop leaves outside stays outside, but for its item (11). Each process runs under its own
party's identity, on which the test passes; the refusal of others is Setup.Places. The game draws a party's ML-KEM seed
and takes a secret of 64 bytes on which the call kem_seed gives it. So the premise Fit makes kem_seed a bijection on
64 bytes. cSHAKE256 is not expected to be one: the game replaces this call, as it replaces the other hashes, and the
witnesses put the identity in its place. A process that the guard has stopped takes no more rounds, where the code would give aborts
(Ends). The machine's state beside it counts the statement as made and signed, a corruption shows this state, which is more than the
stopped member holds, and the stop does not count as the call erase. Faults of the machine, against which the guard
stands, are not modelled.
-/

noncomputable section
namespace Refine.Seed.SessionRound

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical Common Refine.Seed.Session Refine.Seed.SessionTop
open Refine.Seed.Setup (said)
open _root_.Seed (chance)
open _root_.Seed.Session (Frame)

/-- The signed post y holds a complaint and fewer than T goods among its first N entries. -/
def Thin (st : setup.Setup) (y : List ℕ) : Prop := said y st.n.val 2 ≠ 0 ∧ said y st.n.val 1 < st.t.val

/-- The guard, on a member that holds a state of the machine in the round of statements and on any delivery. It
returns if step does. It gives what step gives, but that a thin statement gives TooFew and a member at its last step.
So the guard's second reading of join list, key and delivery passes. -/
def Passes [varve.Ext] : Prop := ∀ H st π id m r (b : Slice U8) signer vk o, CallsAre H → Laws H → Ready H st π id →
  phaseKeys H st π = some (signer, vk) → Reached H st π m → Holds H st π m r → r.last = some .Deal →
  session.Member.step r st id b = .ok o →
  session.Member.guarded r st id b ⦃ o' => if ∃ y, o.1 = .Ok y ∧ Thin st (octets y) then
    o'.1 = .Err .TooFew ∧ o'.2.last = some .Show else o' = o ⦄

/-- A member at its last step gives an abort and stays as it is, if the round returns. -/
def Ends [varve.Ext] : Prop := ∀ (r : session.Member) st id b o, r.last = some .Show →
  session.Member.round r st id b = .ok o → o.2 = r ∧ ∃ e, o.1 = .Err e

variable {Pr α : Type} {st : setup.Setup} {G : Given Pr} (secret : Wide → Array U8 64#usize)

variable (st G) in
/-- The premises of the inner game. Under each set of outside calls, kem_seed gives w on the secret of w. A lasting
public key holds the hash tr of its signing key. -/
def Fit : Prop := Ok st G ∧
  (∀ H, Like G.base H → ∀ w, @hash.kem_seed (G.ext H) (secret w) ⦃ k => wide k = w ⦄) ∧
  ∀ s, (G.lasting s).2.tr = (G.lasting s).1.1.parts.tr

/-- The premise on kem_seed can be met beside those on the other outside calls. -/
def FitExists : Prop := ∀ (X : varve.Ext) (base : Calls), @CallsAre X base →
  ∃ (ext : Calls → varve.Ext) (secret : Wide → Array U8 64#usize), ∀ H, Like base H →
    @CallsAre (ext H) H ∧ ∀ w, @hash.kem_seed (ext H) (secret w) ⦃ k => wide k = w ⦄

variable [Fintype Pr]
/-- A party's identity, with the secret of its ML-KEM seed. -/
def holderOf (y : CDraws st G) (a : Party) : setup.Identity := { identity y a with secret := secret (y.1.1.1 (.inr a)) }

variable {y : CDraws st G}
/-- The code's public round on the delivery b, from Member::at at the first call. -/
def run (π : Pr) (W : World y) (b : Slice U8) : Option (core.result.Result (alloc.vec.Vec U8) Abort × session.Member) :=
  let m := match outcome (keysOf G y.2.1) y.1.2 y.2.2 π W.ghost (Rust.nats b.val) with
    | .post m _ => m | _ => W.ghost.σ.mem π
  let X := G.ext (callsOf (keysOf G y.2.1) y.1.2 y.2.2 m y.1.1 y.2.1 π)
  let id := holderOf secret y ((model st).party () (G.point π))
  (W.code π <|> (ran (@session.Member.at X (SessionTop.setupOf y) id (word (G.point π)) (keyArr 0))).join).bind fun r =>
    ran (@session.Member.round X r (SessionTop.setupOf y) id b)

variable (y) in
/-- The machine's state, the code's members, and the processes that the guard has stopped. -/
structure Outer where
  W : World y := {}
  shut : Finset Pr := ∅
/-- The round takes a member from the step Deal to the last step. -/
def Halts (π : Pr) (W : World y) (b : Slice U8) : Prop :=
  Open π W b ∧ ∃ r ∈ W.code π, ∃ o ∈ run secret π W b, r.last = some .Deal ∧ o.2.last = some .Show
def Outer.step (O : Outer y) : CCall st G → Outer y
  | .round π b => if π ∈ O.shut then O else
    { W := { ghost := (O.W.step (.round π b)).ghost
             code := if Open π O.W b then
               Function.update O.W.code π ((run secret π O.W b).map (·.2) <|> O.W.code π) else O.W.code }
      shut := if Halts secret π O.W b then insert π O.shut else O.shut }
  | c => { O with W := O.W.step c }
/-- A round is answered by the code's public call, and the other calls as in the inner game. -/
def Outer.reply (O : Outer y) (real : Bool) : (c : CCall st G) → c.Reply
  | .round π b => if π ∉ O.shut ∧ Open π O.W b then (run secret π O.W b).map fun o => Log.outcome octets o.1 else none
  | c => O.W.reply real c
variable (y) in
def outerOf (cs : List (CCall st G)) : Outer y := cs.foldr (fun c O => O.step secret c) {}
/-- The game on the public calls. -/
def oPlay (real : Bool) (𝒜 : Adversary st G α) (E : α → (y : CDraws st G) → Outer y → Prop) : ℝ :=
  chance (fun y c cs => ((outerOf secret y cs).reply secret real c, c :: cs)) [] 𝒜 fun a y cs =>
    E a y (outerOf secret y cs)

/-- The wrapper passes each call on. It keeps back a thin statement (a post whose step is 3), answers TooFew in its
place, and passes no more rounds to this process. -/
def screen : (c : CCall st G) → Finset Pr → Adversary st G (c.Reply × Finset Pr)
  | .round π b, s => if π ∈ s then pure (none, s) else
    (fun a : Option (List ℕ ⊕ Abort) => if ∃ y, a = some (.inl y) ∧ y.getD 4 0 = 3 ∧ Thin st y then
      (some (.inr .TooFew), insert π s) else (a, s)) <$> call (R := CCall.Reply) (.round π b)
  | c, s => (·, s) <$> call (R := CCall.Reply) c
def shield (𝒜 : Adversary st G α) : Adversary st G α := (·.1) <$> 𝒜.serve screen ∅

/-- The chance that two inputs of the digests meet or two processes share their keys, as in SessionTop.Tied. -/
def apart (Pr : Type) [Fintype Pr] (st : setup.Setup) (G : Given Pr) (q c D : ℕ) : ℝ :=
  Fintype.card Pr ^ 2 * (sig G false).meets (sig G false) + rare st.n.val q c D

/-- The wrapper makes no more calls of any kind than the adversary, and each event on the output, the draws and the
machine's state keeps its chance up to apart. -/
def Carries : Prop := ∀ (Pr α : Type) [Fintype Pr] st (G : Given Pr) (𝒜 : Adversary st G α),
  (∀ o n, 𝒜.Calls o n → (shield 𝒜).Calls o n) ∧
  ∀ secret, Fit st G secret → ∀ real q c D, Counted 𝒜 q c D → ∀ E : α → (y : CDraws st G) → Ghost y.1.1 → Prop,
    |oPlay secret real 𝒜 (fun a y O => E a y O.W.ghost) - cPlay real (shield 𝒜) fun a y W => E a y W.ghost| ≤ apart Pr st G q c D

/-- A member that may still run fails to hold the machine's state with no more chance than apart. -/
def OnCode : Prop := ∀ (Pr α : Type) [Fintype Pr] st (G : Given Pr) secret, Fit st G secret →
  ∀ real (𝒜 : Adversary st G α) q c D, Counted 𝒜 q c D →
    oPlay secret real 𝒜 (fun _ y O => ∃ π ∉ O.W.ghost.spent, π ∉ O.shut ∧ ∃ r ∈ O.W.code π,
      ¬ Holds (callsOf (keysOf G y.2.1) y.1.2 y.2.2 (O.W.ghost.σ.mem π) y.1.1 y.2.1 π) st
        (proc G π (y.1.1.2.1 ((model st).party () (G.point π)))) (down (keysOf G y.2.1) y.1.2 (O.W.ghost.σ.mem π)) r) ≤
      apart Pr st G q c D

open _root_.Seed.Session.Real in
/-- The bounds of SessionTop.Bounds hold for the game on the public calls, at the wrapped adversary and with the term
apart added, twice for secrecy. -/
def Bounds : Prop := ∀ (Pr : Type) [Fintype Pr] st (G : Given Pr) secret γ, Fit st G secret → Spread (kem G) γ →
  let N := st.n.val
  let B := N.choose (st.f.val + 2)
  let ε : ℝ := 1 / 3329 ^ 21
  let η : ℝ := 1 / 3329 ^ 36
  (∀ real (𝒜 : Adversary st G Unit) (q c D n l : ℕ), Counted 𝒜 q c D →
    𝒜.Calls (· matches .kem (.game (.hashPad ..))) n → 𝒜.Calls (· matches .kem (.game (.hashWeigh ..))) l →
      let d := collide Dig N (calls N q c D) c + added real (kem G) N (calls N q c D) c γ (wrap (shield 𝒜)) +
        forge real (shield 𝒜) + rare N q c D + apart Pr st G q c D
      let s := Frame.split (Pr := Pr) N B η (l + N * c)
      oPlay secret real 𝒜 (fun _ _ O => TwoRecords O.W.ghost.σ) ≤ d ∧
      oPlay secret real 𝒜 (fun _ y O => Untrue (y.1.2.to _) O.W.ghost.σ) ≤ s + d ∧
      oPlay secret real 𝒜 (fun _ y O => OtherValue (y.1.2.to _) O.W.ghost.σ) ≤
        (n + Fintype.card Pr * Fintype.card (Session.Rows st) * N ^ 2) * ε + s + d ∧
      oPlay secret real 𝒜 (fun _ y O => FalseField (y.1.2.to _) O.W.ghost.σ) ≤
        Fintype.card Pr * Fintype.card (Session.Rows st) * N ^ 2 * ε + s + d) ∧
  ∀ (𝒜 : Adversary st G Bool) (q c D n l m : ℕ), Counted 𝒜 q c D →
    𝒜.Calls (· matches .kem (.game (.hashPad ..))) n → 𝒜.Calls (· matches .kem (.game (.hashWeigh ..))) l →
    𝒜.Calls (· matches .kem (.game (.hashSeed ..))) m →
      |oPlay secret true 𝒜 (fun b _ _ => b = true) - oPlay secret false 𝒜 (fun b _ _ => b = true)| ≤
        n / 2 ^ 256 + m / 3329 ^ 21 + Frame.split (Pr := Pr) N B η (l + N * c) + 2 * collide Dig N (calls N q c D) c +
          ∑ b : Bool, (added b (kem G) N (calls N q c D) c γ (wrap (shield 𝒜)) + forge b (shield 𝒜) + rare N q c D +
            apart Pr st G q c D)

end Refine.Seed.SessionRound
