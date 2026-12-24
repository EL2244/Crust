import Potluck.Spec.UnmodifiedDirect
import Potluck.Spec.UnmodifiedClosed
import Faest.Spec.NoCounter
/-!
# Direct signing in the random oracle model

This composes `UnmodifiedDirect.lean` with `SameBoundChosenRho`, for classical forgers. The box calls the random oracle.
The bound has no term for a PRF. The propositions are proved in `Potluck/Unmodified`.
-/
namespace Faest.Unmodified
open Prog hiding pure bind
variable (C : Ctx) {G : Group} {α : Type}

structure Book (C : Ctx) where
  /-- one entry for each signature: the owner's `ρ`, or `none` for a run -/
  calls : List (Option C.Key) := []
  log : Log := []
  /-- a valid key found in a query to `H₃` -/
  key : Option C.Key := none

def keyIn (pk : PK C.P) (q : Query) : Option C.Key :=
  let k := ofBits C.P.lam (q.inp.drop (C.skPrefix pk.x).length)
  if q.tag = .H3 ∧ C.validKey pk k then some k else none

/-- Each run and each new `ρ` of the owner gets a `ρ` of its own: its position among the calls. -/
def relabel (pk : PK C.P) : (q : SimQ) → Book C → Prog C.AdvSig ((SimSig C).R q × Book C)
  | .ro q, s => do pure (← ask (S := C.AdvSig) (.ro q), { s with key := s.key.or (keyIn C pk q) })
  | .sign forRun msg, s => do
    let ρ : Option C.Key ← if forRun then pure none else some <$> bits _
    let j := if forRun then s.calls.length else s.calls.idxOf ρ
    let σ := (← ask (S := C.AdvSig) (.sign msg (.ofNat _ j))).map Signature.toBits
    pure (σ, { s with calls := s.calls ++ [ρ], log := (msg, σ) :: s.log })

/-- The output of `reduction` or, if a key was found, a signature under it on a message longer than all those signed. -/
def conclude (pk : PK C.P) (out : Bits × List Bits) (s : Book C) : Prog C.AdvSig (Bits × Signature C.P) :=
  match s.key with
  | none => pure ((pick out s.log).1, .read _ (pick out s.log).2)
  | some k => do
    let msg := false :: s.log.flatMap (·.1)
    let σ ← (C.sign k pk msg 0).lift (S := C.O) fun q => ask (S := C.AdvSig) (.ro q)
    pure (msg, σ.getD (.read _ []))

variable (corrupt : List G.Party)

/-- A forger against v3 that chooses `ρ`. It runs `A` once. -/
def romReduction (A : Forger G) : G.C.Forger := fun pk => do
  let r ← (simulated corrupt A pk).simulate (relabel G.C pk) {}
  conclude G.C pk r.1 r.2

def Call.isRO (t : Tag) : Call G → Bool | .ro q => q.tag = t | _ => false

/-- At most `Q` queries to each hash, and `qs` runs and calls of the owner together. -/
def Bounded (A : Forger G) (Q qs : Nat) : Prop :=
  ∀ pk shares, (∀ t, (A pk shares).AtMost (Call.isRO t) Q) ∧ (A pk shares).AtMost Call.isRunOrSign qs

/-- Queries of `romReduction` to each hash. -/
def romQueries (t Q qs : Nat) : Nat := Q + (t + 704) * qs + 2 ^ 32

/-- A collision of digests, the key check, and a search that finds no counter. -/
def epsDirect (C : Ctx) (t Q qs : Nat) : Rat :=
  (Q + (t + 1) * qs + 2 : Nat) ^ 2 / 2 ^ (2 * C.P.lam) + 3 * (qs : Rat) / 2 ^ C.P.lam + 2 / 2 ^ 3000

/-- The paper's `ε_⊥`. The second bound needs no limit on the queries. -/
def DirectStuck : Prop := ForAllDirect fun G corrupt _ => ∀ A : Forger G,
  (∀ Q qs, Bounded A Q qs → probROM (getsStuck corrupt A) ≤ (Q + qs : Nat) * G.C.epsNone) ∧
  probROM (getsStuck corrupt A) ≤ 1 / 2 ^ 3000

/-- Existential and strong unforgeability of direct signing, from the assumptions of v3's theorems. -/
def DirectClosed : Prop := ForAllDirect fun G corrupt _ => ∀ (A : Forger G) (Q qs : Nat) (η : Rat),
  Bounded A Q qs → qs ≤ 2 ^ 64 → 0 ≤ η →
  let B := romReduction corrupt A
  let Q' := romQueries G.t Q qs
  G.C.Bounded B (fun _ => Q') qs ∧
  probROM (game corrupt false A) ≤ eufClosed G.C B Q' qs η + epsDirect G.C G.t Q qs ∧
  probROM (game corrupt true A) ≤ sufClosed G.C B Q' qs η + epsDirect G.C G.t Q qs

/-- The statistical terms of `DirectClosed` at `2^64` runs and calls, for `t ≤ 2^10`. -/
def DirectNumbers : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool), ∀ t ≤ 2 ^ 10,
    let C := faest s T skWithX
    let stat (Q : Nat) := eps C (romQueries t Q (2 ^ 64)) (2 ^ 64) + epsDirect C t Q (2 ^ 64)
    stat (2 ^ (C.P.lam - 8)) ≤ (if C.P.em then 10 else 26) / 2 ^ 8 ∧
    stat (2 ^ 100) ≤ (if C.P.em then 10 else 26) * 2 ^ 100 / 2 ^ C.P.lam ∧
    stat 0 ≤ 2 ^ 81 / 2 ^ C.P.lam

/-! ## The game and the budget are not too narrow -/

/-- `getsStuck` occurs exactly when the forger sees a run that passes the key check and ends without a signature. -/
def StuckIsSeen : Prop := ∀ (G : Group) (corrupt : List G.Party) (A : Forger G), getsStuck corrupt A = do
  let (k, pk) ← G.C.keyGen
  let share ← G.deal ⟨k⟩
  pure (← ((A pk (leak corrupt share)).noticing (S := Api G) fun
    | .run .., .ok (_, none) => true
    | _, _ => false).simulate (oracles corrupt k pk share) {}).1

def toOwner (G : Group) : (q : Ctx.WQ) → Prog (Api G) (G.C.WSig.R q)
  | .ro q => ask (S := Api G) (.ro q)
  | .sign msg => ask (S := Api G) (.sign msg)

/-- A forger against v3 that sends its signing queries to the owner. -/
def viaOwner (B : G.C.WForger) : Forger G := fun pk _ => do
  let r ← (B pk).lift (toOwner G)
  pure (r.1, [r.2])

/-- It wins as often as in the textbook game, within the same budget. -/
def ContainsCma : Prop := ∀ (G : Group) (corrupt : List G.Party) (B : G.C.WForger),
  (∀ H, probWith H (game corrupt false (viaOwner B)) = probWith H (cmaGame G.C false B)) ∧
  ∀ Q qs, G.C.WBounded B (fun _ => Q) qs → Bounded (viaOwner B) Q qs

/-- A call of the owner counts once: after it, two different valid signatures win the strong game. -/
def OwnerCountsOnce : Prop := ∀ (G : Group) (corrupt : List G.Party) H m msg (B B' : PK G.C.P → Bits), (∀ pk, B pk ≠ B' pk) →
  probWith H (game corrupt true fun pk _ => .query (.sign m) fun _ => pure (msg, [B pk, B' pk])) =
    probWith H do let (_, pk) ← G.C.keyGen; pure ((← G.C.verifyBits pk msg (B pk)) && (← G.C.verifyBits pk msg (B' pk)))

/-- Before the search, `signWith` opens what `preSign` publishes with `μ` as the label, and `a`. -/
def OpensPresignature : Prop := ∀ (C : Ctx) k pk (t : Coins C),
  (do pure (← signWith C k pk (← C.label pk) t).1) = do
    let p ← C.preSign k pk (t.extractLsb' 0 _) (t.extractLsb' C.P.lam _)
    let _ ← C.grind p.pub.ch2 p.a.toList (2 ^ 32) 0
    pure (p.pub, p.a)

/-- A run of honest members on one message shows the forger all that `signWith` returns, for the key and uniform coins. -/
def RunShowsAll : Prop := ForAllDirect fun G corrupt H => ∀ (Q : Vector G.Party G.t) msg shares s (test : Outcome G.C → Bool),
  Q.toList.Nodup → (∀ p : G.Slot, Q[p] ∉ corrupt) →
  probWith H (do
    let (k, pk) ← G.C.keyGen
    let share ← G.deal ⟨k⟩
    let r : Outcome G.C × State ← oracles corrupt k pk share (.run Q (.replicate _ msg) shares) s
    pure (test r.1)) =
  probWith H do
    let (k, pk) ← G.C.keyGen
    pure (test (.ok (← signWith G.C k pk (← G.C.digest pk msg) (← bits _))))

/-- A budget of `qs` allows `qs` runs. -/
def RunsFitBudget : Prop := ∀ (G : Group) Q msgs shares out qs,
  Bounded (G := G) (fun _ _ => (vec (ask (S := Api G) (.run Q msgs shares)) qs).bind fun _ => pure out) 0 qs

end Faest.Unmodified
