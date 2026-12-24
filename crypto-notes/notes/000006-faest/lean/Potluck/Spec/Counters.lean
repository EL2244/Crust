import Potluck.Spec.NoCounter
import Potluck.Spec.QuantumStatic
import Potluck.Spec.UnmodifiedROM
import Faest.Spec.QNoCounter
/-! # The search for a counter in the threshold games, with a fixed or a random hash (proved in `Potluck/Counters.lean`)

Whether a search can fail depends only on the hash function. If it *has counters*, no search fails; almost all functions have
them. The statements hold for quantum forgers, for every key pair and with any number of queries. -/
namespace Faest
open Prog hiding pure bind

namespace Ctx
variable (C : Ctx) (H : Query → C.Ans)

/-- The challenge of this input to `H₂³` is admissible. -/
def Admits (z : Bits) : Prop := C.admissible ((H ⟨.H23, z⟩).setWidth _) = true

/-- Some counter is admissible for every `chall₂ ‖ a` (v3) and for every `chall₂ ‖ a ‖ μ` (FAEST′). -/
def HasCounters : Prop := ∀ ch2 (a : Vector C.K 7), ∃ ctr, C.Admits H (C.z3 ch2 a.toList ctr)
def HasCounters' : Prop := ∀ ch2 (a : Vector C.K 7) mu, ∃ ctr, C.Admits H (C.z3' ch2 a.toList mu ctr)

/-- The event never occurs under a hash that has counters, and hardly ever under a random oracle. -/
def Rare {d : Nat} (event : QProg C.O C.P.M d Bool) : Prop :=
  (∀ H, C.HasCounters' H → qProbWith H event = 0) ∧ probQROM event ≤ 1 / 2 ^ 2600

def preFailed : (q : C.PreQ) → C.PreSig.R q → Bool
  | .sign .., σ => σ.isNone
  | .fin .., r => r.any (·.2.isNone)
  | _, _ => false

end Ctx

/-- The searches fail exactly when no counter is admissible. -/
def SearchIsExact : Prop := ∀ (C : Ctx) H ch2 (a : Vector C.K 7),
  (probWith H (do pure (← C.grind ch2 a.toList (2 ^ 32) 0).isNone) = 0 ↔ ∃ ctr, C.Admits H (C.z3 ch2 a.toList ctr)) ∧
  ∀ mu, probWith H (do pure (← C.challenge ch2 a mu).isNone) = 0 ↔ ∃ ctr, C.Admits H (C.z3' ch2 a.toList mu ctr)

/-- An event that needs a hash without counters is rare, such as the success of a test of all inputs. -/
def FewHashesLackCounters : Prop := ForSets fun _ C => ∀ d (event : QProg C.O C.P.M d Bool),
  ((∀ H, C.HasCounters H → qProbWith H event = 0) → probQROM event ≤ 1 / 2 ^ 3000) ∧
  ((∀ H, C.HasCounters' H → qProbWith H event = 0) → probQROM event ≤ 1 / 2 ^ 2600)

/-- The same if only some hashes are random, `H₂³` among them, and the others are fixed, as in `BlackBoxGames.lean`. -/
def FewMixedHashesLackCounters : Prop := ForSets fun _ C => ∀ random : Tag → Bool, random .H23 →
  ∀ (H₀ : Query → C.Ans) (event : Prog C.O Bool),
  let mixed := event.lift (S := C.O) fun q => if random q.tag then ask (S := C.O) q else .pure (H₀ q)
  let Agrees (H : Query → C.Ans) := ∀ q, random q.tag = false → H q = H₀ q
  ((∀ H, Agrees H → C.HasCounters H → probWith H event = 0) → probROM mixed ≤ 1 / 2 ^ 3000) ∧
  ((∀ H, Agrees H → C.HasCounters' H → probWith H event = 0) → probROM mixed ≤ 1 / 2 ^ 2600)

/-- Hashes with counters exist, and so do hashes without. -/
def HashesOfBothKinds : Prop := ForSets fun _ C =>
  (∃ H, C.HasCounters H) ∧ (∃ H, C.HasCounters' H) ∧ ∃ H, ¬ C.HasCounters H ∧ ¬ C.HasCounters' H

/-- v3: the events of `QSomeSignFails` never occur under a hash that has counters. -/
def NoSignFails : Prop := ∀ (C : Ctx) H, C.HasCounters H → ∀ rho k pk (A : C.QForger),
  qProbWith H ((A.run pk).failsAt C.noSignature (C.qOracles rho k pk) []) = 0 ∧
  qProbWith H ((A.run pk).failsAt C.noSignature (C.qSufOracles rho k pk) []) = 0

/-- FAEST′: no call that signs or finishes a presignature fails. -/
def QPreSomeSignFails : Prop := ForSets fun _ C => ∀ k pk (A : C.QPreForger),
  C.Rare ((A.run pk).failsAt C.preFailed (C.preOracles k pk) {})

/-- As `QFailuresAreSeen`. -/
def QPreFailuresAreSeen : Prop := ∀ (C : Ctx) k pk,
  (∀ A, probQROM (d := 1) ((QProg.ofProg (A pk)).failsAt C.preFailed (C.preOracles k pk) {}) = probROM (C.failsPre k pk A)) ∧
  ∀ A : C.QPreForger, probQROM (((A.run pk).against (C.preOracles k pk) {}).bind fun r => .pure (r.2.signed.any (·.2.isNone))) ≤
    probQROM ((A.run pk).failsAt C.preFailed (C.preOracles k pk) {})

/-! ## Direct signing -/

def Unmodified.failed {G : Group} : (q : Call G) → (Api G).R q → Bool
  | .ro _, _ => false
  | .sign _, σ => σ.isNone
  | .run .., o => o.stuck

/-- Neither a joint run nor the owner of the key misses a counter. -/
def Unmodified.DirectFails : Prop := ForSets fun _ C => ∀ n t f records,
  let G : Group := ⟨C, n, t, f, records⟩
  ∀ corrupt k pk share d (A : QProg (Api G) C.P.M d (Bits × List Bits)),
    let event := A.failsAt failed (oracles corrupt k pk share) {}
    (∀ H, C.HasCounters H → qProbWith H event = 0) ∧ probQROM event ≤ 1 / 2 ^ 3000

/-- The event includes that of `DirectStuck`, and one call to the owner fails with probability `epsNone`. -/
def Unmodified.DirectFailuresAreSeen : Prop := ∀ (G : Group) corrupt k pk share,
  let h := oracles corrupt k pk share
  (∀ d (A : QProg (Api G) G.C.P.M d (Bits × List Bits)),
    probQROM ((A.against h {}).bind fun r => .pure r.2.stuck) ≤ probQROM (A.failsAt failed h {})) ∧
  ∀ msg, probQROM (d := 1) ((QProg.query (S := Api G) (.sign msg) fun _ => .pure ()).failsAt failed h {}) = G.C.epsNone

/-- The term of `DirectUnforgeable` for a search that fails is zero under a hash that has counters. -/
def Unmodified.DirectNotStuck : Prop := ∀ (G : Group) corrupt A H, G.C.HasCounters H → probWith H (getsStuck corrupt A) = 0

/-! ## Round 2 -/

def Group.Reply.isNoCounter {G : Group} : G.Reply → Bool | .noCounter => true | _ => false

def Group.failed (G : Group) : (q : G.Call) → G.Api.R q → Bool
  | .sign .., σ => σ.isNone
  | .round2 .., r => r.isNoCounter
  | _, _ => false

def Static.failed {G : Group} : (q : Call G) → (Api G).R q → Bool
  | .sign .., σ => σ.isNone
  | .round2 .., r => r.isNoCounter
  | _, _ => false

/-- Adaptive corruptions: no signer finds itself without a counter in Round 2, nor does the owner of the key. -/
def Round2Fails : Prop := ForSets fun _ C => ∀ n t f records,
  let G : Group := ⟨C, n, t, f, records⟩
  ∀ k pk share keys (A : G.QuantumForger), C.Rare ((A.run pk).failsAt G.failed (G.oracles k pk share keys) {})

/-- The same for static corruptions, with any PRF or with random functions in its place. -/
def Static.Round2Fails : Prop := ForSets fun _ C => ∀ n t f records,
  let G : Group := ⟨C, n, t, f, records⟩
  ∀ (E : Setup G) k pk share (A : QuantumForger G),
    let event := (QProg.ofProg (hashing (C.label pk))).bind fun lbl =>
      (A.run pk (E.leak share)).failsAt failed (oracles E k pk lbl share) {}
    (∀ F, C.Rare (qWithPrf F event)) ∧ C.Rare (qWithRandom event)

/-- One request with the right MAC to an honest signer of a session fails with probability `epsNone`, and so does one call
to the owner. -/
def OneRound2Fails : Prop := ∀ (G : Group) k pk share keys (s : G.State) msg,
  let fails (A : Prog G.Api Unit) := probQROM (d := 1) ((QProg.ofProg A).failsAt G.failed (G.oracles k pk share keys) s)
  (∀ rho, fails (.query (.sign msg rho) fun _ => pure ()) = G.C.epsNone) ∧
  ∀ sid pre coins i a, s.sessions.lookup sid = some (pre, coins) → i ∉ s.corrupt → i ∈ sid.signers →
    fails (do
      let mu ← (G.C.digest pk msg).lift fun q => ask (S := G.Api) (.ro q)
      .query (.round2 sid i msg a (G.mac coins[i] a mu)) fun _ => pure ()) = G.C.epsNone

def Static.OneRound2Fails : Prop := ∀ (G : Group) (E : Setup G) F k pk lbl share (s : State G) msg,
  let fails (A : Prog (Api G) Unit) :=
    probQROM (d := 1) (qWithPrf F ((QProg.ofProg A).failsAt failed (oracles E k pk lbl share) s))
  (∀ rho, fails (.query (.sign msg rho) fun _ => pure ()) = G.C.epsNone) ∧
  ∀ sid pre coins i a, s.sessions.lookup sid = some (pre, coins) → i ∉ E.corrupt → i ∈ sid.signers →
    fails (do
      let mu ← (G.C.digest pk msg).lift fun q => ask (S := Api G) (.ro q)
      .query (.round2 sid i msg a (G.mac coins[i] a mu)) fun _ => pure ()) = G.C.epsNone

end Faest
