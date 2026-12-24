import Gyre.Async.Quantum.Proof.Hashed.Steps
import Gyre.Async.Quantum.Statement.HashedSeeded
import Gyre.Async.Statement.Game.Approval
/-! # The game with hashed digests opens a key and signs

`Signs` says that an adversary within the premises of `Quantum.HashedSeeded.Whole` drives the game from no key to a valid
signature, with a chance above 0. This holds for each hash in the place of FIPS 204's, each ExpandA, each map from
numbers to messages and each key in range. The caps of the setup are small, and so is the term for equal heads and lucky
passes. No claim here bounds the terms that name a solver. An honest process reads the signature from the values that it opened. No two
inputs of the hash h that the actions read have equal heads, and the commitment matrix binds.

`Staged` gives such a run on its tables, under the premise `Scene.Ok` of the steps of the proof, as the image of a run of
the model with no luck. It does not show the premise on luck that the steps put on the replayed game. `Tied` shows that the game
with a record is the game of the bound. `Idle` and `Strict` are controls for the test. The record and the scenes are defined
in Proof/Hashed/Plan, the renaming of roots in `Unlucky` in Proof/Hashed/Open, and the claim `Local` of Proof/Hashed/Steps
shows that each reply rests on recorded inputs alone.

The claims do not fix the following, which hold in the proof's run. It has four positions at degree 12, with B = w = 1.
It has a key generation, a resharing that opens t, a second resharing and a signing session. Its limits:
- Party 3 is corrupt and follows the rules. A fifth party is honest and idle. No member falls back, so box M does not
run and no vector is hashed.
- The stream keys, pads and salts are 0, and so are the values that follow each head of h. So the challenges of the
dealings and of the proofs are 0.
- Fresh values are dealt on constant polynomials, so the points of the corrupt party show them.
- The nonce y equals its mask m, so the signature has z = c s1 and shows the key.
- The hash on ω and the hash of a DEAL are constant.
- The test of `Signs` does not read luck.
- The adversary is chosen after the key and names the signature ahead. The chance that the draws meet it lies far below
the loss terms of the bound, and no claim bounds it from below. -/
open Gyre.Async.Approval Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin Quantum
noncomputable section
namespace Gyre.Async.Hashed.Witness
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Quantum Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out)
  (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L))

/-- The process x puts out f on message m of session s. It holds that MSG, started step 8 of an attempt r on it, opened
the values xs of that step and recorded a result. The signature f is the public part of step 8, on xs and on the values
that x took in the steps that step 8 reads, as in rule R13. -/
def Outputs (x : Proc ℕ (V L)) (s : Sd L) (m : ℕ) (f : Forgery) : Prop := ∃ r pub xs z rd,
  .held (.msg s pub.msgs.length m) ∈ x.mem ∧ .used s (.lam r) 1 pub ∈ x.mem ∧ pub.msg = some m ∧
  .opened s (.lam r) xs ∈ x.mem ∧ .result s pub.msgs.length z ∈ x.mem ∧
  let k := p.keyAt u s; let η := c.shapeOn .none s pub
  let vals := valsOn (valsAt ((.lam r, xs) :: pub.vals)) (.lam r :: c.circ.reads s η (.lam r)); let v := p.late vals r
  p.ready H k s η vals r = some rd ∧ PrH H ((fun g => decide (f = g)) <$>
    signature k.A k.t rd.d (p.enc m) (p.mu H k m) (v.getD 0 []) (v.getD 1 []) ((p.scalars xs).take 640)) = 1
/-- A process puts out f in a session that follows a chain of three sessions and has a corrupt position. The session's key
is k, a key of the run, read from the points of honest members. The message of f is held and backed under that key, and
Verify accepts f. -/
def Signed (k : Key) (f : Forgery) : Prop := ∃ x ∈ σ.procs, ∃ s m, Outputs p u H c x s m f ∧ s.src.length = 3 ∧
  s.committee.ps.any p.cor ∧ p.keyAt u s = k ∧ (∃ y ∈ keysIn p u c σ, y.1 = k ∧ f.msg ∈ y.2) ∧ Backed p u c σ k f.msg ∧
    PrH H (Circuit.verify k.rho k.A k.t f) = 1
/-- A test at the end of a run. It reads the public values, h, the parameters, the state, the inputs of h that the actions
read, and the adversary's output. -/
abbrev Last (L : Type) [Field L] [Algebra Fq L] :=
  Public → (In (V L) → Ans L) → Ctx Fq (V L) ℕ → State ℕ (V L) → List (In (V L)) → Forgery → Prop
/-- `Hashed.real` with a record of the inputs of h that each action reads, and with such a test. -/
def recorded [Fintype L] (Ex : Game.Rho → Arith.Mat) (S : Inputs L) (𝒜 : Adv L) (last : Last L) : Coin.P Bool := do
  let u : Public := (← Coin.unif Com, ← Coin.unif (Omega → Game.Rho), Ex)
  let τ := inField sidOf (table S.1 (← Coin.unif (S.1 → V L))); let h := table S.2.1 (← Coin.unif (S.2.1 → Ans L))
  let ς := bytes S.2.2.1 (← Coin.unif (S.2.2.1 → Fin (2 ^ 256))); let π := table S.2.2.2 (← Coin.unif (S.2.2.2 → V L))
  let (f, σ, U) ← (𝒜 u).serve (fun x z => pure ((look p u H τ ς π fun _ _ _ => True).kept oracle h x z)) (.init, [])
  pure (decide (last u h (game p u H h τ π) σ U f))
/-- The output is the run's signature under k, no two recorded inputs have equal heads, and the matrix binds on bits. -/
def cleanly (k : Key) : Last L := fun u h c σ U f => Signed p u H c σ k f ∧ (∀ x ∈ U, ∀ x' ∈ U, (h x).1 = (h x').1 → x = x') ∧
  ∀ r r' : V L, r * r = r → r' * r' = r' → u.1.part 0 256 r = u.1.part 0 256 r' → r = r'

/-- A claim on each hash H, each ExpandA, each map from numbers to messages, and the key of FIPS 204 for each seed rho and
each s1, s2 with coefficients from -4 to 4. -/
def EachKey (C : (Bytes → Common.Out) → (Game.Rho → Arith.Mat) → (ℕ → Bytes) → Key → Prop) : Prop :=
  ∀ H Ex enc rho (s1 : Vec 5 Fq) (s2 : Vec 6 Fq), infNorm s1 ≤ 4 → infNorm s2 ≤ 4 → C H Ex enc ⟨rho, Ex rho, (Ex rho).app s1 + s2⟩
/-- The caps on attempts, keys and commitments and the bound on eps are small. -/
def Modest : Prop := p.N ≤ 100000 ∧ p.NG ≤ 100000 ∧ p.NC ≤ 2 ^ 26 ∧ p.eps ≤ 2 ^ 50 * Common.q ^ 4
/-- An adversary A with no query and at most 100,000 actions, whose slots have at most ℓ entries, meets the counts of the bound, where the term for
equal heads and lucky passes is at most 2^-190. The program c plays A and passes the test with a chance above 0. -/
def Signs : Prop := letI := Fintype.ofFinite Game.K48
  EachKey fun H Ex enc k => ∃ (p : Game.Setup Game.K48) (A : HashedSeeded.Foe Game.K48) (c : HashedSeeded.Adversary Game.K48) (a ℓ : ℕ),
    p.enc = enc ∧ p.Ok ∧ Modest p ∧ a ≤ 100000 ∧ HashedSeeded.Counts A 0 0 0 0 a ∧ A.Plays c ∧ HashedSeeded.Brief a ℓ c ∧
    chainBound (sizes p) (28 * p.eps / (6 * Common.q ^ 16)) 0 0 (2 ^ 16 * a : ℕ) (31 * a : ℕ) ≤ 1 / 2 ^ 190 ∧
    ∀ᶠ S in Filter.atTop, 0 < Coin.Pr (recorded p H Ex S (HashedSeeded.seeded c) (cleanly p H k))
/-- The state σ is a state of the model with ideal digests, with its roots renamed one to one. The model reaches that state,
and nothing in it passed by luck. -/
def Unlucky : Prop := ∃ (O : Opn ℕ (V L)) (c' : Ctx Fq (V L) ℕ) (υ : State ℕ (V L)), O.Rel c' c ∧ σ = O.state υ ∧ c'.Good ∧
  c'.Reachable .none υ ∧ c'.NoLuck υ
/-- Some scene with `Scene.Ok` ends in a valid signature of the run, in a state with no luck. -/
def Staged : Prop := EachKey fun H Ex enc k => ∃ (S : Scene Game.K48) (f : Forgery), S.H = H ∧ S.u.2.2 = Ex ∧ S.p.enc = enc ∧
  S.Ok ∧ (∀ x, S.ς x < 2 ^ 256) ∧ Signed S.p S.u H S.c S.last k f ∧ Unlucky S.c S.last
variable (L) [Fintype L]
/-- The record changes nothing: with the test for a forgery, this is the game of the bound. -/
def Tied : Prop := ∀ (p : Game.Setup L) H Ex S 𝒜, Coin.Pr (real p H Ex S 𝒜 forged) =
  Coin.Pr (recorded p H Ex S 𝒜 fun u _ c σ _ f => forged (fun x => pure (H x)) (keysIn p u c σ) f = pure true)
/-- An adversary that makes no call never passes the test. -/
def Idle : Prop := ∀ (p : Game.Setup L) H Ex S k (f : Public → Forgery),
  Coin.Pr (recorded p H Ex S (fun u => pure (f u)) (cleanly p H k)) = 0
/-- The test asks for more than a valid signature on a backed message. At the end of some run that signs, Verify accepts
a second signature on the same message under the same key. Step 8 gives it on other values, and no process of the run
puts it out. The proof takes the zero hash and the zero key. -/
def Strict : Prop := ∃ (S : Scene Game.K48) (k : Key) (f g : Forgery), Signed S.p S.u S.H S.c S.last k f ∧
  g.msg = f.msg ∧ PrH S.H (Circuit.verify k.rho k.A k.t g) = 1 ∧
  (∃ d mu e psi lam, PrH S.H ((fun g' => decide (g = g')) <$> signature k.A k.t d g.msg mu e psi lam) = 1) ∧
  ∀ x ∈ S.last.procs, ∀ s m, ¬ Outputs S.p S.u S.H S.c x s m g
end Gyre.Async.Hashed.Witness
