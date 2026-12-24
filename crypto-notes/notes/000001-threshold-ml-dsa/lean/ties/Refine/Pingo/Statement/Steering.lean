import Refine.Pingo.Statement.Programs
import Pingo.Statement.Completes
import Refine.Glaze.Statement.Combine
/-! # Steering, the sort, the rotation and Combine

steer is the model's choice under the rules of the specification, twist reads its vectors by Glaze's integer
program, and Combine assembles a signature. propose and matrix read floats and are not translated: they enter by the laws Proposes and Matrices.
Statement.Glue shows the premises on the public key and the public vector for a group that is read, and that on ExpandA where it ends. The called pick comes from steps of
the coordinator that are not translated, and no claim joins steering to Combine, or Combine to the model's combine. The strings of
rotations are joined to the model's by their range alone, and they read block, attempt and party modulo 2^16. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs retry sq roundedUp)
open _root_.JointTest (Rules offsetVec)
open _root_.Pingo.Squares (Vectors)
open Fips204 (Rq real ml65)
open Mldsa (used)
open List (ofFn)

/-! ## Steering -/

/-- SHAKE256 as the oracle of FIPS 204. -/
def shake (y : Bytes) : Common.Out := fun i => real.H y i.val
/-- p holds the matrix of the model's key k, and the low part of its t. -/
def IsPublicKey (p : glaze.fips.Public) (k : Common.KeyOnly.Public) : Prop := (∃ A, Mldsa.IsMatrix p.a A ∧ Fips204.toMat A = k.1.2) ∧
  p.t0.length = 6 ∧ ∀ i : Fin (6 * 256), ((p.t0.val[i.val / 256]!).val[i.val % 256]!).val = Common.low k.2 i
/-- p holds the choice y of the rules ρ on the sum x: hash, challenge, offset and w1. -/
def IsPick (ρ : Rules) (k : Common.KeyOnly.Public) (x : Common.Pad 10) (p : Pick) (y : Fin 64 × _root_.Pingo.Pick) : Prop :=
  bytes p.c_tilde.val = ofFn y.2.ct ++ .replicate 16 0 ∧ IntsAre p.c.val y.2.c ∧ p.first = none ∧
  (p.offset.1.val, p.offset.2.val) = ((ρ.offset k x).1.val, (ρ.offset k x).2.val) ∧
  p.w1.val.flatMap (nats ·.val) = ofFn fun i => (ρ.high k x y.1 i).val
/-- On this table, steer gives the model's choice, on all cells of 10 bits. -/
def SteersAs (T : steer.Table) (k : Common.KeyOnly.Public) (dev : ℕ) : Prop :=
  ∀ mu (cells : Slice (Std.Array U16 256#usize)) (t : Usize) (x : Common.Pad 10), t.val < 2 ^ 16 →
    cells.val.flatMap (nats ·.val) = ofFn (x · |>.val) → steer.steer T mu cells t ⦃ r =>
      Option.Rel (IsPick (.spec t.val dev) k x) r (sure (Common.fixed shake (Pingo.Honest.choose (.spec t.val dev) k (bytes mu.val) x))) ⦄
/-- Table::new returns such a table. -/
def Steers : Prop := Words64 → ∀ p k (dev : I64) (n : ℕ), dev.val = n → 0 < n → n ≤ 50000 → IsPublicKey p k →
  steer.Table.new p dev ⦃ T => SteersAs T k n ⦄

/-! ## The rotation -/

/-- Four streams, word by word in turn. -/
def laced (f : ℕ → Flow) : Flow := fun i => f (i / 8 % 4) (8 * (i / 32) + i % 8)
def twistFlow (tr : Bytes) (b k p : ℕ) : Flow := laced fun l => seeded "pingo/twist" (tr.take 32) l (tr.drop 32 ++ two b ++ two k ++ two p)
/-- After two words, vectors of lengths 257 down to 1, each again until it is long. -/
def vectorsAt (f : Flow) : Option Vectors :=
  ((List.range 257).foldlM (fun (p : List (List ℤ) × ℕ) t => (retry (Glaze.Rotation.entries (257 - t) f)
    (fun x => ((257 - t : ℕ) : ℤ) * 2 ^ 56 ≤ 4 * sq x) p.2).map fun x => (p.1 ++ [x.1], x.2)) ([], 16)).map
    fun p => ⟨fun t i => if t ≤ i then (p.1[t.val]!)[i.val - t.val]! else 0⟩
/-- The program on two words is the model's, and these are the vectors of some string of the model. -/
def AsKept : Prop := (∀ x, Glaze.Game.Spec.pair x = Glaze.Rotation.box x.1.val x.2.val) ∧ ∀ f, ∀ T ∈ vectorsAt f, ∃ ω : Scores.KeptWords, T = Scores.vectors ω
/-- What floats propose is the value of the program, unless they leave it to the program. -/
def Proposes [Ext] : Prop := ∀ x y, latent.rotation.propose x y ⦃ a b close => close = false → 2 ^ 28 ≤ x.val →
  (a.val, b.val) = (roundedUp (Glaze.Rotation.box x.val y.val).1 20, roundedUp (Glaze.Rotation.box x.val y.val).2 20) ⦄
/-- On a result of twist that is not void, matrix is the model's. -/
def Matrices [Ext] : Prop := ∀ tr b k p w T, latent.twist tr b k p = .ok w → IsRotation w.rotation T → ¬ T.Void →
  latent.Twist.matrix w ⦃ m => ints m.val = (ofFn fun i => ofFn (T.matrix i)).flatten ⦄
/-- twist gives the shift and the mirrors of these vectors, which are long and bounded, and void is the model's test. -/
def Twists : Prop := ∀ [Ext], Proposes → Words64 → ∀ (tr : Digest) (b k p : Usize), let f := twistFlow (bytes tr.val) b.val k.val p.val
  Runs (latent.twist tr b k p) (vectorsAt f) fun r T => r.shift.val = number (read f 0 8) % 2 ^ 32 ∧ IsRotation r.rotation T ∧
    latent.Twist.void r = .ok (decide T.Void)

/-- The code's own steering and rotation meet the premises of Refines, Joined and AtPrograms, and the clauses twist and steer of Agree
at the model's printed rotation and the rules of the specification. Each pick is fit. -/
def OwnRest : Prop := ∀ [Ext] [Nonempty Scores.KeptWords], Proposes → Matrices → Words64 → ∀ (key : key.Key) r k, OnRow key.group.val.d r →
  IsPublicKey key.group.val.public k → steer.Table.new key.group.val.public key.group.val.d.row.dev2 = .ok key.group.val.steering →
  ∃ twist void matrix steer, ∃ toW : latent.Twist → Scores.printed.W,
    (∀ (O : Outside) live, MeetsEngine key O live → MeetsRest key { O with twist, void, matrix, steer } live) ∧
    (∀ tr b k p, ∀ w ∈ twist tr b k p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (Scores.vectors (toW w).2) ∧
      Scores.printed.shift (toW w) = w.shift.val ∧ Scores.printed.matrix (toW w) = matrix w ∧ (Scores.printed.void (toW w) ↔ void w = true)) ∧
    (∀ mu x, Common.fixed shake (Pingo.steer (.spec r.active r.dev2) k mu x) =
      pure ((steer mu (ofFn fun c => (x c).val)).map World.pickOf)) ∧
    ∀ mu l, ∀ c ∈ steer mu l, JointTest.Fit (World.pickOf c).c

/-! ## Combine -/
variable {Γ : Family}

/-- The responses less the locks, from the replies of all places in block b. -/
def unlocked (j : Place Γ) (party : Place Γ → ℕ) (b : ℕ) (vw : Bytes) (replies : List Bytes) : P (Common.Vec 5 Fq) := do
  need (replies.length = Γ.row.T) .Malformed
  let r ← (List.finRange Γ.row.T).mapM fun p => within replies[p.val]! do
    let keys ← many (Γ.row.f + 1) element'
    let z ← if Γ.Active b p then do
        let v ← orElse .Malformed (getBits (.replicate 1280 23) (← take 3680))
        need (∀ x ∈ v, x < Common.q) .Malformed
        pure fun i : Fin (5 * 256) => (v[i.val]! : Fq)
      else pure 0
    pure (keys, z)
  pure ((r.map (·.2)).sum - ∑ a : Slot Γ with Keeps a, vector (lockOf vw (party (Γ.seat j b a)) (r.map (·.1[a.val]!)).sum) 0)
def polys {n : ℕ} {α : Type} (z : Common.Vec n α) : Vector (Vector α 256) n := .ofFn fun j => .ofFn fun i => z (finProdFinEquiv (j, i))
/-- The group holds the matrix A and t1 of its public key, and the public vector u. -/
structure Verifies (g : key.Group) (A : Vector (Vector Rq 5) 6) (u : Common.Vec 5 Fq) : Prop where
  format : g.public.format = params.FORMAT
  pk : g.public.pk.length = ml65.pkLen
  matrix : Mldsa.IsMatrix g.public.a A
  t1 : Mldsa.AllRed g.public.t1.val 6 ∧ Mldsa.vi g.public.t1.val 6 = (Fips204.pkDecode ml65 (bytes g.public.pk.val)).2
  fraction : g.fraction.length = 5 ∧ Mldsa.AllRed g.fraction.val 5 ∧ flat g.fraction.val = u
/-- answered refuses without a call. Else, on any replies, it refuses them or assembles on the offset, plus the responses less the
locks, less c u. If A is the matrix of the key, the hash is that of some mu and w1, and the challenge has its full
weight, FIPS 204 accepts each signature that it gives. No clause says that honest replies give one, and answered does not read mu. -/
def Combines : Prop := Words64 → ∀ (Γ : Family) (j : Place Γ) party (co : coordinator.Coordinator) (s : coordinator.Session) A u
    (x : Slice (alloc.vec.Vec U8)), let g := co.group.val; let pk := bytes g.public.pk.val
  OnRow g.d Γ.row → Verifies g A u → nats co.set.val = ofFn party →
  (s.call = none → coordinator.Coordinator.answered co s x = .ok (.Err .Refused)) ∧
  ∀ pick call (o : ZMod 512 × Fin 8), s.call = some (pick, call) → pick.first = none → pick.w1.length = 6 →
    (pick.offset.1.val, pick.offset.2.val) = (o.1.val, o.2.val) → let ct := (bytes pick.c_tilde.val).take 48
    let c := Common.sampleInBall (shake ct)
    Runs (coordinator.Coordinator.answered co s x) (unlocked j party s.block.b.val (bytes s.view.val) (owned x.val) []).run (Res fun a y =>
      a.map Glaze.text = Mldsa.assembleOn ml65 A (.ofFn c) pk ct (polys (Common.modq (offsetVec o) + y.1 - Common.scale c u))
        (Mldsa.vi pick.w1.val 6) ∧
      ∀ σ ∈ a, ∀ mu, A ∈ Fips204.expandA ml65 real used (Fips204.pkDecode ml65 pk).1 →
        ct = real.h (mu ++ Fips204.w1Encode ml65 (Mldsa.vi pick.w1.val 6)) 48 →
        ∑ k, c k ^ 2 = 49 → Fips204.verifyMu ml65 real used pk mu (Glaze.text σ) = some true)

end Refine.Pingo
