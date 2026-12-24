import Refine.NilasRoot.Witness.Control
import Refine.Nilas.Witness.HostSigns
/-!
# An honest run under a root reaches a credential and a signature

The coordinator of `Refine.Nilas.Code.session` makes a key and a signature by the moves of the game under a root. It hands the
certificate to an approver of the crate, the root signs the plain string, and the coordinator outputs the credential with the
signature. The root is an ideal signer as in `Witness/Control.lean`, against which no forger wins, and the outside calls are FIPS 204.
As in `Refine.Nilas.Code.HostSigns`, the part on fixed tables carries the claim. The root's secret is the element 1, so the plain verifier's test of
the root's signature shows little here. The pass of the approver, both answers and the group's signature are forced.
-/
noncomputable section
namespace Refine.NilasRoot.Code
open Aeneas Aeneas.Std Common Rust nilas nilas_root MeasureTheory Refine.Nilas Refine.Nilas.Code
open _root_.NilasRoot (certContext)

/-- The root's matrix holds only 16384, and its key is the first column, so that the secret is the element 1. -/
def rootAt : Rho × Mat := (0, fun _ _ _ => 16384)
def rootKey : PK := .of rootAt (ShortLived.column rootAt.2)
/-- The signature with the nonce 0, as a program and for a fixed hash function. -/
def unitSig {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (m : Bytes) : M Sig := do
  let ct := take 48 (← hash ((← digest hash rootKey m) ++ w1Encode 0))
  pure ⟨ct, modq (scale (sampleInBall (← hash ct)) (Nilas.unit 0)), fun _ => false⟩
def unitAt (H : Bytes → Out) (m : Bytes) : Sig := let ct := take 48 (H (ShortLived.Witness.muAt H rootKey m ++ w1Encode 0))
  ⟨ct, modq (scale (sampleInBall (H ct)) (Nilas.unit 0)), fun _ => false⟩
/-- One signer under this key, which notes the messages that it signs. Its test asks for a noted message. -/
abbrev keyed : _root_.NilasRoot.Root (_root_.NilasRoot.sharedH.sum none₀) := { signer True with
  host m s := (some ·, m :: s) <$> unitSig (fun y => call (R := (_root_.NilasRoot.sharedH.sum none₀).V) (.inl y)) m
  valid _ m σ s := (· ∧ m ∈ s) <$> accepts (fun y => call (R := (_root_.NilasRoot.sharedH.sum none₀).V) (.inl y)) 55 rootKey m σ }
theorem valid_at {Y : Setting} (t : Tables Y none₀) (k : PK) (m σ) (P : Prop → Prop) :
    Common.fixed t (ofRoot (P <$> accepts (fun y => call (R := (_root_.NilasRoot.sharedH.sum none₀).V) (.inl y)) 55 k m σ)) =
      (Common.fixed t.nilas (accepts Nilas.hashH 55 k m σ)).map P := (fixed_ofRoot t _).trans (Hop.fixed_map ..)
theorem keyed_valid (x m σ) (s : List Bytes) : keyed.valid x m σ s =
    (· ∧ m ∈ s) <$> accepts (fun y => call (R := (_root_.NilasRoot.sharedH.sum none₀).V) (.inl y)) 55 rootKey m σ := rfl
theorem plain_valid {Y : Setting} (t : Tables Y none₀) (x m σ) (s : List Bytes) : Common.fixed t (ofRoot (keyed.valid x m σ s)) =
    (Common.fixed t.nilas (accepts Nilas.hashH 55 rootKey m σ)).map (· ∧ m ∈ s) :=
  (congrArg (fun p => Common.fixed t (ofRoot p)) (keyed_valid x m σ s)).trans (valid_at t rootKey m σ _)
/-- Verifiers hold the root's key, and each approver holds each list and policy, for the plain format. -/
def plainFace (Y : Setting) : Face Y keyed := ⟨Unit, id, fun _ _ σ => σ, fun _ _ _ => rootKey, fun _ _ m s => m ∈ s,
  fun _ _ _ _ => True, False, fun _ _ _ => False, plain_valid,
  fun _ _ _ w _ _ => ⟨(), w, rfl, rfl⟩⟩
/-- The plain string for the list's hash `h` and the key vector `t`. -/
def plainString (h : Dig) (a : Rho × Mat) (t : Vec 6 Fq) : Bytes :=
  List.ofFn h ++ (PK.of a t).encode ++ (terms Nilas.Witness.plainTerms).bytes
/-- The request to the approver, and the output with the credential. -/
def approval (Y : Setting) (i : Input keyed) (d : Ends) : Prog (Move Y keyed) Move.Reply (Output Unit) := do
  let o := output Y i.2 d
  let h ← call (R := Move.Reply) (Move.leaf (.point (.list ⟨2, 2, 0, i.2.2⟩)))
  let u := plainString h i.2.1 d.1
  let r ← call (R := Move.Reply) (Move.approve (Nilas.formatted certContext u) o.list anyTerms o.cert 0#u64 none)
  pure ⟨(), slice (u ++ Fips204.encodeSig (r.join.getD ⟨[], 0, 0⟩)), none, 0#u64, slice [], slice [], o.sigs, o.list, o.cert⟩
def certified (Y : Setting) (i : Input keyed) : Prog (Move Y keyed) Move.Reply (Ends × Output Unit) := do
  let d ← (session Y i.2).via fun x => call (R := Move.Reply) (Move.leaf x)
  (d, ·) <$> approval Y i d
/-- All calls returned, the approver passed one request, each party approved and answered once, the plain verifier takes the output under the root's
key, and it is no win. -/
def Certified {Y : Setting} (C : Outside Y) (t : Tables Y none₀) (a : Rho × Mat) (o : Output Unit) (s : State keyed) : Prop :=
  s.leaf.broke = false ∧ s.passes.length = 1 ∧ s.leaf.log.map (·.1) = [1, 0] ∧ Answered s.leaf ∧
  (∃ u, verdict (C.X (C.O t.nilas rootAt)) (C.X (C.O t.nilas a)) (slice rootKey.encode) o = some (some u)) ∧
  ¬ wins (plainFace Y) C t a o s
/-- The game under the root with two parties and this coordinator, judged by `Certified` and `Live`. -/
def certifying {Y : Setting} (C : Outside Y) (t : Tables Y none₀) : Both Y none₀ Prop := do
  let r ← ofRoot keyed.first
  let a ← sample (unif (Rho × Mat))
  let coins ← each 2 fun _ => do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting)
  match (List.ofFn coins).mapM (@enrol (C.X (C.O t.nilas a)) Y.ids) with
  | none => pure False
  | some ps => do
    let i := (r.1, a, ps.map Party.key)
    let x ← (certified Y i).serve (host (plainFace Y) C (C.O t.nilas a) i) ⟨⟨ps, [], fun _ => none, 0, [], false, []⟩, r.2, []⟩
    pure (Certified C t a x.1.2 x.2 ∧ Live x.1.1)
/-- **On fixed tables each calm path is certified**, if the group's key is not the root's and SampleInBall also ends for the root's signature. -/
def OnTables {Y : Setting} {G : Stream} {Λ : Layout} (S : Stock Y G Λ) : Prop := ∀ (t : Tables Y none₀) a ps,
  Enrolled S.toOutside t.nilas a ps → let i := ((), a, ps.map Party.key)
  let run := Common.fixed t ((certified Y i).serve (host (plainFace Y) S.toOutside (S.O t.nilas a) i)
    ⟨⟨ps, [], fun _ => none, 0, [], false, []⟩, [], []⟩)
  (∀ r ∈ run.support, EachPath S t.nilas a ps r.1.1 r.2.leaf ((PK.of a r.1.1.1).encode ≠ rootKey.encode →
    BallEnds S t.nilas rootAt (unitAt (fun x => t.nilas (.h x))
      (Nilas.formatted certContext (plainString (t.nilas (.list ⟨2, 2, 0, i.2.2⟩)) a r.1.1.1))) → Certified S.toOutside t a r.1.2 r.2)) ∧
    Reached S t.nilas a ps ((·.2.leaf) '' run.support) ∧ CanBeCalm t.nilas a ps

/-- **An honest run under a root signs**, under the premises of `Refine.Nilas.Code.HostSigns`, for outside calls that have a tester, as
`StockFits` gives them: under fixed tables on each calm path that `OnTables` names, and with positive chance under a group key that is not 0. -/
def RootSigns : Prop := (∀ B, keyed.forge B = 0) ∧ ∀ row K s G Λ, let Y : Setting := ⟨2, row, K, s⟩
  Y.Ok → s ≠ .MlDsa44 → K.Standard G Λ (Mldsa.par s) → ∀ S : Stock Y G Λ, Nonempty (Tester S.toOutside) →
    OnTables S ∧ (Expands G (Mldsa.par s) →
    letI : ∀ z : Nilas.Point Bytes row.b ⊕ none₀.Z, MeasurableSpace (Two Nilas.Point.Ans none₀.V z) := fun _ => ⊤
    0 < ∫⁻ t, Common.fixed t (certifying S.toOutside t) True ∂Measure.infinitePi fun z => (laws (Y := Y) z).toMeasure)
end Refine.NilasRoot.Code
