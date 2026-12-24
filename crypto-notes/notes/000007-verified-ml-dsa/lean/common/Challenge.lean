import Runs.PermCalls
import Complete.PermStmt
import Target.Final
import Leaky.View
import Target.ComplexDef
import Signer.AloneDef
import Signer.TablesDef
import Target.PermStmt
import Target.DirectStmt
import Lang.OverDef
import Signer.Decided
import OnBinary.Work
/-! The results, for the parameter set of the folder that is built with this one. signer code i is the binary for x86-64 (i = false) or
AArch64 (i = true), with the entry points named by code. Pins.lean fixes what the definitions mean. -/
namespace MlDsa.Claim
open Skel Skel.Q Skel.QL Lang Processor Signer Classical
open OnProgram (entry entries)
open Problems (bytesOf)

/-! ### Unforgeability of the binaries. X stands for the calls: it gives the events of each call that ends. -/
/-- Weak and strong unforgeability for many keys, against classical adversaries. -/
def unforgeable : Prop := ∀ X, Plays (signer entry) entry X →
  Secure X (unfit (signer entry) entry) (reduceM entry (binShows entry))
/-- The same against adversaries that call the hash functions in superposition, with rational amplitudes. -/
def unforgeableQ : Prop := ∀ X, Plays (signer entry) entry X →
  SecureQ X (unfit (signer entry) entry) (reduceMQ entry (binShows entry))
/-- The bounds of unforgeableQ and leakyQ for complex amplitudes, with the reductions run on the adversary itself, and the step to one
oracle for the solvers that they give, which doubles the number of calls in superposition. -/
def unforgeableC : Prop := (∀ X, Plays (signer entry) entry X →
    SecureC X (unfit (signer entry) entry) (Real.reduceM entry (binShows entry))) ∧
  SecureC (fun _ : Unit => Leaky.exec) (fun _ _ => 0) Real.reduceLeaky ∧
  Target.Real.Tight Params.factor (Target.Real.reduce (Target.small Target.known)) ∧
  ∀ (B : RRed) s, (∀ sb M t, (B.solve sb M t).Budget (fun _ => 0) 1 s) →
    ∀ A, (Target.Real.reduce (Target.small Target.known) B A).Budget (fun _ => 0) 1 (2 * s)
/-- In the same game, for classical adversaries: keys are made and replies are signatures that Fips.verify accepts, except with small chance.
On μ the failures are an empty reply, and one that does not verify for the message that the adversary names. -/
def answers : Prop := ∀ X, Plays (signer entry) entry X → Answers X (unfit (signer entry) entry)

/-! ### SelfTargetMSIS with one oracle -/
/-- The bounds of unforgeable and unforgeableQ from this form. -/
def oneOracle : Prop := ∀ X, Plays (signer entry) entry X →
  Std.Secure (Target.reduce (Target.small Target.known)) Params.factor X (unfit (signer entry) entry) (reduceM entry (binShows entry))
/-- The quantum form. -/
def oneOracleQ : Prop := ∀ X, Plays (signer entry) entry X →
  Std.SecureQ (Target.reduceQ (Target.small Target.known)) Params.factor X (unfit (signer entry) entry) (reduceMQ entry (binShows entry))
section
open Target Problems Modular
/-- The step itself, for every solver of the form with two oracles. -/
def toOneOracle : Prop :=
  (∀ B q, (∀ sb M t, (B sb M t).Budget (fun _ => 1) q) → let C := Target.reduce (small known) B
    succSTM B ≤ Params.factor * Target.succ zeta C + loss q ∧ ∀ A, (C A).Budget (fun _ => 1) (q + 1)) ∧
  ∀ (B : Quant.QRed) q, (∀ sb M t, (B.solve sb M t).Budget (fun _ => 1) 1 q) → let C := Target.reduceQ (small known) B
    succSTM B.den.solve ≤ Params.factor * Target.succ zeta C.den + lossQ q ∧ ∀ A, (C.run A).Budget (fun _ => 1) 1 (2 * q + 1)
/-- For classical solvers that ask H q times and read r entries of the table of SampleInBall there is a step without a factor. -/
def toOneOracleDirect : Prop := ∀ (B : Reader) q r, (∀ sb M t, (Reads.fix sb (B M t)).Budget (fun _ => 1) q) →
  (∀ M t, (B M t).Budget Reads.isRead r) → (∀ A, (direct B A).Budget (fun _ => 1) (q + 2)) ∧
  succSTM (fun sb M t => Reads.fix sb (B M t)) ≤ Target.succ zeta (direct B) + (loss q + (q + 1) * (q + r + 1) / FinSum.card Quant.Cnt.Key)
/-- So the classical bounds hold with this term, for the binaries and for the signer that shows rejected attempts. -/
def oneOracleDirect : Prop := let K := Lazy.machine entry (binShows entry)
  (∀ X, Plays (signer entry) entry X → Std.Direct X (unfit (signer entry) entry) (Lazy.red K) (Lazy.reader K)) ∧
  Std.Direct (fun _ : Unit => Leaky.exec) (fun _ _ => 0) (Lazy.red Lazy.leaky) (Lazy.reader Lazy.leaky)
end

/-! ### The sponge code of the binaries over a random permutation π -/
section
open Sponge OnBinary
/-- The bound; T lets the first state and the leftovers of each call depend on π. The run over π is the run with the sponge over π as
oracles, and the run with the code for Keccak-f is the run over Keccak-f, with named leakage in the place of each call. -/
def overPermutation : Prop :=
  (∀ T : _ → Shell Entry → Shell Entry, (∀ π i H, H.Ok (signer entry i) entry → (T π H).Ok (signer entry i) entry ∧ (T π H).place = H.place) →
    SecureP (fun π x => resultsOn (signer entry) entry place π (x.1, T π x.2)) (unfit (signer entry) entry) Params.permCalls
      (reduceP binSponge idle entry (binShows entry))) ∧ ∀ i, let V := fun _ : Unit => PCode.verify
    Ends.Sponged (place i) (signer entry i) entry (binSponge i) ∧ Ends.Permutes (place i) (signer entry i) entry (binKeccak i) ∧
    Ends.Sponged (place i) (signer V i) V (binSponge i) ∧ Ends.Permutes (place i) (signer V i) V (binKeccak i)
/-- The bound from SelfTargetMSIS with one oracle. -/
def oneOracleP : Prop := ∀ T : _ → Shell Entry → Shell Entry,
  (∀ π i H, H.Ok (signer entry i) entry → (T π H).Ok (signer entry i) entry ∧ (T π H).place = H.place) →
  Std.SecureP (Target.reduce (Target.small Target.known)) Params.factor (fun π x => resultsOn (signer entry) entry place π (x.1, T π x.2))
    (unfit (signer entry) entry) Params.permCalls (reduceP binSponge idle entry (binShows entry))
/-- In the same game, keys and signatures are made, except with small chance. A signer that never signs fails this. -/
def permutationAnswers : Prop := AnswersP (resultsOn (signer entry) entry place) (unfit (signer entry) entry) Params.permCalls ∧
  ¬ AnswersP (fun _ (_ : Unit) e _ => .ret [.reply (if e = .keygen then [1] else []) []]) (fun _ _ => 0) Params.permCalls
end

/-! ### Single calls of the binaries, with their own code for Keccak -/
/-- The reveals of the specification, then the reply that f gives. -/
noncomputable def told (e : Entry) (ins : List Bytes) (f : Orc (Bytes × Bytes)) : Orc Signer.Events := do
  let l ← Spec.exec e ins
  let r ← f
  pure (l.filter (· matches .reveal _) ++ [.reply r.1 r.2])
/-- Each call ends, with the reveals of the specification and the reply of FIPS 204, or an empty reply at a bound on a loop. -/
def keygen : Prop := ∀ i ξ, let ins := [[], [], [], ξ]
  Fit .keygen ins → Ends.Computes (signer entry i) entry .keygen ins (told .keygen ins ((Fips.keyGen ξ).map (·.getD ([], []))))
/-- The same for signing. -/
def sign : Prop := ∀ i quick ext M sk rnd, let ins := [[], M, sk, rnd]
  Fit (.sign quick ext) ins → Ends.Computes (signer entry i) entry (.sign quick ext) ins (told (.sign quick ext) ins
    ((if ext then if M.length = 64 then Fips.signMu sk M rnd else pure none else Fips.sign sk M rnd).map fun r => (r.getD [], [])))
/-- A private key of another length gets the empty reply, and nothing is revealed. -/
def refuses : Prop := ∀ i quick ext M sk rnd, sk.length ≠ Params.skBytes ∧ rnd.length = 32 →
  Ends.Computes (signer entry i) entry (.sign quick ext) [[], M, sk, rnd] (pure [.reply [] []])
/-- The verifier reveals σ, if the lengths fit, and replies 1 just if Verify_internal accepts. -/
def verify : Prop := ∀ i pk M σ, IsBytes pk ∧ IsBytes M ∧ IsBytes σ →
  Ends.Computes (signer (fun _ : Unit => PCode.verify) i) (fun _ => PCode.verify) () [pk, M, σ, []]
    ((Fips.verify pk M σ).map fun r => (if Params.readable pk M σ then [.reveal σ] else []) ++ [.reply [if r = some true then 1 else 0] []])
/-- Events as in the program, the code of the hash functions in the place of the oracles, zeroization, and layouts. -/
def carried : Prop := ∀ i, Ends.Carries (signer entry i) entry (binShows entry i) (binHashes i) ∧
  Ends.Carries (signer (fun _ : Unit => PCode.verify) i) (fun _ => PCode.verify) (binShows (fun _ => PCode.verify) i) (binHashes i)
/-- The leakage is computed from public data. -/
def simulated : Prop := ∀ i, ∀ p ∈ entries,
  Ends.Simulated (signer (fun _ : Unit => p) i) (fun _ => p) (binShows (fun _ => p) i) (binHashes i)
/-- Two calls at one place on one message, for which the specification has the same first k reveals and replies, show the same up to
the next one: under every oracle, over every π with the code of the sponge, and under SHAKE with all code. For the premise see alike. -/
def constantTime : Prop := ∀ i O e P M sk sk' r r' junk junk' s s' l l' k,
  let ins := [[], M, sk, r]
  let ins' := [[], M, sk', r']
  let c := (signer entry i).call entry e P ins junk
  let c' := (signer entry i).call entry e P ins' junk'
  let Same (R R' : Lang.Events → Prop) := ∃ u u', R u ∧ R' u' ∧ Ends.before k (u.map outside) = Ends.before k (u'.map outside)
  Fit e ins → Fit e ins' → (c true).Ready s ins → (c' true).Ready s' ins' → Gives O (Spec.exec e ins) l → Gives O (Spec.exec e ins') l' →
  (l.map outside).take k = (l'.map outside).take k → Same ((c true).Runs O s) ((c' true).Runs O s') ∧
    (∀ π, O = Sponge.sponge π → Same ((c true).RunsOn (OnBinary.place i) π s) ((c' true).RunsOn (OnBinary.place i) π s')) ∧
    (O = keccakOracle → Same ((c false).Runs O s) ((c' false).Runs O s'))

/-! ### The program, the algorithms, and the generated C -/
/-- Under every oracle the program has the reveals and the reply of the specification. -/
def refines : Prop := ∀ O e ins, Fit e ins → Gives O (Spec.exec e ins) (marks O (entry e) ins)
/-- Under every oracle the program reveals as the specification and replies as the transcription of FIPS 204. A private key of another
length gets the empty reply. -/
def replies : Prop := ∀ O,
  (∀ ξ, let ins := [[], [], [], ξ]
    Fit .keygen ins → Gives O (told .keygen ins ((Fips.keyGen ξ).map (·.getD ([], [])))) (marks O PCode.keygen ins)) ∧
  (∀ quick ext M sk rnd, let (e, ins) := (Entry.sign quick ext, [[], M, sk, rnd])
    (Fit e ins → Gives O (told e ins ((if ext then if M.length = 64 then Fips.signMu sk M rnd else pure none else Fips.sign sk M rnd).map
      fun r => (r.getD [], []))) (marks O (entry e) ins)) ∧
    (sk.length ≠ Params.skBytes ∧ rnd.length = 32 → marks O (entry e) ins = [.reply [] []])) ∧
  ∀ pk M σ, IsBytes pk ∧ IsBytes M ∧ IsBytes σ → Gives O ((Fips.verify pk M σ).map fun r =>
    (if Params.readable pk M σ then [.reveal σ] else []) ++ [.reply [if r = some true then 1 else 0] []]) (marks O PCode.verify [pk, M, σ, []])
/-- A signature under a generated key verifies. -/
def correct : Prop := ∀ O ξ pk sk M rnd σ, Gives O (Fips.keyGen ξ) (some (pk, sk)) → Gives O (Fips.sign sk M rnd) (some σ) →
  Gives O (Fips.verify pk M σ) (some true)
/-- Over random oracles a key and a signature that verifies are made, except with small chance, for M' and rnd chosen from both keys. -/
def complete : Prop := Complete
/-- The trees of the C have the events of the specification. -/
def printed : Prop := ∀ O e ins, Fit e ins → (∀ b ∈ ins, b.length < 2 ^ 64) →
  Gives keccakOracle (Spec.exec e ins) (C.events O (entry e).link ins)
/-- They give the empty reply for a private key of another length. -/
def printedRefuses : Prop := ∀ O quick ext M sk rnd, let (p, ins) := ((entry (.sign quick ext)).link, [[], M, sk, rnd])
  sk.length ≠ Params.skBytes ∧ rnd.length = 32 → (∀ b ∈ [M, sk, rnd], b.length < 2 ^ 64 ∧ IsBytes b) →
  C.events O p ins = [.reply [] []]
/-- The same for the verifier. -/
def printedVerify : Prop := ∀ O pk M σ, IsBytes pk ∧ IsBytes M ∧ IsBytes σ → pk.length < 2 ^ 64 ∧ M.length < 2 ^ 64 ∧ σ.length < 2 ^ 64 →
  let f := (Fips.verify pk M σ).map fun r => (if Params.readable pk M σ then [.reveal σ] else []) ++ [.reply [if r = some true then 1 else 0] []]
  Gives keccakOracle f (C.events O PCode.verify.link [pk, M, σ, []])
/-- In over, an oracle overwrites the output of each hash function after its code. Under Keccak it shows the same as the printed tree.
Under every oracle, two calls on one message, for which the specification has the same first k reveals and replies, show the same up to
the next one. -/
def printedTime : Prop :=
  (∀ e ins, Fit e ins → (∀ b ∈ ins, b.length < 2 ^ 64) → C.timed keccakOracle (entry e).link ins = C.timed keccakOracle (entry e).over ins) ∧
  ∀ O e M sk sk' r r' l l' k, let (p, ins, ins') := ((entry e).over, [[], M, sk, r], [[], M, sk', r'])
    Fit e ins → Fit e ins' → M.length < 2 ^ 64 → Gives O (Spec.exec e ins) l → Gives O (Spec.exec e ins') l' →
    (l.map outside).take k = (l'.map outside).take k →
    C.events O p ins = l ∧ Ends.before k ((C.timed O p ins).map outside) = Ends.before k ((C.timed O p ins').map outside)

/-! ### One attempt against its simulation -/
/-- The bound on the distance for the matrix A. -/
noncomputable def Δ (A : Rejected.Mat Params.k Params.l) : ℝ := Rejected.Delta (2 * Params.γ₂ / 3) (2 * Params.γ₁ / 3) (Rejected.flat A)
/-- The mean over all matrices is small; the value at the zero matrix is not. -/
def meanDelta : Prop := Rejected.avg Finset.univ Δ ≤ 1 / 2 ^ Params.mean ∧ 1 ≤ Δ fun _ _ _ => 0
/-- Each χ ≥ 2 Δ(A) bounds the distance of the views and the chance of each w1, both laws have mass 1, such a χ has a small mean,
and a hidden z is rarely guessed from the view. -/
def rejected : Prop := (∀ A (χ : Rat), 2 * Δ (Lat.rejA A) ≤ χ → ∀ chal r y,
    (∀ s, Problems.Short s → (∃ n : Nat, n ≤ Params.τ ∧ Sig.IsChallenge n (chal y)) →
      Close χ (maskLaw.map fun m => realView A chal s r m y) ((simView A chal (Problems.tOf A s) r y).map (·.1))) ∧
    ∀ x, maskLaw.Pr (fun m => Spec.high (commitment A r m) = x) ≤ (1 + χ) / 2 ^ Params.entropy ∧
      ∀ t, (simView A chal t r y).Pr (·.1.w1 = x) ≤ (1 + χ) / 2 ^ Params.entropy) ∧
  (maskLaw.mass = 1 ∧ ∀ A chal t r y, (simView A chal t r y).mass = 1) ∧
  (∃ χ : Problems.Mat → Rat, (∀ A, 2 * Δ (Lat.rejA A) ≤ χ A) ∧ Problems.matLaw.E χ ≤ 4 / 2 ^ Params.mean) ∧
  ∀ A chal t r y (f : View → List Int), (simView A chal t r y).Pr (fun p => p.1.z = none ∧ f p.1 = p.2) ≤ 1 / 2 ^ 6000

/-! ### Signers that show rejected attempts -/
/-- Unforgeability of a signer that also shows t₀, and w₁ and the failing coefficients of each rejected attempt. -/
def leaky : Prop := Secure (fun _ : Unit => Leaky.exec) (fun _ _ => 0) Leaky.reduce
/-- The quantum form. -/
def leakyQ : Prop := SecureQ (fun _ : Unit => Leaky.exec) (fun _ _ => 0) Leaky.reduceQ
/-- Both from SelfTargetMSIS with one oracle. -/
def leakyOneOracle : Prop :=
  Std.Secure (Target.reduce (Target.small Target.known)) Params.factor (fun _ : Unit => Leaky.exec) (fun _ _ => 0) Leaky.reduce
/-- The quantum form. -/
def leakyOneOracleQ : Prop :=
  Std.SecureQ (Target.reduceQ (Target.small Target.known)) Params.factor (fun _ : Unit => Leaky.exec) (fun _ _ => 0) Leaky.reduceQ
/-- What this signer shows: t₀ before the reveals and the keys of key generation, and the view of each attempt that FIPS 204 makes. -/
def leakyShows : Prop := ∀ O,
  (∀ ξ, ∃ r l, Gives O (Fips.keyGen ξ) r ∧ Gives O (Spec.exec .keygen [[], [], [], ξ]) l ∧ reply l = r.getD ([], []) ∧
    Gives O (Leaky.exec .keygen [[], [], [], ξ]) (.reveal (View.low (r.getD ([], [])).2) :: l)) ∧
  ∀ quick ext M sk rnd, ∃ r v,
    Gives O (if ext = true then if M.length = 64 then Fips.signMu sk M rnd else pure none else Fips.sign sk M rnd) r ∧
    Gives O (View.sign ext M sk rnd) v ∧
    Gives O (Leaky.exec (.sign quick ext) [[], M, sk, rnd]) (v.flatten.map .reveal ++ [.reply (r.getD []) []])
/-- The reveals of both forms of the specification are computed from these events and ρ, with SampleInBall on each c~. -/
def leakyCovers : Prop := ∀ O quick ext M sk rnd l, Gives O (Leaky.exec (.sign quick ext) [[], M, sk, rnd]) l →
  ∃ u, Gives O (Spec.exec (.sign quick ext) [[], M, sk, rnd]) u ∧ Gives O (View.cover quick ext M (sk.take 32) (l.map outside)) u

/-! ### The work of the reductions -/
/-- Each reduction of unforgeable and leaky has the meaning of one run of the adversary through a wrapper that draws the entries of its
tables as it reads them, with at most as many reads and as many hash calls as the bound counts. -/
def lazyTables : Prop :=
  Lazy.Drawn (Lazy.machine entry (binShows entry)) (reduceM entry (binShows entry)) ∧ Lazy.Drawn Lazy.leaky Leaky.reduce
/-- So the classical bounds hold for these reductions. -/
def unforgeableLazy : Prop :=
  (∀ X, Plays (signer entry) entry X → Secure X (unfit (signer entry) entry) (Lazy.red (Lazy.machine entry (binShows entry)))) ∧
  Secure (fun _ : Unit => Leaky.exec) (fun _ _ => 0) (Lazy.red Lazy.leaky)
/-- The erased run in the reductions is the run with a clock. It does at most 2^39 units of work and 2^17 queries for a call. -/
def erasedCost : Prop := ∀ e, let p := opened (entry e)
  unclocked p.head p.body = exec' p.body ∧ Quick (2 ^ 39) p ∧ ∀ inp msg priv coins, (eraseEntry p inp msg priv coins).Asks (2 ^ 17)
/-- Each solver of unforgeableQ and leakyQ runs the adversary once under a classical wrapper and uses the tables of ExpandA and SampleInBall at
most as often as it may ask its oracle, c times. Tables from any law that agrees on 2c points at a time give the same advantage. -/
def onceQ : Prop := Once.Is (reduceMQ entry (binShows entry)) (Once.machine entry (binShows entry)) ∧ Once.Is Leaky.reduceQ Once.leaky
/-- The same solvers draw no table: tables and their own oracle are polynomials with 2 c coefficients over finite fields. The oracle has
one polynomial for each field, and answers a point in the least field that holds its number. Without coefficients nothing is drawn. -/
def sampledQ : Prop := Once.Sampled (reduceMQ entry (binShows entry)) (Once.machine entry (binShows entry)) ∧
  Once.Sampled Leaky.reduceQ Once.leaky ∧ ∃ T, ∀ g, (Once.polys 0 (Problems.unifT _)).E g = g T
/-- For adversaries whose registers hold an answer register (the usual ones, also with one more bit), the quantum
reductions have a form on usual registers that writes no entries over the oracle, and the solver of SelfTargetMSIS one with H alone. -/
def standardSolvers : Prop :=
  (∀ G (S : Split G) g,
    (∀ A, let B := reduceMQ entry (binShows entry) G A g
      Standard B (S.solvers B.dist B.solve B.short) ∧ Alone B.toQRed (S.solver B.solve)) ∧
    ∀ A, let B := Leaky.reduceQ G A g
      Standard B (S.solvers B.dist B.solve B.short) ∧ Alone B.toQRed (S.solver B.solve)) ∧
  (∀ (I W : Type) [FinSum.FinT I] [FinSum.FinT W] p (i : I) (w : W), Nonempty (Split (Quant.usual p i w))) ∧
  ∀ G, Split G → Nonempty (Split (double G))
end MlDsa.Claim
