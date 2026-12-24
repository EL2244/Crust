import Graupel.Outside.Statement.Lift
import Graupel.Statement.Release.Corollaries
/-! # Outside evaluators for Graupel: lifting and unforgeability

The claims are for Graupel with a dealer, static corruption and classical
calls of random oracles, in both forms and with any mix of light signers and signers that evaluate. Lifting passes to Graupel's own game at a loss ε, the chance that untrue bytes pass.
TrueBytes, with Signatures, Tags and TagCalls in Vouchers, bounds ε. WithSignatures and WithTags bound the chance of a forgery.

What the model takes as given.
* One build of the evaluation, faultless evaluators, at most 128 of them outside the committee, and the whole table in each
  signer's record. Signer and Game list the other limits of the model.
* Labels and layouts with one reading, the two labels of G apart from all other oracles, and signatures whose hash is apart
  from the oracle H (see Signing).
* The limits of Graupel's game and bounds (Graupel/Statement/Game and Claim). A command to reshare, which the parties
  refuse, can make the key count as lost here too.

What the claims do not say.
* Progress. The counts need not fit the lists, so a form under which no voucher ever passes meets all premises, and no rate
  of signing follows. Witness/GameSpec has such a form, an honest run, and a control without (V).
* The generic signer, proofs on bytes, quantum calls and adaptive corruption.
* A finer count of calls. Graupel's bounds count the adversary's calls and its messages M, and bound the honest
  parties' calls by M. So the work of B shows as 9,000 M + 20 Qe more calls. No premise caps the requests Qe. Operators must keep the strings that one
  evaluator signs under 2 ^ 64.
* Time. B runs load and up to eight evaluations of a block for each request, and each
  reduction below it does so too. toCollision, as
  written, also evaluates a batch anew for each line of took (up to 64 blocks for a message of P3 and 448 for one of R2 or R3,
  2 ^ 71.1 at the caps) and tests all pairs of inputs. A cache by batch and a sort by hash give the same result.

The base with a free name is Graupel's own game under the hash Form.named x, for a string x that B draws in a first stage with
no call of Graupel's oracles. Graupel's bounds hold for each hash, so they hold for each stage, and each term below is the mean
over the stage of a term of those bounds. A mean of chances or signed advantages (a collision, and the core with
each ending) is that of one program. A mean of absolute advantages (PRF, ring-LWE, circular security, generator or LWE, lock) is not: it
is read for programs with the stage written in as advice. The entry for the strands of Γ is not modelled. -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Function Common Common.Threshold
open Form (Count)

/-- The mean of f under p. -/
def average {α : Type} (p : PMF α) (f : α → ℝ) : ℝ := (mean p fun a => .ofReal (f a)).toReal
/-- The chance of a forgery in Graupel's game, at each count. -/
def forgeAt {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (B : Adversary F T N) : Count → ℝ
  | .opened => forge F T N .opened C B
  | .answered => forge F T N .answered C B
  | .released => Release.forge F T N C B
variable (Λ : Form) (D : Finset Member) (C : Finset Party) (A : Λ.Adversary D)
/-- The calls of the resource: requests to evaluators, and looks at the records. -/
def isRequest : Move (Λ.scheme D) → Bool | .ideal .. => true | _ => false
/-- A makes at most qH calls of the oracles, sends at most M commands and messages to signers, and makes at most Qe calls of the
resource. Qe counts repeats, looks and tests too. -/
def Bounded (qH M Qe : ℕ) : Prop := ∀ x, Law.Calls Move.isOracle (A x) qH ∧
  Law.Calls (fun m => !m.isOracle && !isRequest Λ D m) (A x) M ∧ Law.Calls (isRequest Λ D) (A x) Qe

/-- B wins in the base with at least the chance of A less the chance that untrue bytes pass. It makes at most
9,000 oracle calls and one move of the base for each message of A, and 20 oracle calls for each request. There is no premise
on the evaluation, the vouchers or the corrupt sets. -/
def Lifting : Prop := ∀ (Λ : Form) D C (A : Λ.Adversary D),
  (∀ count, Λ.forge D C count A ≤
    average Λ.stage (fun ω => forgeAt (Λ.named ω.1.1) Λ.T Λ.N C (Λ.lift D C ω A) count) + Λ.untrue D C A) ∧
  ∀ qH M Qe (ω : Λ.Stage), Bounded Λ D A qH M Qe →
    Graupel.Bounded (Λ.named ω.1.1) Λ.T Λ.N (Λ.lift D C ω A) (qH + 9000 * M + 20 * Qe) M

/-- Premise (V): fewer than n₁ members of E₁ are corrupt, or fewer than n₂ members of E₂. A corrupt holder is corrupt as an
evaluator too. This second part only hands the holder's record to the adversary, and no proof needs it. -/
def Premise : Prop := (#(Λ.lists.outside ∩ D) < Λ.lists.n₁ ∨ #(Λ.lists.inside ∩ D) < Λ.lists.n₂) ∧ ∀ i ∈ C, member i ∈ D
/-- From vouchers to true bytes. Under (V), for an evaluation that reads at most t1 of t, untrue bytes pass only with a collision or a false voucher. The forger of vouchers
calls G at most qH times, asks for vouchers at most Qe times, and makes at most n_E (2 ^ 64 + 2 ^ 68) tests. -/
def TrueBytes : Prop := ∀ (Λ : Form) D C (A : Λ.Adversary D),
  (Premise Λ D C → Λ.V.Blind → Λ.untrue D C A ≤ Λ.collision (Λ.toCollision D C A) + Λ.W.forged D C (Λ.toVouchers D C A)) ∧
  ∀ qH M Qe x, Bounded Λ D A qH M Qe → let X := Λ.toVouchers D C A x
    Law.Calls Vouchers.Use.isLabel X qH ∧ Law.Calls Vouchers.Use.isVouch X Qe ∧
    Law.Calls Vouchers.Use.isTest X (#Λ.lists.members * (2 ^ 64 + 2 ^ 68))
/-- The build of the specified hash, on the inputs B of single calls. The table is cut into pieces, their digests form a list, and the group key holds the hash
of this list. Each other input is one call. Graupel's inputs sharing and block, which Form.outer replaces, are never hashed here and take a spare label. -/
structure Build (V : Parts) (X B : Type) where
  (pieces : Published → List B) (list : List Digest → B) (key : Group X → Digest → B) (plain : Hashed V X → B)
  table : ∀ p p', pieces p = pieces p' → p.seed = p'.seed ∧ p.bodiesSk = p'.bodiesSk ∧ p.bodiesOk = p'.bodiesOk
  lists : Injective list
  keys : ∀ γ d γ' d', key γ d = key γ' d' → d = d' ∧ γ.pub.ρ = γ'.pub.ρ ∧ high γ.pub.t = high γ'.pub.t
  others : Injective plain
  label : ∀ y γ d, plain y ≠ key γ d
/-- The input of the last call of h for one value of the hash, and those of the calls before it. -/
def Build.calls {V : Parts} {X B : Type} (W : Build V X B) (h : B → Digest) : Hashed V X → B × List B
  | .group γ => let l := W.list ((W.pieces γ.pub).map h); (W.key γ (h l), l :: W.pieces γ.pub)
  | y => (W.plain y, [])
/-- For a hash of this build, the search wins only if two different inputs of single calls behind the pair that it returns have one value. No claim
writes out the bytes. -/
def OnCalls : Prop := ∀ (Λ : Form) D C (A : Λ.Adversary D) (B : Type) (W : Build Λ.V Λ.W.Entries B) (h : B → Digest),
  (∀ y, Λ.hash y = h (W.calls h y).1) → let all y := (W.calls h y).1 :: (W.calls h y).2
  Λ.collision (Λ.toCollision D C A) ≤ odds ((fun o => decide (∃ x ∈ o, ∃ b ∈ all x.1, ∃ b' ∈ all x.2, b ≠ b' ∧ h b = h b')) <$> Λ.toCollision D C A)

/-! ## Unforgeability -/
/-- The terms of Graupel's bound at each count, for the adversary B: the PRF, the machinery with x for the generator, and
the core with y for key-only forgery (Graupel/Statement/Corollaries and Release/Corollaries). -/
def terms (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) {E : Evaluator} (F : Primitives E) (T N : ℕ)
    (C : Finset Party) (B : Adversary F T N) : Count → ℝ × ℝ × ℝ :=
  let early (m : Moment) := (advPrf F T N C B m, staying F T N C B m + x ((telling F T N C m).run B ()),
    factor m * y ((forging F T N C m).run B))
  fun
  | .opened => early .opened
  | .answered => early .answered
  | .released => (Release.advPrf F T N C B, Release.advOpening F T N C B + Release.advCircular F T N C B +
      x ((Release.Solver.generator F T N C).run B ()) + Release.advLock F T N C B,
      2 ^ (1.21 : ℝ) * y ((Release.Solver.forger F T N C).run B))
/-- Graupel's bound, with each term read at B and averaged over its first stage. The collision is one of the form's hash. -/
def base (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (count : Count) (ε : ℝ) (qH M Qe : ℕ) : ℝ :=
  let F (ω : Λ.Stage) := Λ.named ω.1.1
  let t (ω : Λ.Stage) := terms x y (F ω) Λ.T Λ.N C (Λ.lift D C ω A) count
  bound (calls (qH + 9000 * M + 20 * Qe) M) ε
    (average Λ.stage (fun ω => (t ω).1) + average Λ.stage fun ω =>
      Λ.collision (Λ.trace ω.1.1 <$> (toCollision (F ω) Λ.T Λ.N C).run (Λ.lift D C ω A) ()))
    (average Λ.stage fun ω => (t ω).2.1) (average Λ.stage fun ω => (t ω).2.2)
/-- The endings for the core: key-only forgery itself, ML-DSA-65's MLWE and SelfTargetMSIS, or EUF-CMA of the stock signer. -/
def endings : Set (Ladder.KeyOnly .rom → ℝ) :=
  keyTerms ∪ {y | ∃ passes pre S, 814 ≤ passes ∧ passes ≤ 2 ^ 64 ∧ y = advStock passes pre S}
/-- The chance of a forgery is at most εV plus Graupel's bound, at each count and with each ending, under (V), for an evaluation
that reads at most t1 of t, and under the premises of Graupel's claims. -/
def Within (εV : ℕ → ℝ) : Prop := ∀ x ∈ generatorTerms, ∀ y ∈ endings, ∀ count (ε : ℝ) (qH M Qe : ℕ),
  Λ.T ≤ Λ.N → Λ.N ≤ 128 → #C < Λ.T → 0 ≤ ε → Λ.E.Correct ε → Premise Λ D C → Λ.V.Blind → Bounded Λ D A qH M Qe →
  Λ.forge D C count A ≤ εV qH + base Λ D C A x y count ε qH M Qe
/-- With signatures, εV is the chance of a collision plus one term on EUF-CMA for each honest evaluator. The keys of corrupt
evaluators are any function of the drawn keys. The circuit's bounds are bit patterns, so an injective encoding exists. -/
def WithSignatures : Prop := ∀ (V : Parts) (Γ : Signing) (encode : Vouched V → Bytes) listed (T N : ℕ) (lists : Lists) hash prf light D C,
  let Λ : Form := ⟨V, signed Γ lists.members encode listed, hash, prf, T, N, lists, light⟩
  Injective encode → (∀ pk, ∀ e ∉ D, listed pk e = pk e) → ∀ A : Λ.Adversary D,
  Within Λ D C A fun _ => Λ.collision (Λ.toCollision D C A) +
    ∑ e ∈ lists.members \ D, Γ.euf (toEuf Γ lists.members encode listed D C e (Λ.toVouchers D C A))
/-- With tags, for each member e and each party i ≠ e of the committee, εV is the chance of a collision, the advantage against
the PRF on these n_E N keys or fewer, qH 2 ^ (-256) and n_E 2 ^ (-187.9). -/
def WithTags : Prop := ∀ (V : Parts) (tag : Key → TagInput (Vouched V) → Key) (T N : ℕ) (lists : Lists),
  let pair (e : Member) (i : Party) := e ∈ lists.members ∧ i.val < N ∧ e ≠ member i
  ∀ hash prf light D C, let Λ : Form := ⟨V, tagged tag pair, hash, prf, T, N, lists, light⟩
  ∀ A : Λ.Adversary D, Within Λ D C A fun qH => Λ.collision (Λ.toCollision D C A) +
    advantage (tagPrf tag) (toTagPrf D C tag pair (Λ.toVouchers D C A)) + qH / 2 ^ 256 + #lists.members * 2 ^ (-187.9 : ℝ)
/-- At the ciphertexts that Graupel's party forms, the light signer's code for the shares is Graupel's. -/
def SameShares : Prop := ∀ (Λ : Form) p S rid view a (k : Kept Λ.E × Pick) v',
  shareValue p S view a k = Form.shareValueOn p S view a k.1.string (Λ.V.value p.table k.1.block.2.1 a.position k.2.2) ∧
  shareResponse p S rid view a (k, v') = Form.shareResponseOn p S rid view a (k, v')
    (Λ.V.value p.table k.1.block.2.1 a.position k.2.2) (Λ.V.reject p.table k.1.block.2.1 a.position (rangeOf v'))
end Graupel.Outside
