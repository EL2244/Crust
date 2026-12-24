import Refine.Rime.Statement.Bound
/-! # The bounds on forgery, at the verifier of FIPS 204

The games of Statement/Game judge a forgery by the model's verifier. Here Verify of FIPS 204 (Algorithm 3) judges it, on the
bytes of the group's public key, the context, the message and the signature, with any bounds on its loops that let SampleInBall read at
most 256 bytes and RejNTTPoly take at most 448 turns. The least bounds of Appendix C and the bounds of the crate mldsa are such
bounds. A Verify that passes a bound returns no verdict, and this is no win. A Verify that reads on with no bound is outside the claim.
All other parts of the game, and its limits, are those of Statement/Game and Statement/Bound. Bound sessions are outside. -/
noncomputable section
namespace Rime.Tie.Standard
variable [Form]
open Classical MeasureTheory Finset Aeneas Rust
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-- The win. Check accepts the recovery data for the named description, Verify accepts the signature under the key of these
data, and the run kept the counts. For the weak win no honest party bound a session on the context and message under this group.
For the released win the challenge input of the signature is the pick of no released attempt, or the model's verifier finds no such input. -/
def Forged (b : Fips204.Bound) (O : Oracles φ κ) (k : Model.Counts) (least : Prop) (weak : Bool)
    (f : Model.Output ρ (φ.world κ)) (s : Model.State ρ (φ.world κ)) : Prop :=
  ∃ p ∈ s.description, ∃ g ∈ run O () (check p f.recoveryData),
    Fips204.verify Fips204.ml65 (xof O) b g.pk.encode f.msg f.sig f.ctx = some (some true) ∧
    (if weak then ∀ j S con, (j, .bind S con (format f.ctx f.msg)) ∉ under (G := G φ κ) s.log g.gid
      else ∀ y ∈ value (oracle O) () (pointOf hf g.pk (format f.ctx f.msg) f.sig), ¬ Model.Released (under (G := G φ κ) s.log g.gid) y) ∧
    Model.Within k least s
variable (b : Fips204.Bound) (code : Tables φ κ → rime.Ext) (k : Model.Counts) (least : Prop) (weak : Bool)
  (A : Player φ κ (Model.Output ρ (φ.world κ)))
/-- The chance of a win on the tables g. As in Statement/Game, a crash of the code counts as a win. -/
def wins (g : Tables φ κ) : ENNReal := ((unif (Fin ρ.n → Key)).bind fun seed =>
  (returned (identities (κ := κ) (X := code g) seed)).elim (.pure true) fun vk => if ∃ j ∉ κ.C, vk j = none then .pure false else
    (lawWith (host code g) (A vk) ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩).map
      fun z => z.2.crashed || decide (Forged b g.oracles k least weak z.1 z.2.judged)) true
/-- Its mean from above, over tables that are drawn whole. -/
def chance : ℝ := (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins b code k least weak A ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure).toReal

/-- A forgery at Verify is no more likely than a forgery in the game of Statement/Game, so each bound of Statement/Bound holds for it. -/
def Below : Prop := ∀ b : Fips204.Bound, b.ball ≤ 256 → b.ntt ≤ 448 → ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) code k least weak A,
  chance (φ := φ) (κ := κ) b code k least weak A ≤ forges code k least weak A
/-- The win is no narrower than the model's. Each win of the model's judge is a win at Verify, if ExpandA and SampleInBall end within the bounds. -/
def Pinned : Prop := ∀ b : Fips204.Bound, b.ball ≤ 256 → b.ntt ≤ 448 → ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ) k least weak f s,
  value (oracle O) () (Model.final k least weak (f, 0) s) = true →
  (Fips204.expandA Fips204.ml65 (xof O) b f.recoveryData.publicValues.rho.bytes).isSome →
  (Fips204.sampleInBall Fips204.ml65 (xof O) b (Fips204.sigDecode Fips204.ml65 f.sig).1).isSome → Forged b O k least weak f s
/-- The hedged bounds with numbers, written out. The other bounds follow from Below in the same way. -/
def Bounded : Prop := ∀ b : Fips204.Bound, b.ball ≤ 256 → b.ntt ≤ 448 → EachGame fun φ ρ κ code U i k weak => Capped (φ.world κ) →
  ∀ A qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM → let ε := unit ρ qH (2 * qM)
    ∀ δ d, GivesUp (φ.world κ) δ →
      chance b code k True weak A ≤ ∑ h ∈ univ \ κ.C, partyTerms (W := Model.counting (φ.world κ) h) weak U i
        (inner (w := wire φ κ) h (toModel A)) ε
        (identityTerms (W := Model.counting (φ.world κ) h) δ d (inner (w := wire φ κ) h (toModel A)) ε (2 * qM)) ∧
      chance b code k False weak A ≤ partyTerms weak U i (direct (w := wire φ κ) (toModel A)) ε
        (identityTerms δ d (direct (w := wire φ κ) (toModel A)) ε (2 * qM))
omit [Form] in
/-- The claim, with the two named bounds on loops among those that it serves. -/
def Claim : Prop := (∀ [Form], Form.bound = false → Below ∧ Pinned ∧ Bounded) ∧
  ∀ b ∈ [Fips204.Bound.least, Refine.Mldsa.used], b.ball ≤ 256 ∧ b.ntt ≤ 448
end Rime.Tie.Standard
