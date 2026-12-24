import Refine.Rime.Statement.Bound
import Rime.Hedge.Statement
/-! # The bounds on forgery, for a host that hedges the salt

In the game of Statement/Game the host hands each Commit request to the signer as it came. Here it first calls Signer::hedged on
the request and 32 bytes x, as the specification asks, and hands the result to Commit. If the call refuses, the host drops the offer. The
adversary names x, so it may repeat or choose these bytes. Corruption is static and calls are classical. The host does not run unless_stuck, and the other
limits are those of Statement/Game and Statement/Bound. -/
noncomputable section
namespace Rime.Tie.Hedged
variable [Form]
open Classical Function MeasureTheory Finset Aeneas Aeneas.Std Rust rime Rime.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-- Each message comes with 32 bytes, which Commit alone reads. -/
abbrev Sent (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := (face φ κ).O ⊕ Call φ κ × Key
abbrev Heard (φ : Fns) {ρ : Row} (κ : Caps ρ.n) : Sent φ κ → Type := Two (face φ κ).Rep fun _ => Option Bytes
abbrev Player (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (α : Type) := Model.Keys ρ (φ.world κ) → Prog (Sent φ κ) (Heard φ κ) α
/-- One call, as in Statement/Game, with the hedge before Commit. -/
def serve (O : Oracles φ κ) [X : rime.Ext] (r : Key) (f : Seed) : Call φ κ × Key → State φ κ → Result (Option Bytes × State φ κ)
  | (.commit m b, x), s => (s.processes[m]?).elim (.ok (none, s)) fun (p, i, g) =>
      let k := s.kept m; (k.offered (handle b)).elim (.ok (none, s)) fun o => do
      let y ← stuck.Signer.hedged p o b (arr _ x)
      match y with
      | .Ok b' => Tie.serve O r f (.commit m b'.deref) s
      | .Err _ => .ok (none, s.note m { k with offered := update k.offered (handle b) none } g.gid i [])
  | (y, _), s => Tie.serve O r f y s
section
variable (code : Tables φ κ → rime.Ext) (k : Model.Counts) (least : Prop) (weak : Bool)
def host (g : Tables φ κ) : (y : Sent φ κ) → State φ κ → PMF (Heard φ κ y × State φ κ)
  | .inl o, s => (·, s) <$> Common.fixed g ((face φ κ).shown o)
  | .inr y, s => (fun τ : Key × Seed => (returned (serve (X := code g) g.oracles τ.1 τ.2 y s)).getD
      (none, { s with crashed := true })) <$> unif _
variable (A : Player φ κ (Model.Output ρ (φ.world κ)))
/-- The chance of a win on the tables g, and its mean from above. As in Statement/Game, a crash of the code counts as a win. -/
def wins (g : Tables φ κ) : ENNReal := ((unif (Fin ρ.n → Key)).bind fun seed =>
  (returned (identities (κ := κ) (X := code g) seed)).elim (.pure true) fun vk => if ∃ j ∉ κ.C, vk j = none then .pure false else
    (lawWith (host code g) (A vk) ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩).map
      fun z => z.2.crashed || value (oracle g.oracles) () (Model.final k least weak (z.1, 0) z.2.judged)) true
def chance : ℝ := (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins code k least weak A ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure).toReal
end

/-! ## The adversary of the model's game with the hedge -/
abbrev Below (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Prog ((face φ κ).O ⊕ Model.Move ρ (φ.world κ) × Key) (Hedge.Heard (wire φ κ))
/-- A move goes on with the bytes x. -/
def beside (x : Key) : (y : (face φ κ).O ⊕ Model.Move ρ (φ.world κ)) → Below φ κ (Model.Replies (face φ κ) y)
  | .inl o => .ask (.inl o) .ret
  | .inr y => .ask (.inr (y, x)) .ret
/-- The front of Statement/Game, which passes x on with each move. -/
def front (vk : Model.Keys ρ (φ.world κ)) : (y : Sent φ κ) → Front φ κ → Below φ κ (Heard φ κ y × Front φ κ)
  | .inl o, f => .ask (.inl o) fun a => .ret (a, f)
  | .inr (y, x), f => (Tie.front vk (.inr y) f).via (beside x)
def toModel (A : Player φ κ α) : Hedge.Player (wire φ κ) α := fun vk => Prod.fst <$> (A vk).serve (front vk) Front.start

/-- An adversary wins against the code with at most the chance with which it wins the model's game with the hedge, and with this chance
if each seed gives a key. The front adds no call of a hash, and at most doubles the messages. -/
def Carries : Prop := ∀ (φ : Fns), ∀ ρ ∈ served, ∀ (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext),
  (∀ g, Computes (X := code g) φ g.oracles) → ∀ A : Player φ κ (Model.Output ρ (φ.world κ)),
    (∀ k least weak, (Form.mode = .wanted → weak = true) → chance code k least weak A ≤ Hedge.chance (wire φ κ) k least weak (toModel A) ∧
      ((∀ x, φ.made x) → chance code k least weak A = Hedge.chance (wire φ κ) k least weak (toModel A))) ∧
    (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) → ∀ vk, Law.Calls Sum.isLeft (toModel A vk) q) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (toModel A) (2 * N)
/-- The bounds with numbers of Statement/Bound, with four more units, at the adversary that draws the hedged salts itself. -/
def Bounded : Prop := EachGame fun φ ρ κ code U i k weak => Capped (φ.world κ) →
  ∀ (A : Player φ κ _) qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM → let ε := unit ρ qH (2 * qM); let B := (toModel A).bare
    (∀ δ d, GivesUp (φ.world κ) δ →
      chance code k True weak A ≤ 4 * ε + ∑ h ∈ univ \ κ.C, partyTerms (W := Model.counting (φ.world κ) h) weak U i (inner (w := wire φ κ) h B) ε
        (identityTerms (W := Model.counting (φ.world κ) h) δ d (inner (w := wire φ κ) h B) ε (2 * qM)) ∧
      chance code k False weak A ≤ 4 * ε + partyTerms weak U i (direct (w := wire φ κ) B) ε
        (identityTerms δ d (direct (w := wire φ κ) B) ε (2 * qM))) ∧
    chance code k True weak A ≤ 4 * ε + ∑ h ∈ univ \ κ.C, partyTerms (W := Model.counting (φ.world κ) h) weak U i (inner (w := wire φ κ) h B) ε
      (namedRndTerms (W := Model.counting (φ.world κ) h) (inner (w := wire φ κ) h B)) ∧
    chance code k False weak A ≤ 4 * ε + partyTerms weak U i (direct (w := wire φ κ) B) ε (namedRndTerms (direct (w := wire φ κ) B))
omit [Form] in
def Claim : Prop := ∀ [Form], Form.bound = false → Carries ∧ Bounded
end Rime.Tie.Hedged
