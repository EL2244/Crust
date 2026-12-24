import ExactSeeds.SlotBatch.Witness.PlayedMadeAny
import ExactSeeds.Joined.Witness.KeySignsRate
/-! # Keys that are not odd sign often, and hashes under which no key is odd -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Signing
open Classical Finset Function Common
open Further (Regular)
open ExactSeeds.Joined.Witness.Signing (light calm_of)
open SlotBatch.Witness SlotBatch.Witness.Join
open SlotRuns (Engine)
open scoped BigOperators

theorem neverOdd : NeverOdd := by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨A, light, fun H h Γ G S kid msg f a => ?_⟩
  rintro (n | ⟨mu, -, c⟩)
  · exact n (by rw [f, a]; exact r)
  · rw [calm_of h] at c; norm_num at c
theorem rate {H : Bytes → Out} {A : Mat} (r : Regular ((8 + 1) * 1023) A) {mu : Bytes} {s : Pair} (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4)
    (c : 3 / 4 ≤ Further.calm H (image A s) mu) {x y : ℝ} (hx : x ≤ 1 / 2 ^ 30) (hy : y ≤ 1 / 2 ^ 30) :
    0.132 ≤ Further.chance H A s mu - (0.195356 * design.delta + ExactSeeds.wide ((8 + 1) * 1023 : ℕ) A) - x - y := by
  have p := (often H A s mu h₁ h₂).2
  have d := design_delta.2
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg A
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg A
  have e : (0.132 + (0.195356 * (2 / 3 / 2 ^ 70) + 1 / 2 ^ 80 + 1 / 2 ^ 30 + 1 / 2 ^ 30) : ℝ) ≤ 0.177 * (3 / 4) := by norm_num
  rw [Regular] at r
  linarith

section Any
variable {Γ : Profile} (P : Deployment Γ) {k' : ℕ} (ok : P.Ok k') {A : Mat} {C : Finset P.G.H}
  {U : SeedEngine.Sets P.G.H Γ.f} (within : C ⊆ U.1) {L : ℕ}
  (last : ∀ y z, (P.J A).X.parse y = some z → z.prog.last ≤ L)
include ok within last
theorem shapes_of (y z) (h : (P.under C U A).X.parse y = some z) : z.prog.Shape (P.under C U A).X ∧ z.prog.last ≤ L := by
  refine ⟨((((Proof.deploys _ _ _ ok).1 C U within).2.1 A).1.programs _ z h).2.2.1, ?_⟩
  obtain ⟨z', e', rfl⟩ := Option.map_eq_some_iff.1 h
  exact last _ z' e'
theorem delivers_of (r : Regular ((8 + 1) * 1023) A) (slots : Γ.σ = design) (x : (P.J A).Session) {k l : ℕ} (X : x.Fits ∅ k)
    (read : ∀ r m, (P.J A).X.read (Prep.Design.program x.y) r (x.write r m) = some m) (sh : Setup.short x.y k ≤ 1 / 2 ^ 30)
    (lv : ∀ one, P.G.levels one ≤ l) (loss : x.loss (flat ((L + 6) * ((Γ.N + 1) * stepCalls (P.J A)) +
      (10 + x.y.r.attempts.length * (l + 7)) * (Γ.N + 1))) k k' ≤ 1 / 2 ^ 30) (H : Bytes → Out) (rho : Rho) {s : Pair} (t u y)
    (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4) (c : ∀ mu, digest (LowerBounds.Exact.fixedHash H) (.of (rho, A) (image A s)) x.msg = pure mu →
      3 / 4 ≤ Further.calm H (image A s) mu) (lead salt) :
    0.132 ≤ Setup.Session.deliversBeside (J := P.under C U A) H C
      { Moving.moved C U x with table := t, streams := u, key := y } (rho, A) s lead salt := by
  obtain ⟨g, f, -⟩ := (Proof.deploys _ _ _ ok).1 C U within
  have Y := Moving.moved_fits C U x X read
  have keeps := beside_keeps (J := P.under C U A) H C ((rho, A), image A s)
    { Moving.moved C U x with table := t, streams := u, key := y } lead salt (L := L) (fun ν z h => shapes_of P ok within last _ z h) lv
  have rt := beside_rate (J := P.under C U A) (x := { Moving.moved C U x with table := t, streams := u, key := y })
    (a := (rho, A)) ((8 + 1) * 1023) (f A).1 g ⟨Y.parse, Y.read, Y.back, Y.held, Y.honest, Y.sets, Y.attempts, Y.sizes⟩ h₁ h₂ keeps
  rw [slots] at rt
  exact (rate r h₁ h₂ (c _ rfl) sh ((Moving.moved_loss C U x _ _ _).trans_le loss)).trans rt
end Any

variable (z : Choice) (e : Rho → Mat) (C : Finset (Fin 25)) (U : SeedEngine.Sets (Fin 25) 8) (msg : Bytes)
/-- The deployment for no corrupt holder, and the session under the sets `C` and `U`. -/
abbrev deployment : Deployment (profile z.lever) := ⟨_, setup nobody z.lever z.brief⟩
theorem deployment_ok : (deployment z).Ok (Engine.least z.brief) := ⟨engine_fits nobody .., setup_fits nobody _ _⟩
def sessions (A : Mat) : (((calm z e).under C U).J A).Session :=
  Moving.moved (J := (deployment z).J A) C U (session nobody z.lever z.brief A msg)
variable {C U} (within : C ⊆ U.1)
include within
theorem shapes (A : Mat) (x y) (h : ((deployment z).under C U A).X.parse x = some y) :
    y.prog.Shape ((deployment z).under C U A).X ∧ y.prog.last ≤ 142 :=
  shapes_of (deployment z) (deployment_ok z) within (batch_rounds nobody z.lever z.brief A) x y h
/-- **A short key that is not odd signs often,** on all known streams and points. -/
theorem delivers (H : Bytes → Out) (rid rho) {s : Pair} (t u k) (h₁ : size s.1 ≤ 4) (h₂ : size s.2 ≤ 4)
    (even : ¬ Suite.Odd (S := (calm z e).under C U) H (rid, rho, image (e rho) s) msg) (lead salt) :
    0.132 ≤ Setup.Session.deliversBeside H C
      { sessions z e C U msg (e rho) with table := t, streams := u, key := k } (rho, e rho) s lead salt :=
  delivers_of (deployment z) (deployment_ok z) within (batch_rounds nobody z.lever z.brief _) (not_not.1 (not_or.1 even).1) rfl
    (session nobody z.lever z.brief (e rho) msg) (session_fits nobody z.lever z.brief (e rho) msg)
    (fun r m => read_write nobody z.lever (e rho) _ r m) (short_small nobody z.lever z.brief (e rho) msg) (levels_le nobody z.lever z.brief)
    (loss_small nobody z.lever z.brief (e rho) msg ((count nobody z.lever z.brief (e rho) msg).trans (by norm_num))) H rho t u k h₁ h₂
    (fun mu d => not_lt.1 fun l => (not_or.1 even).2 ⟨mu, d, l⟩) lead salt
end ExactSeeds.SlotBatch.Joined.Witness.Signing
