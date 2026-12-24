import Sylvanite.Spec.Code.Pw.YardCode
import Sylvanite.Proof.Impl.Pw.YardPlays
import Sylvanite.Proof.Impl.Pw.Joined
/-! The raid on the whole web server, played by code/pw on the core's API, and the claims as bounds on that code. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices)

omit [Pw.Raid.Channel] in
theorem shapes_resp : ∀ k, ∀ s ∈ X.shapes k, s.resp < 2 ^ 20 := fun k _ h =>
  let ⟨x, e, e'⟩ := Option.map_eq_some_iff.1 h; e' ▸ X.resp k x e

theorem yard_code {α} (rates) {tenant : Bytes} (ht : tenant.length < 2 ^ 20)
    (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop)
    (hg : (Yard.yard X.shapes (ratesV rates) tenant fun a s => win a s.book s.first).Linear) :
    X.Same N (onYard X rates tenant win) (Yard.yard X.shapes (ratesV rates) tenant fun a s => win a s.book s.first) :=
  X.same N hg (fun O => ⟨_, @yard_follows _ O (X.hs O) _ _ _ _ _ (X.spec O) _ ht (X.tame O) rates _ win⟩)
    fun _ _ => by constructor <;> simp only [onYard, yard]

variable (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞) (β : Budget → ℝ≥0∞)
  (thief : ∀ {α}, Bytes → Adv M (Option Bool) Op Op.Ans α → Adv M (Option Bool) Raid.Op Raid.Op.Ans α)

variable {o work μ δ β thief}
theorem raidedOnCode (lg : ∀ r t g p, (Yard.guessing X.shapes r t g p).Linear) (lf : ∀ r t g p, (Yard.forging X.shapes r t g p).Linear)
    (c : Raided X.shapes X.played o work μ δ β thief) : RaidedOnCode X N o work μ δ β thief :=
  have cv {η α} (cg : CodeGame η Op Op.Ans α) {A : Adv M (Option Bool) Op Op.Ans α} {b} (h : Op.weights.Bounds A b) :
      Op.weights.Bounds (cg.clip A) b :=
    ⟨clip_cost _ h.hash, clip_cost _ h.keys, clip_cost _ h.thefts, clip_cost _ h.own, clip_cost _ h.calls, h.pos⟩
  { covers := fun _ _ t _ _ b m T _ h h' f => c.covers _ t _ b m T (cv _ h) (clip_cost _ h') f
    guessing := fun r t g p A b m T O ht h' h f => ((yard_code X N r ht (fun x b f => b.pw.map Prod.snd = some x ∧ b.Fair false g (g + 1) p ∧ f = none)
      (lg _ t g p) A).1 O true).trans_le
      (c.guessing _ t g p _ b m T (clip_cost _ h') (cv _ h) f)
    forging := fun r t g p A b m T O ht h' h f => ((yard_code X N r ht (fun _ _ f => ∃ b ∈ f, b.Fair false g g p)
      (lf _ t g p) A).1 O true).trans_le
      (c.forging _ t g p _ b m T (clip_cost _ h') (cv _ h) f) }

end Sylvanite.Impl.Pw.YardPlay
