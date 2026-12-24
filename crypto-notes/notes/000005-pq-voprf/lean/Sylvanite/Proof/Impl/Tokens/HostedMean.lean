import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.Tokens.Hosted
import Sylvanite.Proof.Impl.Tokens.EngineSuites
import Sylvanite.Proof.Impl.Tokens.ClosedWhole
import Sylvanite.Proof.Impl.Final.Claims
import Sylvanite.Proof.Math.Final.Strings.Laws
import Sylvanite.Proof.Math.Final.SecureSuites
/-! The Rust client, averaged over the hash function, plays the ungated game on the specification. -/
open Aeneas Aeneas.Std ENNReal sylvanite_core
namespace Sylvanite.Impl.Tok.Engine
open Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Tok.Whole Final Final.Model Final.Scheme Code

theorem played_re {Q R Leak ι σ} {M : Model Q R} (i : PMF σ) (st) [Fintype ι] [DecidableEq ι] (own : ℕ → ι)
    (l slack code mac short k b) (A : M.Adv Timed (Timed.Ans Leak) Bool) :
    realTokens (M := M.re i st) k ⊤ b (armed mac own l (fronted slack code mac short k A)) =
      realTokens (M := M) k ⊤ b (armed mac own l (fronted slack code mac short k A)) := by
  simp only [realTokens, armed, Gate.kept, fronted]
  erw [wrap_re (M := M), wrap_re (M := M), wrap_re (M := M)]
  simp only [wrap_re (M := M)]
  rfl

theorem roMac_eval (O : Bytes → Block) (k m) : (MacRom.roMac k m).eval O = PMF.pure (macWith O k m) := by
  simp only [MacRom.roMac, Comp.eval_map, Comp.eval_ask, PMF.pure_map, MacRom.macTag, macWith]
  congr 1

theorem hosted_mean {T K St Sk E Leak ι : Type} {M : Model Bytes (Bridge.RB Bytes Block)} (N : M.Slices) (h : ∀ O, Hashing O)
    (I : (Bytes → Block) → scheme.Scheme T K St Sk E) {code short}
    {S : (Bytes → Block) → Scheme Bytes (Bridge.RB Bytes Block) Leak} {S'} (run : ∀ O, Nonempty (Runs (I O) code (S O) O))
    (sh : ∀ O, Shortens (I O) code short O)
    (ref : ∀ O, Nonempty ((S O).Refines S' O)) [Fintype ι] [DecidableEq ι] (own : ℕ → ι) (l : Gate.Limits) (slack)
    (hs : 3000 + 2 * slack ≤ l.skew) (k b) (A : M.Adv Timed (Timed.Ans Leak) Bool) :
    mean (fun O => letI := h O; hosted (M := N.slice O) l slack (I O) code own k b A true) = freePlay S' M
      (realTokens k ⊤ b (armed MacRom.roMac own l (fronted slack code MacRom.roMac short k A))) := by
  rw [← free_mean N ref]
  refine mean_congr fun O => ?_
  let _ := h O
  rw [joins (N.fixed O) (run O) (sh O) (roMac_eval O) hs, ← played_re N.init (N.step O)]
  rfl

variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c p)) (id : U8)

/-- The short form of a key costs at most 2^30 hash calls. In every model, for a skew of at least `3000 + 2 slack`, the
hosted Rust client averaged over the hash function equals `freePlay` on the specification. -/
def OnHost : Prop := (∀ pk, (D.lazySpec.shorten pk).QBound (2 ^ 30)) ∧
  ∀ (M : Model Bytes (Bridge.RB Bytes Block)) (X : M.Slices) (h : ∀ O, Hashing O) ι [Fintype ι] [DecidableEq ι] (own : ℕ → ι)
    (l : Gate.Limits) slack, 3000 + 2 * slack ≤ l.skew → ∀ k b (A : M.Adv Timed (Timed.Ans (Option Bool)) Bool),
    mean (fun O => letI := h O; hosted (M := X.slice O) l slack Impl.Scheme.plain id own k b A true) =
      freePlay (D.spec.mapLeak noAttempt) M (realTokens k ⊤ b
        (armed MacRom.roMac own l (fronted slack id MacRom.roMac D.lazySpec.shorten k A)))

variable {D id} in
theorem onHost (q : ∀ pk, (D.lazySpec.shorten pk).QBound (2 ^ 30))
    (e : ∀ O pk, (D.lazySpec.shorten pk).eval O = (D.spec.shorten pk).eval O) (a : ∀ O h, @Served O h id D.spec)
    (r : ∀ O h, @ApiRefines O h id D.spec) : OnHost D id :=
  ⟨q, fun M X h ι _ _ own l slack hs k b A => hosted_mean X h (fun O => letI := h O; Impl.Scheme.plain)
    (fun O => (a O (h O) false O).elim fun ρ _ => ⟨ρ⟩)
    (fun O pk ref key v => letI := h O; (a O (h O) false O).elim fun _ s => (s.1 pk ref key v).imp fun _ y => ⟨y.1, (e ..).trans y.2⟩)
    (fun O => r O (h O) false) own l slack hs k b A⟩

set_option maxRecDepth 8000
open Suites

protected theorem _root_.Sylvanite.SuiteId.host (s : SuiteId) (hv : s.verifiable) : OnHost s.D s.rust.id :=
  onHost (D := s.D) (s.lazy_costs _).shorten
    (fun O pk => ((s.clientLaws.reads' O).shorten pk).trans ((s.clientLaws.reads O).shorten pk).symm)
    (fun O h => by exact @SuiteId.served O h s s.D.Good)
    fun O h => by exact @SuiteId.code O h s s.D.Good

end Sylvanite.Impl.Tok.Engine
