import Sylvanite.Proof.Impl.Tokens.DeskCost
import Sylvanite.Proof.Impl.Tokens.DeskBuilds
/-! The claims of Spec/Tokens/DeskClaims.lean from their parts. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Gate Tok.Ind

variable {Q : Type} {R : Q → Type} {M : Model Q R} {Λ : Keys.Lists} {F : Feed Λ} {l : Limits} {D P w o : ℕ} {k : Kind}
  {ok : accept.Config → Prop}

theorem deskBy_eq (pl : Plays) {T K St Sk E α} (I : sylvanite_core.scheme.Scheme T K St Sk E) (code) [sylvanite_core.Hasher] {σ}
    (i : PMF σ) (st) (A : Game M Λ α) {m} (c : Calls A cost m) (hm : m < 2 ^ 63) : deskBy (M := M.re i st) F l D P k ok I code A =
      played (M := M.re i st) l 300 (fun _ => True) k I code (coarse (M := M) F l D P ok A) := by
  simp only [deskBy, played]
  congr; funext s
  rw [@pl _ _ (M.re i st) _ _ _ _ _ _ _ F l D P k ok I code _ s A m c hm, coarse_re]; rfl

theorem core_map {Leak α β} {S : Scheme Q R Leak} {X : S.ClientSim} (e lim) (f : α → β) (c) :
    Sylvanite.Ind.withCore (M := M) X e lim (f <$> c) = (Sylvanite.Ind.withCore X e lim c).map f := by
  simp only [Sylvanite.Ind.withCore, serve_map, run_map', PMF.map_comp]; rfl

theorem indistinct_of [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (rf : Refines) (fa : Facts)
    (hc : Consistent F D P k ok w o) (hl : l.skew = 3600) {Leak} {S : Scheme Q R Leak}
    {X : S.ClientSim} {code short mac ι good} (hM : M.Pointwise good) (kp : ∀ H, good H → Keeps X mac short H)
    {real : Game M Λ Bool → ℝ≥0∞} {fits} {ε : ι → ℝ≥0∞}
    (u : ∀ A x, fits A x → gap (real A) (simulated l 300 (fun _ => True) k X code short mac (coarse F l D P ok A) true) ≤
      ε x + split l 300 (fun _ => True) k X code short mac (coarse F l D P ok A))
    (f : ∀ A x, fits A x → ∃ m < 2 ^ 63, Calls A cost m) :
    Indistinct F D P k w real (fun A => idealized F l D P k ok X code short A true) fits ε := by
  have obs A x (a : fits A x) : gap (real A) (idealized F l D P k ok X code short A true) ≤ ε x := by
    obtain ⟨m, lt, c⟩ := f A x a
    obtain ⟨e, z⟩ := rf X F l D P k ok code short mac w o _ m hM kp hc hl c lt
    simpa only [e, z, add_zero] using u A x a
  have fa := fa F l D P k (simulation l D P k ok code X.one short M Leak) hc.2.2.2.1
  have two {A B x} (a : fits A x) (b : fits B x) (z : idealized F l D P k ok X code short A =
      idealized F l D P k ok X code short B) : gap (real A) (real B) ≤ 2 * ε x :=
    (Sylvanite.Ind.gap_trans _ _ _).trans ((add_le_add (obs _ x a) (by have := obs _ x b; rwa [gap, sup_comm, ← gap, ← z] at this)).trans_eq
      (two_mul _).symm)
  refine ⟨obs, fun A x h => two (h _) (h _) (by rw [idealized, idealized, fa.1]),
    fun A x h => two (h _) (h _) (by rw [idealized, idealized, fa.2.1]),
    fun lw => ⟨fun A x h h' => two h h' (by rw [idealized, idealized, carried_eq hc lw, fa.1]),
      fun A x h h' => two h h' (by rw [idealized, idealized, carried_eq hc lw, fa.2.1])⟩, fun A x h => ?_⟩
  have := obs _ x h
  rw [idealized, fa.2.2, core_map, ← pr_true_eq (PMF.map ..), pr_map, pr_eq_zero (by simp)] at this
  simpa [gap] using this

end Sylvanite.Tok.Desk

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Sylvanite.Tok.Ind Sylvanite.Tok.Desk Final Final.Model Code sylvanite_core
variable {ε κ : Count → ℕ → ℝ≥0∞} {δ μ : ℕ → ℕ → ℝ≥0∞} {k : Kind} (pl : Plays) (rf : Refines) (fa : Facts)
include pl

section
variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P} {D : Data C (proofs C.hashes c p)} {id : U8}
  {M M' : Model Bytes (Bridge.RB Bytes Block)}

theorem deskIn_eq {𝒪} [Hashing 𝒪] {σ} (i : PMF σ) (st) {Λ} (φ : Feed Λ) (l d per ok) (A : Game M Λ Bool) {m}
    (c : Calls A cost m) (hm : m < 2 ^ 63) : deskIn (N := M.re i st) id k φ l d per ok A =
      playedIn (N := M.re i st) id k l 300 (fun _ => True) (coarse (M := M) φ l d per ok A) := by
  exact deskBy_eq pl _ _ _ _ _ c hm

include rf fa
variable (kp : ∀ O, Desk.Keeps (D.sim.mapLeak noAttempt) MacRom.roMac D.lazySpec.shorten O)
include kp

theorem deskShip (hM : M.Pointwise fun _ => True) {X : M.Slices} (u : IndShip D id k X ε κ δ μ) : DeskShip D id k X ε κ δ μ :=
  fun h Λ φ l d per ok _ _ h₁ hc => indistinct_of rf fa hc h₁ hM (fun H _ => kp H)
    (fun A y f => by
      rw [mean_congr fun O => congrArg (· true) (@deskIn_eq _ pl _ _ _ (h O) _ X.init (X.step O) _ _ _ _ _ _ _ _ f.2.1 f.2.2.1)]
      exact u h l 300 _ h₁.ge h₁.le _ y (sized_coarse f))
    fun _ _ f => ⟨_, f.2.2.1, f.2.1⟩
end

end Sylvanite.Impl.Tok
