import Frm.AdEngGauss
import Frm.AdAbs
import Frm.AdMain
import Frm.CmaAbs
import Frm.SigFit
import Frm.InvMain
import Base.Arith
namespace Frm.Ad
open Skel Comp
set_option linter.unusedSectionVars false
section
variable {Pt Pb In Sl X O HX HY Out A C A' C' A₂ C₂ : Type} {δ ε : Rat}
/-- Any static scheme reduction for the policy with no corrupt party carries over (games with presignatures too). -/
theorem adaptive_any (Γ : Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop) (B : BoxPar Pt X O) (hB : BoxPar.Reads B) (uY : List HY)
    {S : Src Pt Pb X A C} {R : Res (BH Pt (Lab Sl In) X O ⊕ Pt) (BB Pb O ⊕ Unit) A' C'} {σ} (h : Realizes δ R σ (boxA fit B S))
    {I : Res (SH Pt In HX) (SB Pb HY) A₂ C₂} {τ} (h' : Realizes ε (ideal Γ (pol ok []) B.x0 uY S) τ I)
    (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forgeA ok Γ.once vf (schemeA Γ ok uY R) T ≤ forge (pol ok []) Γ.once vf I (τ.absorb (toStill Γ ok fit
      ((((σ.left HX HY).right _ _).comp (simA Γ ok B A C)).absorb T))) + (δ + ε) := by
  have h1 := forgeA_mono ok Γ.once vf (engine_adaptive Γ ok fit B hB uY h) T
  rw [forgeA_absorb] at h1
  exact ar3 h1 (forgeA_still Γ ok fit B.x0 uY S vf _) (Ev.forge_absorb (pol ok []) Γ.once vf τ I _ ▸ Ev.forge_mono (pol ok []) Γ.once vf h' _)
end
namespace Eng
open Lean.Grind
open Frm.Lss (msum)
section
variable {K Pt X O : Type} [Field K] [DecidableEq K] [Mod K X] [Mod K O] {m : Nat} {bs : List X}
/-- The coordinates need to separate only the values of admissible maps. -/
theorem solveK_solves' (hb : ∀ x : X, ∃ κ : X → K, x = msum K bs fun b => κ b ⋆ b) {co : List (O → K)}
    (cl : ∀ c ∈ co, ∀ a b (r : K), c (a + r ⋆ b) = c a + r * c b) {B : BoxPar Pt X O}
    (ci : ∀ G φ, B.adm G φ → ∀ u v, (∀ c ∈ co, c (φ u) = c (φ v)) → φ u = φ v)
    (ha : ∀ G φ, B.adm G φ → Lin K G φ ∧ ∀ g ∈ G, g < m) : Solves B (solveK bs co m) := by
  intro l hl ⟨y, hy⟩ p hp
  obtain ⟨G₀, a₀⟩ := hl p hp
  rw [← hy p hp]
  refine ci G₀ _ a₀ _ _ fun c hc => ?_
  rw [hy p hp]
  have ln : ∀ p ∈ l, ∀ c ∈ co, Lin K (List.range m) fun v => c (p.1 v) := fun p' h' c' hc' => by
    obtain ⟨G, a⟩ := hl p' h'
    exact ⟨fun u v r => by show c' (p'.1 _) = _; rw [(ha _ _ a).1.lin, cl c' hc']; rfl,
      fun u v h => congrArg c' ((ha _ _ a).1.reads u v fun g hg => h g (List.mem_range.2 ((ha _ _ a).2 g hg)))⟩
  obtain ⟨z, lz, hz⟩ := units_span hb y m
  refine (lin_combine (ln p hp c hc) _ _).trans (gauss_spec _ (rows (units K bs m) co l) (fun q hq => ?_) ⟨z, lz, fun q hq => ?_⟩
    (_, c p.2) (List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨c, hc, rfl⟩⟩))
  all_goals obtain ⟨p', h', hq⟩ := List.mem_flatMap.1 hq; obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hq
  · exact List.length_map _
  · refine (lin_combine (ln p' h' c' hc') _ z).symm.trans (((ln p' h' c' hc').reads _ y fun g hg => ?_).trans (congrArg c' (hy p' h')))
    rw [hz, if_pos (List.mem_range.1 hg)]
/-- Points and differences are invertible, xs lists X once, and bs spans X. -/
structure Setup (K : Type) {Pt X : Type} [Field K] [Mod K X] (pt inv : Pt → K) (xs bs : List X) : Prop where
  hu : ∀ i, inv i * pt i = 1
  hd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1
  hn : xs.Nodup
  hx : ∀ x, x ∈ xs
  hb : ∀ x : X, ∃ κ : X → K, x = msum K bs fun b => κ b ⋆ b
/-- Sets of 2d + 1 or more, and linear maps on records below m with values that satisfy V. -/
def fieldBox (K : Type) [Field K] [Mod K X] [Mod K O] (d m : Nat) (V : O → Prop) (x0 : X) : BoxPar Pt X O :=
  ⟨fun _ => false, fun W => W.Nodup ∧ 2 * d + 1 ≤ W.length, fun G φ => (Lin K G φ ∧ ∀ g ∈ G, g < m) ∧ ∀ v, V (φ v), x0⟩
theorem fieldBox_local (d : Nat) (V : O → Prop) (x0 : X) : BoxPar.Reads (fieldBox (Pt := Pt) K d m V x0) := fun _ _ h => h.1.1.reads
end

section
variable {K X : Type}
/-- The coordinates of X, read on the second component. -/
def sndCo (Y : Type) (co : List (X → K)) : List (Y × X → K) := co.map fun c p => c p.2
end

/-- The openings of s Schnorr signatures with a seed: the seed, and nonce plus seed plus challenge times key. -/
def seededEqs (s : Nat) : List (((Nat → Arith.Zp 7) → Arith.Zp 7) × Arith.Zp 7) := (List.range s).flatMap fun a =>
  let c : Arith.Zp 7 := Fin.ofNat 7 (a + 1)
  [(fun v => v (2 * a + 2), 3), (fun v => v (2 * a + 1) + v (2 * a + 2) + c * v 0, c + 1)]
/-- **The solver runs**: the kernel evaluates it on 24 equations in 25 unknowns. -/
theorem solveK_runs : (seededEqs 12).all fun p => p.1 (solveK [1] [id] 25 (seededEqs 12)) = p.2 := by decide +kernel

end Eng
end Frm.Ad
