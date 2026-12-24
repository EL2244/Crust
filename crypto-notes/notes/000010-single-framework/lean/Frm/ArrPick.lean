import Frm.ArrMain
import Frm.AdField
namespace Frm.Arr
open Skel Skel.Dist Comp Lean.Grind
variable {K Pb In Sl X O Out HX HY A C A' C' A₂ C₂ : Type}
section
variable [CommRing K] [Mod K X] [Mod K O] {a : Arr} {w : World a} {E : Env a K X O} {Γ : Prg (Fin a.N) Pb In Sl X O HX HY}
  {uY : List HY} {δ ε : Rat} (hv : a.valid = true) (hΓ : Fits a K (Lin K) Γ) (G : a.form = .gated → Gate a K In Sl X O E.pad)
include hv hΓ
/-- **Configuration and scheme reduction.** The errors add. -/
theorem pick {S : Src (Fin a.N) Pb X A C} {Y : Src (Fin a.N) Pb (Fin a.N → X) A' C'} {τ}
    (hY : Realizes δ Y τ ((Lss.deal (sh a w E) (cor a w) 0).on S))
    (hG : ∀ h, a.cls.masked = true → Steerable Γ (G h).kind 0 (G h).mask S) {F : Res (SH (Fin a.N) In HX) (SB Pb HY) A₂ C₂} {ρ}
    (hF : Realizes ε (ideal Γ (target a w) 0 uY S) ρ F) :
    Realizes (err a E δ + ε) (build a w E Γ uY S Y τ G).R ((build a w E Γ uY S Y τ G).σ.comp ρ) F :=
  Realizes.trans (arrangement hv hΓ hY G hG) hF
/-- **For a program whose opened values follow from the output of the single-party scheme**, with n one-time slots: forgery is
at most EUF-CMA success plus the error of the configuration plus n ε. Under conditional release no step after the first is a plain sum,
and shares and masks are ideal. -/
theorem pick_cma {F : Alg X Pb In Out HX HY} {D mk idx d sim} (n : Nat) (hU : uY ≠ []) (hε : 0 ≤ ε) (hs : Std.Shape Γ idx d)
    (ho : Std.OutSim Γ F D mk idx d uY sim ε) {Y : Src (Fin a.N) Pb (Fin a.N → X) A' C'} {τ}
    (hY : Realizes δ Y τ ((Lss.deal (sh a w E) (cor a w) 0).on (Std.stdSrc F.gen F.pub D mk n)))
    (hG : ∀ h, a.cls.masked = true → ∀ j, 2 ≤ j → (G h).kind j ≠ .sum) (vf T) :
    forge (target a w) Γ.once vf (build a w E Γ uY (Std.stdSrc F.gen F.pub D mk n) Y τ G).R T ≤ cma F vf uY (Ev.toCma (((build a w E Γ uY (Std.stdSrc F.gen F.pub D mk n) Y τ G).σ.comp
      (Std.simStd Γ (target a w) mk idx n sim)).absorb T)) + (err a E δ + n * ε) :=
  Ev.realizes_cma _ _ vf F uY (pick hv hΓ G hY (fun h c => .inl (hG h c)) (Std.sim_realizes _ 0 n hU hε hs ho)) T
/-- **The same under conditional release, on each source Y' of shares of values and masks.** -/
theorem gated_cma (hg : a.form = .gated) (G : Gate a K In Sl X O E.pad) (hG : ∀ j, 2 ≤ j → G.kind j ≠ .sum) {F : Alg X Pb In Out HX HY}
    {D mk idx d sim} (n : Nat) (hU : uY ≠ []) (hε : 0 ≤ ε) (hs : Std.Shape Γ idx d) (ho : Std.OutSim Γ F D mk idx d uY sim ε)
    {Y' : Src (Fin a.N) Pb (Fin a.N → X × G.M) A' C'} {τ'} (hY : Realizes δ Y' τ' (shMasks a w E (Std.stdSrc F.gen F.pub D mk n) G)) (vf T) :
    let p := gatedOn a w E Γ uY G Y' τ'
    forge (target a w) Γ.once vf p.R T ≤
      cma F vf uY (Ev.toCma ((p.σ.comp (Std.simStd Γ (target a w) mk idx n sim)).absorb T)) + (δ + n * ε) :=
  Ev.realizes_cma _ _ vf F uY (Realizes.trans (gated_on hv hg hΓ G (.inl hG) hY) (Std.sim_realizes _ 0 n hU hε hs ho)) T
end

section
/-- Linear maps on records below the cap g with values in V, among sets of T or more. -/
def parA (a : Arr) (K : Type) [Field K] [Mod K X] [Mod K O] (g : Nat) (V : O → Prop) : BoxPar (Fin a.N) X O :=
  ⟨fun _ => false, Big a, fun G φ => (Lin K G φ ∧ ∀ k ∈ G, k < g) ∧ ∀ v, V (φ v), 0⟩
/-- Finitely many linear coordinates in the field separate the values in V. -/
def Separates (K : Type) [Field K] [Mod K O] (V : O → Prop) (co : List (O → K)) : Prop :=
  (∀ c ∈ co, ∀ x y (r : K), c (x + Mod.smul r y) = c x + r * c y) ∧ ∀ x y, V x → V y → (∀ c ∈ co, c x = c y) → x = y
end

/-- Over a finite field, with distinct nonzero points and finite values, each configuration has a setting. -/
noncomputable def fieldEnv [Field K] [Mod K X] [Mod K O] (a : Arr) (pt : Fin a.N → K) (h0 : ∀ i, pt i ≠ 0) (h1 : ∀ i j, i ≠ j → pt i ≠ pt j)
    {uK : List K} (hK : uK.Nodup) {uO : List O} (hO : uO.Nodup) (all : ∀ x, x ∈ uO) (coins : Dist (Mac.Fix (Fin a.N) (Fin a.N) K X)) : Env a K X O where
  pt := pt
  inv i := (pt i)⁻¹
  unit i := by have := h0 i; grind
  apart i j h := ⟨(pt i - pt j)⁻¹, by have := h1 i j h; grind⟩
  keys := Mac.keyLaw (List.finRange a.N) uK
  eps lam := ((uK.length : Rat)⁻¹) ^ lam
  coins := coins
  pad := unif uO
  mac _ := ⟨Mac.free_field, fun lam => ⟨Mac.guess_unif (List.nodup_finRange _) List.mem_finRange hK lam,
    Rat.le_trans (E_nonneg _ fun _ => (test_ind _ _).1) (Mac.guess_unif (List.nodup_finRange a.N.succ) List.mem_finRange hK lam 0 0 fun _ => 0)⟩⟩
  flat _ := Sum.flat_unif uO hO all
theorem all_std {α : Type} {q : α → Prop} : ∀ {h : HP HX HY α}, Std.All q h → Key.HP.All q h
  | .ret _, k => k
  | .ask _ _, k => fun y => all_std (k y)
end Frm.Arr
