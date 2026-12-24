import Frm.InvPre
import Frm.ArrKey
namespace Frm.Arr
open Skel Comp Lean.Grind

section
variable {K Pb Pp In X O Out Sg HX HY A' C' : Type} [CommRing K] [Mod K X] [Mod K O] {a : Arr} {w : World a} {E : Env a K X O}
  {Γ : Prg (Fin a.N) Pb In Nat X O HX HY} {uY : List HY} {δ ε : Rat}
/-- **For a program whose opened values follow from the output of Fin**, with n presignatures: forgery is at most the success
in the game with presignatures plus the error of the configuration plus n ε. Under conditional release no step after the first
is a plain sum, and shares and masks are ideal. -/
theorem pick_pre (hv : a.valid = true) (hΓ : Fits a K (Lin K) Γ) (G : a.form = .gated → Gate a K In Nat X O E.pad)
    {F : Pre.Two X Pb Pp In Out HX HY} {mk d sim} (n : Nat) (hU : uY ≠ []) (hε : 0 ≤ ε) (hs : Pre.Shape Γ d)
    (ho : Pre.FinSim Γ F mk d uY sim ε) {Y : Src (Fin a.N) Pb (Fin a.N → X) A' C'} {τ}
    (hY : Realizes δ Y τ ((Lss.deal (sh a w E) (cor a w) 0).on (Pre.preSrc F mk n)))
    (hG : ∀ h, a.cls.masked = true → ∀ j, 2 ≤ j → (G h).kind j ≠ .sum)
    (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    let p := build a w E Γ uY (Pre.preSrc F mk n) Y τ G
    forge (target a w) true vf p.R T ≤
      Pre.preEuf F vf uY (Pre.toPre ((p.σ.comp (Pre.simPre Γ (target a w) mk n sim)).absorb T)) + (err a E δ + n * ε) :=
  Pre.pre_bound F _ uY (pick hv hΓ G hY (fun h c => .inl (hG h c)) (Pre.pre_realizes _ 0 n hU hε hs ho)) vf T
/-- **The same under conditional release, on each source Y' of shares of values and masks.** -/
theorem gated_pre (hv : a.valid = true) (hg : a.form = .gated) (hΓ : Fits a K (Lin K) Γ) (G : Gate a K In Nat X O E.pad)
    (hG : ∀ j, 2 ≤ j → G.kind j ≠ .sum) {F : Pre.Two X Pb Pp In Out HX HY} {mk d sim} (n : Nat) (hU : uY ≠ []) (hε : 0 ≤ ε)
    (hs : Pre.Shape Γ d) (ho : Pre.FinSim Γ F mk d uY sim ε) {Y' : Src (Fin a.N) Pb (Fin a.N → X × G.M) A' C'} {τ'}
    (hY : Realizes δ Y' τ' (shMasks a w E (Pre.preSrc F mk n) G)) (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    let p := gatedOn a w E Γ uY G Y' τ'
    forge (target a w) true vf p.R T ≤
      Pre.preEuf F vf uY (Pre.toPre ((p.σ.comp (Pre.simPre Γ (target a w) mk n sim)).absorb T)) + (δ + n * ε) :=
  Pre.pre_bound F _ uY (Realizes.trans (gated_on hv hg hΓ G (.inl hG) hY) (Pre.pre_realizes _ 0 n hU hε hs ho)) vf T
end

/-- **The evaluation class** (BLS, DDH PRF, ElGamal), depth one, on reusable or one-time slots that name the key only. -/
theorem eval_gives {K Pb In Nm X O Out HX HY : Type} [CommRing K] [Mod K X] [Mod K O] {a : Arr} (hv : a.valid = true)
    (hf : a.form ≠ .gated) (w : World a) (E : Env a K X O) (L : Ev.Lev X Pb In O Out HX HY) (hL : L.Linear K)
    (mk : List (Fin a.N) → Pb) {uY : List HY} (hU : uY ≠ []) :
    Gives a hf w E (L.prg (Nm := Nm) a.cls.once 0) uY (Std.stdSrc L.gen L.pub (fun _ => .pure 0) mk 0) 0
      (Std.simStd (L.prg a.cls.once 0) (target a w) mk (fun _ => none) 0 L.sim) (L.alg.res (target a w) a.cls.once uY) :=
  gives hv ⟨rfl, fun _ _ _ _ _ _ => rfl, fun s p m vs => all_std (L.lin hL _ 0 s p m vs), rfl⟩ (Ev.Lev.realizes L _ 0 _ 0 _ mk hU)

variable {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (w : World a) (n : Nat)

section
open Frm.Inv
variable {K G In HX HY : Type} [Field K] [Mod K G]
theorem ecdsaP_lin (c r : K) (s : Nat) : Lin K [0, s + 1] fun v : Nat → K × K => c * (v (s + 1)).1 + r * (v (s + 1)).2 :=
  ⟨fun u v t => by
    show c * ((u (s + 1)).1 + t * (v (s + 1)).1) + r * ((u (s + 1)).2 + t * (v (s + 1)).2) =
      c * (u (s + 1)).1 + r * (u (s + 1)).2 + t * (c * (v (s + 1)).1 + r * (v (s + 1)).2)
    grind, fun _ _ h => by rw [h (s + 1) (by simp)]⟩
include hv ho
omit hv [Mod K G] in
theorem ecdsaP_fits (conv : G → K) (pt : In → HX) (hs : HY → K) : Fits a K (Lin K) (ecdsaP (Pt := Fin a.N) conv pt hs) :=
  ⟨ho.symm, fun _ s p m v vs => by simp only [ecdsaP]; rfl, fun s p m vs => by
    unfold ecdsaP; dsimp only; split
    · intro y φ e; cases e; exact ecdsaP_lin _ _ s
    · exact fun _ e => (nomatch e), rfl⟩
/-- **ECDSA with public R**, depth one, down to the scheme with presignatures of the general definition: for a random key, and key
by key with the same simulator. -/
theorem ecdsa_pre_pick (E : Env a K (K × K) K) {uY : List HY} (hU : uY ≠ []) (u : List K) (g : G) (conv : G → K) (pt : In → HX)
    (hs : HY → K) : let F := ecdsaTwo u g conv pt hs
    Gives a hf w E (ecdsaP conv pt hs) uY (Pre.preSrc F .slot n) 0
      (Pre.simPre (ecdsaP conv pt hs) (target a w) .slot n simS) (Pre.preRes F (target a w) uY) ∧
    ∀ k, F.gen.Supp k → Gives a hf w E (ecdsaP conv pt hs) uY (Pre.preSrc (F.at k) .slot n) (n * 0)
      (Pre.simPre (ecdsaP conv pt hs) (target a w) .slot n simS) (Pre.preRes (F.at k) (target a w) uY) :=
  ⟨gives hv (ecdsaP_fits ho conv pt hs) (ecdsa_pre u g conv pt hs (target a w) n hU), fun _ k =>
    gives_pre_key hv hf w E n hU Rat.le_refl (ecdsaP_fits ho conv pt hs) (ecdsaP_shape conv pt hs) (ecdsaP_sim u g conv pt hs uY) k⟩
end

section
open Frm.Sig
open Frm.Mod (smul)
variable {K X Y In HX HY : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
theorem three_lin (x y z x' y' z' : X) (c d r : K) : x + smul r x' + smul c (y + smul r y') + smul d (z + smul r z') =
    x + smul c y + smul d z + smul r (x' + smul c y' + smul d z') := by
  simp only [Mod.smul_add, ← Mod.mul_smul]
  rw [show c * r = r * c by grind, show d * r = r * d by grind, Lss.add4 (K := K) x, Lss.add4 (K := K) (x + _)]
include hv ho
/-- **Schnorr with two public nonces**, depth one, down to the scheme with presignatures. -/
theorem pair_pick (enc₂ : Y → Y → Y → In → HX) (E : Env a K (X × X) X) {uY : List HY} (hU : uY ≠ []) :
    Gives a hf w E (pair S enc₂) uY (Pre.preSrc (S.two enc₂) (fun W r => .inr (W, r)) n) 0
      (Pre.simPre (pair S enc₂) (target a w) (fun W r => .inr (W, r)) n (simOne id)) (Pre.preRes (S.two enc₂) (target a w) uY) :=
  gives hv ⟨ho.symm, fun _ s p m v vs => by simp only [pair]; rfl, fun s p m vs => by
    unfold pair; dsimp only; split
    · intro _ _ φ e; cases e
      exact ⟨fun u v r => three_lin _ _ _ _ _ _ _ _ r, fun _ _ h => by rw [h (s + 1) (by simp), h 0 (by simp)]⟩
    · exact fun _ e => (nomatch e), rfl⟩ (pair_realizes S enc₂ (target a w) n hU)
end

end Frm.Arr
