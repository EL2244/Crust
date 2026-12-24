import Frm.AdPlainMain
import Frm.AdFixSrc
import Frm.AdCost
import Frm.SigPre
import Frm.InvPre
import Frm.UovShort
namespace Frm.Ad.Eng
open Skel Skel.Prog Comp Lean.Grind

section
variable {K Pt Pb Pp In Sl X O HX HY Ky Out Sg A C : Type} [Field K] [DecidableEq K] [Mod K X] [Mod K O]
/-- Linear coordinates that separate the values in V. -/
structure Coords (K : Type) [Field K] [Mod K O] (co : List (O → K)) (V : O → Prop) : Prop where
  lin : ∀ c ∈ co, ∀ a b (r : K), c (a + r ⋆ b) = c a + r * c b
  sep : ∀ a b, V a → V b → (∀ c ∈ co, c a = c b) → a = b
variable (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (pt inv : Pt → K) (xs bs : List X) (co : List (O → K)) (d m : Nat)
  (V : O → Prop) (x0 : X)
/-- The program on Shamir openings of degree d among 2d + 1 or more, with a uniform dealer that shares the records below m at the start. -/
noncomputable def onShares (uY : List HY) (R : Src Pt Pb X A C) (val : R.σ → Nat → X) :=
  schemeA Γ ok uY (plain (shamir X O pt inv d m) (fieldBox K d m V x0) (uniform xs pt d m) R val)
/-- The adversary against the ideal execution with no corrupt party: T with the two simulators inside. -/
noncomputable def reduce (A C : Type) {α : Type} (T : GP Pt Pb In HX HY
    (((Pt × Act Sl In) ⊕ Pt) ⊕ (((EN Pt (Lab Sl In) X O ⊕ A) ⊕ Unit) ⊕ HX))
    ((Unit ⊕ Option (Late.Phs Pt Pb In Sl X O)) ⊕ (((ED Pt (Lab Sl In) X O ⊕ C) ⊕ List Pt) ⊕ HY)) α) : WP Pt Pb In Sl O HX HY A C α :=
  toStill Γ ok (·.length ≤ d) (((((sim (shamir X O pt inv d m) (solveK bs co m) (uniform xs pt d m) A C).left HX HY).right _ _).comp
    (simA Γ ok (fieldBox K d m V x0) A C)).absorb T)
variable {pt inv xs bs co V}
/-- **Openings in the field on an ordinary dealer, under up to d adaptive corruptions**: a forgery is a forgery on the ideal execution
with no corrupt party. -/
theorem plain_still (h : Setup K pt inv xs bs) (hc : Coords K co V) (uY : List HY) {R : Src Pt Pb X A C} {val} (hR : Fixed R val)
    (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forgeA ok Γ.once vf (onShares Γ ok pt inv xs d m V x0 uY R val) T ≤
      forge (pol ok []) Γ.once vf (ideal Γ (pol ok []) x0 uY R) (reduce Γ ok pt inv xs bs co d m V x0 A C T) := by
  have h1 := forgeA_mono ok Γ.once vf (engine_adaptive Γ ok _ _ (fieldBox_local d V x0) uY (plain_field (m := m) h d hc.lin hc.sep x0 hR)) T
  rw [forgeA_absorb, Rat.add_zero] at h1
  exact Rat.le_trans h1 (forgeA_still Γ ok _ x0 uY R vf _)
/-- A scheme reduction on the standard source gives the EUF-CMA bound. -/
theorem plain_cma (h : Setup K pt inv xs bs) (hc : Coords K co V) (uY : List HY) {gen pub D mk n} (F : Alg Ky Pb In Out HX HY) {τ ε}
    (h' : Realizes ε (ideal Γ (pol ok []) x0 uY (Std.stdSrc gen pub D mk n)) τ (F.res (pol ok []) Γ.once uY))
    (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forgeA ok Γ.once vf (onShares Γ ok pt inv xs d m V x0 uY (stdEarly gen pub D mk n) stdVal) T ≤
      cma F vf uY (Ev.toCma (τ.absorb (reduce Γ ok pt inv xs bs co d m V x0 _ _ T))) + ε :=
  Rat.le_trans (plain_still Γ ok d m x0 h hc uY (stdEarly_fixed gen pub D mk n) vf T)
    (Ev.realizes_cma _ _ vf F uY (ideal_of_le (stdEarly_le gen pub D mk n) h') _)
/-- A scheme reduction on the source with public presignatures gives the bound of the game with presignatures. -/
theorem plain_pre (h : Setup K pt inv xs bs) (hc : Coords K co V) (uY : List HY) (o : Γ.once = true) (F : Pre.Two X Pb Pp In Out HX HY)
    {mk n τ ε} (h' : Realizes ε (ideal Γ (pol ok []) x0 uY (Pre.preSrc F mk n)) τ (Pre.preRes F (pol ok []) uY))
    (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    forgeA ok true vf (onShares Γ ok pt inv xs d m V x0 uY (preEarly F mk n) preVal) T ≤
      Pre.preEuf F vf uY (Pre.toPre (τ.absorb (reduce Γ ok pt inv xs bs co d m V x0 _ _ T))) + ε := by
  have := plain_still Γ ok d m x0 h hc uY (preEarly_fixed F mk n) vf T
  rw [o] at this
  exact Rat.le_trans this (Pre.pre_bound F _ uY (ideal_of_le (preEarly_le F mk n) h') vf _)
end

section
variable {K Pt X Y In HX HY Sg : Type} [Field K] [DecidableEq K] [Mod K X] [Mod K Y] {pt inv : Pt → K}
open Frm.Sig
theorem seeded_calls (S : Sigma K X Y In HX HY) : (seeded (Pt := Pt) S).Calls 1 := fun a p m vs => by
  simp only [seeded]; split
  · trivial
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · trivial
/-- **Schnorr with public presignatures and a seed, on an ordinary dealer.** T makes calls of H and activations of parties, q_H in all,
of which q_S are activations. -/
theorem seeded_plain (S : Sigma K X Y In HX HY) {xs bs : List X} (h : Setup K pt inv xs bs) (d m n : Nat) {co : List (X → K)}
    (hc : Coords K co fun _ => True) (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ []) {pr : Rat} (F : S.Fit pr) (T) {qH qS : Nat}
    (bH : Budget (tCost 1 1) T qH) (bS : Budget (tCost 0 1) T qS) :
    forgeA ok true S.vf (onShares (seeded S) ok pt inv xs d m (·.1 = 0) 0 uY (src S even n) (sigVal (K := K))) T ≤
      ko S uY (toKo S (pol ok []) uY n (reduce (seeded S) ok pt inv xs bs (sndCo Y co) d m (·.1 = 0) 0 _ _ T)) +
        (qS * (qH + 1 + qS) : Nat) * pr := by
  have c : Coords K (sndCo Y co) (fun p : Y × X => p.1 = 0) :=
    ⟨fun c hc' a b r => by obtain ⟨c', h', rfl⟩ := List.mem_map.1 hc'; exact hc.lin c' h' _ _ r,
      fun a b ha hb k => Prod.ext (ha.trans hb.symm) (hc.sep _ _ trivial trivial fun c hc => k _ (List.mem_map.2 ⟨c, hc, rfl⟩))⟩
  have eH : (cH : Qy Pt In HX → Nat) = sCost 1 0 := funext fun q => by
    rcases q with (_ | _ | _) | (_ | _ | _ | _) | _ | _ <;> rfl
  have eS : (cS : Qy Pt In HX → Nat) = sCost 0 1 := funext fun q => by
    rcases q with (_ | _ | _) | (_ | _ | _ | _) | _ | _ <;> rfl
  exact Rat.le_trans (plain_still (seeded S) ok d m 0 h c uY (sigSrc_fixed S even n) S.vf T) (seeded_ko F hY _
    (eH ▸ reduction_budget (seeded_calls S) ok _ _ _ 1 0 bH) (eS ▸ reduction_budget (seeded_calls S) ok _ _ _ 0 1 bS))
/-- **Schnorr with two dealt nonces, on an ordinary dealer**: forgery is bounded by that in the game with two nonces. -/
theorem pair_plain (S : Sigma K X Y In HX HY) (enc₂ : Y → Y → Y → In → HX) {xs bs : List (X × X)} (h : Setup K pt inv xs bs) (d m n : Nat)
    {co : List (X → K)} (hc : Coords K co fun _ => True) (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ [])
    (vf : Pub2 Pt Y → In → Sg → Prog HX HY Bool) (T) :
    forgeA ok true vf (onShares (pair S enc₂) ok pt inv xs d m (fun _ => True) (0, 0) uY
        (preEarly (S.two enc₂) (fun W r => .inr (W, r)) n) preVal) T ≤
      Pre.preEuf (S.two enc₂) vf uY (Pre.toPre ((Pre.simPre (pair S enc₂) (pol ok []) (fun W r => .inr (W, r)) n (simOne id)).absorb
        (reduce (pair S enc₂) ok pt inv xs bs co d m (fun _ => True) (0, 0) _ _ T))) :=
  Rat.add_zero (Pre.preEuf ..) ▸ plain_pre _ ok d m _ h hc uY rfl _ (pair_realizes S enc₂ _ n hY) vf T
end

section
variable {K Pt G In HX HY Sg : Type} [Field K] [DecidableEq K] [Mod K G] {pt inv : Pt → K}
open Frm.Inv
omit [DecidableEq K] in
theorem coords_self : Coords K [fun x : K => x] fun _ => True :=
  ⟨fun c hc _ _ _ => by cases List.mem_singleton.1 hc; rfl, fun _ _ _ _ k => k _ List.mem_cons_self⟩
/-- **ECDSA with public presignatures, on an ordinary dealer**: forgery is bounded by that in the game with presignatures. -/
theorem ecdsa_plain {xs bs : List (K × K)} (h : Setup K pt inv xs bs) (d m n : Nat) (u : List K) (g : G) (conv : G → K) (p : In → HX)
    (hs : HY → K) (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ []) (vf : Pub Pt G G → In → Sg → Prog HX HY Bool) (T) :
    forgeA ok true vf (onShares (ecdsaP conv p hs) ok pt inv xs d m (fun _ => True) (0, 0) uY
        (preEarly (ecdsaTwo u g conv p hs) .slot n) preVal) T ≤
      Pre.preEuf (ecdsaTwo u g conv p hs) vf uY (Pre.toPre ((Pre.simPre (ecdsaP conv p hs) (pol ok []) .slot n simS).absorb
        (reduce (ecdsaP conv p hs) ok pt inv xs bs [fun x => x] d m (fun _ => True) (0, 0) _ _ T))) :=
  Rat.add_zero (Pre.preEuf ..) ▸ plain_pre _ ok d m _ h coords_self uY rfl _ (ecdsa_pre u g conv p hs _ n hY) vf T
end

end Frm.Ad.Eng
