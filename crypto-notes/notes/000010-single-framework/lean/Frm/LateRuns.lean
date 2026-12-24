import Frm.LateFair
import Frm.LssServeInst
import Frm.QuoLss
namespace Frm.Late
open Skel Comp Lean.Grind
open Frm.Arr (fair Rule Still sessions)
variable {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O)

/-- The network on an MPC layer whose values ν delivers. -/
def netOn (ν : Simu ((Req Pt (Lab Sl In) X O × List Pt) ⊕ A) (O ⊕ C) A' C') :=
  (net Γ P.cor A C).comp (((ν.right (Dl Pt (Lab Sl In) X O) Unit).left HX HY).right (Ev Pt Sl In) Unit)
/-- **Completeness on any MPC layer that serves a network that delivers.** -/
theorem complete_on (hc : B.cor = P.cor) (hA : Admits Γ B) (uY : List HY) (S : Src Pt Pb X A C) (hS : Still S) (ρ : Rule Pt Pb In Sl O)
    (hρ : ∀ q l, ρ.may q l → Fits Γ q P Z B l) {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {ν}
    (h : Realizes δ ((fair B Z.quo ρ.cap).on S) ν R) :
    Realizes δ (sessions Γ P.cor ρ B.x0 uY S) (netOn Γ P ν) (scheme Γ P Z uY R) :=
  ((late_complete Γ P Z B hc hA uY S hS ρ hρ).trans (((h.under proc).parL (oracle uY)).under (run Γ P Z))).mono
    (le_of_eq' (Rat.zero_add δ))

/-- With at most f corrupt members and T + f ≤ |W|, the honest members of W are a quorum. -/
theorem honest_quorum {cor : Pt → Bool} {W : List Pt} {T f : Nat} (hn : W.Nodup) (hf : (W.filter cor).length ≤ f) (h : T + f ≤ W.length) :
    Quo.atLeast T W (honest cor W) :=
  ⟨hn.filter _, fun _ x => (List.mem_filter.1 x).1, by have := Comp.Late.len_split W cor; unfold honest; omega⟩
/-- Sets of w ≤ m holders and quorums of T that the honest members can form and that meet the count exist iff m > 3f + e. -/
theorem quorum_size_resets (m f e : Nat) : (∃ T w, w ≤ m ∧ T + f ≤ w ∧ m + f + e < 2 * T) ↔ 3 * f + e < m :=
  ⟨fun ⟨_, _, a, b, c⟩ => by omega, fun h => ⟨m - f, m, by omega, by omega, by omega⟩⟩

variable {K : Type} [CommRing K] [Mod K X] [Mod K O]
/-- **Shamir shares of degree d, quorums of T, silent corrupt members.** With T ≥ d + f + 1, sessions whose quorum is the set of the
honest members of W complete, whatever test use the parties make on holders and set. The network reads the tags and no share. -/
theorem shamir_complete (use : List Pt → List Pt → Prop) (res : Pt → Bool) {bad : List Pt} {pt inv : Pt → K} {T d f : Nat}
    (hc : B.cor = P.cor) (hL : Lss.Linear K B) (hA : Admits Γ B) (hd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1)
    (hb : ∀ j, P.cor j = true → j ∈ bad) (h2 : bad.length ≤ f) (hT : d + f + 1 ≤ T) (uY : List HY)
    (S : Src Pt Pb X A C) (hS : Still S) :
    let Sh := Lss.shamir (fun _ => 0) (fun _ => d) pt inv fun _ => bad
    let Z : Par Pt := ⟨use, Quo.atLeast T, res, false⟩
    let ρ : Rule Pt Pb In Sl O := ⟨fun q l => (∃ H, Γ.W q.a q.p = some H ∧ use H q.W) ∧ B.Q q.W ∧ q.W.Nodup ∧ P.ok q.W ∧
      T + f ≤ q.W.length ∧ q.V = honest P.cor q.W ∧ (∀ i ∈ q.V, (i, q.m, none) ∈ l) ∧ 0 < q.d, fun _ _ => True, none⟩
    Realizes 0 (sessions Γ P.cor ρ B.x0 uY S)
      (netOn Γ P ((Lss.relay Sh B.cor (fun i r V e => (i, r, V, e)) A C).comp (((Lss.reading Pt Pt X A C).left _ _).right _ _)))
      (scheme Γ P Z uY (Quo.engine Sh B (Quo.atLeast T) ((Lss.deal Sh B.cor B.x0).on S))) := by
  intro Sh Z ρ
  have few : ∀ V : List Pt, V.Nodup → (V.filter P.cor).length ≤ f := fun V n =>
    Nat.le_trans (Comp.Late.len_le (n.filter _) fun j m => hb j (List.mem_filter.1 m).2) h2
  refine complete_on Γ P Z B hc hA uY S hS ρ (fun q l ⟨a, b, c, o, n, v, ap, z⟩ => ?_) (Quo.quorum_serves_sh
    (Lss.shamir_quorum (Q := fun V => ∃ W, B.Q W ∧ Quo.atLeast T W V) (fun i j x _ => hd i j x) fun V ⟨W, q, a⟩ => ⟨a.1, 0, fun _ _ => rfl, by
      have := Quo.honest_len a.1 (fun _ y => y) (few V a.1); have := a.2.2; rw [hc]; omega⟩) hL none S)
  have k : Quo.atLeast T q.W q.V := v ▸ honest_quorum c (few _ c) n
  exact ⟨a, o, b, k.2.1, k, k.1, fun i m _ => .inl (ap i m), z⟩

end Frm.Late
