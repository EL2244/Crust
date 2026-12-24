import Frm.GatCovMain
import Frm.GatQMain
namespace Frm.Sum
open Skel Comp Lean.Grind Frm.Lss
variable {Pt R K Pb L X M M' U O A C : Type} [CommRing K] [Mod K X] [Mod K M] [Mod K M'] [Mod K O]

attribute [instance] funMod
def Hom (K : Type) [CommRing K] [Mod K M] [Mod K M'] (f : M → M') : Prop := ∀ a b (r : K), f (a + Mod.smul r b) = f a + Mod.smul r (f b)
variable {S : Par Pt R K}
theorem Hom.row {f : M → M'} (h : Hom K f) (c : Nat) (x : M) (ρ : Nat → M) (k : R) :
    f (S.row c x ρ k) = S.row c (f x) (fun j => f (ρ j)) k :=
  lin_row (G := [0]) (φ := fun v => f (v 0)) ⟨fun a b r => h _ _ r, fun _ _ e => by rw [e 0 (List.mem_singleton.2 rfl)]⟩ c
    (fun _ => x) (fun _ => ρ) k
/-- The coefficients a recover values and products of two sharings, and constants are their own shares. -/
def Mult (S : Par Pt R K) (c : Nat) (B : List (Pt × R)) (a : Pt × R → K) : Prop :=
  S.Recovers c B a ∧ (∀ k, S.one c k = 1) ∧ ∀ j j', j < S.dim c → j' < S.dim c → ksum B (fun b => a b * S.mat c b.2 j * S.mat c b.2 j') = 0
theorem Mult.prod {c B a} (h : Mult S c B a) {β : M → M' → O} (h1 : ∀ y, Hom K (β · y)) (h2 : ∀ x, Hom K (β x)) (x ρ y σ) :
    msum K B (fun b => Mod.smul (a b) (β (S.row c x ρ b.2) (S.row c y σ b.2))) = β x y := by
  have kill : ∀ j, j < S.dim c → ∀ (z : O) (τ : Nat → O), msum K B (fun b => Mod.smul (a b * S.mat c b.2 j) (S.row c z τ b.2)) = 0 :=
    fun j hj z τ => by
      simp only [Par.row, Mod.smul_add, smul_msum, ← Mod.mul_smul, msum_add, h.2.1, Semiring.mul_one]
      rw [← ksum_smul, h.1.2 j hj, Mod.zero_smul, msum_swap, msum_congr (g := fun _ => 0) fun j' hj' => by
        rw [← ksum_smul, h.2.2 j j' hj (List.mem_range.1 hj'), Mod.zero_smul], msum_zero, madd_zero]
  have e : ∀ k, β (S.row c x ρ k) (S.row c y σ k) = S.row c (β x y) (fun j => β x (σ j)) k +
      msum K (List.range (S.dim c)) fun j => Mod.smul (S.mat c k j) (S.row c (β (ρ j) y) (fun j' => β (ρ j) (σ j')) k) := fun k => by
    rw [(h1 _).row, Par.row, h.2.1, Mod.one_smul, (h2 x).row]; simp only [(h2 _).row]
  simp only [e, Mod.smul_add, msum_add, smul_msum, ← Mod.mul_smul]
  rw [h.1.row, msum_swap, msum_congr (g := fun _ => 0) fun j hj => kill j (List.mem_range.1 hj) _ _, msum_zero, madd_zero]

variable {D : Dist U} {d : Dist O} (V : Cover K U M D d) (γ : GReq Pt L X O → Nat)
/-- The product of mask and errors is bilinear. -/
def Bilinear : Prop := (∀ e, Hom K (V.mul · e)) ∧ ∀ (l : List (Claim X O)) a, Hom K fun E : Claim X O → O => V.mul a (l.map E)
def MultSets (S : Par Pt R K) (co : List Pt → Pt × R → K) (Q' : GReq Pt L X O → Prop) : Prop :=
  ∀ x, Q' x → x.r.W.Nodup ∧ ∃ c, (∀ j ∈ x.r.W, S.com j = c) ∧ Mult S c (allRows S x.r.W) (co x.r.W)
/-- The piece of a party: the map on each of its rows, with the public weights. -/
def locP {Y L' : Type} (S : Par Pt R K) (co : List Pt → Pt × R → K) : Loc Pt R L' Y O :=
  fun y j v => piece S co y.r.W j fun k => y.r.fn fun g => v g k
def Below (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (y : LReq Pt L X M O) : Prop := ∃ x b, y = tr V γ x b ∧ Q' x ∧ x.Ok B
theorem adds_below {co} {B : BoxPar Pt X O} {Q' : GReq Pt L X O → Prop} (hL : Linear K B) (hV : Bilinear (X := X) V)
    (hC : Covered V γ Q') (hM : MultSets S co Q') : Adds S (locP S co) (Below V γ B Q') := by
  rintro _ ⟨x, b, rfl, q, ok⟩
  obtain ⟨nd, c, hc, mu⟩ := hM x q
  have lin := hL _ _ ok.1
  refine ⟨rfl, nd, ⟨c, hc⟩, fun j u v e => msum_congr fun k _ => ?_, fun val ρ => ?_⟩
  · have e1 : ∀ g ∈ x.r.G, (u g k).1 = (v g k).1 := fun g m => by rw [e g m]
    simp only [tr, lin.reads _ _ e1, errs, List.map_congr_left fun z m => congrArg (· + neg K z.2) ((hL _ _ (ok.2 z m)).reads _ _ e1)]
    by_cases g : x.gate = true
    · rw [e _ (hC x q g).1]
    · simp only [g, Bool.false_eq_true, if_false]
  · let ρ' : Nat → Nat → X × M := fun g j => ρ g j + Mod.smul (S.κ c j) (val g)
    have f1 : Hom K (Prod.fst : X × M → X) := fun _ _ _ => rfl
    have f2 : Hom K (Prod.snd : X × M → M) := fun _ _ _ => rfl
    have step : msum K x.r.W (fun j => locP S co (tr V γ x b) j fun g => S.share (ρ g) (val g) j) =
        msum K (allRows S x.r.W) fun z => Mod.smul (co x.r.W z) ((tr V γ x b).r.fn fun g => S.row c (val g) (ρ' g) z.2) := by
      rw [allRows, msum_flat]
      refine msum_congr fun j m => ?_
      rw [msum_map]
      exact msum_congr fun k hk => by simp only [Par.share, hk, if_true, hc j m, row_ell]; rfl
    refine step.trans ?_
    cases b with
    | false => simp only [tr, Bool.false_eq_true, if_false, smul_zero, msum_zero]
    | true =>
      simp only [tr, if_true, f1.row, f2.row, lin_row lin]
      by_cases g : x.gate = true
      · have er : ∀ k, errs K x (fun g => S.row c (val g).1 (fun j => (ρ' g j).1) k) = x.chk.map
            (S.row c (fun z : Claim X O => z.1 (fun g => (val g).1) + neg K z.2) (fun j z => z.1 fun g => (ρ' g j).1) k) := fun k =>
          List.map_congr_left fun z m => by
            rw [lin_row (hL _ _ (ok.2 z m)), (show Hom K (fun E : Claim X O → O => E z) from fun _ _ _ => rfl).row]
            simp only [Par.row, mu.2.1, Mod.one_smul]
            rw [Mod.add_assoc (K := K), Mod.add_assoc (K := K), Mod.add_comm (K := K) (neg K z.2)]
        simp only [g, if_true, Mod.smul_add, msum_add, mu.1.row, er]
        rw [mu.prod (β := fun a (E : Claim X O → O) => V.mul a (x.chk.map E)) (fun _ => hV.1 _) (hV.2 _)]; rfl
      · simp only [g, Bool.false_eq_true, if_false, mu.1.row]

/-- **An MPC layer for conditional sums.** Shares of the records and of one mask for each record, pads, and one message for each request. -/
theorem gate_realizes (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (hD : D.mass = 1) (hd : Flat K d) (hQ : ∀ W, ¬ B.Q W) (hL : Linear K B) (hS : S.Hides B.cor) (hV : Bilinear (X := X) V)
    (hC : Covered V γ Q') (hM : MultSets S co Q') (Z : Src Pt Pb X A C) :
    Realizes 0 ((gater V γ B Q').on (quadEngine K (locP S co) B.cor (Below V γ B Q') d
        ((deal S B.cor (B.x0, V.m0)).on (covered V Z))))
      (((quadSim S (locP S co) B.cor d A C).right _ _).comp (covSim V γ B.cor A C)) ((gbox B Q').on Z) :=
  Le.mono (Realizes.serial (gater V γ B Q') (quad_realizes S _ B.cor _ d _ hS (adds_below V γ hL hV hC hM) hd _)
    (cover_realizes V γ B Q' hD hd hQ (fun G φ h => (hL G φ h).reads) hC (fun x b q o => ⟨x, b, rfl, q, o⟩) Z))
    (le_of_eq' (Rat.add_zero 0))

end Frm.Sum
