import Frm.LssTagServe
import Frm.LssTagInst
import Frm.LssServeInst
import Frm.DlVsServe
namespace Frm.Tag
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Sum Frm.Dl Frm.Arr

/-- The parties for openings refuse a list that lacks a tag, and change nothing. -/
theorem refuses_open {Pt R K Pb L X O σ : Type} [CommRing K] [Mod K X] [Mod K O] (S : Par Pt R K) (B : BoxPar Pt X O)
    (V : Req Pt L X O → Prop) (st : SS σ Pt Pb (R → X)) :
    Refuses B.cor (partiesV (Pb := Pb) S B V) (openShape Pt R L X O) st fun _ => True :=
  ⟨trivial, fun _ _ _ => always_true _, fun _ _ _ => always_true _, fun (t : Pt → St Pt R Pb L X O) q y l k _ e n G => by
    cases e
    change (Bool × (Pt → St Pt R Pb L X O)) × (σ × List (Pt × Msg Pt R L X O)) → Rat at G
    show ((paV S B V t q).run _ _).E G = G ((false, t), (y, l))
    unfold paV paN onList
    split
    · split
      · exact E_ret ..
      · next c =>
        have : ¬ ∀ j ∈ q.2.1.W.filter (· ≠ q.1), B.cor j = true ∨ (j, q.2.1, q.2.2 j) ∈ l := fun z => n ⟨by simpa using c, z⟩
        split
        · simp only [E_run_map, E_bothR, E_checkEach, eq_false this, decide_false, Bool.false_eq_true, if_false, put_id]
        · simp only [E_run_map, E_ret, put_id]
    · exact E_ret ..⟩

variable {Pt F Pb L X O A C : Type} [Field F] [Mod F X] [Mod F O] {lam f : Nat} {all : List Pt} {uK : List F}
  {w : List (Fin lam → Pt → O)} {pt inv : Pt → F} {bad : List Pt} (B : BoxPar Pt X O) {u : List X} {Y : Src Pt Pb X A C}
  (Z : Born Y.init Y.hon Y.adv)
/-- **Shamir openings on the ordinary dealer with tags from dealt keys serve** among 2f + 1 parties: the system of opens_ordinary,
with lists taken for all requests among allowed sets. -/
theorem opens_serve (h : Full F all uK w) (hm : ∀ x, x ∈ u) (few : Few f pt inv bad B.cor) (hQ : ∀ W, B.Q W → Big (2 * f + 1) W)
    (hL : Linear F B) {V : Req Pt L X O → Prop} (hV : ∀ r, B.Q r.W → V r) (cap : Option Nat) :
    Realizes 0 ((fair B (fun W U => B.Q W ∧ U = W) cap).on Y)
      ((relay (sham f pt inv []) B.cor (fun i r _ e => (i, r, e)) A C).comp
        (bring F (linear F lam Prod.fst Prod.snd) B.cor (openShape Pt Pt L X O) _ _))
      (opens (sham f pt inv []) B all uK w V (ordinary f pt inv B.cor u Z)) := by
  have q : (sham f pt inv []).Quorum B.cor B.Q := few.quorum hQ
  have a := serves (S := sham f pt inv []) (quo := (fun W U => B.Q W ∧ U = W)) (mk := fun i r _ e => (i, r, e))
    (dealerDeals B.cor B.x0 Y Z (fun _ => rfl) (unif_coins_mass (K := F) hm f)) (net := paV (sham f pt inv []) B V)
    (fun r ps i V' e T ci o ts tg σ st s G => by
      obtain ⟨k, rfl⟩ : B.Q r.W ∧ V' = r.W := ts.2.2.1
      simp only [paV, hV r k, paN, ci, Bool.false_eq_true, if_false, onList, o, ts.2.2.2, and_self, if_true, E_run_map, E_bothR,
        E_checkEach, eq_true tg, decide_true]) (fun _ ⟨W, k, e⟩ => q _ (e.2 ▸ k)) hL cap
  exact (a.trans (macs_serve (Mac.keyLaw_mass all (List.ne_nil_of_mem (h.fld.2 0)) lam)
    (mass_unif (List.ne_nil_of_mem (h.tgs.2 fun _ _ => 0))) (fits_open _ B V) _ (refuses_open _ B V _))).mono (le_of_eq' (Rat.add_zero 0))
end Frm.Tag

namespace Frm.Mac
open Comp Lean.Grind Frm.Lss Frm.Arr
variable {Pt F Pb L X O A C : Type} [Field F] [Mod F X] [Mod F O] {f : Nat} (lam : Nat) {pt : Pt → F} {B : BoxPar Pt X O}
  {all : List Pt} {uK : List F} {u : List X} {Y : Src Pt Pb X A C} (Z : Dl.Born Y.init Y.hon Y.adv)
/-- **MAC openings on the ordinary dealer with a cap of n deliveries serve**, for each n: the system of openings_le. -/
theorem openings_serve (h : Setting f pt B all uK u) (n : Nat) :
    let S := shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => []
    Realizes 0 ((fair (L := L) B Late.whole (some n)).on Y) (relay S B.cor (fromHoldings S B.cor) fun a => inR (call a))
      (openings f lam pt B all uK u Z L) :=
  Le.trans0 (serves_field f lam n h.nz h.inj B h.pts.2 h.few h.sets h.lin (List.ne_nil_of_mem (h.fld.2 0))
    (List.ne_nil_of_mem (h.val.2 0)) Z) (Le.simu _ (cap_both _ B lam n _).2)
end Frm.Mac
