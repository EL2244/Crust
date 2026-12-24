import Frm.LssLiveAll
import Frm.ConNetDef
import Frm.ConSplit
namespace Frm.Con
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss

section general
theorem live_tags {Pt : Type} (cor : Pt → Bool) (Z : Type) : Live (tags cor Z) any anyA any (fun _ => 0) 0 :=
  Live.plain (mass_pure _) (fun _ q => by cases q <;> exact mass_pure _) (fun _ _ => mass_pure _) 0
theorem dealer_answers {Pt Pb S : Type} {D : Dist (Pb × (Pt → S))} (hD : D.mass = 1) (cor : Pt → Bool) : Answers (dealer D cor) :=
  Live.plain (mass_pure _) (fun _ _ => mass_pure _) (fun s q => by
    simp only [dealer]; split
    · exact (Unif.map_mass _ _).trans hD
    all_goals exact mass_pure _) 0
end general

section loc
variable {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : LPrg Pt In N Im Rep Msg S Pb HX HY)
abbrev TotT {α : Type} (p : TP Pt In Rep HX HY α) : Prop := Tot (Sum.elim any any) (sides anyA anyA) p fun _ => True
theorem tot_send (i k s a n c) : TotT (send L i k s a n c) :=
  (tot_hp _).inR.bind fun _ _ => (Tot.left (Lss.tot_call _)).map fun _ _ => trivial
theorem tot_act (hL : L.law.mass = 1) (ok i k l s x) : TotT (act L ok i k l s x) := by
  cases x <;> simp only [act] <;> split
  · exact ⟨hL, fun _ _ => trivial⟩
  · trivial
  · split; exact tot_send ..; trivial
  · trivial
  · refine Tot.bind (R := fun _ => True) ?_ fun b _ => ?_
    · split; exact Tot.left (Lss.tot_check _ _); trivial
    · split; exact tot_send ..; trivial
  · trivial
/-- **Parties that run a local program on a dealing do not stop.** -/
theorem real_answers (P : Pol Pt) {D : Dist (Pb × (Pt → S))} {uY : List HY} (hL : L.law.mass = 1) (hD : D.mass = 1) (hY : uY ≠ []) :
    Answers (real L P D uY) := by
  refine Answers.of ((Live.par (dealer_answers hD _) ((live_tags _ _).par (live_oracle hY 0))).on (parties L P)
    (okH' := any) (sh' := anyA) (okN := any) (fun t q _ => ?_) fun t q _ => ?_) (fun _ => trivial) fun q => ?_
  · cases q with
    | hash x => exact (Lss.tot_call _).inR.inR.map fun _ _ => trivial
    | approve a => trivial
    | key i => exact (Tot.left (Lss.tot_call _)).map fun _ _ => trivial
  · simp only [parties]; split
    · trivial
    · refine (Tot.left (Lss.tot_call _)).bind fun o _ => ?_
      split
      · exact (tot_act L hL ..).inR.map fun _ _ => trivial
      · trivial
  · rcases q with _ | _ | _ | _ <;> exact ⟨trivial, rfl⟩
/-- The ideal execution of a local program does not stop. -/
theorem execC_answers (P : Pol Pt) {Y : Split Pt A X Pb S} {uY : List HY} (hL : L.law.mass = 1) (hg : Y.gen.mass = 1) (hY : uY ≠ []) :
    Answers (execC L P Y uY) := by
  refine Answers.of (((live_tags _ _).par (live_oracle hY 0)).on (machine L P Y)
    (okH' := any) (sh' := anyA) (okN := any) (fun t q _ => ?_) fun t q _ => ?_) (fun _ => trivial) fun q => ?_
  · cases q with
    | hash x => exact (Lss.tot_call _).inR.map fun _ _ => trivial
    | _ => trivial
  · simp only [machine]; split
    · trivial
    · exact ⟨hg, fun _ _ => trivial⟩
    · trivial
    · trivial
    · split
      · exact (tot_act L hL ..).map fun _ _ => trivial
      · trivial
    all_goals trivial
  · rcases q with _ | _ | _ <;> exact ⟨trivial, rfl⟩
end loc

variable {K X Y V In HX HY Pt J : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (P : Pol Pt) {uY : List HY}

abbrev TotN {α : Type} (p : NP Pt In Y HX HY α) : Prop :=
  Tot (Sum.elim any (Sum.elim any any)) (sides anyA (sides anyA anyA)) p fun _ => True
theorem tot_test (q) : TotN (test q : NP Pt In Y HX HY Bool) := (Tot.left (Lss.tot_call _)).map fun _ _ => trivial
theorem tot_echo (on s L) : TotN (echo on s L : NP Pt In Y HX HY Bool) := by
  unfold echo; split
  · exact (Tot.left (Lss.tot_check _ _)).inR
  · trivial
theorem tot_signer (hX : S.uX ≠ []) (early lam ok) (i : Pt) (y x l st q) : TotN (signer S early lam ok i y x l st q) := by
  cases q <;> simp only [signer] <;> split
  · exact ⟨mass_unif hX, fun _ _ => (Tot.left (Lss.tot_call _)).map fun _ _ => trivial⟩
  · trivial
  · refine (tot_test _).bind fun _ _ => ?_
    split; exact (Tot.left (Lss.tot_call _)).inR.map fun _ _ => trivial; trivial
  · trivial
  · refine (tot_echo ..).bind fun _ _ => ?_
    split; exact (Tot.left (Lss.tot_call _)).map fun _ _ => trivial; trivial
  · trivial
  · refine (tot_echo ..).bind fun _ _ => (tot_test _).bind fun _ _ => ?_
    split; exact (Lss.tot_call _).inR.inR.map fun _ _ => trivial; trivial
  · trivial
/-- **The rounds do not stop**, on a resource for the shares that does not stop. -/
theorem rounds_answers (early lam) (f : V → Y) {A C : Type} {R : Res Pt (Option (PK Pt Y × X)) A C} (hR : Answers R)
    (hX : S.uX ≠ []) (hY : uY ≠ []) : Answers (rounds S early lam P f uY R) := by
  have c : Live (coms (CLab Pt In) f) any anyA any (fun _ => 0) 0 :=
    Live.plain (mass_pure _) (fun _ _ => mass_pure _) (fun _ _ => mass_pure _) 0
  refine Answers.of ((Live.par hR (c.par ((live_tags _ _).par (live_oracle hY 0)))).on (signers S early lam P)
    (okH' := any) (sh' := anyA) (okN := any) (fun t q _ => ?_) fun t q _ => ?_) (fun _ => trivial) fun q => ?_
  · cases q with
    | hash x => exact (Lss.tot_call _).inR.inR.inR.map fun _ _ => trivial
    | approve a => trivial
    | key i => exact (Tot.left (Lss.tot_call _)).map fun _ _ => trivial
  · simp only [signers]; split
    · trivial
    · refine (Tot.left (Lss.tot_call _)).bind fun o _ => ?_
      split
      · exact (tot_signer S hX ..).inR.map fun _ _ => trivial
      · trivial
  · rcases q with _ | _ | _ | _ | _ <;> exact ⟨trivial, rfl⟩
theorem deal_mass {Pb : Type} {gen : Dist X} (pub : X → Pb) {uX : List X} (M : Pt → J → K) (js : List J) (ν : Pt → K)
    (hg : gen.mass = 1) (hX : uX ≠ []) : (linDeal gen pub uX M js ν).mass = 1 :=
  mass_bind_supp hg fun _ _ => (Unif.map_mass _ _).trans (prodF_mass _ (fun _ => mass_unif hX) _)
/-- The rounds do not stop on the dealer of a linear scheme that publishes the images of the shares. -/
theorem rounds_dealt_answers (early lam) (f : V → Y) (M : Pt → J → K) (js : List J) (ν : Pt → K) (hX : S.uX ≠ [])
    (hg : S.gen.mass = 1) (hY : uY ≠ []) :
    Answers (rounds S early lam P f uY (dealer (withImages S (linDeal S.gen S.φ S.uX M js ν)) P.cor)) :=
  rounds_answers S P early lam f (dealer_answers ((Unif.map_mass _ _).trans (deal_mass _ M js ν hg hX)) _) hX hY

end Frm.Con
