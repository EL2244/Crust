import Frm.AdPadTop
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Arith Unif
open Frm.Ad.Mv (AllN vA vH vA_who vA_log vA_src E_look vH_box)
open Frm.Ad.Sum (ofMod Done)
section
variable {K Pt Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {B : BoxPar Pt X O} {S : Src Pt Pb X A C} {val : S.σ → Nat → X}

/-- Requests as in F_open on the records below m. No party gets a value. -/
@[reducible] noncomputable def asks (L : Type) (B : BoxPar Pt X O) (m : Nat) (hS : Fixed S val) :
    Host Pt (Rq L B) (Fin m → Unit → X) (BH Pt L X O) (BB Pb O) A C where
  σ := BSt Pt Pb L X O × S.σ
  init := S.init.map fun s => (⟨fun _ => none, [], []⟩, s)
  hon c := ((box (par B c)).on S).hon
  adv _ s a := (S.adv s.2 a).map fun r => (r.1, (s.1, r.2))
  val s := fun g _ => val s.2 g
  log s := adm B (Mac.Vs.names s.1)
  keepH c s q r h := by
    obtain ⟨z, hz, rfl⟩ := supp_map (d := (bh B c s.1 q).run S.hon s.2) h
    have := box_supp hS hz
    exact ⟨by simp only [this.1], adm_mono this.2.1⟩
  keepA c s q r h := by
    obtain ⟨y, hy, rfl⟩ := supp_map h
    exact ⟨by simp only [hS.adv _ _ _ hy], fun _ h => h⟩
/-- Simulator for `asks`: it passes the log and the revealed values on, and allows no delivery. -/
@[reducible] noncomputable def asksSim (L : Type) (B : BoxPar Pt X O) (A C : Type) :
    Simu ((Sum.IA (Rq L B) ⊕ A) ⊕ Unit) ((Sum.IC Pt (Rq L B) (Unit → O) ⊕ C) ⊕ List Pt)
      ((VN Pt L X O ⊕ A) ⊕ Unit) ((VD Pt L X O ⊕ C) ⊕ List Pt) :=
  ⟨Unit, (), fun _ q => match q with
    | .inl (.inl .log) => .ask (.inl (.inl .log)) fun b => match b with
      | .inl (.inl (.log l)) => .ret (.inl (.inl (.log (adm B l))), ())
      | _ => Prog.fail
    | .inl (.inl (.look r)) => Mv.look r.1 fun o => .ret (.inl (.inl (.val (o.map fun y _ => y))), ())
    | .inl (.inr a) => .ask (.inl (.inr a)) fun b => match b with | .inl (.inr y) => .ret (.inl (.inr y), ()) | _ => Prog.fail
    | .inr _ => .ask (.inr ()) fun a => match a with | .inr c => .ret (.inr c, ()) | _ => Prog.fail⟩
theorem asks_vbox {N : Type} {m : Nat} [IntModule N] [IntModule (Fin m → Unit → X)] [IntModule (Unit → O)]
    (P : Sum.Par Pt (Rq L B) N (Fin m → Unit → X) (Unit → O)) (hP : ∀ l, P.W l = l.1.W ∧ ∀ x, P.φ l x = fun o => l.1.fn (ext K (x · o)))
    (hL : Below K B m) (fit : List Pt → Prop) (hS : Fixed S val) :
    Realizes 0 (sums P fit (asks L B m hS)) (asksSim L B A C) (vboxA fit B S) := by
  refine Le.of_sim (fun (s : VS S L O) (t : Unit × VS S L O) => t.2 = s ∧ Tidy B s.2.1 (val s.2.2)) 
    (fun (f : VS S L O → Rat) (f' : Unit × VS S L O → Rat) h _ => ?_)
    (fun ⟨c, b, σ⟩ ⟨(u : Unit), t⟩ q ⟨e, g⟩ (f : _ × VS S L O → Rat) (f' : _ × Unit × VS S L O → Rat) k _ => ?_)
    fun ⟨c, b, σ⟩ ⟨(u : Unit), t⟩ q ⟨e, g⟩ (f : _ × VS S L O → Rat) (f' : _ × Unit × VS S L O → Rat) k _ => ?_
  · show ((S.init.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), s)).map fun s => (([] : List Pt), s)).E f ≤
      (((S.init.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), s)).map fun s => (([] : List Pt), s)).map fun s => ((), s)).E f'
    simp only [E_map]
    exact E_mono _ fun _ => h _ _ ⟨rfl, fun _ _ x => (nomatch x), fun _ x => nomatch x⟩
  · cases e
    show (vH fit B S (c, b, σ) q).E f ≤ ((vH fit B S (c, b, σ) q).map fun r => (r.1, (u, r.2))).E f'
    rw [E_map]
    cases q with
    | inl q =>
      rw [vH_box, vH_box]
      exact E_mono_supp fun r hr => k _ _ _ ⟨rfl, (box_supp hS hr).1 ▸ (box_supp hS hr).2.2 g⟩
    | inr i =>
      show (if fit (i :: c) then Dist.pure ((.inr () : BB Pb O ⊕ Unit), (i :: c, b, σ)) else .zero).E f ≤
        (if fit (i :: c) then Dist.pure ((.inr () : BB Pb O ⊕ Unit), (i :: c, b, σ)) else .zero).E _
      split
      · rw [E_pure, E_pure]; exact k _ _ _ ⟨rfl, g⟩
      · rw [E_zero_dist, E_zero_dist]; exact Rat.le_refl
  · cases e
    show (lo P fit (asks L B m hS) (c, b, σ) q).E f ≤ (wrap (asksSim L B A C).step (vA fit B S) (u, (c, b, σ)) q).E f'
    rw [E_wrap]
    rcases q with ((_ | r) | a) | _
    · simp only [lo_log, asksSim, E_ask, vA_log, E_ret]; exact k _ _ _ ⟨rfl, g⟩
    · have d : Done P c (adm B (Mac.Vs.names b)) r ↔ AllN c (Mac.Vs.names b) r.1 := by simp only [Done, AllN, (hP r).1, mem_adm]
      have : kn P (asks L B m hS) (c, b, σ) r = (if AllN c (Mac.Vs.names b) r.1 then some (r.1.fn (b.c.val B.x0)) else none).map fun y _ => y := by
        show (if Done P c (adm B (Mac.Vs.names b)) r then some (P.φ r fun a _ => val σ a) else none) = _
        simp only [d]; split
        · next a =>
          obtain ⟨j, hj, x⟩ := a.2
          rw [(hP r).2, g.fn hL (a.1 j hj x)]
          exact congrArg some (funext fun _ => fn_cut (hL _ _ r.2.2) _)
        · rfl
      simp only [lo_look, asksSim, E_look, E_ret, this]; exact k _ _ _ ⟨rfl, g⟩
    · simp only [lo_src, asksSim, E_ask, vA_src, E_ret]
      refine Rat.le_trans (le_of_eq' (E_map _ (S.adv σ a) _)) (E_mono_supp fun r hr => k _ _ _ ⟨rfl, hS.adv _ _ _ hr ▸ g⟩)
    · exact Rat.le_trans (le_of_eq' (lo_who P fit _ _ _)) (by simp only [asksSim, E_ask, vA_who, E_ret]; exact k _ _ _ ⟨rfl, g⟩)
end

section
variable {K Pt Pb L X O A C : Type} [Field K] [Mod K X] [Mod K O] [FinT Pt] [FinT X] [FinT O] {m g : Nat}
  {B : BoxPar Pt X O} {pt : Pt → K} {S : Src Pt Pb X A C} {val : S.σ → Nat → X}
instance : FinT Unit := ⟨[()], by simp, by simp⟩
/-- **Plain sums on shares**: a dealer shares the records with degree g, and each message is sent under pairwise pads. -/
noncomputable def plainSums (L : Type) (h : Degree K pt B m g) (hS : Fixed S val) (f : Nat) :=
  letI := ofMod K X; letI := ofMod K O
  engine (shamir L Unit h) (·.length ≤ f) (unifT _) (univ _) (asks L B m hS)
noncomputable def plainSim (L A C : Type) (h : Degree K pt B m g) :=
  letI := ofMod K X; letI := ofMod K O
  (sim (shamir L Unit h) (unifT _) (univ _) _ _).comp (asksSim L B A C)
/-- **Shares of degree g and pads realize sums under f ≤ g adaptive corruptions**, with no error, for many records and for requests
chosen during the run. The simulator inverts no map. -/
theorem shares_sums (h : Degree K pt B m g) (hS : Fixed S val) {f : Nat} (hf : f ≤ g) :
    Realizes 0 (plainSums L h hS f) (plainSim L A C h) (vboxA (·.length ≤ f) B S) := by
  letI := ofMod K X; letI := ofMod K O
  have a := pads_realize (P := shamir L Unit h) (fit := (·.length ≤ f)) (D := unifT _) (ps := univ _) (Z := asks L B m hS)
    (fun _ hc => shamir_safe h (Nat.le_trans hc hf)) unifT_add nodup_univ mem_univ
  exact (a.trans (asks_vbox (shamir L Unit h) (fun _ => ⟨rfl, fun _ => rfl⟩) h.maps _ hS)).mono (le_of_eq' (Rat.zero_add _))
end

end Frm.Ad.Pad

namespace Frm.Ad.W
open Comp
variable {Pt Pb In Sl X O HX HY A C A' C' : Type} {δ : Rat}
variable (Γ : Prg Pt Pb In Sl X O HX HY) (ok fit : List Pt → Prop) (B : BoxPar Pt X O) (hB : BoxPar.Reads B) (uY : List HY)
  {S : Src Pt Pb X A C} {R : Res (BH Pt (Lab Sl In) X O ⊕ Pt) (BB Pb O ⊕ Unit) A' C'} {σ}
include hB
/-- On any MPC layer for verified sums with adaptive corruptions, the variant with no echo realizes the ideal execution. -/
theorem noEcho_layer (h : Realizes δ R σ (vboxA fit B S)) :
    Realizes δ (schemeA Γ ok uY R) (((σ.left HX HY).right _ _).comp (simA Γ ok B A C)) (idealA Γ ok fit B.x0 uY S) := by
  have := (h.parL (oracle uY)).serial (runA Γ ok) (noEcho_adaptive Γ ok fit B hB uY S)
  rwa [Rat.add_zero] at this
end Frm.Ad.W

namespace Frm.Ad.Pad
open Skel Comp Lean.Grind Arith
variable {K Pt Pb In Sl X O HX HY Ky Out A C : Type} [Field K] [Mod K X] [Mod K O] [FinT K] [FinT Pt] [FinT X] [FinT O] {m g f : Nat}
  {B : BoxPar Pt X O} {pt : Pt → K} (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (uY : List HY)
/-- **Any program on shares, with no echo, under f ≤ g adaptive corruptions** realizes its ideal execution with error d / |K|. -/
theorem shares_program {S : Src Pt Pb X A C} {val} (h : Degree K pt B m g) (hS : Fixed S val) (hf : f ≤ g) (d : Nat) :
    Realizes (d * (card K : Rat)⁻¹) (W.schemeA Γ ok uY (shares _ h hS f d))
      ((((sharesSim _ A C h d).left HX HY).right _ _).comp (W.simA Γ ok B A C)) (idealA Γ ok (·.length ≤ f) B.x0 uY S) :=
  W.noEcho_layer Γ ok _ B (fun _ _ a => (h.maps _ _ a).1.reads) uY (shares_vbox h hS hf d)
/-- A scheme reduction of error ε on the standard source gives the EUF-CMA bound plus d / |K| + ε, for openings in any finite module. -/
theorem shares_cma (h : Degree K pt B m g) (hf : f ≤ g) (d : Nat) {gen pub D mk n} (F : Alg Ky Pb In Out HX HY) {τ ε}
    (h' : Realizes ε (ideal Γ (pol ok []) B.x0 uY (Std.stdSrc gen pub D mk n)) τ (F.res (pol ok []) Γ.once uY))
    (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forgeA ok Γ.once vf (W.schemeA Γ ok uY (shares _ h (stdEarly_fixed gen pub D mk n) f d)) T ≤
      cma F vf uY (Ev.toCma (τ.absorb (toStill Γ ok (·.length ≤ f)
        (((((sharesSim _ _ _ h d).left HX HY).right _ _).comp (W.simA Γ ok B _ _)).absorb T)))) + (d * (card K : Rat)⁻¹ + ε) :=
  W.noEcho_cma Γ ok _ B (fun _ _ a => (h.maps _ _ a).1.reads) uY (shares_vbox h (stdEarly_fixed gen pub D mk n) hf d) F
    (ideal_of_le (stdEarly_le _ _ _ _ _) h') vf T
end Frm.Ad.Pad
