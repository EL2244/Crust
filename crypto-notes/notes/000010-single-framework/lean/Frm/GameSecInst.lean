import Frm.GameSec
import Frm.DlMain
namespace Frm.Sec
open Skel Skel.Prog Skel.Dist Comp Frm.Ev Frm.Std Lean.Grind
variable {Pt Rw Pb In HX HY K Out Q Y A C Nm L X O : Type}

variable [CommRing K] [Mod K X] [Mod K O]
theorem lss_live (S : Lss.Par Pt Rw K) (B : BoxPar Pt X O) {Z : Src Pt Pb (Rw → X) A C} (hi : Z.init.mass = 1)
    (h : Lss.Full Z.hon) (h' : Lss.Full Z.adv) (u : Nat) : Live (Lss.engine (L := L) S B Z) any anyA any (fun _ => 0) u := by
  have hp := Lss.parties_full (L := L) S B h
  have e : (Z.par (Lss.tags B.cor (Lss.Msg Pt Rw L X O))).hon = Lss.both Z.hon (Lss.tgH B.cor) := Lss.par_hon _ _
  rw [← e] at hp
  refine Live.plain (R := Lss.engine S B Z) ?_ hp.1 (fun s q => ?_) u
  · exact (Unif.map_mass _ _).trans (mass_bind_supp hi fun _ _ => (Unif.map_mass _ _).trans (mass_pure _))
  rcases q with q | a | _
  · exact (Unif.map_mass _ _).trans (hp.2 s q)
  · exact (Unif.map_mass _ _).trans ((Unif.map_mass _ _).trans (h' _ a))
  · exact (Unif.map_mass _ _).trans ((Unif.map_mass _ _).trans (mass_pure _))
/-- **Openings on an ordinary dealer do not stop.** -/
theorem dealer_live (S : Lss.Par Pt Rw K) (B : BoxPar Pt X O) {U : Dist (Nat → X)} {gen : Dist X} {pub : X → Pb} {D mk}
    (hU : U.mass = 1) (hg : gen.mass = 1) (hD : ∀ k, (D k).mass = 1) (n u : Nat) :
    Live (Lss.engine (L := L) S B (Dl.dealer S B.cor U gen pub D mk n)) any anyA any (fun _ => 0) u := by
  have e : ∀ co g, (Dl.ensure U co g).mass = 1 := fun co g => by
    unfold Dl.ensure; split; exact (Unif.map_mass _ _).trans hU; exact mass_pure _
  refine lss_live S B ?_ (fun _ _ => ?_) (fun t q => ?_) u
  · exact (Unif.map_mass (stdSrc gen pub D mk n).init _).trans ((Unif.map_mass gen _).trans hg)
  · simp only [Dl.dealer, stdSrc, E_map, E_pure]
  show ((Dl.dealer S B.cor U gen pub D mk n).adv t q).mass = 1
  rcases q with ⟨_ | g, j⟩ | (_ | i | ⟨g, W⟩ | ⟨g, i⟩) <;> simp only [Dl.dealer]
  · split; exact (Unif.map_mass _ _).trans (e _ _); exact mass_pure _
  · exact mass_pure _
  · exact (Unif.map_mass _ _).trans (mass_pure _)
  · exact (Unif.map_mass _ _).trans (e _ _)
  · split; exact mass_bind_supp (hD _) fun _ _ => (Unif.map_mass _ _).trans hU; exact mass_pure _
  · refine (Unif.map_mass _ _).trans ?_; simp only [stdSrc]; split <;> exact mass_pure _

theorem Tot.weaken {Q A α : Type} {ok ok' : Q → Prop} {sh : Q → A → Prop} {T : Prog Q A α} {R} (h : Tot ok sh T R)
    (w : ∀ q, ok q → ok' q) : Tot ok' sh T R := by
  induction T with
  | ret x => exact h
  | ask q k ih => exact ⟨w q h.1, fun a s => ih a (h.2 a s)⟩
  | coin d k ih => exact ⟨h.1, fun b s => ih b (h.2 b s)⟩

/-- The evaluation class on shares from an ordinary dealer of the key k with uniform coefficients from u. -/
noncomputable def dealtEval (Nm : Type) (E : Lev X Pb In O Out HX HY) (once : Bool) (P : Pol Pt) (uY : List HY) (S : Lss.Par Pt Rw K)
    (Qs : List Pt → Prop) (u : List X) (mk : List Pt → Pb) (k : X) :=
  scheme (E.prg (Nm := Nm) once 0) P uY (Lss.engine S (linBox K P.cor Qs 0)
    (Dl.dealer S P.cor (Lss.coins K (unif u) (S.dim 0)) (.pure k) E.pub (fun _ => .pure 0) mk 0))
noncomputable def dealtSim (Nm : Type) (E : Lev X Pb In O Out HX HY) (once : Bool) (P : Pol Pt) (S : Lss.Par Pt Rw K)
    (Qs : List Pt → Prop) (u : List X) (mk : List Pt → Pb) :=
  (((((((Dl.simD (R := Rw) (Pb := Pb) P.cor (Lss.coins K (unif u) (S.dim 0))).left _ _).right _ _).comp (Lss.sim S P.cor _ _)).left HX HY).right _ _).comp
    (simRun (E.prg (Nm := Nm) once 0) P (linBox K P.cor Qs 0) _ _)).comp (simStd (E.prg once 0) P mk (fun _ => none) 0 E.sim)

/-- **Secrecy of the evaluation class on a linear sharing with an ordinary dealer**, with no loss: the advantage of each T is at most that
of one explicit adversary in the single-party game. -/
theorem dealt_secret (E : Lev X Pb In O Out HX HY) (Z : Sec X In Q Y HX HY) (hZ : ∀ k b q, Tot any anyA (Z.chal k b q) fun _ => True)
    (once : Bool) (P : Pol Pt) {uY : List HY} (hY : uY ≠ []) (S : Lss.Par Pt Rw K) (Qs : List Pt → Prop) (hc : ∀ i, S.com i = 0)
    (hS : S.Hides P.cor) (hQ : S.Quorum P.cor Qs) {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (mk : List Pt → Pb) {T}
    (t : Tot any anyA T fun _ => True) (b b' : Bool) :
    let R := dealtEval Nm E once P uY S Qs u mk
    let B := Z.toSingle P once (((dealtSim Nm E once P S Qs u mk).right _ _).absorb T)
    Z.real P once E.gen R T b - Z.real P once E.gen R T b' ≤ Z.single E.alg uY B b - Z.single E.alg uY B b' := by
  have := engine_secret P (F := E.alg) Z (linBox K P.cor Qs 0) rfl (fun _ _ h => h.reads) 0 hY Rat.le_refl Rat.le_refl
    (E.shape (Nm := Nm) once 0) (E.outSim once 0 (fun _ => .pure 0) mk uY) (u := 0)
    (fun k _ => ⟨Lss.lss_of S (linBox K P.cor Qs 0) hS hQ (fun _ _ h => h) (Dl.dealer_realizes hc hS (Dl.fair_unif S hn hm)),
      dealer_live S _ (Lss.coins_mass (mass_unif (List.ne_nil_of_mem (hm 0))) _) (mass_pure _) (fun _ => mass_pure _) 0 0⟩) hZ
    (Tot.weaken t fun q _ => by rcases q with _ | _ | _ | _ | _ <;> trivial)
    (by rw [show Sum.elim _ _ = fun _ => 0 from funext fun q => by rcases q with _ | _ | _ | _ | _ <;> rfl]; exact budget_zero _ _) b b'
  refine Rat.le_trans this (le_of_eq' ?_)
  rw [show (2 : Rat) * (0 + (0 : Nat) * 0) = 0 by simp]
  exact Rat.add_zero _

end Frm.Sec
