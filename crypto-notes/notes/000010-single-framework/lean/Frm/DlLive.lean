import Frm.MacLive
import Frm.DlInst
import Frm.DlGate
import Frm.LateMore
namespace Frm.Dl
open Skel Skel.Dist Comp Lean.Grind Frm.Lss
variable {Pt R K Pb In Sl L X O HX HY A C : Type}

theorem pick_mass {α : Type} {p : Prop} [Decidable p] {d e : Dist α} (hd : d.mass = 1) (he : e.mass = 1) :
    (if p then d else e).mass = 1 := by split <;> assumption

section variants
variable (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) {uY : List HY} (hY : uY ≠ []) {okA : A → Prop} {c : A → Nat} {n : Nat}
include hY
/-- **The parties with verified sums in place of the echo stop only where their MPC layer stops.** -/
theorem noEcho_live {E : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C} (l : Live E any anyA okA c n) :
    Live (Ad.W.scheme Γ P uY E) any anyA (Sum.elim any (Sum.elim okA any)) (Sum.elim free (Sum.elim c free)) n :=
  (l.par (live_oracle hY n)).on (Ad.W.run Γ P) (fun t q _ => by
    cases q with
    | hash x => exact (tot_call x).inR.map fun _ _ => trivial
    | approve a => trivial
    | key i => exact ⟨trivial, fun _ _ => trivial⟩) fun t q _ => by
    simp only [Ad.W.run]; split
    · trivial
    · refine Tot.map (R := fun _ => True) (Tot.map (R := fun _ => True) ?_ fun _ _ => trivial) fun _ _ => trivial
      unfold Ad.W.pstep; split
      · split
        · refine (tot_infos _ _).bind fun o _ => ?_
          split
          · split
            · exact tot_advance ..
            · trivial
          · trivial
        · trivial
      · split
        · refine ⟨trivial, fun b _ => ?_⟩; dsimp only; split
          · exact tot_advance ..
          · trivial
        · trivial
omit hY in
theorem tot_infosS (i : Pt) : ∀ l, Tot (Sum.elim any any) (sides anyA anyA) (Sum.infos i l : Sum.SP' Pt Pb In Sl X O HX HY _) fun _ => True
  | [] => trivial
  | _ :: l => ⟨trivial, fun a _ => by
    dsimp only; split
    · exact (tot_infosS i l).map fun _ _ => trivial
    · trivial⟩
omit hY in
theorem tot_advanceS (kind i a p W m cl) :
    Tot (Sum.elim any any) (sides anyA anyA) (Sum.advance Γ kind i a p W m cl) fun _ => True :=
  (tot_hp _).inR.bind fun o _ => by
    cases o with
    | none => trivial
    | some φ => dsimp only; split; trivial; exact ⟨trivial, fun _ _ => trivial⟩
/-- **The parties that act on reports stop only where their MPC layer for sums stops.** -/
theorem schemeS_live (kind : Nat → Sum.Kind) {E : Res (Sum.GH Pt (Lab Sl In) X O) (BB Pb O) A C} (l : Live E any anyA okA c n) :
    Live (Sum.schemeS Γ kind P uY E) any anyA (Sum.elim any (Sum.elim okA any)) (Sum.elim free (Sum.elim c free)) n :=
  (l.par (live_oracle hY n)).on (Sum.runS Γ kind P) (fun t q _ => by
    cases q with
    | hash x => exact (tot_call x).inR.map fun _ _ => trivial
    | approve a => trivial
    | key i => exact ⟨trivial, fun _ _ => trivial⟩) fun t q _ => by
    simp only [Sum.runS]; split
    · trivial
    · refine Tot.map (R := fun _ => True) ?_ fun _ _ => trivial
      unfold Sum.party; split
      · split
        · refine (tot_infosS _ _).bind fun o _ => ?_
          split
          · split
            · exact (tot_advanceS ..).map fun _ _ => trivial
            · trivial
          · trivial
        · trivial
      · split
        · exact (tot_advanceS ..).map fun _ _ => trivial
        · trivial
end variants

variable [CommRing K] [Mod K X]
theorem unif_coins_mass {u : List X} (hm : ∀ x, x ∈ u) (m : Nat) : (coins K (unif u) m).mass = 1 :=
  Lss.coins_mass (mass_unif (List.ne_nil_of_mem (hm (0 : X)))) m
omit [CommRing K] [Mod K X] in
theorem ensure_mass {U : Dist (Nat → X)} (hU : U.mass = 1) (co g) : (ensure U co g).mass = 1 :=
  pick_mass ((Unif.map_mass _ _).trans hU) (mass_pure _)
variable (S : Par Pt R K) (cor : Pt → Bool) {U : Dist (Nat → X)} (hU : U.mass = 1)
include hU
/-- **The dealer stops only where its source stops.** -/
theorem dealerG_live {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) {okA c n} (l : Live Y any anyA okA c n) :
    Live (dealerG S cor U Z) any anyA (Sum.elim any okA) (Sum.elim free c) n := by
  obtain ⟨I, h⟩ := l
  refine ⟨fun s m => I s.1 m, fun s => h.mono s.1, (Unif.map_mass _ _).trans h.mass, fun s hs => ?_, fun m s q i _ => ?_,
    fun m s q i o k => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := supp_map hs; exact h.init y hy
  · have := h.hon m s.1 q i trivial
    exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ⟨(this.2 y hy).1, trivial⟩⟩
  · rcases q with ⟨g, j⟩ | a
    · exact ⟨mass_pure _, fun r hr => by rw [supp_pure hr]; exact i⟩
    · have := h.adv m s.1 a i o k
      refine ⟨mass_bind_supp this.1 fun y _ => ?_, fun r hr => ?_⟩
      · split
        · exact (Unif.map_mass _ _).trans (ensure_mass hU _ _)
        · exact mass_pure _
      · obtain ⟨y, hy, hr⟩ := supp_bind hr
        split at hr
        · obtain ⟨_, _, rfl⟩ := supp_map hr; exact this.2 y hy
        · rw [supp_pure hr]; exact this.2 y hy
theorem dealerG_total {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) (l : Answers Y) : Answers (dealerG S cor U Z) :=
  (dealerG_live S cor hU Z l).weaken fun q _ => by cases q <;> exact ⟨trivial, Nat.le_refl _⟩
omit hU

variable [Mod K O] (B : BoxPar Pt X O)
section
variable {Y : Src Pt Pb (R → X) A C} (l : Answers Y)
include l
/-- **Openings on a source of shares that does not stop do not stop.** -/
theorem open_total : Answers (engine (L := L) S B Y) :=
  (engine_live S B l).weaken fun q _ => by rcases q with q | q | q <;> exact ⟨trivial, Nat.le_refl _⟩
end

end Frm.Dl
