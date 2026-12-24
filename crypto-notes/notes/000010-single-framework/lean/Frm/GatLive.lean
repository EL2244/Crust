import Frm.LssLiveAll
import Frm.PadsAll
namespace Frm.Sum
open Skel Skel.Dist Comp Lean.Grind Frm.Lss
set_option linter.unusedSectionVars false
variable {Pt R K Pb L X O A C A₂ C₂ : Type}

section
variable {Z : Src Pt Pb X A C} {okA : A → Prop} {c : A → Nat} {n : Nat} (l : Comp.Live Z any anyA okA c n)
include l
/-- A source with hidden values beside its records stops only where the source stops. -/
theorem withMask_live {U X' : Type} {D : Dist U} (hD : D.mass = 1) (emb : U → Nat → X → X') :
    Comp.Live (withMask Z D emb) any anyA okA c n := by
  obtain ⟨I, h⟩ := l
  refine ⟨fun s m => I s.2 m, fun s => h.mono s.2, mass_bind_supp hD fun _ _ => (Unif.map_mass _ _).trans h.mass, fun s hs => ?_,
    fun m s q i _ => ?_, fun m s q i o k => ?_⟩
  · obtain ⟨_, _, hs⟩ := supp_bind hs; obtain ⟨y, hy, rfl⟩ := supp_map hs; exact h.init y hy
  · have := h.hon m s.2 q i trivial
    exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by obtain ⟨y, hy, rfl⟩ := supp_map hr; exact ⟨(this.2 y hy).1, trivial⟩⟩
  · have := h.adv m s.2 q i o k
    exact ⟨(Unif.map_mass _ _).trans this.1, fun r hr => by obtain ⟨y, hy, rfl⟩ := supp_map hr; exact this.2 y hy⟩
end

variable [CommRing K] [Mod K X] [Mod K O]
/-- Pads over all of W do not stop. -/
theorem padsAll_live (cor : Pt → Bool) {d : Dist O} (hd : d.mass = 1) (n : Nat) :
    Comp.Live (padsAll (L := L) (X := X) K cor d) any anyA any free n :=
  Live.plain (mass_pure _) (fun s q => by
    simp only [padsAll]; split
    · exact mass_pure _
    · refine (Unif.map_mass _ _).trans ?_; split
      · exact mass_pure _
      · exact hd) (fun _ _ => mass_pure _) n

section
variable {Y : Src Pt Pb (R → X) A C} {okA : A → Prop} {c : A → Nat} {n : Nat} (l : Comp.Live Y any anyA okA c n)
  {P : Res (Pt × GReq Pt L X O) O A₂ C₂} {okP : A₂ → Prop} {cP : A₂ → Nat}
include l
/-- **Weighted shares under pads stop only where the source of shares or the pads stop.** -/
theorem summers_live (p : Comp.Live P any anyA okP cP n) (S : Par Pt R K) (co) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) :
    Comp.Live ((summers S co B Q').on ((Y.par (tags B.cor (Msg Pt R L X O))).par P)) any anyA
      (Sum.elim any (Sum.elim (Sum.elim okA any) okP)) (Sum.elim free (Sum.elim (Sum.elim c free) cP)) n :=
  ((l.par (tags_live B.cor n)).par p).on (summers S co B Q') (fun t q _ => by
    rcases q with q | ⟨i, x⟩
    · exact (tot_paH S B _ q).left.map fun _ _ => trivial
    · simp only [summers, sumH]; split
      · exact (tot_readAll i _ _).left.left.map fun _ _ => trivial
      · trivial) fun t q _ => by
    rcases q with q | ⟨i, x⟩
    · exact (tot_paN S B _ q).left.map fun _ _ => trivial
    · simp only [summers, sumN]; split
      · exact (tot_call _).inR.map fun _ _ => trivial
      · trivial
/-- **Local pieces under pads stop only where the source of shares or the pads stop.** -/
theorem quads_live (p : Comp.Live P any anyA okP cP n) (loc : Loc Pt R L X O) (cor : Pt → Bool) (Q' : GReq Pt L X O → Prop) :
    Comp.Live ((quads (K := K) loc cor Q').on (Y.par P)) any anyA (Sum.elim any (Sum.elim okA okP))
      (Sum.elim free (Sum.elim c cP)) n :=
  (l.par p).on (quads (K := K) loc cor Q') (fun t q _ => by
    rcases q with (⟨i, g⟩ | _ | _) | ⟨i, x⟩
    · exact (tot_read1 _ i g).left.map fun _ _ => trivial
    · trivial
    · trivial
    · simp only [quads, quadH]; split
      · exact (tot_readAll i _ _).left.map fun _ _ => trivial
      · trivial) fun t q _ => by
    simp only [quads, quadN]; split
    · exact (tot_call _).inR.map fun _ _ => trivial
    · trivial
variable {d : Dist O} (hd : d.mass = 1)
include hd
/-- The layer for sums with pads over all of W stops only where the source of shares stops. -/
theorem padEngineAll_live (S : Par Pt R K) (co) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) :
    Comp.Live (padEngineAll S co B Q' d Y) any anyA
      (Sum.elim any (Sum.elim (Sum.elim okA any) any)) (Sum.elim free (Sum.elim (Sum.elim c free) free)) n :=
  summers_live l (padsAll_live B.cor hd n) S co B Q'
/-- The layer for local pieces with pads over all of W stops only where the source of shares stops. -/
theorem quadEngineAll_live (loc : Loc Pt R L X O) (cor : Pt → Bool) (Q' : GReq Pt L X O → Prop) :
    Comp.Live (quadEngineAll K loc cor Q' d Y) any anyA (Sum.elim any (Sum.elim okA any)) (Sum.elim free (Sum.elim c free)) n :=
  quads_live l (padsAll_live cor hd n) loc cor Q'
end

variable {M U : Type} {D : Dist U} {d : Dist O} (V : Cover K U M D d) (γ : GReq Pt L X O → Nat)
/-- **The parties with masks stop only where the layer for sums below them stops.** -/
theorem gater_live (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) {E : Res (GH Pt (GReq Pt L X O × Bool) (X × M) O) (BB Pb O) A C}
    {okA c n} (l : Comp.Live E any anyA okA c n) :
    Comp.Live ((gater V γ B Q').on E) any anyA (Sum.elim any okA) (Sum.elim free c) n :=
  l.on (gater V γ B Q') (fun t q _ => by
    rcases q with (⟨i, g⟩ | _ | _) | ⟨i, x⟩
    · exact (tot_call _).map fun _ _ => trivial
    · trivial
    · trivial
    · simp only [gater]; split
      · exact (tot_call _).map fun _ _ => trivial
      · trivial) fun _ q _ => q.elim
variable [Mod K M] {Y : Src Pt Pb (R → X × M) A C} {okA : A → Prop} {c : A → Nat} {n : Nat} (l : Comp.Live Y any anyA okA c n)
  (hd : d.mass = 1) (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
include l hd
/-- The layer for conditional sums with pads over all of W stops only where the source of shares stops. -/
theorem gateEngineAll_live : Comp.Live (gateEngineAll V γ S co B Q' Y) any anyA (Sum.elim any (Sum.elim any (Sum.elim okA any)))
    (Sum.elim free (Sum.elim free (Sum.elim c free))) n :=
  gater_live V γ B Q' (quadEngineAll_live l hd _ _ _)

end Frm.Sum
