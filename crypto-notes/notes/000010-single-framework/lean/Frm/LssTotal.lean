import Frm.LssLive
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
variable {Pt R K Pb L X O σ : Type}

def Full {Q B : Type} (st : Step σ Q B) : Prop := ∀ s q, (st s q).E (fun _ => 1) = 1
theorem read_full {st : SS σ Pt Pb X} (h : Full st) (c : Cache Pb X) (i g s) : ((read1 c i g).run st s).E (fun _ => 1) = 1 := by
  simp only [read1, run, E_bind]
  exact (E_congr _ fun r => by rcases r with ⟨_ | x, t⟩ <;> simp only [run, E_pure]).trans (h s (i, g))
theorem readAll_full {st : SS σ Pt Pb X} (h : Full st) (i : Pt) (l : List Nat) : ∀ (c : Cache Pb X) s,
    ((readAll i l c).run st s).E (fun _ => 1) = 1 := by
  induction l with
  | nil => intro c s; simp only [readAll, run, E_pure]
  | cons g l ih =>
    intro c s
    simp only [readAll, E_run_bind]
    exact (E_congr _ fun r => by split <;> simp only [ih, run, E_pure]).trans (read_full h c i g s)
variable [CommRing K] [Mod K X] [Mod K O]
theorem parties_full (S : Par Pt R K) (B : BoxPar Pt X O) {st : SS σ Pt Pb (R → X)} (h : Full st) :
    Full (wrap (paH (L := L) S B) (both st (tgH B.cor))) ∧ Full (wrap (paN (L := L) (Pb := Pb) S B) (both st (tgH B.cor))) := by
  refine ⟨fun ⟨ps, s, T⟩ q => ?_, fun ⟨ps, s, T⟩ ⟨i, r, e⟩ => ?_⟩
  · cases q with
    | info i g => simp only [wrap, paH, onCall, E_map, E_run_map, E_bothL, read_full h]
    | opn i r =>
      simp only [wrap, paH, onCall, E_map, E_run_map]
      split
      · simp only [E_run_bind, E_bothL]
        exact (E_congr _ fun x => by
          split <;> simp only [E_run_map, E_bothR, call, run, tgH_send, E_bind, E_pure]).trans (readAll_full h i r.G _ s)
      · simp only [run, E_pure]
    | get i r => simp only [wrap, paH, onCall, E_map, E_run_map, run, E_pure]
  · simp only [wrap, paN, onList, E_map]
    split
    · simp only [run, E_pure]
    · simp only [E_run_map]; split <;> simp only [E_run_map, E_bothR, E_checkEach, run, E_pure]

end Frm.Lss
