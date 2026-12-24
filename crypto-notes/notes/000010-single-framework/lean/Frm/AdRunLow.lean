import Frm.AdDef
namespace Frm.Ad.Run
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C σ α : Type}

abbrev LH (Pt In Sl X O : Type) := BH Pt (Lab Sl In) X O ⊕ Pt
variable (π : Proto (SH Pt In HX ⊕ Pt) (SB Pb HY ⊕ Unit) ((Pt × Act Sl In) ⊕ Pt) (Unit ⊕ Option (Late.Phs Pt Pb In Sl X O))
    (LH Pt In Sl X O ⊕ HX) ((BB Pb O ⊕ Unit) ⊕ HY)) (uY : List HY)
  (hn : Step σ (LH Pt In Sl X O) (BB Pb O ⊕ Unit)) (ad : Step σ A C)
noncomputable def low : Step (σ × Table HX HY) (LH Pt In Sl X O ⊕ HX) ((BB Pb O ⊕ Unit) ⊕ HY) := fun s q => match q with
  | .inl h => (hn s.1 h).map fun r => (.inl r.1, (r.2, s.2))
  | .inr x => (lazy uY s.2 x).map fun r => (.inr r.1, (s.1, r.2))
noncomputable def top : Step (π.τ × (σ × Table HX HY)) ((SH Pt In HX ⊕ Pt) ⊕ (((Pt × Act Sl In) ⊕ Pt) ⊕ (A ⊕ HX)))
    ((SB Pb HY ⊕ Unit) ⊕ ((Unit ⊕ Option (Late.Phs Pt Pb In Sl X O)) ⊕ (C ⊕ HY))) := fun s q => match q with
  | .inl h => (wrap π.hon (low uY hn) s h).map fun r => (.inl r.1, r.2)
  | .inr (.inl n) => ((wrap π.net (low uY hn) s n).map fun r => (.inl r.1, r.2)).map fun r => (.inr r.1, r.2)
  | .inr (.inr (.inl a)) => (((ad s.2.1 a).map fun r => ((.inl r.1 : C ⊕ HY), (r.2, s.2.2))).map
      fun r => (.inr r.1, (s.1, r.2))).map fun r => (.inr r.1, r.2)
  | .inr (.inr (.inr x)) => (((lazy uY s.2.2 x).map fun r => ((.inr r.1 : C ⊕ HY), (s.2.1, r.2))).map
      fun r => (.inr r.1, (s.1, r.2))).map fun r => (.inr r.1, r.2)
theorem out_top (R : Res (LH Pt In Sl X O) (BB Pb O ⊕ Unit) A C) (T) (g : α → Rat) :
    (Prog.out T (π.on (R.par (oracle uY))).sys).E g = R.init.E fun s => (T.run (top π uY R.hon R.adv) (π.t0, (s, []))).E fun r => g r.1 := by
  have l : (R.par (oracle (HX := HX) uY)).hon = low uY R.hon := funext fun s => funext fun q => by cases q <;> rfl
  have e : (π.on (R.par (oracle uY))).sys.step = top π uY R.hon R.adv := funext fun s => funext fun q => by
    rcases q with h | n | a | x <;> simp only [top, ← l] <;> rfl
  rw [E_out, e]
  exact (E_map _ _ _).trans ((E_bind _ _ _).trans (E_congr _ fun s => (E_map _ _ _).trans (E_pure _ _)))
noncomputable def low0 (bx : Step σ (BH Pt (Lab Sl In) X O) (BB Pb O)) : Step (σ × Table HX HY) (RH Pt In Sl X O HX) (BB Pb O ⊕ HY) :=
  fun s q => match q with
  | .inl h => (bx s.1 h).map fun r => (.inl r.1, (r.2, s.2))
  | .inr x => (lazy uY s.2 x).map fun r => (.inr r.1, (s.1, r.2))
theorem up_low {bx} (h : ∀ s q G, (hn s (.inl q)).E G = (bx s q).E fun r => G (.inl r.1, r.2)) (p : RP Pt Pb In Sl X O HX HY α) (s G) :
    ((up p).run (low uY hn) s).E G = (p.run (low0 uY bx) s).E G := by
  induction p generalizing s with
  | ret y => simp only [up, Prog.run]
  | coin d k ih => simp only [up, Prog.run, E_bind]; exact E_congr _ fun b => ih b s
  | ask q k ih =>
    cases q with
    | inl q => simp only [up, Prog.run, E_bind, low, low0, E_map, h]; exact E_congr _ fun r => ih _ _
    | inr q => simp only [up, Prog.run, E_bind, low, low0, E_map]; exact E_congr _ fun r => ih _ _

end Frm.Ad.Run
