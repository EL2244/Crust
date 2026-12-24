import Frm.AdEngIdeal
namespace Frm.Ad.Eng
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Comp.Ad (recouple')
open Comp.Ls (simSys drawStep before_draw)
variable {K Pt Pb L X O A C α : Type} [CommRing K] [Mod K X] [Mod K O] {S : Sch K Pt X O} {B : BoxPar Pt X O} {D : Dist (Hid Pt X)}
  (R : Src Pt Pb X A C) {solve : List (((Nat → X) → O) × O) → Nat → X}

noncomputable def dH (S : Sch K Pt X O) (B : BoxPar Pt X O) : Step (BX Pt Pb L X O R.σ) (BH Pt L X O ⊕ Pt) (BB Pb O ⊕ Unit) :=
  (boxA S.fit B R).hon
omit [CommRing K] [Mod K X] [Mod K O] in
theorem dH_inl (c x q) : dH (L := L) R S B (c, x) (.inl q) = (bH R B c x q).map fun r => (.inl r.1, (c, r.2)) := rfl
omit [CommRing K] [Mod K X] [Mod K O] in
theorem dH_inr (c x i) : dH (L := L) R S B (c, x) (.inr i) =
    if S.fit (i :: c) then Dist.pure (.inr (), (i :: c, x)) else .zero := rfl
theorem drop_step (x : XS Pt Pb L X O R.σ) (y) (q) (h : y = (x.1, x.2.2)) (f f' : _ → Rat)
    (hf : ∀ a (t : XS Pt Pb L X O R.σ) t', t' = (t.1, t.2.2) → f (a, t) ≤ f' (a, t')) (_h0 : ∀ r, 0 ≤ f' r) :
    (sysB R S B (fun _ => catchUp S solve) x q).E f ≤ (simSys (step S A C (catchUp S solve)) (dH R S B) (dA R S B) y q).E f' := by
  subst h
  obtain ⟨t, d, c, x⟩ := x
  rcases q with (q | i) | q
  · simp only [sysB, simSys, Few.two, dH_inl, E_map]; exact E_mono _ fun _ => hf _ _ _ rfl
  · simp only [sysB, simSys, Few.two, dH_inr, E_map]
    split
    · rw [E_pure, E_pure]; exact hf _ _ _ rfl
    · rw [E_zero_dist, E_zero_dist]; exact Rat.le_refl
  · simp only [sysB, simSys, Few.two, E_map]; exact E_mono _ fun _ => hf _ _ _ rfl

theorem whole (hS : S.Ok B) (hD : S.Fair D) (hs : Solves B solve) (T : Prog (QQ Pt L X O A) (AA Pt Pb L X O C) α)
    (g : α → Rat) (hg : ∀ x, 0 ≤ g x) :
    ((((D.bind fun u => R.init.map fun s => ((⟨fun _ => none, fun _ => [], u, [], fun _ => []⟩ : Z Pt Pb L X O), s)).map
      fun s => (([] : List Pt), s)).bind (T.run (realS R S B))).map Prod.fst).E g ≤
    (((((R.init.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), s)).map fun s => (([] : List Pt), s)).map
      fun s => ((none : Option (Hid Pt X × Aux Pt L X O)), s)).bind
      (T.run (simSys (drawStep (step S A C (catchUp S solve)) (D.map fun u => (u, ([], [], fun _ => [])))) (dH R S B)
        (dA R S B)))).map Prod.fst).E g := by
  simp only [E_map, E_bind]
  rw [E_comm]
  refine E_mono _ fun s => Rat.le_trans ?_ (before_draw _ _ _ _ T _ g hg)
  let p0 : PX Pt Pb L X O R.σ := (([], [], fun _ => []), (nil0 (K := K), ([], (⟨fun _ => none, [], []⟩, s))))
  have one : ∀ u, D.Supp u → (T.run (realS R S B) ([], (⟨fun _ => none, fun _ => [], u, [], fun _ => []⟩, s))).E (fun r => g r.1) ≤
      (T.run (sysB R S B fun d t _ => shift (K := K) d t.1) (mk u p0)).E fun r => g r.1 := fun u hu =>
    run_sim (Rel R S B) (fun x y q h f f' hf _ => real_step R hS x y q h f f' hf) T _ _
      ⟨rfl, rfl, rfl, by rw [show shift (K := K) (mk u p0).2.1 (mk u p0).1.1 = u from shift_nil u]; exact Inv.start hS (hD.zero u hu)⟩
      _ _ (fun _ _ _ _ => Rat.le_refl) fun _ => hg _
  have two := recouple' D (Good S B D) (fun p => Kp K p.1.1 p.1.2.1) mk _ _ (fun p q => steps R hS hD hs p q) g T p0 (fun _ => 1)
    ⟨hS.start, hS.start, fun _ h => h, fun _ h => h, fun _ h => (by cases h), gap_nil _ _⟩ fun _ _ _ => rfl
  simp only [Rat.one_mul] at two
  refine Rat.le_trans (E_mono_supp one) ?_
  rw [two, E_map]
  exact E_mono _ fun u => run_sim (fun x y => y = (x.1, x.2.2)) (drop_step R) T _ _ rfl _ _ (fun _ _ _ _ => Rat.le_refl) fun _ => hg _

theorem ideal_eq {H B A C A' C' : Type} (X : Simu A' C' A C) (I : Res H B A C) : (X.on I).sys.step = simSys X.step I.hon I.adv := by
  funext s q; cases q <;> rfl
/-- **Dealer, tags and one-round openings realize F_open with adaptive corruptions**, on any source, with no error, if the simulator can
solve the opened linear equations. -/
theorem falls_realizes (S : Sch K Pt X O) (B : BoxPar Pt X O) (hS : S.Ok B) {D : Dist (Hid Pt X)} (hD : S.Fair D)
    {solve : List (((Nat → X) → O) × O) → Nat → X} (hs : Solves B solve) (R : Src Pt Pb X A C) :
    Realizes 0 (engine (L := L) S B D R) (sim S solve D A C) (boxA S.fit B R) := by
  intro α T g hg
  rw [Rat.add_zero, Prog.out, Prog.out, ideal_eq]
  exact whole R hS hD hs T g fun x => (hg x).1

noncomputable def byChoice (x0 : X) (l : List (((Nat → X) → O) × O)) : Nat → X :=
  if h : ∃ y, ∀ p ∈ l, p.1 y = p.2 then choose h else fun _ => x0
omit [CommRing K] [Mod K X] [Mod K O] in
theorem byChoice_solves (B : BoxPar Pt X O) (x0 : X) : Solves B (byChoice x0) := fun l _ h => by
  simp only [byChoice, h, dite_true]; exact choose_spec h

end Frm.Ad.Eng
