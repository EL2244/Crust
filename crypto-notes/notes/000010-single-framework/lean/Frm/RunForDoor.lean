import Frm.RunPins
namespace Comp.Pw
open Skel Skel.Prog Skel.Dist Unif Arith Classical
variable (K : Type) [FinT K] {H B A C Z : Type}

/-- R with a back door: for a uniform password in K, the adversary reads z of the state of R. -/
noncomputable def door (R : Res H B A C) (z : R.σ → Z) : Res H B (A ⊕ K) (C ⊕ Option Z) where
  σ := R.σ × K
  init := R.init.bind fun s => (unifT K).map (s, ·)
  hon s q := (R.hon s.1 q).map fun r => (r.1, (r.2, s.2))
  adv s q := match q with
    | .inl a => (R.adv s.1 a).map fun r => (.inl r.1, (r.2, s.2))
    | .inr w => .pure (.inr (if w = s.2 then some (z s.1) else none), s)
/-- Pass the calls of R, and refuse every password. -/
@[reducible] def shut (A C Z : Type) : Simu (A ⊕ K) (C ⊕ Option Z) A C :=
  ⟨Unit, (), fun _ q => match q with | .inl a => (call a).map fun c => (.inl c, ()) | .inr _ => .ret (.inr none, ())⟩
variable (R : Res H B A C) (z : R.σ → Z)
noncomputable def stD : Step (R.σ × K) (H ⊕ (A ⊕ K)) (B ⊕ (C ⊕ Option Z)) := (door K R z).sys.step
noncomputable def stS : Step (Unit × R.σ) (H ⊕ (A ⊕ K)) (B ⊕ (C ⊕ Option Z)) := ((shut K A C Z).on R).sys.step
theorem door_few (D : Prog (H ⊕ (A ⊕ K)) (B ⊕ (C ⊕ Option Z)) Bool) : ∀ s q, Budget (advCost H (Sum.elim (fun _ => 0) fun _ => 1)) D q →
    (unifT K).E (fun w => (D.run (stD K R z) (s, w)).E fun r => ind r.1) ≤
      (D.run (stS K R) ((), s)).E (fun r => ind r.1) + q * (1 / (card K : Nat)) := by
  have c : (0 : Rat) ≤ 1 / (card K : Nat) := div_nonneg' (by decide) Rat.natCast_nonneg
  have n : ∀ q : Nat, (0 : Rat) ≤ q * (1 / (card K : Nat)) := fun q => Rat.mul_nonneg Rat.natCast_nonneg c
  have pass : ∀ {β : Type} (d : Dist β) (q : Nat) (f : K → β → Rat) (g : β → Rat),
      (∀ b, d.Supp b → (unifT K).E (f · b) ≤ g b + q * (1 / (card K : Nat))) →
      (unifT K).E (fun w => d.E (f w)) ≤ d.E g + q * (1 / (card K : Nat)) := fun d q f g h => by
    rw [E_comm]
    refine Rat.le_trans (E_mono_supp h) ?_
    rw [E_add]; exact Rat.add_le_add_left.2 (E_le_const _ (n q) fun _ _ => Rat.le_refl)
  induction D with
  | ret x =>
    intro s q _; simp only [E_ret]
    have := E_le_const (unifT K) (f := fun _ => ind x) (ind_nonneg x) fun _ _ => Rat.le_refl
    have := n q; grind
  | coin d k ih => intro s q h; simp only [E_coin]; exact pass d q _ _ fun x hx => ih x s q (h x hx)
  | ask y k ih =>
    intro s q h
    rcases y with y | a | v
    · simp only [E_ask, stD, stS, door, E_map]; exact pass _ q _ _ fun x _ => ih _ x.2 q (h.2 _)
    · simp only [E_ask, stD, stS, door, E_map, wrap, E_run_map, E_call]; exact pass _ q _ _ fun x _ => ih _ x.2 q (h.2 _)
    · obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by have : 1 ≤ q := h.1; omega⟩
      have a := ih (.inr (.inr none)) s q (h.2 _)
      have e : (Prog.run (stS K R) (.ask (.inr (.inr v)) k) ((), s)).E (fun r => ind r.1) =
          ((k (.inr (.inr none))).run (stS K R) ((), s)).E fun r => ind r.1 := by
        simp only [E_ask, stS, E_map, wrap, E_ret]
      have l : (unifT K).E (fun w => (Prog.run (stD K R z) (.ask (.inr (.inr v)) k) (s, w)).E fun r => ind r.1) ≤
          (unifT K).E fun w => ind (decide (w = v)) + ((k (.inr (.inr none))).run (stD K R z) (s, w)).E fun r => ind r.1 :=
        E_mono _ fun w => by
          have p := E_nonneg ((k (.inr (.inr none))).run (stD K R z) (s, w)) (f := fun r => ind r.1) fun _ => ind_nonneg _
          have u := E_test_le_one ((k (.inr (.inr (some (z s))))).run (stD K R z) (s, w)) (test_ind fun r => r.1)
          refine Frm.leL ((E_ask _ _ _ _ _).trans ((E_map _ _ _).trans (E_pure _ _))) ?_
          by_cases x : v = w
          · subst x; simp only [if_true, decide_true, ind_true]; grind
          · have y : ¬ w = v := fun z => x z.symm
            simp only [if_neg x, y, decide_false, ind_false, Rat.zero_add]; exact Rat.le_refl
      rw [E_add, Mac.unif_point] at l
      rw [e, Rat.natCast_add]; grind
theorem door_leB (q : Nat) :
    LeB (Sum.elim (fun _ => 0) fun _ => 1) q (q * (1 / (card K : Nat))) (door K R z) ((shut K A C Z).on R) :=
  leB_iff.2 fun D b => by
    refine Frm.le2 ((E_out _ _ _).trans ((E_bind _ _ _).trans (E_congr _ fun _ => E_map _ _ _)))
      (congrArg (· + _) ((E_out _ _ _).trans (E_map _ _ _))) (Rat.le_trans (E_mono _ fun s => door_few K R z D s q b) ?_)
    rw [E_add]; exact Rat.add_le_add_left.2 (E_le_const _ (Rat.mul_nonneg Rat.natCast_nonneg
      (div_nonneg' (by decide) Rat.natCast_nonneg)) fun _ _ => Rat.le_refl)
end Comp.Pw

namespace Frm
open Skel.Prog Comp Classical Arith
variable {Pt Pb In Sl X O HX HY A C A' C' Z : Type} {δ : Rat}
/-- A bound on the layer for a budget of calls gives the premise of the theorems for one distinguisher. -/
theorem at_of_leB (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (uY : List HY) {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'}
    {σ : Simu A' C' A C} {I} {c : A' → Nat} {n : Nat} (h : LeB c n δ R (σ.on I)) {D}
    (b : Budget (advCost _ (Sum.elim (fun _ => 0) (Sum.elim c fun _ => 0))) D n) : RealizesAt (toLayer Γ P uY D) δ R σ I := by
  have := leB_iff.1 ((h.parL (oracle uY)).proto (run Γ P)) D b
  have e : ∀ Y : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C', Ev.pr ((run Γ P).on (Y.par (oracle uY))) D = Ev.pr Y (toLayer Γ P uY D) :=
    fun Y => (pr_proto _ _ D).trans (out_par Y _ _ _)
  rwa [e, e] at this
/-- **An MPC layer with an error for bounded distinguishers only.** F_open with a back door to any part z of its state, the key
among them, meets the premise with the error q/|K| for each distinguisher that tries q passwords. -/
theorem door_at (K : Type) [FinT K] (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (uY : List HY) (B : BoxPar Pt X O)
    (S : Src Pt Pb X A C) (z : ((box (L := Lab Sl In) B).on S).σ → Z) {q : Nat} {D}
    (b : Budget (advCost _ (Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 0))) D q) :
    RealizesAt (toLayer Γ P uY D) (q * (1 / (card K : Nat))) (Pw.door K ((box B).on S) z) (Pw.shut K _ _ Z) ((box B).on S) :=
  at_of_leB Γ P uY (Pw.door_leB K _ z q) b
end Frm
