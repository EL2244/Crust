import Frm.StdGuardTop
namespace Frm.Std.Ex
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt K HY α : Type}

/-- On the input true the program opens the key, and on the input false the constant c. -/
def prg (c : K) : Prg Pt Unit Bool (List Pt) K K Unit HY :=
  ⟨false, fun _ => [0], fun a _ => some a, fun _ _ m vs => .ret (match vs with | [] => some fun v => if m then v 0 else c | _ => none), c⟩
/-- The algorithm reveals nothing of the key. -/
def alg (gen : Dist K) : Alg K Unit Bool Unit Unit HY := ⟨gen, fun _ => (), fun _ _ => .ret ()⟩
theorem shape (c : K) : Shape (prg (Pt := Pt) (HY := HY) c) (fun _ => none) 1 where
  groups _ := rfl
  fresh _ _ h := nomatch h
  depth _ _ _ vs h := by cases vs with | nil => cases h | cons v l => rfl
  reads a p m vs := by
    cases vs with
    | nil => intro φ h v v' e; cases h; dsimp only; rw [e 0 (List.mem_singleton.2 rfl)]
    | cons v l => intro φ h; cases h
theorem total (gen : Dist K) (uY : List HY) : Total (alg gen) uY := fun _ _ _ _ => mass_pure _
/-- The condition holds on the input false. -/
theorem on_false (c : K) (gen : Dist K) (D mk) (uY : List HY) : OutSimOn (prg (Pt := Pt) c) (alg gen) (fun _ m => m = false) D mk
    (fun _ => none) 1 uY (fun _ _ _ _ => .ret [c]) 0 where
  key k a m τ _ v _ := by subst v; exact Close.refl _
  slot _ _ _ _ _ _ _ _ h := nomatch h

/-- A guard that calls H: the input true passes only if H answers y₀. -/
noncomputable def test (y₀ : HY) (_ : Unit) (m : Bool) : HP Unit HY Bool := if m then .ask () fun y => .ret (decide (y = y₀)) else .ret true
noncomputable abbrev lz (uY : List HY) := @lazy Unit HY (fun a b => propDecidable (a = b)) uY
noncomputable def left (uY : List HY) (y₀ : HY) (τ : Table Unit HY) : Rat := (lz uY τ ()).E fun r => ind (decide (r.1 = y₀))
theorem left_nonneg (uY : List HY) (y₀ : HY) (τ) : 0 ≤ left uY y₀ τ := E_nonneg _ fun _ => ind_nonneg _
theorem left_at {uY : List HY} (y₀ : HY) {τ r} (h : (lz uY τ ()).Supp r) : left uY y₀ r.2 = ind (decide (r.1 = y₀)) :=
  @E_lazy_some _ _ (fun a b => propDecidable (a = b)) _ _ _ _ (Run.lazy_ext h).1 _
theorem hit_left (gen : Dist K) (uY : List HY) (y₀ : HY) (k : K) (T : Prog (Unit ⊕ Bool) (HY ⊕ Option Unit) α) (τ) :
    hit (single (guardAlg (test y₀) (alg gen)) uY k) (fun _ q a => ∃ m o, q = .inr m ∧ a = .inr o ∧ Passes (fun _ m => m = false) k m o)
      T τ ≤ left uY y₀ τ := by
  induction T generalizing τ with
  | ret x => exact left_nonneg ..
  | coin d c ih => exact E_le_const _ (left_nonneg ..) fun b _ => ih b τ
  | ask q c ih =>
    rcases q with _ | _ | _
    · simp only [hit, single, E_map]
      refine E_mono_supp fun r h => ?_
      rw [if_neg (by simp), ← left_at y₀ h]; exact ih _ _
    · simp only [hit, single, E_map, guardAlg, alg, test, HP.prog, Prog.bind, Prog.map, E_ret, if_true, Bool.false_eq_true, if_false]
      rw [if_neg (by simp [Passes])]; exact ih _ _
    · simp only [hit, single, E_map, guardAlg, alg, test, HP.prog, Prog.bind, E_ask, if_true]
      refine E_mono_supp fun r h => ?_
      by_cases e : r.1 = y₀
      · simp [e, Prog.map, Prog.bind, E_ret, Passes, ind]
      · simp only [e, decide_false, Bool.false_eq_true, if_false, E_ret]
        rw [if_neg (by simp [Passes])]
        exact Rat.le_trans (ih _ _) (le_of_eq' ((left_at y₀ h).trans (by simp [e])))
/-- The soundness error of this guard, against each adversary, is at most the probability of y₀. -/
theorem test_sound (gen : Dist K) (uY : List HY) (y₀ : HY) (B : Unit → Prog (Unit ⊕ Bool) (HY ⊕ Option Unit) α) :
    unsound (guardAlg (test y₀) (alg gen)) uY (Passes fun _ m => m = false) B ≤ (unif uY).Pr fun y => decide (y = y₀) :=
  E_le_const _ (E_nonneg _ fun _ => ind_nonneg _) fun k _ =>
    Rat.le_trans (hit_left gen uY y₀ k _ []) (le_of_eq' (@E_lazy_none _ _ (fun a b => propDecidable (a = b)) _ _ _ rfl _))

theorem ar_z {a b : Rat} (h : a ≤ b) : 0 + ((0 : Nat) : Rat) * 0 + a ≤ b := by simpa using h
/-- The guarded program over F_open is the oracle of the guarded algorithm up to the probability of y₀. -/
theorem guarded (c : K) (gen : Dist K) {uY : List HY} (hY : uY ≠ []) (y₀ : HY) (P : Pol Pt) (B : BoxPar Pt K K) (hc : B.cor = P.cor)
    (hB : B.Reads) (D mk) (T : Prog _ _ α) : Close ((unif uY).Pr fun y => decide (y = y₀))
      (T.out (scheme (guardPrg (test y₀) (prg c)) P uY ((box B).on (stdSrc gen (fun _ => ()) D mk 0))).sys)
      ((inside (guardPrg (test y₀) (prg c)) P B mk (fun _ => none) 0 (guardSim fun _ _ _ _ => .ret [c]) (Simu.id _ _) T).out
        ((guardAlg (test y₀) (alg gen)).res P false uY).sys) :=
  (engine_guard (F := alg gen) P B hc hB 0 hY Rat.le_refl (Realizes.refl _) (test y₀) (total gen uY) (shape c)
    (on_false c gen D mk uY) T).mono (ar_z (test_sound gen uY y₀ _))

end Frm.Std.Ex
