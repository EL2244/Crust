import Ogive.Proof.Circuit.Laws
import Ogive.Proof.Shared.EvalThree
import Common.Ladder.Proof.Merge
import Common.Tools.Product
/-! # The cells of an ideal pool are independent draws -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common Common.Hop
section
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- Code with no draw, on a table that holds all points that it calls. -/
theorem lazy_eval {p : Prog Z V α} (h : NoDraw p) (g : (z : Z) → V z) (T : (z : Z) → Option (V z)) (hT : ∀ z ∈ asked g p, T z = some (g z)) :
    lazy ν p T = .pure (eval g p) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask z k ih =>
    rw [Ladder.lazy_ask_some ν k (hT z (by simp [asked]))]
    exact ih _ (h _) fun y hy => hT y (by simp [asked, hy])
/-- The table with the values v i at the points f i. -/
def fillAt : {n : ℕ} → (f : Fin n → Z) → ((i : Fin n) → V (f i)) → ((z : Z) → Option (V z)) → (z : Z) → Option (V z)
  | 0, _, _, T => T
  | _ + 1, f, v, T => fillAt (fun i => f i.succ) (fun i => v i.succ) (update T (f 0) (some (v 0)))
theorem fillAt_other {n : ℕ} (f : Fin n → Z) (v : (i : Fin n) → V (f i)) (T) {z : Z} (h : ∀ i, f i ≠ z) : fillAt f v T z = T z := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih => rw [fillAt, ih _ _ _ fun i => h i.succ, update_of_ne (h 0).symm]
theorem fillAt_self {n : ℕ} {f : Fin n → Z} (inj : Injective f) (v : (i : Fin n) → V (f i)) (T) (i : Fin n) : fillAt f v T (f i) = some (v i) := by
  induction n generalizing T with
  | zero => exact i.elim0
  | succ n ih =>
    rw [fillAt]
    cases i using Fin.cases with
    | zero => rw [fillAt_other _ _ _ fun i e => Fin.succ_ne_zero i (inj e), update_self]
    | succ i => exact ih (inj.comp (Fin.succ_injective n)) _ _ i
/-- The values at n new points may be drawn at once. -/
theorem lazy_many (p : Prog Z V α) {n : ℕ} {f : Fin n → Z} (inj : Injective f) (T) (hT : ∀ i, T (f i) = none) :
    lazy ν p T = (Subgaussian.pi fun i => ν (f i)).bind fun v => lazy ν p (fillAt f v T) := by
  induction n generalizing T with
  | zero => exact (PMF.bind_const _ _).symm
  | succ n ih =>
    have e : (Subgaussian.pi fun i => ν (f i)) = (ν (f 0)).bind fun a => (Subgaussian.pi fun i : Fin n => ν (f i.succ)).map (Fin.cons a) := by
      ext v
      rw [PMF.bind_apply, tsum_eq_single (v 0) fun a ha => by
        rw [PMF.map_apply]; simp [show ∀ w, v ≠ Fin.cons a w from fun w e => ha (by simp [e])], PMF.map_apply,
        tsum_eq_single (Fin.tail v) fun w hw => by rw [if_neg fun e => hw (funext fun i => (congrFun e i.succ).symm)], if_pos (Fin.cons_self_tail v).symm]
      simp only [Subgaussian.pi_apply, Fin.prod_univ_succ, Fin.tail]
    rw [Ladder.lazy_early ν p T _ (hT 0), e, PMF.bind_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [ih (inj.comp (Fin.succ_injective n)) _ fun i => (update_of_ne (fun e => Fin.succ_ne_zero i (inj e)) _ _).trans (hT _), PMF.bind_map]
    rfl
variable (g : (z : Z) → V z) (P : Z → Prop)
/-- Each point that the code calls meets P. -/
def Inside (p : Prog Z V α) : Prop := ∀ z ∈ asked g p, P z
variable {g P}
theorem Inside.ret (a : α) : Inside g P (pure a) := fun _ h => absurd h List.not_mem_nil
theorem Inside.one {z : Z} (h : P z) : Inside g P (call z) := fun _ e => List.mem_singleton.1 e ▸ h
theorem Inside.bind {p : Prog Z V α} {f : α → Prog Z V β} (h : Inside g P p) (h' : ∀ a, Inside g P (f a)) : Inside g P (p >>= f) := fun z e => by
  rw [asked_bind, List.mem_append] at e; exact e.elim (h' _ z) (h z)
theorem Inside.each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Inside g P (f i)) : Inside g P (each n f) := by
  induction n with
  | zero => exact .ret _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .ret _
theorem Inside.ite {c : Prop} [Decidable c] {p q : Prog Z V α} (h : Inside g P p) (h' : Inside g P q) : Inside g P (if c then p else q) := by
  split_ifs <;> assumption
end

variable {Γ : Setting} (pid : Hash) {J : ℕ}
/-- The cells of J kits, and the table that holds given values at them. -/
abbrev numberCell (n : Fin J) : Ora .three Γ := .inr (.inr (.number pid n))
abbrev maskCell (g : Fin 3) (n : Fin J) : Ora .three Γ := .inr (.inr (.mask pid n g))
abbrev pieceCell (g : Fin 3) (n : Fin J) : Ora .three Γ := .inr (.inr (.piece pid n g))
def table (E : Fin J → ℕ) (r : Fin 3 → Fin J → Γ.ρ.Circle) (b : Fin 3 → Fin J → Γ.ρ.Circle → ZMod 2) : (z : Ora .three Γ) → Option z.Ans :=
  fillAt (pieceCell pid 0) (b 0) <| fillAt (pieceCell pid 1) (b 1) <| fillAt (pieceCell pid 2) (b 2) <|
  fillAt (maskCell pid 0) (r 0) <| fillAt (maskCell pid 1) (r 1) <| fillAt (maskCell pid 2) (r 2) <| fillAt (numberCell pid) E fun _ => none
theorem numberCell_inj : Injective (numberCell (Γ := Γ) (J := J) pid) := fun _ _ e => by simpa [Fin.val_inj] using e
theorem maskCell_inj (g) : Injective (maskCell (Γ := Γ) (J := J) pid g) := fun _ _ e => by simpa [Fin.val_inj] using e
theorem pieceCell_inj (g) : Injective (pieceCell (Γ := Γ) (J := J) pid g) := fun _ _ e => by simpa [Fin.val_inj] using e
theorem table_cells (E r b) (g : Fin 3) (n : Fin J) : table (Γ := Γ) pid E r b (numberCell pid n) = some (E n) ∧
    table pid E r b (maskCell pid g n) = some (r g n) ∧ table pid E r b (pieceCell pid g n) = some (b g n) := by
  unfold table
  fin_cases g <;> refine ⟨?_, ?_, ?_⟩ <;> repeat first
    | exact fillAt_self (numberCell_inj pid) _ _ _ | exact fillAt_self (maskCell_inj pid _) _ _ _ | exact fillAt_self (pieceCell_inj pid _) _ _ _
    | rw [fillAt_other _ _ _ (by simp)]
theorem lazy_table {α : Type} (p : Three.Code Γ α) (J : ℕ) : lazy Ora.law p (fun _ => none) = (each J fun _ => Γ.D.kit) >>= fun E =>
    unif (Fin 3 → Fin J → Γ.ρ.Circle) >>= fun r => unif (Fin 3 → Fin J → Γ.ρ.Circle → ZMod 2) >>= fun b => lazy Ora.law p (table pid E r b) := ext_mean fun φ => by
  have m (g T hT) := (lazy_many Ora.law p (maskCell_inj (J := J) pid g) T hT).trans
    (congrArg (PMF.bind · _) ((Subgaussian.pi_eq_each fun _ => unif Γ.ρ.Circle).trans (Ladder.each_unif J)))
  have k (g T hT) := (lazy_many Ora.law p (pieceCell_inj (J := J) pid g) T hT).trans
    (congrArg (PMF.bind · _) ((Subgaussian.pi_eq_each fun _ => unif (Γ.ρ.Circle → ZMod 2)).trans (Ladder.each_unif J)))
  rw [(lazy_many Ora.law p (numberCell_inj (J := J) pid) _ fun _ => rfl).trans (congrArg (PMF.bind · _) (Subgaussian.pi_eq_each fun _ => Γ.D.kit))]
  simp only [mean_bind, mean_bind', mean_three (α := Fin J → Γ.ρ.Circle), mean_three (α := Fin J → Γ.ρ.Circle → ZMod 2)]
  refine congrArg _ (funext fun E => ?_)
  rw [m 2 _ fun _ => by repeat rw [fillAt_other _ _ _ (by simp)], mean_bind]; refine congrArg _ (funext fun _ => ?_)
  rw [m 1 _ fun _ => by repeat rw [fillAt_other _ _ _ (by simp)], mean_bind]; refine congrArg _ (funext fun _ => ?_)
  rw [m 0 _ fun _ => by repeat rw [fillAt_other _ _ _ (by simp)], mean_bind]; refine congrArg _ (funext fun _ => ?_)
  rw [k 2 _ fun _ => by repeat rw [fillAt_other _ _ _ (by simp)], mean_bind]; refine congrArg _ (funext fun _ => ?_)
  rw [k 1 _ fun _ => by repeat rw [fillAt_other _ _ _ (by simp)], mean_bind]; refine congrArg _ (funext fun _ => ?_)
  rw [k 0 _ fun _ => by repeat rw [fillAt_other _ _ _ (by simp)], mean_bind]; rfl
theorem cells : Cells := fun Γ pid S x J => by
  rw [ideal, lazy_table pid _ J]
  refine congrArg _ (funext fun E => congrArg _ (funext fun r => congrArg _ (funext fun b => ?_)))
  let g (z : Ora .three Γ) : z.Ans := (table pid E r b z).getD z.law.support_nonempty.some
  have a (c n) := table_cells pid E r b c n
  have ga (c) (n : Fin J) : g (numberCell pid n) = E n ∧ g (maskCell pid c n) = r c n ∧ g (pieceCell pid c n) = b c n := by
    simp only [g, (a c n).1, (a c n).2.1, (a c n).2.2, Option.getD_some, and_self]
  have im (c) (n : Fin J) : Inside g (fun z => table pid E r b z = some (g z)) (Three.mask pid S x n c) := .ite (.one (by rw [(a c n).2.1, (ga c n).2.1])) (.ret _)
  have il (c) (n : Fin J) : Inside g (fun z => table pid E r b z = some (g z)) (Three.loose pid S x n c) := .ite (.one (by rw [(a c n).2.2, (ga c n).2.2])) (.ret _)
  refine (lazy_eval _ (noDraw_each fun _ => noDraw_each fun _ => noDraw_bind (Three.noDraw_mask ..) fun _ => noDraw_bind (Three.noDraw_piece ..) fun _ => noDraw_pure _) g _
    (Inside.each fun n => .each fun c => (im c n).bind fun _ => .bind (.ite (.bind (.one (by rw [(a c n).1, (ga c n).1])) fun _ => .bind (.each fun c => im c n) fun _ =>
      (il _ n).bind fun _ => (il _ n).bind fun _ => .ret _) (il c n)) fun _ => .ret _)).trans (congrArg PMF.pure (funext fun n => funext fun c => ?_))
  simp only [eval_each, eval_bind, eval_pure, Three.mask, Three.piece, Three.loose, eval_ite, eval_F, dealt, (ga c n).1, fun c => (ga c n).2.1, fun c => (ga c n).2.2]
end Ogive.Wires
