import Graupel.Proof.SignLabelLab
import Graupel.Proof.SignPlan
open Common.Hop Graupel.Lock
noncomputable section
namespace Graupel.Proof.Sign.Labels
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops (Tools)
open Common (Gains)
open Graupel.Lock (with_bind with_map with_call with_pure with_sample)
open Common.Reprogram (unif_prod unif_equiv)
variable (m : ℕ) (new : Bool) (G : Label → Cell) (x : Batch) (c : ℕ) (U : Label → Option Cell)

theorem unif_one {Y β : Type} [Fintype Y] [Nonempty Y] (F : Y → PMF β) :
    ((unif (Fin 1 → Y)).bind fun y => F (y 0)) = (unif Y).bind F := by
  convert unif_equiv (Equiv.funUnique (Fin 1) Y) F; rfl
def stream (n : Cell) : Streams := (look G U (.gen n.2.1)).2.2
section
variable {S : Type} {P : Label → Prop} {ε : ℝ}
theorem with_side (z h s) : lawWith (lawOf m new G) (side (S := S) (P := P) (ε := ε) z h) s = .pure (look G s.2 z, s) := with_call ..
theorem with_put (z y h s) : lawWith (lawOf m new G) (put (S := S) (P := P) (ε := ε) z y h) s =
    .pure ((), s.1, update s.2 z (some y)) := with_call ..
end
theorem tau_law : lawWith (lawOf m new G) (tauCode x) (c, U) = if c + x.nb < m then (unif Dig).bind fun u => (unif Cell).map fun y =>
      (some (u, fun b => stream G U (look G U (named x (if new then y else look G U (spot x u)).1 b))), c + x.nb + 1,
        if new then update U (spot x u) (some y) else U)
    else .pure (none, c, U) := by
  have read (y : Cell) (s : Sheet Label Cell) : lawWith (lawOf (S := Dig) (P := isTau) (ε := eTau) m new G) (each _ fun b =>
      side (named x y.1 b) tau_named >>= fun n => (·.2.2) <$> side (.gen n.2.1) tau_gen) s =
      .pure (fun b => stream G s.2 (look G s.2 (named x y.1 b)), s) :=
    with_each fun b => by simp only [with_bind, with_map, with_side, PMF.pure_bind, PMF.pure_map, stream]
  rw [tauCode, lawWith, lawOf]
  show PMF.bind (if c + x.nb < m then _ else _) _ = _
  split_ifs with room e
  · refine (PMF.bind_bind ..).trans (congrArg _ (funext fun u => (PMF.bind_map ..).trans ?_))
    refine Eq.trans (congrArg _ (funext fun y => ?_)) (unif_one _)
    have w : paint U ((planTau x).pts u) y = update U (spot x u) (some (y (0 : Fin 1))) := paint_one ..
    simp only [comp, with_map, read, PMF.pure_map, w]
    simp only [stream, look, named, spot, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]; rfl
  · refine (PMF.bind_bind ..).trans (congrArg _ (funext fun u => (PMF.bind_map ..).trans ?_))
    simp only [comp_def, with_map, read, PMF.pure_map, planTau, PMF.bind_const]
    exact (PMF.map_const ..).symm
  · exact PMF.pure_bind ..
theorem name_law : lawWith (lawOf m new G) (nameCode x) (c, U) = if c + x.nb < m then (unif Dig).bind fun u =>
      (unif Cell).bind fun y => (unif (Fin (x.nb + 1) → Cell)).map fun n =>
        (some (u, fun b => stream G U (if new then n b else look G U (named x y.1 b))), c + x.nb + 1,
          update (if new then paint U (named x y.1) n else U) (spot x u) (some y))
    else .pure (none, c, U) := by
  have read (n : Fin (x.nb + 1) → Cell) (s : Sheet Label Cell) : lawWith (lawOf (S := Cell) (P := isName) (ε := eTau) m new G)
      (each _ fun b => (·.2.2) <$> side (.gen (n b).2.1) name_gen) s = .pure (fun b => stream G s.2 (n b), s) :=
    with_each fun b => by simp only [with_map, with_side, PMF.pure_map, stream]
  have off (y : Cell) (n k) : paint U (named x y.1) n (.gen k) = U (.gen k) := paint_off _ _ fun _ => nofun
  rw [nameCode, lawWith, lawOf]
  show PMF.bind (if c + x.nb < m then _ else _) _ = _
  by_cases room : c + x.nb < m
  swap; · rw [if_neg room, if_neg room]; exact PMF.pure_bind ..
  rw [if_pos room, if_pos room, PMF.bind_comm, PMF.bind_bind]
  refine congrArg _ (funext fun y => (PMF.bind_map ..).trans (Eq.trans ?_ (PMF.bind_comm ..)))
  refine congrArg _ (funext fun (n : Fin (x.nb + 1) → Cell) => ?_)
  cases new <;> simp only [comp_def, with_bind, with_map, with_sample, with_put, read, PMF.bind_map, PMF.pure_map, PMF.pure_bind,
    planName, stream, look, spot, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, off, if_true, if_false,
    Bool.false_eq_true]
def wrote (U : Label → Option Cell) (z : Label) (d : Cell × Cell) : Label → Option Cell :=
  update (if new then update U (.gen d.1.2.1) (some d.2) else U) z (some d.1)
theorem block_law (z h) (room : c < m) : lawWith (lawOf m new G) (block z h) (c, U) = (unif (Cell × Cell)).map fun d =>
    (if new then d.2.2.2 else stream G U d.1, c + 1, wrote new U z d) := by
  rw [block, lawWith, lawOf, if_pos (show c + planGen.w < m from room), PMF.bind_bind]
  refine Eq.trans (congrArg _ (funext fun n => (PMF.bind_map ..).trans ?_)) (Reprogram.unif_prod _).symm
  refine Eq.trans (congrArg _ (funext fun y => ?_)) (unif_one _)
  cases new <;> simp only [comp_def, with_map, with_put, PMF.pure_map, planGen, paint_one, stream, wrote, if_true, if_false,
    Bool.false_eq_true]
theorem blocks_law {n : ℕ} (z : Fin n → Label) (h : ∀ b, isName (z b)) (room : c + n ≤ m) :
    lawWith (lawOf m new G) (each n fun b => block (z b) (h b)) (c, U) = (each n fun _ => unif (Cell × Cell)).map fun d =>
      (fun b => if new then (d b).2.2.2 else stream G U (d b).1, c + n,
        (List.finRange n).foldl (fun U b => wrote new U (z b) (d b)) U) := by
  induction n generalizing c U with
  | zero => rw [each, each, Lock.pmf_pure, PMF.pure_map]; exact congrArg (fun a => PMF.pure (a, c, U)) (Subsingleton.elim _ _)
  | succ n ih =>
    have keep (d e) : (if new then e.2.2.2 else stream G (wrote new U (z 0) d) e.1) =
        if new then e.2.2.2 else stream G U (e : Cell × Cell).1 := by
      have := h 0
      cases new; swap; · rfl
      cases hz : z 0 <;> simp_all [isName, stream, look, wrote]
    rw [each, with_bind, block_law m new G c U _ _ (by omega), each_cons, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun d => ?_)
    simp only [comp_def, with_bind, ih (c + 1) _ (fun b => z b.succ) _ (by omega), with_pure, PMF.bind_map, PMF.map_comp, keep,
      List.finRange_succ, List.foldl_cons, List.foldl_map, Fin.cons_zero, Fin.cons_succ]
    refine congrArg _ (funext fun e => congrArg PMF.pure (Prod.ext (funext (Fin.cases rfl fun _ => rfl)) ?_))
    exact Prod.ext (by dsimp only; omega) rfl
theorem gen_law : lawWith (lawOf m new G) (genCode m x) (c, U) = if c + x.nb < m then (unif Dig).bind fun u =>
      (unif Cell).bind fun y => (each (x.nb + 1) fun _ => unif (Cell × Cell)).map fun d =>
        (some (u, fun b => if new then (d b).2.2.2 else stream G U (d b).1), c + x.nb + 1,
          update ((List.finRange _).foldl (fun U b => wrote new U (named x y.1 b) (d b)) U) (spot x u) (some y))
    else .pure (none, c, U) := by
  rw [genCode, lawWith, lawOf, PMF.pure_bind]
  dsimp only
  by_cases room : c + x.nb < m
  swap; · rw [if_neg room, if_neg room]; rfl
  rw [if_pos room, if_pos room, with_bind, with_sample, PMF.bind_map]
  refine congrArg _ (funext fun u => ?_)
  rw [comp, with_bind, with_sample, PMF.bind_map]
  refine congrArg _ (funext fun y => ?_)
  rw [comp, with_bind, blocks_law m new G c U _ _ (show c + (x.nb + 1) ≤ m from room), PMF.bind_map]
  refine congrArg _ (funext fun d => ?_)
  rw [comp, with_map, with_put, PMF.pure_map]; rfl
theorem fold_paint {X Y : Type} {n : ℕ} {z : Fin n → X} (inj : Injective z) (v : Fin n → Y) (U : X → Option Y) :
    (List.finRange n).foldl (fun U b => update U (z b) (some (v b))) U = paint U z v := by
  induction n generalizing U with
  | zero => exact funext fun _ => (paint_off _ _ fun i => i.elim0).symm
  | succ n ih =>
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map, ih (z := fun b => z b.succ) (inj.comp (Fin.succ_injective n)) fun b => v b.succ]
    funext y
    by_cases h : ∃ b, z b = y
    · obtain ⟨b, rfl⟩ := h
      rw [paint_at _ inj]
      cases b using Fin.cases
      · exact (paint_off _ _ fun i e => Fin.succ_ne_zero i (inj e)).trans (update_self ..)
      · exact paint_at _ (inj.comp (Fin.succ_injective n)) _ _
    · exact (paint_off _ _ fun i e => h ⟨_, e⟩).trans
        ((update_of_ne (fun e => h ⟨0, e.symm⟩) ..).trans (paint_off _ _ fun i e => h ⟨i, e⟩).symm)
theorem staged_same (T : Tools) {S S' : Type} {P P' : Label → Prop} {ε ε' : ℝ} {new' : Bool} {f : (x : Batch) → On S P ε (Made x)}
    {f' : (x : Batch) → On S' P' ε' (Made x)}
    (h : ∀ G x c U, lawWith (lawOf m new G) (f x) (c, U) = lawWith (lawOf m new' G) (f' x) (c, U)) (B : Hop.Caller Lab.Reply) :
    (staged m new (lab f)).chance B = (staged m new' (lab f')).chance B := by
  unfold staged
  apply on_tied T.tables (V := fun _ => Cell) id (fun _ => id) injective_id (fun _ => PMF.map_id _) Eq
  · exact fun _ => .pure ⟨rfl, rfl⟩
  swap; · exact fun _ _ _ _ _ => rfl
  rintro G x ⟨c, U⟩ _ rfl
  have e : lawWith (lawOf m new G) (lab f x) (c, U) = lawWith (lawOf m new' G) (lab f' x) (c, U) := by
    cases x; swap; · exact h ..
    rw [lab, lab, with_map, with_map, with_call, with_call]; rfl
  rw [fixed_staged, fixed_staged]
  exact e ▸ fun F F' u => Tied.refl _ F F' fun a _ q => q ▸ u a a ⟨rfl, rfl⟩
theorem redraws_near (T : Tools) {n : ℕ} (le : m ≤ n) (B : Hop.Caller Lab.Reply) (v : Gains) (p : Positive v)
    (b : v.Bounds Sum.isLeft B) : Near ((staged m false (lab tauCode)).chance B) ((staged m true (lab (genCode m))).chance B)
      (2 * v.freshX 1 n m eTau + v.freshX 1 n m eName) (2 * v.freshE 1 n m eTau + v.freshE 1 n m eName) := by
  have t : 0 ≤ eTau := by unfold eTau; positivity
  have t' : 0 ≤ eName := by unfold eName; positivity
  have one := lab_near T m _ t quiet_tau le B v b
  have two := lab_near T m _ t quiet_name le B v b
  have three := lab_near T m _ t' (quiet_gen m) le B v b
  rw [staged_same m true T (new' := false) (f' := nameCode) fun G x c U => by
    rw [tau_law, name_law]
    exact if_congr .rfl (congrArg _ (funext fun u => congrArg _ (funext fun y => (PMF.map_const ..).symm))) rfl] at one
  rw [staged_same m true T (new' := false) (f' := genCode m) fun G x c U => by
    have e : unif (Fin (x.nb + 1) → Cell) = (each _ fun _ => unif (Cell × Cell)).map fun d b => (d b).1 := by
      rw [← each_pmf_map, unif_each]; exact congrArg _ (funext fun _ => unif_fst.symm)
    rw [name_law, gen_law, e]
    simp only [if_true, Bool.false_eq_true, if_false, wrote, fold_paint (named_inj x _), PMF.map_comp, comp_def]] at two
  have ⟨x1, e1, _⟩ := p 1 n m eTau t
  have ⟨x2, e2, _⟩ := p 1 n m eName t'
  rw [two_mul, two_mul]
  exact join (join one two (chance_nonneg ..) (chance_nonneg ..) e1 e1 x1) three (chance_nonneg ..) (chance_nonneg ..)
    (add_nonneg e1 e1) e2 x2
end Graupel.Proof.Sign.Labels
