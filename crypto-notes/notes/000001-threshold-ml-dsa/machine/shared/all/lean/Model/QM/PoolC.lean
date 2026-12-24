import Model.QM.PoolB
import Model.QM.PoolDef
import Model.Skel.Literal
namespace Skel.Q.Pl
open Skel Skel.Dist Skel.Prog Classical
set_option linter.unusedSectionVars false
variable {I K X Y α : Type} [DecidableEq I] [DecidableEq K] [DecidableEq X] {P : Pool I K X} {uY : List Y} {R : Reg X Y}

theorem ev_fst {σ : Type} (h : X → Y) (g : α → Rat) (T : QP R X Y (α × σ)) (v : R.V) : ev h g (T.map Prod.fst) v = ev h (fun r => g r.1) T v :=
  ev_bind_ofProg h g T (fun r => .ret r.1) v
def Bad (P : Pool I K X) (τ : Table X Y) (κ : I → K) : Prop :=
  (∃ i ∈ P.ix, ∃ j ∈ P.ix, i ≠ j ∧ ∃ x ∈ P.pts i (κ i), x ∈ P.pts j (κ j)) ∨ ∃ e ∈ τ, ∃ i ∈ P.ix, e.1 ∈ P.pts i (κ i)
theorem keys_le (hn : P.ix.Nodup) {i : I} (hi : i ∈ P.ix) {f : K → Rat} (hf : ∀ k, 0 ≤ f k) : P.keys.E (fun κ => f (κ i)) ≤ P.law.E f := by
  unfold Pool.keys
  rw [prodF_extract _ _ hn hi P.k0]
  simp only [setAt_self]
  exact E_mono _ fun k => E_le_const _ (hf k) fun _ _ => Rat.le_refl
theorem bad_le {ε ε' m : Rat} (G : P.Good ε ε' m) (τ : Table X Y) : P.keys.E (fun κ => ind (decide (Bad P τ κ))) ≤ τ.length * ε + m := by
  have a : P.keys.E (fun κ => ind (decide (Bad P τ κ))) ≤ P.keys.E fun κ =>
      lsum τ (fun e => lsum P.ix fun i => ind (decide (e.1 ∈ P.pts i (κ i)))) +
        ind (decide (∃ i ∈ P.ix, ∃ j ∈ P.ix, i ≠ j ∧ ∃ x ∈ P.pts i (κ i), x ∈ P.pts j (κ j))) := E_mono _ fun κ => by
    have n1 : ∀ e ∈ τ, 0 ≤ lsum P.ix fun i => ind (decide (e.1 ∈ P.pts i (κ i))) := fun _ _ => lsum_nonneg fun _ _ => ind_nonneg _
    have n2 := lsum_nonneg n1
    have n3 := ind_nonneg (decide (∃ i ∈ P.ix, ∃ j ∈ P.ix, i ≠ j ∧ ∃ x ∈ P.pts i (κ i), x ∈ P.pts j (κ j)))
    by_cases b : Bad P τ κ
    · rw [decide_eq_true b, ind_true]
      rcases b with b | ⟨e, he, i, hi, m⟩
      · rw [decide_eq_true b, ind_true]; grind
      · have c := le_lsum_of_mem (u := P.ix) (f := fun i => ind (decide (e.1 ∈ P.pts i (κ i)))) (fun _ _ => ind_nonneg _) hi
        have d := le_lsum_of_mem n1 he
        simp only [decide_eq_true m, ind_true] at c
        grind
    · rw [decide_eq_false b, ind_false]; grind
  rw [E_add, E_lsum] at a
  have b : lsum τ (fun e => P.keys.E fun κ => lsum P.ix fun i => ind (decide (e.1 ∈ P.pts i (κ i)))) ≤ lsum τ fun _ => ε :=
    lsum_le fun e _ => by
      rw [E_lsum]
      exact Rat.le_trans (lsum_le fun i hi => keys_le G.nodup hi (f := fun k => ind (decide (e.1 ∈ P.pts i k))) fun _ => ind_nonneg _) (G.hit e.1)
  rw [lsum_const] at b
  have c : P.keys.E _ ≤ m := G.meet
  grind
noncomputable def mkU (P : Pool I K X) (κ : I → K) (ys : I → List Y) (j : I) : K × List Y := if j ∈ P.ix then (κ j, ys j) else (P.k0, [])
theorem D_init (hn : P.ix.Nodup) (Ψ : (I → K × List Y) → Rat) : (D P uY {}).E Ψ = P.keys.E fun κ =>
    (prodF (fun i => iid (unif uY) (P.len i)) (fun _ => []) P.ix).E fun ys => Ψ (mkU P κ ys) := by
  have a := prodF_bind (fun _ => P.law) (fun i k => (iid (unif uY) (P.len i)).map fun l => (k, l)) (fun _ => P.k0)
    (fun _ => (P.k0, ([] : List Y))) hn Ψ
  refine Eq.trans a ?_
  rw [E_bind]
  refine E_congr _ fun κ => ?_
  rw [prodF_base _ _ (fun j => (κ j, ([] : List Y)))]
  exact prodF_map (fun i => iid (unif uY) (P.len i)) (fun j l => (κ j, l)) (fun _ => []) P.ix _

theorem good_eq {ε ε' m : Rat} (G : P.Good ε ε' m) {τ : Table X Y} {κ : I → K} (b : ¬ Bad P τ κ) {ys : I → List Y}
    (hy : (prodF (fun i => iid (unif uY) (P.len i)) (fun _ => []) P.ix).Supp ys) (h : X → Y) (g : α → Rat)
    (T : QP R (X ⊕ PQ I K) (Y ⊕ PA K Y) α) (v : R.V) :
    ev (over τ (over (P.ix.flatMap fun i => (P.pts i (κ i)).zip (ys i)) h)) (fun r => g r.1) (T.via P.real (fun _ => []) κ) v =
      ev (over τ h) (fun r => g r.1) (T.via ((hider P uY).implR (mkU P κ ys))
        (fun s => (hider P uY).W s (mkU P κ ys) ++ (hider P uY).ov s) {}) v := by
  have u : ∀ i ∈ P.ix, mkU P κ ys i = (κ i, ys i) := fun i hi => if_pos hi
  have z : (P.ix.flatMap fun i => (P.pts i (κ i)).zip (ys i)) = P.ix.flatMap (ent P (mkU P κ ys)) :=
    fm_congr fun i hi => by unfold ent; rw [u i hi]
  have fn : Fn (P.ix.flatMap fun i => (P.pts i (κ i)).zip (ys i)) := fun x y y' m m' => by
    obtain ⟨i, hi, m⟩ := List.mem_flatMap.1 m
    obtain ⟨j, hj, m'⟩ := List.mem_flatMap.1 m'
    by_cases c : i = j
    · subst c; exact zip_fn (G.pts i (κ i)).2 _ x y y' m m'
    · exact absurd (Or.inl ⟨i, hi, j, hj, c, x, (List.of_mem_zip m).1, (List.of_mem_zip m').1⟩) b
  have sw : over τ (over (P.ix.flatMap fun i => (P.pts i (κ i)).zip (ys i)) h) =
      over (P.ix.flatMap fun i => (P.pts i (κ i)).zip (ys i)) (over τ h) := funext fun x => by
    unfold over
    cases e1 : look τ x with
    | none => rfl
    | some y =>
      cases e2 : look (P.ix.flatMap fun i => (P.pts i (κ i)).zip (ys i)) x with
      | none => rfl
      | some y' =>
        obtain ⟨i, hi, m⟩ := List.mem_flatMap.1 (look_mem e2)
        exact absurd (Or.inr ⟨(x, y), look_mem e1, i, hi, (List.of_mem_zip m).1⟩) b
  rw [sw, z]
  rw [z] at fn
  exact real_eq (fun i hi => by rw [u i hi]) (fun i hi => by
    rw [u i hi, (G.pts i (κ i)).1]; exact iid_length _ _ (prodF_supp hy i hi)) fn _ g T v

theorem ar {x b y w m : Rat} (a2 : x ≤ b + y) (a3 : y ≤ w) (a4 : b ≤ m) : x ≤ w + m := by grind
theorem ar1 {x p : Rat} (h : x ≤ 1) (hp : 0 ≤ p) : x ≤ 1 + p := by grind
theorem ar2 {x y a l t e e' m : Rat} (h : x ≤ 1 * (y + (((1 + 1⁻¹) * (4 * 0) + a) * e + t * e')) + (l * e + m)) :
    x ≤ y + ((a + l) * e + t * e' + m) := by grind
attribute [local irreducible] tabs prodF Dist.E ev QP.via over in
theorem core (hide : StmtHide) {ε ε' m e : Rat} (hY : Full uY) (G : P.Good ε ε' m) (he : 0 < e) {zs : List X} (hn : zs.Nodup)
    (hz : ∀ κ, P.keys.Supp κ → ∀ i ∈ P.ix, ∀ x ∈ P.pts i (κ i), x ∈ zs) (τ : Table X Y) {g : α → Rat} (hg : Test g)
    (T : QP R (X ⊕ PQ I K) (Y ⊕ PA K Y) α) {q a t : Nat} (h1 : T.Budget (fun _ => 0) 1 q) (h2 : T.Budget isOracle 0 a)
    (h3 : T.Budget isTest 0 t) :
    (tabs uY R.y0 zs).E (fun h => ev (over τ h) g (poolReal P T) R.v0) ≤
      (1 + e) ^ q * ((tabs uY R.y0 zs).E (fun h => ev (over τ h) g (poolIdeal P uY T) R.v0) +
        (((1 + e⁻¹) * (4 * q) + a) * ε + t * ε')) + (τ.length * ε + m) := by
  let Ψ : (X → Y) → (I → K × List Y) → Rat := fun h u => ev (over τ h) (fun r => g r.1) (T.via ((hider P uY).implR u)
    (fun s => (hider P uY).W s u ++ (hider P uY).ov s) {}) R.v0
  have g' : Test fun r : α × (I → K) => g r.1 := fun r => hg r.1
  have Ψ0 : ∀ h u, 0 ≤ Ψ h u := fun h u => ev_nonneg _ (fun (r : α × St I K X Y) => (hg r.1).1) _ _
  have a1 : (tabs uY R.y0 zs).E (fun h => ev (over τ h) g (poolReal P T) R.v0) =
      P.keys.E fun κ => (tabs uY R.y0 zs).E fun h => ev (over τ h) (fun r => g r.1) (T.via P.real (fun _ => []) κ) R.v0 := by
    rw [← E_comm]
    refine E_congr _ fun h => ?_
    unfold poolReal
    rw [ev]
    exact E_congr _ fun κ => ev_fst _ g _ _
  have a2 : (P.keys.E fun κ => (tabs uY R.y0 zs).E fun h => ev (over τ h) (fun r => g r.1) (T.via P.real (fun _ => []) κ) R.v0) ≤
      P.keys.E fun κ => ind (decide (Bad P τ κ)) + (tabs uY R.y0 zs).E fun h =>
        (prodF (fun i => iid (unif uY) (P.len i)) (fun _ => []) P.ix).E fun ys => Ψ h (mkU P κ ys) := E_mono_supp fun κ hκ => by
    have p : 0 ≤ (tabs uY R.y0 zs).E fun h =>
        (prodF (fun i => iid (unif uY) (P.len i)) (fun _ => []) P.ix).E fun ys => Ψ h (mkU P κ ys) :=
      E_nonneg _ fun h => E_nonneg _ fun _ => Ψ0 _ _
    by_cases b : Bad P τ κ
    · have : (tabs uY R.y0 zs).E (fun h => ev (over τ h) (fun r => g r.1) (T.via P.real (fun _ => []) κ) R.v0) ≤ 1 :=
        E_le_const _ zero_le_one' fun h _ => Rat.le_trans (ev_le _ g' _ _) (le_of_eq' Reg.nrm_v0)
      rw [decide_eq_true b, ind_true]; exact ar1 this p
    · rw [decide_eq_false b, ind_false, Rat.zero_add,
        resample_all (P := P) hY R.y0 hn κ (fun i k => (G.pts i k).1) P.ix G.nodup (hz κ hκ)]
      exact le_of_eq' (E_congr _ fun h => E_congr_supp fun ys hy => good_eq G b hy h g T R.v0)
  rw [E_add] at a2
  have e2 : (Hider.isH : X ⊕ PQ I K → Nat) = isOracle := funext fun x => by cases x <;> rfl
  have e3 : (hider P uY).isC = isTest := funext fun x => by
    cases x with
    | inl x => rfl
    | inr x => cases x <;> rfl
  have a3 : (tabs uY R.y0 zs).E (fun h => P.keys.E fun κ =>
      (prodF (fun i => iid (unif uY) (P.len i)) (fun _ => []) P.ix).E fun ys => Ψ h (mkU P κ ys)) ≤
      (tabs uY R.y0 zs).E fun h => (1 + e) ^ q * (ev (over τ h) g (poolIdeal P uY T) R.v0 + (((1 + e⁻¹) * (4 * q) + a) * ε + t * ε')) :=
    E_mono _ fun h => by
      rw [← D_init G.nodup (Ψ h)]
      have := hide _ _ _ _ _ _ α R (hider P uY) ε ε' e (ok G (R.pt R.b0)) he (over τ h) g hg T q a t {} R.v0 trivial h1
        (by rw [e2]; exact h2) (by rw [e3]; exact h3)
      rw [ideal_eq, Reg.nrm_v0, Rat.mul_one] at this
      unfold poolIdeal
      rw [ev_fst]
      exact this
  rw [E_mul_left, E_add, E_const, tabs_mass hY, Rat.one_mul, E_comm (tabs uY R.y0 zs)] at a3
  rw [a1]
  exact ar a2 a3 (bad_le G τ)

noncomputable def more (P : Pool I K X) : List X := P.keys.atoms.flatMap fun p => P.ix.flatMap fun i => P.pts i (p.1 i)
theorem more_mem {κ : I → K} (h : P.keys.Supp κ) {i : I} (hi : i ∈ P.ix) {x : X} (hx : x ∈ P.pts i (κ i)) : x ∈ more P :=
  let ⟨w, hw, _⟩ := h
  List.mem_flatMap.2 ⟨(κ, w), hw, List.mem_flatMap.2 ⟨i, hi, hx⟩⟩
theorem cover (hY : Full uY) (T : QP R (X ⊕ PQ I K) (Y ⊕ PA K Y) α) : ∃ zs : List X, zs.Nodup ∧ (∀ x ∈ R.pts, x ∈ zs) ∧
    (∀ κ, P.keys.Supp κ → ∀ i ∈ P.ix, ∀ x ∈ P.pts i (κ i), x ∈ zs) ∧ Cov zs (poolReal P T) ∧ Cov zs (poolIdeal P uY T) := by
  obtain ⟨z1, -, -, m1, c1⟩ := exists_cov hY (poolReal P T) (more P)
  obtain ⟨zs, hn, hp, m2, c2⟩ := exists_cov hY (poolIdeal P uY T) z1
  exact ⟨zs, hn, hp, fun κ h i hi x hx => m2 x (m1 x (more_mem h hi hx)), c1.mono m2, c2⟩

theorem poolQ_of (hide : StmtHide) : StmtPoolQ := by
  intro I K X Y _ _ _ R P uY ε ε' m e hY G he T q a t h1 h2 h3 τ
  obtain ⟨zs, hn, hp, hz, c1, c2⟩ := cover (P := P) hY T
  rw [val_eq hY hn hp _ c1, val_eq hY hn hp _ c2]
  exact core hide hY G he hn hz τ (fun b => ⟨ind_nonneg b, ind_le_one b⟩) T h1 h2 h3

def one (x0 : X) (y0 : Y) : Reg X Y :=
  ⟨Unit, [()], by simp, fun _ => List.mem_cons_self, (), y0, fun _ => x0, fun _ b => b, fun _ _ => rfl, fun _ _ => rfl⟩
theorem no_qry {Q A : Type} (T : Prog Q A α) : (QP.ofProg T : QP R Q A α).Budget (fun _ => 0) 1 0 := by
  induction T with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_refl 0, ih⟩
  | coin d k ih => exact fun b _ => ih b
theorem run_eq (hY : Full uY) {zs : List X} (hn : zs.Nodup) (T : Prog X Y α) (c : Cov zs (QP.ofProg T : QP R X Y α)) (τ : Table X Y)
    (g : α → Rat) : (T.run (lazy uY) τ).E (fun r => g r.1) = (tabs uY R.y0 zs).E fun h => ev (over τ h) g (QP.ofProg T : QP R X Y α) R.v0 := by
  have := Br.pcov_born (fun _ => R.y0) _ c R.v0
  rw [QP.born_ofProg] at this
  rw [Br.run_pv hY R.y0 hn g T this]
  exact E_congr _ fun h => by rw [ev_ofProg, Reg.nrm_v0, Rat.one_mul]
theorem of_fst {Q A σ : Type} (T : Prog Q A (α × σ)) : (QP.ofProg T : QP R Q A _).map Prod.fst = QP.ofProg (T.map Prod.fst) :=
  (QP.ofProg_bind T fun x => .ret x.1).symm
theorem pool_of (hide : StmtHide) : StmtPool := by
  intro I K X Y α _ _ _ P uY ε ε' m hn ha ⟨x0⟩ ⟨y0⟩ G T a t h2 h3 τ g hg
  have hY : Full uY := ⟨hn, ha⟩
  have r : poolReal P (QP.ofProg T : QP (one x0 y0) _ _ _) = .ofProg (P.realGame T) := by
    unfold poolReal Pool.realGame
    refine congrArg (QP.coin _) (funext fun κ => ?_)
    rw [QP.via_ofProg]; exact of_fst _
  have i : poolIdeal P uY (QP.ofProg T : QP (one x0 y0) _ _ _) = .ofProg (P.idealGame uY T) := by
    unfold poolIdeal Pool.idealGame
    rw [QP.via_ofProg]; exact of_fst _
  obtain ⟨zs, zn, -, hz, c1, c2⟩ := cover (P := P) hY (QP.ofProg T : QP (one x0 y0) _ _ _)
  have := core hide hY G (e := 1) (by decide +kernel) zn hz τ hg
    (QP.ofProg T : QP (one x0 y0) _ _ _) (no_qry T) (QP.Budget.ofProg h2) (QP.Budget.ofProg h3)
  rw [r] at c1 this
  rw [i] at c2 this
  rw [run_eq hY zn _ c1, run_eq hY zn _ c2]
  have z : ((0 : Nat) : Rat) = 0 := rfl
  rw [Rat.pow_zero, z] at this
  rw [Rat.natCast_add]
  exact ar2 this

end Skel.Q.Pl
