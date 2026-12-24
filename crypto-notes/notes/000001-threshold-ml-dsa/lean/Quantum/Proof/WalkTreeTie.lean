import Quantum.Proof.WalkTreeTieLazy
import Common.Prog
import Common.Oracle
/-! # The run of a tree has at least the chance of its shadow -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Quantum Compressed
open scoped ENNReal
variable {X V A α : Type} {Y : X → Type} {S : Regs}

namespace Tie
/-- The result of a routine on the fixed values g. -/
def valueOn [Zero A] (g : (x : X) → Y x) : Prog (Bit X) (Bit.Reply Y) A → A
  | .ret a => a
  | .draw .. => 0
  | .ask c k => valueOn g (k (g c.1.point))
theorem noted_ask {c : Bit X} (hc : c.1 matches .ask _) (y : Y c.1.point) (D) : noted c y D = D := by
  obtain ⟨_ | _, _⟩ := c
  · rfl
  · cases hc
theorem law_still [Zero A] {a : Bit X → Bool} (ha : ∀ c, a c → c.1 matches .ask _) (g : (x : X) → Y x)
    {f : Prog (Bit X) (Bit.Reply Y) A} {J} (hf : Law.Plain a f J) (D) :
    lawWith (still g) f D = .pure (valueOn g f, D) := by
  induction f generalizing J with
  | ret a => rfl
  | draw p k _ => exact hf.elim
  | ask c k ih => rw [lawWith, still, PMF.pure_bind, noted_ask (ha c hf.1)]; exact ih _ (hf.2.2 _)
theorem win_nonneg {B C : Type} [Fintype B] [Fintype C] [Fintype V] (P : DB C V → Prop) (r : Run B C V) (Ψ Rc) :
    0 ≤ r.win P Ψ Rc := by
  induction r generalizing Ψ Rc with
  | stop => exact mul_nonneg (by unfold ind; split_ifs <;> norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  | call j k ih => exact sum_nonneg fun v _ => ih v _ _
  | step r k n f g ih => exact sum_nonneg fun o _ => ih o _ _
theorem put_at {C : Type} (Rc : DB C V) (j : C) (v : V) : Rc.put j v j = some v := by simp [DB.put]
theorem put_off {C : Type} (Rc : DB C V) {j c : C} (h : c ≠ j) (v : V) : Rc.put j v c = Rc c := by simp [DB.put, h]
theorem nrm_eq_mass {C : Type} [Fintype C] [Fintype V] [Fintype (C → V)] (Ψ : St S.Basis C V) :
    nrm Ψ = ∑ u, Quantum.mass fun z => Ψ z u := by
  unfold nrm Quantum.mass
  rw [sum_comm]
  congr!

variable [Fintype V] [Nonempty V] {F : Finset X} {m : (x : X) → V → Y x} {t : Tree S (Bit X) (Bit.Reply Y) α}
  {a : Bit X → Bool} {pt : X → Bool} {J q d h n n' : ℕ} {μ : (x : X) → PMF (Y x)} {G : Finset (Bit X)}
omit [Fintype V] [Nonempty V] in
theorem full_none {x : X} (hx : x ∈ F) (u : F → V) : full μ F m (fun _ => none) u x = m x (u ⟨x, hx⟩) := by simp [full, hx]
theorem value_down [Zero A] (hm : ∀ x ∈ F, (unif V).map (m x) = μ x) (hG : ∀ c ∈ G, c.1.point ∈ F) (u : F → V)
    {f : Prog (Bit X) (Bit.Reply Y) A} (hf : Quantum.Within (fun c => (μ c.1.point).support) G f) :
    valueOn (full μ F m (fun _ => none) u) f = value u (down F m f) := by
  induction f with
  | ret a => rfl
  | draw p k _ => rfl
  | ask c k ih =>
    have hx := hG c hf.1
    rw [valueOn, down, dif_pos hx, value, full_none hx]
    exact ih _ (hf.2 _ (mem_support hm hx _))
/-- Where the state has weight, the function agrees with the record, and the record shows the entries of look. -/
def Kept (F : Finset X) (m : (x : X) → V → Y x) (Ψ : St S.Basis F V) (Rc : DB F V) (D : (F → V) → Set ((x : X) × Y x)) : Prop :=
  ∀ u, (fun z => Ψ z u) ≠ 0 → (∀ c v, Rc c = some v → u c = v) ∧ D u ⊆ shown F m Rc
omit [Fintype V] [Nonempty V] in
theorem cut_at (j : F) (v : V) (Ψ : St S.Basis F V) (u : F → V) :
    (fun z => cut j v Ψ z u) = if u j = v then (fun z => Ψ z u) else 0 := by
  funext z; unfold cut; split_ifs <;> rfl
omit [Fintype V] [Nonempty V] in
theorem Kept.cut {Ψ Rc D} (k : Kept (S := S) F m Ψ Rc D) (j : F) (v : V) : Kept F m (cut j v Ψ) Rc D := fun u hu =>
  k u fun e => hu (by rw [cut_at, e, ite_self])
omit [Fintype V] [Nonempty V] in
theorem Kept.put {Ψ Rc D} (k : Kept (S := S) F m Ψ Rc D) (c : Bit X) (hx : c.1.point ∈ F) (v : V) :
    Kept F m (Compressed.cut ⟨_, hx⟩ v Ψ) (Rc.put ⟨_, hx⟩ v) fun u => noted c (m _ v) (D u) := fun u hu => by
  have e : u ⟨_, hx⟩ = v := by
    by_contra e
    exact hu (by rw [cut_at, if_neg e])
  obtain ⟨k1, k2⟩ := k.cut ⟨_, hx⟩ v u hu
  have old : D u ⊆ shown F m (Rc.put ⟨_, hx⟩ v) := fun y hy => by
    obtain ⟨c', v', h1, h2⟩ := k2 hy
    refine ⟨c', v', ?_, h2⟩
    by_cases h : c' = ⟨_, hx⟩
    · rw [h, put_at, ← e, ← h, k1 c' v' h1]
    · rw [put_off _ h, h1]
  refine ⟨fun c' v' h1 => ?_, ?_⟩
  · by_cases h : c' = ⟨_, hx⟩
    · rw [h, put_at] at h1; cases h1; rw [h, e]
    · rw [put_off _ h] at h1; exact k1 c' v' h1
  · unfold noted
    split_ifs
    · exact Set.insert_subset ⟨⟨_, hx⟩, v, put_at _ _ _, rfl⟩ old
    · exact old
theorem form_le_win [Fintype (F → V)] (hm : ∀ x ∈ F, (unif V).map (m x) = μ x) (hG : ∀ c ∈ G, c.1.point ∈ F)
    (ha : ∀ c, a c → c.1 matches .ask _) (E : Set ((x : X) × Y x) → Prop) (hE : ∀ D D', D ⊆ D' → E D → E D')
    (hW : t.Within (fun c => (μ c.1.point).support) G) (ho : Law.Calls (fun c => !c.2 && !a c) t.skel 0)
    (Ψ : St S.Basis F V) (Rc : DB F V) (D : (F → V) → Set ((x : X) × Y x)) (k0 : Kept F m Ψ Rc D) :
    ∑ u, t.form (still (full μ F m (fun _ => none) u)) (fun _ => valueOn (full μ F m (fun _ => none) u))
      (fun y => if E y.2 then 1 else 0) (fun z => Ψ z u) (D u) ≤
    .ofReal ((toRun F m J t).win (fun D => E (shown F m D)) Ψ Rc) := by
  induction t generalizing Ψ Rc D with
  | ret x =>
    simp only [Tree.form, toRun, Run.win, nrm_eq_mass, mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg fun u _ => mul_nonneg (by unfold ind; split_ifs <;> norm_num) (mass_nonneg _)]
    refine sum_le_sum fun u _ => ?_
    by_cases h0 : (fun z => Ψ z u) = 0
    · simp [h0, mass_eq_zero.2 rfl]
    · by_cases hu : E (D u)
      · simp [hu, ind, hE _ _ (k0 u h0).2 hu]
      · simp [hu]
  | draw p k ih =>
    have hf : p.support.Finite := hW.1
    simp only [Tree.form, toRun, dif_pos hf, Run.win]
    rw [ENNReal.ofReal_sum_of_nonneg fun o _ => win_nonneg _ _ _ _]
    refine le_of_eq_of_le ?_ (sum_le_sum fun o _ => ih _ (hW.2 _ (hf.mem_toFinset.1 (hf.toFinset.equivFin.symm o).2))
      (ho _ (hf.mem_toFinset.1 (hf.toFinset.equivFin.symm o).2)) _ Rc D fun u hu => k0 u fun e => hu ?_)
    · rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [tsum_eq_sum (s := hf.toFinset) fun b hb => by
        rw [(PMF.apply_eq_zero_iff p b).2 fun h => hb (hf.mem_toFinset.2 h), zero_mul],
        ← sum_coe_sort, ← Equiv.sum_comp hf.toFinset.equivFin.symm]
      refine sum_congr rfl fun o _ => ?_
      refine Eq.trans ?_ (form_smul _ _ _ _ _ (fun z => Ψ z u) _).symm
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (p.apply_ne_top _)]
    · funext z; simp [congrFun e z]
  | ask c k ih =>
    have hx := hG c hW.1
    have split : ∑ u, (Tree.ask c k).form (still (full μ F m (fun _ => none) u)) (fun _ => valueOn (full μ F m (fun _ => none) u))
        (fun y => if E y.2 then 1 else 0) (fun z => Ψ z u) (D u) = ∑ v, ∑ u, (k (m _ v)).form
        (still (full μ F m (fun _ => none) u)) (fun _ => valueOn (full μ F m (fun _ => none) u))
        (fun y => if E y.2 then 1 else 0) (fun z => cut ⟨_, hx⟩ v Ψ z u) (noted c (m _ v) (D u)) := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_eq_single (u ⟨_, hx⟩) (fun v _ hv => by rw [cut_at, if_neg hv.symm, form_zero]) (by simp), cut_at, if_pos rfl,
        Tree.form, ← full_none (μ := μ) (m := m) hx u]
      exact tsum_pure_mul' _ fun r : Bit.Reply Y c × Set ((x : X) × Y x) => (k r.1).form _ _ _ _ r.2
    have next (y) : Law.Calls (fun c => !c.2 && !a c) (k y).skel 0 := by simpa using ho.2 y
    rw [split, toRun, dif_pos hx]
    split_ifs with hb
    · rw [Run.win, ENNReal.ofReal_sum_of_nonneg fun o _ => win_nonneg _ _ _ _]
      exact sum_le_sum fun v _ => ih _ (hW.2 _ (mem_support hm hx v)) (next _) _ _ _ (k0.put c hx v)
    · have hc : a c := by
        have : (!c.2 && !a c).toNat ≤ 0 := ho.1
        revert this
        cases a c <;> simp [hb]
      rw [Run.win, ENNReal.ofReal_sum_of_nonneg fun o _ => win_nonneg _ _ _ _, ← Equiv.sum_comp (Fintype.equivFin V).symm]
      simp only [noted_ask (ha c hc)]
      exact sum_le_sum fun o _ => ih _ (hW.2 _ (mem_support hm hx _)) (next _) _ _ _ (k0.cut _ _)
  | act n op k ih =>
    simp only [Tree.form, toRun, Run.win]
    rw [ENNReal.ofReal_sum_of_nonneg fun o _ => win_nonneg _ _ _ _, sum_comm]
    exact sum_le_sum fun o _ => ih o (hW o) (ho o (PMF.mem_support_uniformOfFintype o)) (app (op o) Ψ) Rc D fun u hu =>
      k0 u fun e => hu ((congrArg (op o).mulVec e).trans (Matrix.mulVec_zero _))
  | layer l f k ih =>
    simp only [Tree.form, toRun, Run.win, Fin.sum_univ_one, fun u x => value_down hm hG u (hW.1 x)]
    exact ih hW.2 ho (fun z u => Quantum.shift l (fun x => value u (down F m (f x))) (fun z' => Ψ z' u) z) Rc D fun u hu =>
      k0 u fun e => hu ((shift_eq_zero _ _).2 e)
end Tie
open Tie
variable [Fintype V] [Nonempty V] {F : Finset X} {m : (x : X) → V → Y x} {t : Tree S (Bit X) (Bit.Reply Y) α}
  {a : Bit X → Bool} {pt : X → Bool} {J q d h n n' : ℕ}
theorem toRun_tie (H : Counts t a pt J q d h n n') (μ : (x : X) → PMF (Y x)) (hm : ∀ x ∈ F, (unif V).map (m x) = μ x)
    (G : Finset (Bit X)) (hG : ∀ c ∈ G, c.1.point ∈ F) (hW : t.Within (fun c => (μ c.1.point).support) G)
    (E : Set ((x : X) × Y x) → Prop) (hE : ∀ D D', D ⊆ D' → E D → E D') (ψ : S.Basis → ℂ) (hψ : Quantum.mass ψ = 1) :
    looked μ E (t.shadow ψ) ≤ .ofReal ((toRun F m J t).chance ψ fun D => E (shown F m D)) := by
  have a1 := lazy_whole hm hG (fun y : α × Set ((x : X) × Y x) => if E y.2 then 1 else 0) _ (within_shadow hW ψ)
    (fun _ => none) nofun ∅
  have a2 := form_le_win (J := J) hm hG H.asks E hE hW H.only (start ψ) (fun _ => none) (fun _ => ∅)
    fun _ _ => ⟨nofun, Set.empty_subset _⟩
  have a3 (u : F → V) := mean_eq_form (still (full μ F m (fun _ => none) u)) (fun _ => valueOn (full μ F m (fun _ => none) u))
    (fun y : α × Set ((x : X) × Y x) => if E y.2 then 1 else 0) H.caps (fun f s hf => law_still H.asks _ hf s) hψ ∅
  simp only [a3] at a1
  have hN : (0 : ℝ) < Fintype.card (F → V) := by exact_mod_cast Fintype.card_pos
  have e : (toRun F m J t).chance ψ (fun D => E (shown F m D)) =
      (toRun F m J t).win (fun D => E (shown F m D)) (start ψ) (fun _ => none) / Fintype.card (F → V) := by
    unfold Run.chance; congr!
  rw [e, ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_natCast, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), mul_comm]
  exact a1.trans_le a2
end Common.Walk
