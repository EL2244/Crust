import Stateless.Steps.Proof.Realizes.Cells.Base
/-! # False MACs

A logged test of a MAC is logged before its cell is read, so it passes with chance `2^-256`. A logged test of masks is on other
masks than those under the MAC, so it passes only at a root of a nonzero polynomial in `Δ`, which no answer reads. -/
noncomputable section
namespace Stateless.Steps.Ops.Cells
open Classical Function Common
open scoped ENNReal
open Nunatak.Engine (B32 B64)
variable {P : Setup} {Cl : Table P → B64 → Inst P → Prop}

/-! ## Masks -/
open Polynomial Finset in
/-- A MAC on other masks passes under at most `blocks` keys `Δ`. -/
theorem mac_roots {η₀ η : Tops} (ne : η₀ ≠ η) (t₀ t : P.F.E) :
    {Δ | t = P.mac (Δ, t₀ - P.mac (Δ, 0) η₀) η}.encard ≤ P.blocks := by
  let f : P.F.E[X] := C (t₀ - t) + ∑ j, monomial (j.val + 1) (P.write η j - P.write η₀ j)
  have deg : f.natDegree ≤ P.blocks := (natDegree_add_le _ _).trans
    (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans j.isLt))
  have f0 : f ≠ 0 := fun e => ne <| P.inj <| funext fun j => by
    have := congrArg (coeff · (j.val + 1)) e
    simp only [f, coeff_add, coeff_C_succ, finsetSum_coeff, coeff_monomial, zero_add, coeff_zero, add_left_inj, Fin.val_inj,
      sum_ite_eq', mem_univ, if_true] at this
    exact (sub_eq_zero.1 this).symm
  refine le_trans (Set.encard_le_encard (t := f.roots.toFinset) fun Δ h => ?_) ?_
  · simp only [Set.mem_ofPred_eq, Setup.mac] at h
    rw [mem_coe, Multiset.mem_toFinset, mem_roots f0]
    simp only [IsRoot, f, eval_add, eval_C, eval_finsetSum, eval_monomial, sub_mul, sum_sub_distrib, h]
    ring
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' f).trans deg)
/-- The logged test `x` of masks passes under the key `Δ`. -/
def Opens (L : Log P) (T : Table P) (x : B64 × Tops × P.F.E) (Δ : P.F.E) : Prop :=
  ∃ η₀ t₀, L.etas x.1 = some η₀ ∧ T (.tag x.1) = some t₀ ∧ x.2.2 = P.mac (Δ, t₀ - P.mac (Δ, 0) η₀) x.2.1
theorem mean_opens {L : Log P} (ok : EtaOk L) (T : Table P) {x} (hx : x ∈ L.etaTests) :
    mean (unif P.F.E) (fun Δ => ind (Opens L T x Δ)) ≤ P.blocks / Fintype.card P.F.E := by
  obtain ⟨η₀, e, ne⟩ := ok x hx
  refine le_trans (mean_ind_mono _ fun Δ _ ⟨η₁, t₀, a, b, c⟩ => ?_)
    (mean_unif_set _ _ (mac_roots ne ((T (.tag x.1)).getD 0) x.2.2))
  cases e.symm.trans a
  rw [b]; exact c

variable {Memo τ α : Type} (J : Party) (held : Held P) (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ))
  (p : Code P Memo α) (t : τ) (n : ℕ)
theorem masks_bound : mean (lawWith (world (ideal J held Cl) e) p (St.init, t)) (fun r => ind (r.2.1.1.1.etaTests.length ≤ n ∧
    ∃ x ∈ r.2.1.1.1.etaTests, ∃ Δ, r.2.1.2.C (.delta x.1) = some Δ ∧ Opens r.2.1.1.1 r.2.1.2.T x Δ)) ≤
    n * P.blocks / Fintype.card P.F.E := by
  refine mean_hidden J held e p t
    (E := fun σ => σ.1.1.etaTests.length ≤ n ∧ ∃ x ∈ σ.1.1.etaTests, ∃ Δ, σ.2.C (.delta x.1) = some Δ ∧ Opens σ.1.1 σ.2.T x Δ)
    (F := fun L T _ C => if L.etaTests.length ≤ n then (L.etaTests.map fun x => chance (.delta x.1) (Opens L T x) C).sum else 0)
    (fun L T _ => ?_) fun r hr => ⟨?_, ?_⟩
  · split_ifs
    exacts [Even.list _ fun x => even_chance _ _, Even.const _]
  · rintro ⟨l, x, hx, Δ, hC, o⟩
    rw [if_pos l]
    exact le_trans ((chance_some hC).trans (ind_pos o)).ge
      (List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem (f := fun x => chance (.delta x.1) (Opens _ _ x) _) hx))
  · split_ifs with l
    swap; · exact zero_le
    have ok := lawWith_leaves (both_eta J held e p (u := (St.init.1, t)) fun _ h => nomatch h) _ r hr
    refine (List.sum_le_card_nsmul _ (P.blocks / Fintype.card P.F.E : ℝ≥0∞) fun c hc => ?_).trans ?_
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      exact (chance_none (z := .delta x.1) (if_pos trivial)).le.trans (mean_opens ok _ hx)
    · rw [List.length_map, nsmul_eq_mul, mul_div_assoc]; gcongr

/-! ## MACs -/
/-- The chances of the logged tests, and `2^-256` for each test that may follow, while there are at most `n`. -/
def owed (ts : List (Mac P × B32)) (C : Tab (Cell.Reply P)) : ℝ≥0∞ :=
  if ts.length ≤ n then (ts.map fun x => chance (.mac x.1) (· = x.2) C).sum + (n - ts.length : ℕ) * (1 / 2 ^ 256) else 0
theorem even_owed (ts : List (Mac P × B32)) : Even (base Cl) IsCell fun β => owed n ts β.C := by
  refine even_base Cl (F := fun _ _ => owed n ts) fun _ _ => ?_
  unfold owed; split_ifs
  exacts [(Even.list _ fun x => even_chance _ _).add (Even.const _), Even.const _]
theorem owed_cons {ts : List (Mac P × B32)} {C : Tab (Cell.Reply P)} {x : Mac P × B32} (h : C (.mac x.1) = none) :
    owed n (x :: ts) C ≤ owed n ts C := by
  unfold owed
  by_cases l : (x :: ts).length ≤ n
  swap; · rw [if_neg l]; exact zero_le
  rw [if_pos l, if_pos (Nat.le_of_succ_le l), List.map_cons, List.sum_cons, (chance_none h).trans (mean_B32 _),
    show n - ts.length = n - (x :: ts).length + 1 by simp at l ⊢; omega]
  push_cast; exact le_of_eq (by ring)
/-- A program that calls no cell of a MAC leaves these cells as they are. -/
theorem mac_same {β : Type} {q : OnBase P β} (h : q.Calls isMac 0) (s : Tabs P) (x : Mac P) :
    ∀ r ∈ (lawWith (base Cl) q s).support, r.2.C (.mac x) = s.C (.mac x) := fun r hr => by
  obtain ⟨_, -, e⟩ := lawWith_inv_calls (h := base Cl) (o := isMac) (Inv := fun m s' => m = 0 ∧ s'.C (.mac x) = s.C (.mac x))
    (fun y s' m l i r hr => ⟨by omega, (mem_base hr fun e => by subst e; exact absurd (i.1 ▸ l) Nat.zero_lt_one.not_ge).trans i.2⟩)
    h.law ⟨rfl, rfl⟩ r hr
  exact e
/-- The cells of MACs that were not given are not drawn. -/
def Undrawn (L : Log P) (β : Tabs P) : Prop := ∀ x ∉ L.issued, β.C (.mac x) = none
/-- A read of the cell of a MAC that is given. -/
theorem read_le {γ : Type} {L L' : Log P} {β : Tabs P} {x : Mac P} (hβ : Undrawn L β) (hx : ∀ y ∉ L'.issued, y ∉ L.issued ∧ y ≠ x)
    {f : B32 → γ} {V : γ × Tabs P → ℝ≥0∞} (hV : ∀ v β', Undrawn L' β' → V (f v, β') ≤ owed n L.tests β'.C) :
    mean (lawWith (base Cl) (f <$> cell (.mac x)) β) V ≤ owed n L.tests β.C := by
  rw [mean_lawWith_map, cell, lawWith_call]
  refine (mean_mono _ fun r hr => hV _ _ fun y hy => ?_).trans (even_owed n _ (.inr (.inr (.mac x))) trivial β).le
  exact (mem_base hr fun e => (hx y hy).2 (by cases e; rfl)).trans (hβ y (hx y hy).1)
theorem macs_bound : mean (lawWith (world (ideal J held Cl) e) p (St.init, t)) (fun r => ind (r.2.1.1.1.tests.length ≤ n ∧
    ∃ x ∈ r.2.1.1.1.tests, r.2.1.2.C (.mac x.1) = some x.2)) ≤ n / 2 ^ 256 := by
  refine (mean_world (base Cl) _ e p St.init.1 St.init.2 t _).le.trans ?_
  refine (mean_mono (g' := fun r => owed n r.1.2.1.1.tests r.2.C) _ fun r _ => ?_).trans ?_
  · by_cases h : r.1.2.1.1.tests.length ≤ n ∧ ∃ x ∈ r.1.2.1.1.tests, r.2.C (.mac x.1) = some x.2
    swap; · exact (ind_neg h).le.trans zero_le
    obtain ⟨l, x, hx, hC⟩ := h
    refine (ind_le_one _).trans ?_
    unfold owed; rw [if_pos l]
    exact le_add_right (le_trans ((chance_some (E := (· = x.2)) hC).trans (ind_pos rfl)).ge (List.single_le_sum
      (fun _ _ => zero_le) _ (List.mem_map_of_mem (f := fun x => chance (.mac x.1) (· = x.2) _) hx)))
  refine (serve_le (base_commutes Cl) (k := both J held e) (Inv := fun u β => Undrawn u.1.1 β)
    (Φ := fun u β => owed n u.1.1.tests β.C) (fun u => even_owed n _) (fun x u β hβ V even le => ?_) p fun _ _ => rfl).trans
    (by simp [owed, St.init, div_eq_mul_inv])
  rcases x with x | x
  swap
  · rw [both, joint, mean_lawWith_map, mean_lawWith_sample]
    exact mean_le _ fun r _ => le ((r.1, (u.1, r.2)), β) hβ
  rw [both, joint, mean_lawWith_map]
  by_cases hx : OnMac x
  swap
  · have a := at_answer J held u.1 x hx
    refine mean_le _ fun r hr => ?_
    have k := lawWith_leaves a.2 β r hr
    have same := fun y => mac_same a.1.mac β y r hr
    refine (le ((r.1.1, (r.1.2, u.2)), r.2) fun y hy => (same y).trans (hβ y (k.1 ▸ hy))).trans (le_of_eq ?_)
    simp only [owed, k.2.1, fun (x : Mac P × B32) => chance_congr (E := (· = x.2)) (same x.1)]
  cases x with
  | issue x =>
    rw [run_issue]; split
    · exact (mean_pure _ _).le.trans (le _ hβ)
    · exact read_le n (L' := { u.1.1 with issued := insert x u.1.1.issued }) hβ
        (fun y hy => ⟨fun h => hy (.inr h), fun h => hy (.inl h)⟩) fun v β' h => le _ h
  | check x t =>
    rw [run_check]; split_ifs with _ hi
    · exact (mean_pure _ _).le.trans (le _ hβ)
    · exact read_le n (L' := u.1.1) hβ (fun y hy => ⟨hy, fun h => hy (h ▸ hi)⟩) fun v β' h => le _ h
    · refine (Skip.touch (base_commutes Cl) (z := .inr (.inr (.mac x))) trivial _ _
        (fun a => even (a.1, (a.2, u.2))) β).le.trans ?_
      exact (mean_pure _ _).le.trans ((le _ hβ).trans (owed_cons n (hβ x hi)))
  | _ => exact hx.elim

theorem _root_.Stateless.Steps.Ops.passed_bound : PassedBound := fun P J held Cl _ _ _ e p t n => by
  refine le_trans (mean_ind_mono _ fun r _ ⟨l₁, l₂, h⟩ => ?_) ((mean_ind_or_le _ _ _).trans
    (add_le_add (macs_bound (Cl := Cl) J held e p t n) (masks_bound (Cl := Cl) J held e p t n)))
  rcases h with h | ⟨x, hx, η₀, t₀, Δ, a, b, c, d⟩
  exacts [.inl ⟨l₁, h⟩, .inr ⟨l₂, x, hx, Δ, c, η₀, t₀, a, b, d⟩]
end Stateless.Steps.Ops.Cells
