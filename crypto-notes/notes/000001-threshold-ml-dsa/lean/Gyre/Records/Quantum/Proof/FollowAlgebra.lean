import Gyre.Records.Quantum.Proof.Defs
import Gyre.Records.Proof.Seeded
import Gyre.Engine.Proof.OnPoly
/-! # Follows: algebra of a dealing -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Alg
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

theorem spread_inlay {r : ℕ} (hr : r ≤ p.rows) (hp : p.rows ≤ 2 ^ 24) (v : Rows p Fq) (w : Long) : spread r (inlay r v w) = trim r v := by
  funext t
  have := t.isLt
  simp only [spread, trim, nth, inlay]
  split_ifs <;> first | rfl | omega | (congr 1; exact Fin.ext (by dsimp only; omega))
theorem getD_flat {a b : ℕ} (c : Fin a → Fin b → Fq) (i : Fin a) (k : Fin b) :
    ((List.ofFn c).flatMap List.ofFn).getD (i.val * b + k.val) 0 = c i k := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
    rw [List.ofFn_succ, List.flatMap_cons]
    cases i using Fin.cases with
    | zero => rw [List.getD_append _ _ _ _ (by simp)]; simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by simp [Nat.succ_mul]; omega), ← ih (fun i => c i.succ) i]
      congr 1; simp [Nat.succ_mul]; omega
theorem getD_flatMap {γ : Type} (l : List γ) {k : ℕ} (f : γ → Fin k → Fq) (rest : List Fq) {i : ℕ} (hi : i < l.length) (t : Fin k) :
    (l.flatMap (fun a => List.ofFn (f a)) ++ rest).getD (i * k + t) 0 = f l[i] t := by
  induction l generalizing i with
  | nil => cases hi
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc]
    cases i with
    | zero => rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]; simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by simp; nlinarith), List.length_ofFn, show (i + 1) * k + t - k = i * k + t by
        rw [Nat.succ_mul]; omega]
      exact ih (by simpa using hi)
variable {c : Committee p} {M : Members p} {i l : Party p}
theorem roll_mem : l ∈ roll c M ↔ (M l).isSome := mem_ranked
theorem readers_mem : l ∈ readers c M i ↔ l ∈ seeded c M i := by
  simp only [readers, List.mem_filter, roll_mem, decide_eq_true_eq]
  exact ⟨fun q => q.2, fun q => ⟨seeded_listed q, q⟩⟩
theorem readers_nodup (c : Committee p) (M : Members p) (i : Party p) : (readers c M i).Nodup := (ranked_nodup c M).filter _
theorem readers_length (h : c.f + 1 ≤ #{i | (M i).isSome}) (i : Party p) : (readers c M i).length = c.f + 1 := by
  rw [← seeded_length h i]
  exact List.Perm.length_eq ((List.perm_ext_iff_of_nodup (readers_nodup c M i) (seeded_nodup c M i)).2 fun _ => readers_mem)
/-- One coordinate of a value is the value of a polynomial at a reader. -/
theorem values_at (σ : Fin (p.f + 1) → Ext Fq) {k : Fin (p.f + 1)} (hk : k.val ≤ c.f) (e) :
    values c M i σ k e = c.at (fun m => σ m e) ((readers c M i).getD k i) := by
  simp only [values, if_pos hk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Committee.at, mul_comm]
theorem cut_at {σ : Fin (p.f + 1) → Ext Fq} (h : c.cut σ = σ) (e) : c.cut (fun m => σ m e) = fun m => σ m e := by
  funext m
  have := congrFun (congrFun h m) e
  unfold Committee.cut at this ⊢
  split_ifs at this ⊢
  exacts [rfl, this]
/-- The values of the sums at the readers fix their coefficients within the bound. -/
theorem values_inj (ok : c.Ok) (hM : ∀ l, (M l).isSome → l ∈ c.members) (h : c.f + 1 ≤ #{l | (M l).isSome})
    {σ σ' : Fin (p.f + 1) → Ext Fq} (hσ : c.cut σ = σ) (hσ' : c.cut σ' = σ') (e : values c M i σ = values c M i σ') : σ = σ' := by
  funext k a
  have same : ∀ l ∈ seeded c M i, c.at (fun m => σ' m a) l = c.at (fun m => σ m a) l := fun l hl => by
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (readers_mem.2 hl)
    have lt : m ≤ c.f := by rw [readers_length h] at hm; omega
    have := congrFun (congrFun e ⟨m, Nat.lt_succ_of_le (lt.trans ok.2.2.2.1)⟩) a
    rw [values_at σ lt, values_at σ' lt] at this
    simpa only [List.getD_eq_getElem _ _ hm] using this.symm
  exact congrFun ((through_eq ok hM h i (cut_at hσ a) fun _ _ => rfl).symm.trans (through_eq ok hM h i (cut_at hσ' a) same)) k
theorem coefficients_values (ok : c.Ok) (hM : ∀ l, (M l).isSome → l ∈ c.members) (h : c.f + 1 ≤ #{l | (M l).isSome})
    {σ : Fin (p.f + 1) → Ext Fq} (hσ : c.cut σ = σ) : coefficients c M i (values c M i σ) = σ :=
  have q := epsilon_spec (p := fun σ' => c.cut σ' = σ' ∧ values c M i σ' = values c M i σ) ⟨σ, hσ, rfl⟩
  values_inj ok hM h q.1 hσ q.2
/-- Values that vanish above the bound are those of coefficients within the bound. -/
theorem coefficients_spec (ok : c.Ok) (hM : ∀ l, (M l).isSome → l ∈ c.members) (h : c.f + 1 ≤ #{l | (M l).isSome})
    {v : Fin (p.f + 1) → Ext Fq} (hv : ∀ e, c.f < e.val → v e = 0) :
    c.cut (coefficients c M i v) = coefficients c M i v ∧ values c M i (coefficients c M i v) = v := by
  refine epsilon_spec (p := fun σ => c.cut σ = σ ∧ values c M i σ = v)
    ⟨fun k a => through c M i (fun l => (List.ofFn v).getD ((readers c M i).idxOf l) 0 a) k, ?_, ?_⟩
  · funext k a
    have := congrFun (cut_through c M i fun l => (List.ofFn v).getD ((readers c M i).idxOf l) 0 a) k
    unfold Committee.cut at this ⊢
    split_ifs at this ⊢
    exacts [rfl, this]
  · funext k a
    by_cases hk : k.val ≤ c.f
    · have hm : k.val < (readers c M i).length := by rw [readers_length h]; omega
      rw [values_at _ hk, List.getD_eq_getElem _ _ hm, through_at ok hM (readers_mem.1 (List.getElem_mem hm)),
        (readers_nodup c M i).idxOf_getElem, List.getD_eq_getElem _ _ (by simpa using k.isLt), List.getElem_ofFn]
    · rw [hv k (by omega), values, if_neg hk]
/-- The sums of a header lie within the bound if the dealt polynomials do. -/
theorem cut_header (r : ℕ) {q : Rows p (Poly p)} (h : ∀ t, c.cut (q t) = q t) (γ : Ext Fq) : c.cut (header r q γ).sigma = (header r q γ).sigma := by
  funext k
  unfold Committee.cut
  split_ifs with hk
  · rfl
  · have : (fun t => trim r q t k) = 0 := funext fun t => by
      have := congrFun (h t) k
      rw [Committee.cut, if_neg hk] at this
      unfold trim; split_ifs
      exacts [rfl, this.symm]
    show 0 = total γ fun t => trim r q t k
    rw [this]
    funext a
    simp [total, nth, Ext.read]
theorem valuesUp_cut {σ : Fin (p.f + 1) → Ext Fq} (hσ : c.cut σ = σ) : valuesUp c M i σ = values c M i σ := by
  funext k
  unfold valuesUp
  split_ifs with hk
  · rw [hσ]
  · have := congrFun hσ k
    rw [Committee.cut, if_neg hk] at this
    rw [values, if_neg hk, ← this]
theorem cut_cut (σ : Fin (p.f + 1) → Ext Fq) : c.cut (c.cut σ) = c.cut σ := by
  funext k; unfold Committee.cut; split_ifs <;> rfl
/-- The map from coefficients to values is the one that the types of the late game invert. -/
theorem valuesUp_good (ok : c.Ok) (hM : ∀ l, (M l).isSome → l ∈ c.members) (h : c.f + 1 ≤ #{l | (M l).isSome}) :
    Function.Bijective (valuesUp c M i) ∧ ∀ σ, (∀ e, c.f < e.val → valuesUp c M i σ e = 0) ↔ c.cut σ = σ := by
  refine ⟨Finite.injective_iff_bijective.1 fun σ σ' e => ?_, fun σ => ⟨fun q => funext fun k => ?_, fun q e he => ?_⟩⟩
  · have e₁ : c.cut σ = c.cut σ' := values_inj (i := i) ok hM h (cut_cut σ) (cut_cut σ') (funext fun k => by
      have := congrFun e k
      unfold valuesUp at this
      by_cases hk : k.val ≤ c.f
      · rwa [if_pos hk, if_pos hk] at this
      · rw [values, values, if_neg hk, if_neg hk])
    funext k
    by_cases hk : k.val ≤ c.f
    · have := congrFun e₁ k; rwa [Committee.cut, Committee.cut, if_pos hk, if_pos hk] at this
    · have := congrFun e k; rwa [valuesUp, valuesUp, if_neg hk, if_neg hk] at this
  · unfold Committee.cut
    split_ifs with hk
    · rfl
    · have := q k (by omega); rw [valuesUp, if_neg hk] at this; exact this.symm
  · rw [valuesUp_cut q, values, if_neg (by omega)]
theorem coeff_symm (ok : c.Ok) (hM : ∀ l, (M l).isSome → l ∈ c.members) (h : c.f + 1 ≤ #{l | (M l).isSome})
    {σ : Fin (p.f + 1) → Ext Fq} (hσ : c.cut σ = σ) : ((kinds p π).coeff c M i).symm σ = values c M i σ := by
  simp only [dif_pos (valuesUp_good (i := i) ok hM h)]
  exact valuesUp_cut hσ
theorem coeff_eq (ok : c.Ok) (hM : ∀ l, (M l).isSome → l ∈ c.members) (h : c.f + 1 ≤ #{l | (M l).isSome})
    {v : Fin (p.f + 1) → Ext Fq} (hv : ∀ e, c.f < e.val → v e = 0) : (kinds p π).coeff c M i v = coefficients c M i v := by
  have q := ((kinds p π).cuts c M i v).1 hv
  rw [← coefficients_values (i := i) ok hM h q, ← coeff_symm (π := π) ok hM h q, Equiv.symm_apply_apply]
/-! ## Numbers -/
theorem num_inj (ok : c.Ok) {j} (hi : i ∈ c.members) (hj : j ∈ c.members) (e : num c i = num c j) : i = j :=
  ok.2.2.2.2.1 hi hj (ZMod.val_injective _ e)
theorem byNumber_num {β : Type} [Zero β] (ok : c.Ok) (v : Party p → β) (hl : l ∈ c.members) : byNumber c v (num c l) = v l := by
  unfold byNumber
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun j => decide (j ∈ c.members ∧ num c j = num c l))).2
    ⟨l, List.mem_finRange l, decide_eq_true ⟨hl, rfl⟩⟩)
  have : j ∈ c.members ∧ num c j = num c l := by simpa using List.find?_some hj
  rw [hj, num_inj ok this.1 hl this.2]; rfl
theorem byList_some {β : Type} {L : Hellos p π} {v : Party p → β} {k a} (h : byList c L v k = some a) :
    ∃ j, (L j).isSome ∧ num c j = k ∧ ∀ v' : Party p → β, byList c L v' k = some (v' j) := by
  obtain ⟨j, hj, -⟩ := Option.map_eq_some_iff.1 h
  have : (L j).isSome ∧ num c j = k := by simpa using List.find?_some hj
  exact ⟨j, this.1, this.2, fun v' => by unfold byList; rw [hj]; rfl⟩
theorem byList_num {β : Type} (ok : c.Ok) {L : Hellos p π} (hL : ∀ l, (L l).isSome → l ∈ c.members) (v : Party p → β) (hl : (L l).isSome) :
    byList c L v (num c l) = some (v l) := by
  unfold byList
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun j => decide ((L j).isSome ∧ num c j = num c l))).2
    ⟨l, List.mem_finRange l, decide_eq_true ⟨hl, rfl⟩⟩)
  have : (L j).isSome ∧ num c j = num c l := by simpa using List.find?_some hj
  rw [hj, num_inj ok (hL _ this.1) (hL _ hl) this.2]; rfl
/-- Values at a number agree if they agree at each listed party with that number. -/
theorem byList_congr {β : Type} {L : Hellos p π} {v v' : Party p → β} {k} (h : ∀ j, (L j).isSome → num c j = k → v j = v' j) :
    byList c L v k = byList c L v' k := by
  unfold byList
  cases hj : (List.finRange p.N).find? fun l => (L l).isSome ∧ num c l = k with
  | none => rfl
  | some j =>
    have : (L j).isSome ∧ num c j = k := by simpa using List.find?_some hj
    exact congrArg some (h j this.1 this.2)
end Gyre.Records.Typed.Lifted.Alg
