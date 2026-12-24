import Gyre.Records.Statement.Typed
import Gyre.Records.Proof.Seeded
import Gyre.Keyed.Proof.TypedAlgebra
/-! # Algebra for the move deal: the sums of a header by their values and by their coefficients -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {c : Committee p} {M : Members p} {i l : Party p}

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
end Gyre.Records.Typed
