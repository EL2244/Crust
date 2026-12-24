import Common.Hops.Proof.Basic
import Moulin.Proof.Gauss.Core.Dom
import Moulin.Proof.Gauss.Core.ManyLateBase
import Moulin.Proof.Lines.Chain.Box
open Common.Hop Shared.Gauss
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open Common.Hop (val)
open scoped ENNReal

section Values
variable {Q α σ τ ι : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
  {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_dead (Dead : σ → Prop) (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (lost : ∀ a s, Dead s → fin a s = 0) (p : Prog Q R α) : ∀ s, Dead s → val h fin p s = 0 := by
  induction p with
  | ret a => exact fun s d => (Core.val_ret ..).trans (lost a s d)
  | draw q k ih => exact fun s d => (Core.val_draw ..).trans (le_antisymm (mean_le _ fun b _ => (ih b s d).le) zero_le)
  | ask x k ih =>
    exact fun s d => (Core.val_ask ..).trans
      (le_antisymm (mean_le _ fun r hr => (ih r.1 r.2 (stay x s d r hr)).le) zero_le)
theorem val_fill (μ : ι → PMF σ) (μ' : ι → PMF τ) (c : ι → ℝ≥0∞) (Inv : ι → Prop) (Dead : σ → Prop)
    (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (lost : ∀ a s, Dead s → fin a s = 0)
    (last : ∀ a j, Inv j → mean (μ j) (fin a) ≤ c j * mean (μ' j) (fin' a))
    (step : ∀ x (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), (∀ r, Dead r.2 → F r = 0) →
      (∀ y j, Inv j → mean (μ j) (fun s => F (y, s)) ≤ c j * mean (μ' j) fun t => F' (y, t)) →
      ∀ j, Inv j → mean (μ j) (fun s => mean (h x s) F) ≤ c j * mean (μ' j) fun t => mean (h' x t) F')
    (p : Prog Q R α) : ∀ j, Inv j → mean (μ j) (val h fin p) ≤ c j * mean (μ' j) (val h' fin' p) := by
  induction p with
  | ret a => intro j e; simpa only [funext (Core.val_ret h fin a), funext (Core.val_ret h' fin' a)] using last a j e
  | draw q k ih =>
    intro j e
    simp only [funext (Core.val_draw h fin q k), funext (Core.val_draw h' fin' q k), avg_eq_mean]
    rw [mean_comm, mean_comm (μ' j), ← mean_mul]; exact mean_mono _ fun b _ => ih b j e
  | ask x k ih =>
    intro j e
    simp only [funext (Core.val_ask h fin x k), funext (Core.val_ask h' fin' x k), avg_eq_mean]
    exact step x _ _ (fun r d => val_dead Dead stay lost _ _ d) (fun y j' e' => ih y j' e') j e
end Values

abbrev Blocks := List (ℕ × (Slot → Attempt))
abbrev Kernel := Slot → Attempt → PMF Attempt
def getL (l : Blocks) (no : ℕ) (i : Slot) : Option Attempt := (l.lookup no).map (· i)
def putL (l : Blocks) (no : ℕ) (i : Slot) (τ : Attempt) : Blocks := l.map fun b => if b.1 = no then (no, update b.2 i τ) else b
def keys (l : Blocks) : List ℕ := l.map Prod.fst
variable (κ : Kernel)
def fillL : Blocks → PMF Blocks
  | [] => PMF.pure []
  | b :: l => (each Kit.m fun k => κ k (b.2 k)).bind fun v => (fillL l).map ((b.1, v) :: ·)
theorem mean_cons (b) (l : Blocks) (G : Blocks → ℝ≥0∞) : mean (fillL κ (b :: l)) G =
    mean (each Kit.m fun k => κ k (b.2 k)) fun v => mean (fillL κ l) fun u => G ((b.1, v) :: u) := by
  simp only [fillL, mean_bind, mean_map]
theorem mean_append (l : Blocks) (b) (G : Blocks → ℝ≥0∞) : mean (fillL κ (l ++ [b])) G =
    mean (fillL κ l) fun u => mean (each Kit.m fun k => κ k (b.2 k)) fun v => G (u ++ [(b.1, v)]) := by
  induction l generalizing G with
  | nil => simp [fillL]
  | cons a l ih => simp only [List.cons_append, mean_cons, ih]
variable {κ}
theorem keys_fill {l u : Blocks} (hu : u ∈ (fillL κ l).support) : keys u = keys l := by
  induction l generalizing u with
  | nil => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu; rfl
  | cons b l ih =>
    simp only [fillL, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hu
    obtain ⟨v, -, w, hw, rfl⟩ := hu
    exact congrArg (b.1 :: ·) (ih hw)
theorem keys_put (l : Blocks) (no i τ) : keys (putL l no i τ) = keys l := by
  simp only [keys, putL, List.map_map]
  exact List.map_congr_left fun b _ => by simp only [comp]; split_ifs with e <;> simp [*]
theorem length_keys (l : Blocks) : (keys l).length = l.length := List.length_map _
theorem lookup_none {l : Blocks} {no : ℕ} : l.lookup no = none ↔ no ∉ keys l := by
  induction l with
  | nil => simp [keys]
  | cons b l ih =>
    rw [List.lookup_cons]
    by_cases e : no = b.1
    · simp [keys, e]
    · have : (no == b.1) = false := by simpa using e
      simp only [this, ih, keys, List.map_cons, List.mem_cons, e, false_or]
theorem get_none {l : Blocks} {no : ℕ} (i) : getL l no i = none ↔ no ∉ keys l := by
  rw [getL, Option.map_eq_none_iff, lookup_none]
theorem put_off {l : Blocks} {no : ℕ} (h : no ∉ keys l) (i τ) : putL l no i τ = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun b hb => if_neg fun e : b.1 = no => h (e ▸ List.mem_map_of_mem hb)
theorem put_cons (b) (l : Blocks) (no i τ) :
    putL (b :: l) no i τ = (if b.1 = no then (no, update b.2 i τ) else b) :: putL l no i τ := rfl
theorem get_cons (b) (l : Blocks) (no i) : getL (b :: l) no i = if b.1 = no then some (b.2 i) else getL l no i := by
  unfold getL; rw [List.lookup_cons]
  by_cases e : b.1 = no
  · simp [e]
  · have : (no == b.1) = false := by simpa using Ne.symm e
    simp only [this, if_neg e]
theorem put_put (l : Blocks) (no i τ τ') : putL (putL l no i τ) no i τ' = putL l no i τ' := by
  simp only [putL, List.map_map]
  exact List.map_congr_left fun b _ => by simp only [comp]; split_ifs with e <;> simp_all
theorem get_put {l : Blocks} {no : ℕ} (h : no ∈ keys l) (i τ) : getL (putL l no i τ) no i = some τ := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [put_cons, get_cons]
    by_cases e : b.1 = no
    · simp [e]
    · simp only [if_neg e]; exact ih ((List.mem_cons.1 h).resolve_left (Ne.symm e))
theorem put_get {l : Blocks} {no i τ} (k : (keys l).Nodup) (h : getL l no i = some τ) : putL l no i τ = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [get_cons] at h; rw [put_cons]
    have k' := List.nodup_cons.1 k
    by_cases e : b.1 = no
    · rw [if_pos e] at h ⊢
      rw [put_off (e ▸ k'.1), ← Option.some.inj h, update_eq_self, ← e]
    · rw [if_neg e] at h ⊢; rw [ih k'.2 h]
theorem focus {l : Blocks} {no i τ} (k : (keys l).Nodup) (h : getL l no i = some τ) (G : Blocks → ℝ≥0∞) :
    mean (fillL κ l) G = mean (κ i τ) fun a => mean (fillL κ l) fun u => G (putL u no i a) := by
  induction l generalizing G with
  | nil => cases h
  | cons b l ih =>
    rw [get_cons] at h
    have k' := List.nodup_cons.1 k
    simp only [mean_cons, put_cons]
    by_cases e : b.1 = no
    · rw [if_pos e] at h
      rw [mean_each_update _ i, Option.some.inj h]
      refine mean_congr _ fun a _ => mean_congr _ fun v _ => mean_congr _ fun u hu => ?_
      rw [if_pos e, put_off (by rw [keys_fill hu]; exact e ▸ k'.1), e]
    · rw [if_neg e] at h
      simp only [if_neg e]
      rw [mean_comm (κ i τ)]
      exact mean_congr _ fun v _ => ih k'.2 h _
theorem rest (l : Blocks) (no i τ a) (G : Blocks → ℝ≥0∞) :
    mean (fillL κ (putL l no i τ)) (fun u => G (putL u no i a)) = mean (fillL κ l) fun u => G (putL u no i a) := by
  induction l generalizing G with
  | nil => rfl
  | cons b l ih =>
    simp only [mean_cons, put_cons]
    by_cases e : b.1 = no
    · simp only [if_pos e, if_true]
      have : (fun k => κ k (update b.2 i τ k)) = update (fun k => κ k (b.2 k)) i (κ i τ) := by
        funext k; by_cases e : k = i
        · subst e; simp
        · simp [update_of_ne e]
      rw [this, Core.Late.mean_each_put]
      simp only [update_idem, mean_const]
      exact mean_congr _ fun v _ => ih fun u => G ((no, update v i a) :: u)
    · simp only [if_neg e]
      exact mean_congr _ fun v _ => ih fun u => G ((b.1, v) :: u)
theorem mean_put {l : Blocks} {no : ℕ} (k : (keys l).Nodup) (h : no ∈ keys l) (i τ) (G : Blocks → ℝ≥0∞) :
    mean (fillL κ (putL l no i τ)) G = mean (κ i τ) fun a => mean (fillL κ l) fun u => G (putL u no i a) := by
  rw [focus (by rwa [keys_put]) (get_put h i τ)]
  exact mean_congr _ fun a _ => rest ..
end Moulin.Proof.Lines.Chain.Dither
