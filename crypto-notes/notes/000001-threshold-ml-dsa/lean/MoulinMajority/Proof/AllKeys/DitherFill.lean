import Moulin.Proof.Chain.DitherStep
import MoulinMajority.Proof.AllKeys.Plan
noncomputable section
namespace MoulinMajority.AllKeys.Dither
open Classical Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain.Dither (Kernel fillT fillL keys keys_fill length_keys)
open scoped ENNReal

def clear (k : Kept) : Kept := { k with tries := ⟨[], k.tries.mus⟩ }
def shape (k : Kept) : Kept × List ℕ := (clear k, keys k.tries.blocks)
theorem sum_set (f : Kept → ℕ) (l : List Kept) (i : ℕ) (hi : i < l.length) (a : Kept) :
    ((l.set i a).map f).sum = ((l.eraseIdx i).map f).sum + f a := by
  induction l generalizing i with
  | nil => cases hi
  | cons k l ih =>
    cases i with
    | zero => simp [add_comm]
    | succ i =>
      simp only [List.set_cons_succ, List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, ih i (by simpa using hi)]
      omega
theorem erase_set (l : List Kept) (i : ℕ) (a : Kept) : (l.set i a).eraseIdx i = l.eraseIdx i := by
  induction l generalizing i with
  | nil => rfl
  | cons k l ih =>
    cases i with
    | zero => rfl
    | succ i => simp [ih]
theorem erase_map {β : Type} (f : Kept → β) (l : List Kept) (i : ℕ) : (l.eraseIdx i).map f = (l.map f).eraseIdx i := by
  induction l generalizing i with
  | nil => rfl
  | cons k l ih =>
    cases i with
    | zero => rfl
    | succ i => simp [ih]
theorem share_eq (C : Caps) {u l : List Kept} (h : u.map shape = l.map shape) (i : ℕ) : share C u i = share C l i := by
  have b : u.map (·.tries.blocks.length) = l.map (·.tries.blocks.length) := by
    have := congrArg (List.map fun p : Kept × List ℕ => p.2.length) h
    simpa [List.map_map, comp_def, shape, length_keys] using this
  have o : u.map (·.tries.mus.length) = l.map (·.tries.mus.length) := by
    have := congrArg (List.map fun p : Kept × List ℕ => p.1.tries.mus.length) h
    simpa [List.map_map, comp_def, shape, clear] using this
  simp only [share, erase_map, b, o]

variable (κ : Row → Pair → Mat → Kernel)
def fillK (k : Kept) : PMF Kept := (fillT (κ k.cls.row k.s k.A) k.tries).map fun t => { k with tries := t }
def fillKs : List Kept → PMF (List Kept)
  | [] => PMF.pure []
  | k :: l => (fillK κ k).bind fun k' => (fillKs l).map (k' :: ·)
theorem mean_nil (G : List Kept → ℝ≥0∞) : mean (fillKs κ []) G = G [] := mean_pure _ _
theorem mean_cons (k l) (G : List Kept → ℝ≥0∞) :
    mean (fillKs κ (k :: l)) G = mean (fillK κ k) fun k' => mean (fillKs κ l) fun u => G (k' :: u) := by
  simp only [fillKs, mean_bind, mean_map]
theorem mean_append (l k) (G : List Kept → ℝ≥0∞) :
    mean (fillKs κ (l ++ [k])) G = mean (fillKs κ l) fun u => mean (fillK κ k) fun k' => G (u ++ [k']) := by
  induction l generalizing G with
  | nil => simp only [List.nil_append, mean_cons, mean_nil]
  | cons a l ih => simp only [List.cons_append, mean_cons, ih]
theorem fillK_empty (k : Kept) (e : k.tries = ⟨[], []⟩) : fillK κ k = PMF.pure k := by
  obtain ⟨cls, rho, A, s, t⟩ := k
  obtain rfl : t = ⟨[], []⟩ := e
  simp [fillK, fillT, fillL, PMF.pure_map]
theorem shape_fillK {k k' : Kept} (h : k' ∈ (fillK κ k).support) : shape k' = shape k := by
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ht
  exact Prod.ext rfl (keys_fill hl)
theorem shape_fill {l u : List Kept} (h : u ∈ (fillKs κ l).support) : u.map shape = l.map shape := by
  induction l generalizing u with
  | nil => obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; rfl
  | cons k l ih =>
    simp only [fillKs, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨k', hk, u', hu, rfl⟩ := h
    simp only [List.map_cons, shape_fillK κ hk, ih hu]
theorem mean_set (l : List Kept) (i : ℕ) (hi : i < l.length) (G : List Kept → ℝ≥0∞) :
    mean (fillKs κ l) G = mean (fillKs κ l) fun u => mean (fillK κ l[i]) fun k' => G (u.set i k') := by
  induction l generalizing i G with
  | nil => cases hi
  | cons k l ih =>
    cases i with
    | zero =>
      simp only [mean_cons, List.set_cons_zero, List.getElem_cons_zero, mean_const]
      exact mean_comm _ _ _
    | succ i =>
      simp only [mean_cons, List.set_cons_succ, List.getElem_cons_succ]
      exact mean_congr _ fun k' _ => ih i (by simpa using hi) _
theorem rest (l : List Kept) (i : ℕ) (a b : Kept) (G : List Kept → ℝ≥0∞) :
    mean (fillKs κ (l.set i a)) (fun u => G (u.set i b)) = mean (fillKs κ l) fun u => G (u.set i b) := by
  induction l generalizing i G with
  | nil => rfl
  | cons k l ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, mean_cons, mean_const]
    | succ i =>
      simp only [List.set_cons_succ, mean_cons]
      exact mean_congr _ fun k' _ => ih i fun v => G (k' :: v)
end MoulinMajority.AllKeys.Dither
