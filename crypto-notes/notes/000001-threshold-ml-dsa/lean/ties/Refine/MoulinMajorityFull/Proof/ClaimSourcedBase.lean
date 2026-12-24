import Refine.MoulinMajorityFull.Proof.ClaimStopsNum
import Refine.MoulinMajorityFull.Proof.ClaimTie
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {α β : Type}

def hedgesB (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (x : Move G) (t : Beside k N fin out last) : List (Bytes × ℕ) :=
  t.2.2.2.1.hedge :: match x with
    | .ask h _ _ c => (t.1.procs h).toList.flatMap fun p => (List.range 4).map fun i => (p.hedge, c + i)
    | _ => []
def srcPt (v : Sixty) (hc : Bytes × ℕ) : Point := .inr (.g (label "source") (encode [List.ofFn v, hc.1, le 8 hc.2]))
def srcB (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (x : Move G) (t : Beside k N fin out last) (u : Fin 3 → Sixty) :
    List Point :=
  (List.finRange 3).flatMap fun i => (hedgesB k N fin out last x t).flatMap fun hc =>
    (List.range 3).map fun j => srcPt (u i) (hc.1, hc.2 + j)

def srcPart (y : Bytes) : Sixty := fun i => (y.drop 3).getD i.val 0
theorem encode_sixty (v : Sixty) (l : List Bytes) :
    encode (List.ofFn v :: l) = [.ofNat 256 2] ++ (le 2 512).reverse ++ List.ofFn v ++ encode l := by
  simp only [encode_form, List.flatMap_cons, List.length_ofFn]
  have : (8 * 64).log2 / 8 + 1 = 2 := by decide
  rw [this]
  simp
theorem srcPart_encode (v : Sixty) (l : List Bytes) : srcPart (encode (List.ofFn v :: l)) = v := by
  funext i
  have hl : ((le 2 512).reverse).length = 2 := by decide
  rw [srcPart, encode_sixty]
  have e : ([Fin.ofNat 256 2] ++ (le 2 512).reverse ++ List.ofFn v ++ encode l).drop 3 = List.ofFn v ++ encode l := by
    rw [List.append_assoc, List.append_assoc]
    rw [show (3 : ℕ) = ([Fin.ofNat 256 2] ++ (le 2 512).reverse).length by simp [hl]]
    rw [← List.append_assoc, List.drop_left]
  rw [e, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
set_option linter.constructorNameAsVariable false in
theorem val_at (i : Fin 3) (v : Sixty) :
    (PMF.uniformOfFintype (Fin 3 → Sixty)).toOuterMeasure {u | u i = v} ≤ .ofReal (1 / 2 ^ 512) := by
  refine unif_le _ 512 ?_
  set S := univ.filter fun u : Fin 3 → Sixty => u ∈ {u : Fin 3 → Sixty | u i = v}
  have inj : Set.InjOn (fun p : (Fin 3 → Sixty) × Sixty => update p.1 i p.2) (S ×ˢ (univ : Finset Sixty) : Finset _) := by
    intro a ha b hb hab
    simp only [S, coe_product, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_univ, Set.mem_prod,
      Set.mem_univ, and_true] at ha hb
    have h2 : a.2 = b.2 := by simpa using congrFun hab i
    have h1 : a.1 = b.1 := by
      funext j
      by_cases hj : j = i
      · rw [hj, ha, hb]
      · have := congrFun hab j
        simp only [update_of_ne hj] at this
        exact this
    exact Prod.ext h1 h2
  have c := card_le_card_of_injOn _ (fun _ _ => mem_univ _) inj
  rw [card_product, card_univ, card_univ] at c
  have e : Fintype.card Sixty = 2 ^ 512 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
  rw [e] at c
  exact c
theorem vals_le (v : Sixty) :
    (PMF.uniformOfFintype (Fin 3 → Sixty)).toOuterMeasure {u | ∃ i, u i = v} ≤ .ofReal (3 / 2 ^ 512) := by
  have e : {u : Fin 3 → Sixty | ∃ i, u i = v} = ⋃ i, {u | u i = v} := by ext u; simp
  rw [e]
  refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_
  calc ∑ i : Fin 3, (PMF.uniformOfFintype (Fin 3 → Sixty)).toOuterMeasure {u | u i = v}
      ≤ ∑ _i : Fin 3, ENNReal.ofReal (1 / 2 ^ 512) := sum_le_sum fun i _ => val_at i v
    _ = ENNReal.ofReal (3 / 2 ^ 512) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; push_cast; ring
theorem mem_srcB {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
    {last : LayerOutput G β → State G → X Bool} {x : Move G} {t : Beside k N fin out last} {u : Fin 3 → Sixty} {z : Point}
    (h : z ∈ srcB k N fin out last x t u) : ∃ i hc, z = srcPt (u i) hc := by
  simp only [srcB, List.mem_flatMap, List.mem_map] at h
  obtain ⟨i, _, hc, _, j, _, rfl⟩ := h
  exact ⟨i, _, rfl⟩
theorem spread_srcB (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (x : Move G) (t : Beside k N fin out last) (z : Point) :
    (PMF.uniformOfFintype (Fin 3 → Sixty)).toOuterMeasure {u | z ∈ srcB k N fin out last x t u} ≤ .ofReal (3 / 2 ^ 512) := by
  have none : (∀ i hc, z ≠ srcPt i hc) → {u | z ∈ srcB k N fin out last x t u} = ∅ := by
    intro hz; ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hu; obtain ⟨i, hc, e⟩ := mem_srcB hu; exact hz _ _ e
  rcases z with z | f
  · rw [none (fun _ _ e => by cases e), MeasureTheory.measure_empty]; exact bot_le
  rcases f with y | ⟨l, y⟩ | ⟨a, l, y⟩
  · rw [none (fun _ _ e => by cases e), MeasureTheory.measure_empty]; exact bot_le
  · refine (MeasureTheory.measure_mono fun u hu => ?_).trans (vals_le (srcPart y))
    obtain ⟨i, hc, e⟩ := mem_srcB hu
    simp only [srcPt, Sum.inr.injEq, Fun.g.injEq] at e
    exact ⟨i, by rw [e.2, srcPart_encode]⟩
  · rw [none (fun _ _ e => by cases e), MeasureTheory.measure_empty]; exact bot_le
end Refine.MoulinMajorityFull
