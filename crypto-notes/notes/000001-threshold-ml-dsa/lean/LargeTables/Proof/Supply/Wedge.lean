import LargeTables.Statement.Engine.Wedge
import LargeTables.Proof.Rings.Fill

/-! # The deal on pairs is sound, and the algebra of the wedge that WedgeSound uses -/
noncomputable section
namespace LargeTables.Proof
open Finset Function Classical

theorem pair_sound {H W Val : Type} [AddCommGroup W] [AddCommGroup Val] {f : ℕ} (code : AddSubgroup (H → W)) (chosen : (H → W) →+ Val) (p : H)
    (meet : (H → W) × Val →+ H → W) {g : ℕ} (hg : 2 ≤ g) (m : Deal.Meets code chosen meet) : (Deal.pair p meet).Sound code chosen g f := by
  have add (u u' : Finset H → W) (v v' : Unit → Val) : meet (fun l => u {p, l} + u' {p, l}, v () + v' ()) =
      meet (fun l => u {p, l}, v ()) + meet (fun l => u' {p, l}, v' ()) := by rw [← map_add]; rfl
  refine ⟨fun u u' v v' => ⟨fun j => funext fun _ => ?_, funext fun l => ?_⟩, fun j u u' v v' h e => ?_, fun u v c => ?_, fun C' y _ hp hy => ?_⟩
  · simp only [Pi.add_apply, add]; split_ifs <;> rfl
  · simp only [Pi.add_apply, add]; split_ifs
    · simp
    · abel
  · have two (l) : #({p, l} : Finset H) ≤ g := card_le_two.trans hg
    by_cases hj : j = p
    · subst hj
      have s : (fun l => u {j, l}) = fun l => u' {j, l} := funext fun l => h _ (mem_insert_self _ _) (two l)
      have s' (l) : u {j, l} = u' {j, l} := congrFun s l
      simp only [Deal.pair, e rfl, s', implies_true, and_self]
    · refine ⟨funext fun _ => ?_, fun e => absurd e hj⟩
      simp only [Deal.pair, if_neg hj]
      exact h _ (mem_insert_of_mem (mem_singleton_self _)) (two j)
  · intro y
    have e : y = meet (fun l => u {p, l}, v ()) := funext fun j => by
      simp only [y, Deal.pair]; split_ifs with h
      · simp [h]
      · simp
    rw [e]; exact m.1 _ _
  · let u : Finset H → W := fun B => if h : ∃ j, B = {p, j} then y () h.choose else 0
    have hu (j) : u {p, j} = y () j := by
      have h : ∃ l, ({p, j} : Finset H) = {p, l} := ⟨j, rfl⟩
      simp only [u, dif_pos h]
      have e := h.choose_spec
      generalize h.choose = l at e
      have a : j ∈ ({p, l} : Finset H) := e ▸ mem_insert_of_mem (mem_singleton_self _)
      have b : l ∈ ({p, j} : Finset H) := e ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at a b
      rcases a with rfl | rfl
      · rcases b with rfl | rfl <;> rfl
      · rfl
    have fix : meet (fun l => y () l, chosen (y ())) = y () := m.2 _ (hy ()).1
    refine ⟨u, fun B hB => ?_, funext fun l => ?_, fun j c => ?_⟩
    · by_cases h : ∃ j, B = {p, j}
      · obtain ⟨j, rfl⟩ := h
        obtain ⟨l, hl, hl'⟩ := not_disjoint_iff.1 hB
        rcases mem_insert.1 hl with rfl | hl
        · exact absurd hl' hp
        · rw [hu]; exact (hy ()).2 j (mem_singleton.1 hl ▸ hl')
      · exact dif_neg h
    · simp only [hu, fix]; split_ifs; exacts [rfl, sub_self _]
    · simp only [hu, fix]; split_ifs with h
      · rw [h]
      · rfl

/-- A double sum over an alternating table is alternating. -/
theorem alternating {H R : Type} [Fintype H] [LinearOrder H] [CommRing R] (t : H → H → R) (anti : ∀ a b, t b a = -t a b) (diag : ∀ a, t a a = 0) (c c' : H → R) :
    (∑ a, c a * ∑ b, c' b * t a b = -∑ a, c' a * ∑ b, c b * t a b) ∧ ∑ a, c a * ∑ b, c b * t a b = 0 := by
  constructor
  · simp only [mul_sum, ← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [anti a b]; ring
  · simp only [mul_sum]
    rw [← sum_product']
    refine sum_involution (fun z _ => z.swap) (fun z _ => ?_) (fun z _ h e => h ?_) (fun _ _ => by simp) fun _ _ => rfl
    · simp only [Prod.fst_swap, Prod.snd_swap]; rw [anti z.1 z.2]; ring
    · have : z.2 = z.1 := congrArg Prod.fst e
      rw [this, diag]; ring

section
variable {H σ W Val : Type} [Fintype H] [LinearOrder H] [AddCommGroup W] [AddCommGroup Val] {k : Ring H σ} (w : Wedge k W Val)
  (u u' : Finset H → k.P × (w.words → W))
theorem value_add (a b : H) : w.value (u + u') a b = w.value u a b + w.value u' a b := by
  simp only [Wedge.value, Pi.add_apply, Prod.fst_add]; split_ifs <;> ring
theorem early_add (c a : H) : w.early (u + u') c a = w.early u c a + w.early u' c a := by
  have : w.value (u + u') a = fun b => w.value u a b + w.value u' a b := funext (value_add w u u' a)
  simp only [Wedge.early, this, Ring.extend_add]; ring
theorem first_add (c : w.words) : w.first (u + u') c = w.first u c + w.first u' c := by
  funext j
  have : w.early (u + u') c = fun a => w.early u c a + w.early u' c a := funext (early_add w u u' c)
  simp only [Wedge.first, this, Ring.extend_add]; rfl
theorem value_anti (a b : H) : w.value u b a = -w.value u a b := by
  have : ({w.dealer, b, a} : Finset H) = {w.dealer, a, b} := by rw [pair_comm b a]
  simp only [Wedge.value, this]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, h.not_gt]
  · simp
  · simp [h, h.not_gt]
/-- The row of the check for the holder c. -/
def check (c b : H) : k.P := (if b = c then 1 else 0) - if b ∈ w.nodes then k.pts.weight (k.pts.x c) w.nodes b else 0
theorem check_sum (y : H → k.P) (c : H) : y c - k.extend w.nodes y (k.pts.x c) = ∑ b, check w c b * y b := by
  simp only [check, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, Ring.extend, sum_ite_mem, univ_inter]
/-- D_ic, for any two holders. -/
def gap (i c : H) : k.P := w.early u c i - k.extend w.nodes (w.early u c) (k.pts.x i)
theorem gap_eq (i c : H) : gap w u i c = ∑ a, check w i a * ∑ b, check w c b * w.value u a b := by
  rw [gap, check_sum]; exact sum_congr rfl fun a _ => by rw [Wedge.early, check_sum]
theorem gap_anti (i c : H) : gap w u i c = -gap w u c i ∧ gap w u c c = 0 := by
  have diag (a) : w.value u a a = 0 := by simp [Wedge.value]
  simp only [gap_eq]
  exact ⟨(alternating _ (value_anti w u) diag _ _).1, (alternating _ (value_anti w u) diag _ 0).2⟩
variable {u u'} in
theorem value_congr {a : H} (h : ∀ b, u {w.dealer, a, b} = u' {w.dealer, a, b}) : w.value u a = w.value u' a := funext fun b => by simp only [Wedge.value, h]
end

end LargeTables.Proof
