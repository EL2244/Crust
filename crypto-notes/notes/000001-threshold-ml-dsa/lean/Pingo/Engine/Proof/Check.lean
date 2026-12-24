import Pingo.Engine.Proof.Basic
import Pingo.Engine.Proof.Levels
/-! The check on values: a true view has error zero, and a false one keeps its error. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
variable {L : G.Lay} {v : G.Seen} {I : G.Inputs}

theorem inner_list {β : Type} {F : Type} [Field F] (l : List β) (f : β → F) (g : ℕ → F)
    (h : ∀ i b, l[i]? = some b → g i = f b) : ∑ i ∈ range l.length, g i = (l.map f).sum := by
  rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_map]
  exact h _ _ (List.getElem?_eq_getElem _)

theorem sum_flatMap {β γ : Type} {F : Type} [AddCommMonoid F] (l : List β) (k : β → List γ) (f : γ → F) :
    ((l.flatMap k).map f).sum = (l.map fun b => ((k b).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]

/-- After the circuit the error is `Σ ω_p (e_p + τ_p)`. -/
theorem batch_error (hR : G.circ.Reads) (L : G.Lay) (v : G.Seen) (I : G.Inputs) :
    inner (count L) (batch L v I).X (batch L v I).Y + (batch L v I).Z = ∑ p, ∑ a ∈ L.atts.toFinset, weight L v p a *
      (G.circ.opened (I.x a) (I.μ a) (replies v a) p + up G.F (replies v a p)) := by
  have a : inner (count L) (batch L v I).X (batch L v I).Y = ∑ p, ∑ a ∈ L.atts.toFinset, weight L v p a *
      ((G.circ.prods p).map fun t => G.circ.wire (I.x a) (I.μ a) (replies v a) t.1 *
        G.circ.wire (I.x a) (I.μ a) (replies v a) t.2).sum := by
    rw [inner, count, sum_range_succ, inner_list (pairs L) (fun q => weight L v q.1.1 q.2 *
      (G.circ.wire (I.x q.2) (I.μ q.2) (replies v q.2) q.1.2.1 * G.circ.wire (I.x q.2) (I.μ q.2) (replies v q.2) q.1.2.2))]
    · have : (batch L v I).Y (pairs L).length = 0 := by simp [batch]
      rw [this, mul_zero, add_zero, pairs, sum_flatMap, Circuit.products, sum_flatMap,
        ← List.sum_toFinset _ hR.1, show G.circ.order.toFinset = univ from eq_univ_of_forall fun p => by simpa using hR.2.1 p]
      refine sum_congr rfl fun p _ => ?_
      simp only [List.map_map, comp_def, ← List.sum_toFinset _ L.nodup, ← List.sum_map_mul_left]
      induction G.circ.prods p with
      | nil => simp
      | cons t l ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]
    · rintro i ⟨q, a⟩ h
      simp only [batch, h, mul_assoc]
  rw [a]
  simp only [batch, ← sum_add_distrib, ← mul_add, Circuit.opened, Circuit.form, add_assoc]

theorem levels_pos {i : ℕ} (h : i < levels (count L)) : 1 ≤ blocks (count L) (i + 1) := by
  unfold blocks
  split_ifs
  · have pos : 0 < span (count L) 1 := by unfold span; positivity
    exact (Nat.le_div_iff_mul_le pos).2 (by unfold count; omega)
  · omega

theorem inner_size (L : G.Lay) (v : G.Seen) (I : G.Inputs) {i : ℕ} (h : i < levels (count L)) :
    inner (size (count L) i) (claim L v I i).X (claim L v I i).Y =
      inner (blocks (count L) (i + 1) * span (count L) (i + 1)) (claim L v I i).X (claim L v I i).Y := by
  cases i with
  | zero =>
    have pos : 0 < span (count L) 1 := by unfold span; positivity
    have le : count L ≤ blocks (count L) 1 * span (count L) 1 := by
      have := Nat.lt_div_mul_add (a := count L + span (count L) 1 - 1) pos
      simp only [blocks, if_true]; omega
    refine sum_subset (range_subset_range.2 le) fun k _ hk => ?_
    have : (pairs L)[k]? = none := List.getElem?_eq_none (by simp [size, count] at hk; omega)
    simp [claim, batch, this]
  | succ i =>
    congr 1
    simp only [size, span, blocks, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_eq_right]
    rw [← pow_succ']; congr 1; omega

theorem size_last (L : G.Lay) : size (count L) (levels (count L)) = 1 := by
  unfold size
  split_ifs with h
  · have := Nat.le_pow_clog (by norm_num : 1 < 8) (count L)
    rw [show Nat.clog 8 (count L) = 0 from h] at this
    unfold count at *; omega
  · simp [span]

theorem reply_last (v : G.Seen) (m : G.Msg) (c : G.Coins) : reply (v ++ [(m, c)]) (v.length + 1) = m := by simp [reply]
theorem coins_last (v : G.Seen) (m : G.Msg) (c : G.Coins) : coins (v ++ [(m, c)]) (v.length + 1) = c := by simp [coins]

theorem isTrue_snoc (hR : G.circ.Reads) (m : G.Msg) (c : G.Coins) :
    IsTrue L (v ++ [(m, c)]) I ↔ IsTrue L v I ∧ m = truth L (v.length + 1) v I := by
  have t : ∀ r ≤ v.length + 1, truth L r (v ++ [(m, c)]) I = truth L r v I := fun r hr => term_append hR 1 L v _ I hr
  simp only [IsTrue, List.length_append, List.length_singleton]
  constructor
  · intro h
    refine ⟨fun r a b => ?_, ?_⟩
    · rw [← reply_append v _ a b, h r a (by omega), t r (by omega)]
    · rw [← t _ le_rfl, ← h _ (by omega) le_rfl, reply_last]
  · rintro ⟨h, e⟩ r a b
    rw [t r b]
    rcases b.eq_or_lt with rfl | b
    · rwa [reply_last]
    · rw [reply_append v _ a (by omega), h r a (by omega)]

/-- The shown values of a level, from the reply `m`. -/
def shownAt (I : G.Inputs) (i : ℕ) (m : G.Msg) : ℕ → G.F := fun k => entry m.2 (k - 1) + I.level (i + 1) k

theorem error_before {i : ℕ} (e : v.length = G.circ.depth + i) (h : i ≤ levels (count L)) :
    error L v I = inner (size (count L) i) (claim L v I i).X (claim L v I i).Y + (claim L v I i).Z := by
  rw [error, if_pos (by unfold last; omega)]
  simp only [e, Nat.add_sub_cancel_left]

theorem error_level (hR : G.circ.Reads) {i : ℕ} (e : v.length = G.circ.depth + i) (h : i < levels (count L)) (m : G.Msg)
    (c : G.Coins) : error L (v ++ [(m, c)]) I =
      (gap G.node (blocks (count L) (i + 1)) (span (count L) (i + 1)) (claim L v I i) (shownAt I i m)).eval (c G.first) := by
  rw [error_before (i := i + 1) (by simp [e, add_assoc]) h, eval_gap]
  simp only [claim, size, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
  rw [claim_append hR L v _ I e.ge, ← e, reply_last, coins_last]
  rfl

theorem error_open (hR : G.circ.Reads) (e : v.length + 1 = last L) (m : G.Msg) (c : G.Coins) :
    error L (v ++ [(m, c)]) I = (c G.first + (claim L v I (levels (count L))).Y 0) *
      ((claim L v I (levels (count L))).X 0 + m.2 0) + error L v I := by
  have e' : v.length = G.circ.depth + levels (count L) := by unfold last at e; omega
  rw [error_before e' le_rfl, size_last, error, if_neg (by simp [e]), delta, claim_append hR L v _ I e'.ge, ← e, reply_last,
    coins_last, delta_eq]
  simp [inner]

theorem true_level (hR : G.circ.Reads) {i : ℕ} (e : v.length = G.circ.depth + i) (h : i < levels (count L)) {m : G.Msg}
    (hm : keep L (v.length + 1) m = m) : m = truth L (v.length + 1) v I ↔ ∀ k, 1 ≤ k → k ≤ 2 * blocks (count L) (i + 1) - 2 →
      shownAt I i m k = (claim L v I i).psi G.node (blocks (count L) (i + 1)) (span (count L) (i + 1)) (G.node k) := by
  have lv : IsLevel L (v.length + 1) := ⟨by omega, by unfold last; omega⟩
  have ne : v.length + 1 ≠ last L := lv.2.ne
  have sub : v.length + 1 - G.circ.depth = i + 1 := by omega
  have b8 := blocks_le (count L) (i + 1)
  have el : ∀ k : Fin 14, (truth L (v.length + 1) v I).2 k = if k.val < 2 * blocks (count L) (i + 1) - 2 then
      (claim L v I i).psi G.node (blocks (count L) (i + 1)) (span (count L) (i + 1)) (G.node (k + 1)) + I.level (i + 1) (k + 1)
      else 0 := fun k => by
    simp only [truth, term, keep, element, lv, ne, sub, true_and, false_and, or_false, if_false, one_mul, Nat.add_sub_cancel]
  constructor
  · intro t k a b
    have lt : k - 1 < 14 := by omega
    rw [shownAt, entry, dif_pos lt, t, el, if_pos (by simp only; omega)]
    simp only [show k - 1 + 1 = k by omega, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro t
    refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_)
    · have : ¬ (G.circ.round p = v.length + 1 ∧ a ∈ L.atts) := fun k => by have := (hR.2.2.2.1 p).2; omega
      rw [← hm]; simp only [truth, term, keep, if_neg this]
    · rw [el]
      split_ifs with a
      · rw [← t (k + 1) (by omega) (by omega), shownAt, entry, dif_pos (by simp), add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rfl
      · rw [← hm]; simp only [keep, lv, ne, sub, true_and, false_and, or_false, if_neg a]

theorem true_open (hR : G.circ.Reads) (e : v.length + 1 = last L) {m : G.Msg} (hm : keep L (v.length + 1) m = m) :
    m = truth L (v.length + 1) v I ↔ (claim L v I (levels (count L))).X 0 + m.2 0 = 0 := by
  have lv : ¬ IsLevel L (last L) := fun k => lt_irrefl _ k.2
  rw [e] at hm ⊢
  constructor
  · intro t
    rw [t]; simp [truth, term, keep, element, CharTwo.add_self_eq_zero]
  · intro t
    refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_)
    · have : ¬ (G.circ.round p = last L ∧ a ∈ L.atts) := fun k => by have := (hR.2.2.2.1 p).2; unfold last at k; omega
      rw [← hm]; simp only [truth, term, keep, if_neg this]
    · by_cases k0 : k = 0
      · subst k0
        simp [truth, term, keep, element, (CharTwo.add_eq_zero.1 t)]
      · rw [← hm]; simp [truth, term, keep, lv, k0]

theorem error_batch (hR : G.circ.Reads) (e : v.length = G.circ.depth) : error L v I = ∑ p, ∑ a ∈ L.atts.toFinset,
    weight L v p a * (G.circ.opened (I.x a) (I.μ a) (replies v a) p + up G.F (replies v a p)) := by
  rw [error_before (i := 0) e (Nat.zero_le _), ← batch_error hR]; rfl

section Binary
variable {T' : ℕ} {C : Circuit T'} {F : Type} [CommRing F] [CharP F 2] {x : In C.Fair T' → F} {μ : C.P → F}
theorem opened_mem (hx : ∀ i, x i ∈ (up F).range) (hμ : ∀ p, μ p ∈ (up F).range) (e : C.P → Bit) (p : C.P) :
    C.opened x μ e p ∈ (up F).range := by
  have mk : ∀ p, C.mask μ p ∈ (up F).range := fun p => by
    unfold Circuit.mask; split_ifs; exact zero_mem _; exact hμ p
  have wr : ∀ w, C.wire x μ e w ∈ (up F).range := fun w => list_sum_mem fun y hy => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
    cases s with
    | one => exact one_mem _
    | drawn i => exact hx i
    | shown q => exact add_mem ⟨_, rfl⟩ (mk q)
  refine add_mem (add_mem (list_sum_mem fun y hy => ?_) (add_mem (wr _) (list_sum_mem fun y hy => ?_))) (mk p)
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy; exact mul_mem (wr _) (wr _)
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy; exact mul_mem ⟨_, rfl⟩ (wr _)
end Binary

theorem values_mem (L : G.Lay) (t : G.Table) (pid : G.Dg) (a : G.Att) :
    (∀ i, (values L t pid).x a i ∈ (up G.F).range) ∧ ∀ p, (values L t pid).μ a p ∈ (up G.F).range := by
  refine ⟨fun i => ?_, fun p => by
    simp only [values, inputs, value]; exact sum_mem fun U _ => RingHom.mem_range_self _ _⟩
  rcases i with i | ⟨s, l⟩
  · simp only [values, inputs, value]; exact sum_mem fun U _ => RingHom.mem_range_self _ _
  · simp only [values, inputs, value]
    refine sum_mem fun U _ => ?_
    unfold without; split_ifs; exact zero_mem _; exact natCast_mem _ _

theorem truth_bit {p : G.circ.P} {a : G.Att} (ha : a ∈ L.atts) :
    (truth L (G.circ.round p) v I).1 p a = G.bit (G.circ.opened (I.x a) (I.μ a) (replies v a) p) := by
  simp [truth, term, keep, ha]

theorem complete : Complete := fun G ok hR L v t pid h1 h2 ht => by
  have base : ∀ v : G.Seen, v.length = G.circ.depth → IsTrue L v (values L t pid) → error L v (values L t pid) = 0 :=
    fun v e ht => by
      rw [error_batch hR e]
      refine sum_eq_zero fun p _ => sum_eq_zero fun a ha => mul_eq_zero_of_right _ ?_
      obtain ⟨b, hb⟩ := opened_mem (values_mem L t pid a).1 (values_mem L t pid a).2 (replies v a) p
      have : replies v a p = b := by
        rw [replies, ht _ (hR.2.2.2.1 p).1 (e ▸ (hR.2.2.2.1 p).2), truth_bit (List.mem_toFinset.1 ha), ← hb, bit_up ok]
      rw [this, hb, CharTwo.add_self_eq_zero]
  induction v using List.reverseRecOn with
  | nil => exact base _ (le_antisymm (Nat.zero_le _) h1) ht
  | append_singleton w y ih =>
    obtain ⟨m, c⟩ := y
    by_cases e : (w ++ [(m, c)]).length = G.circ.depth
    · exact base _ e ht
    simp only [List.length_append, List.length_singleton] at h1 h2 e
    obtain ⟨tw, tm⟩ := (isTrue_snoc hR m c).1 ht
    have z := ih (by omega) (by omega) tw
    have km : keep L (w.length + 1) m = m := by rw [tm]; exact keep_term ..
    rcases h2.eq_or_lt with h2 | h2
    · rw [error_open hR h2, (true_open hR h2 km).1 tm, z, mul_zero, add_zero]
    · obtain ⟨i, e'⟩ : ∃ i, w.length = G.circ.depth + i := ⟨w.length - G.circ.depth, by omega⟩
      have lt : i < levels (count L) := by unfold last at h2; omega
      rw [error_level hR e' lt, (gap_eq_zero ok.node (levels_pos lt) (blocks_le ..) _ _ _).2
        ⟨by rw [← inner_size L w _ lt, ← error_before e' lt.le, z], (true_level hR e' lt km).1 tm⟩, Polynomial.eval_zero]

theorem roundByRound : RoundByRound := fun G ok hR L v I m lt kept caught => by
  set m' := keep L (v.length + 1) m with hm'
  have km : keep L (v.length + 1) m' = m' := keep_keep ..
  have zero : (∀ c, Caught L (v ++ [(m', c)]) I) →
      mean (unif G.Coins) (fun c => ind (¬ Caught L (v ++ [(m', c)]) I)) ≤ 14 / Fintype.card G.F := fun h =>
    mean_le _ fun c _ => by rw [ind_neg (not_not.2 (h c))]; exact zero_le
  have few : ∀ (k : G.Pos) (n : ℕ), n ≤ 14 → (∀ c, {y | error L (v ++ [(m', update c k y)]) I = 0}.encard ≤ n) →
      mean (unif G.Coins) (fun c => ind (¬ Caught L (v ++ [(m', c)]) I)) ≤ 14 / Fintype.card G.F := fun k n hn h => by
    refine (mean_ind_mono _ (E' := fun c => error L (v ++ [(m', c)]) I = 0) fun c _ a => ?_).trans
      ((mean_coin k _ n h).trans (ENNReal.div_le_div_right (by exact_mod_cast hn) _))
    by_contra b; exact a fun _ _ => b
  by_cases tr : IsTrue L v I ∧ m' = truth L (v.length + 1) v I
  · exact zero fun c _ f => absurd ((isTrue_snoc hR m' c).2 tr) f
  rcases lt_trichotomy (v.length + 1) G.circ.depth with d | d | d
  · exact zero fun c a => by simp at a; omega
  · -- the weights
    obtain ⟨p, a, ha, ne⟩ : ∃ p a, a ∈ L.atts ∧ G.circ.opened (I.x a) (I.μ a) (replies (v ++ [(m', 0)]) a) p +
        up G.F (replies (v ++ [(m', 0)]) a p) ≠ 0 := by
      by_contra n
      refine tr ((isTrue_snoc hR m' 0).1 fun r h1 h2 => ?_)
      have k : keep L r (reply (v ++ [(m', 0)]) r) = reply (v ++ [(m', 0)]) r := by
        simp only [List.length_append, List.length_singleton] at h2
        rcases h2.eq_or_lt with rfl | h2
        · rwa [reply_last]
        · rw [reply_append v _ h1 (by omega)]; exact kept r h1 (by omega)
      simp only [List.length_append, List.length_singleton] at h2
      refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun j => ?_)
      · by_cases u : G.circ.round p = r ∧ a ∈ L.atts
        · obtain ⟨rfl, ha⟩ := u
          have := CharTwo.add_eq_zero.1 (not_not.1 fun z => n ⟨p, a, ha, z⟩)
          rw [truth_bit ha, this, bit_up ok]; rfl
        · rw [← k]; simp only [truth, term, keep, if_neg u]
      · have u : ¬ ((IsLevel L r ∧ j.val < 2 * blocks (count L) (r - G.circ.depth) - 2) ∨ (r = last L ∧ j = 0)) := by
          rintro (⟨u, -⟩ | ⟨u, -⟩)
          · have := u.1; omega
          · unfold last at u; omega
        rw [← k]; simp only [truth, term, keep, if_neg u]
    refine few (G.spot L p a) 1 (by norm_num) fun c => ?_
    have rp : ∀ c, replies (v ++ [(m', c)]) = replies (v ++ [(m', 0)]) := fun c => by
      funext a q
      simp only [replies, reply, ← List.getElem?_map, List.map_append, List.map_cons, List.map_nil]
    have wt : ∀ c, weight L (v ++ [(m', c)]) = fun q b => c (G.spot L q b) := fun c => by
      funext q b; rw [Setting.weight, ← d, coins_last]
    let κ : G.circ.P × G.Att → G.F := fun q => G.circ.opened (I.x q.2) (I.μ q.2) (replies (v ++ [(m', 0)]) q.2) q.1 +
      up G.F (replies (v ++ [(m', 0)]) q.2 q.1)
    have mem : (p, a) ∈ (univ : Finset G.circ.P) ×ˢ L.atts.toFinset := by simpa using ha
    refine le_trans (le_of_eq (congrArg _ ?_)) (encard_linear ne
      (∑ q ∈ ((univ : Finset G.circ.P) ×ˢ L.atts.toFinset).erase (p, a), c (G.spot L q.1 q.2) * κ q))
    ext y
    simp only [Set.mem_setOf_eq]
    rw [error_batch hR (by simpa using d), rp, wt, ← sum_product' (f := fun q b => update c (G.spot L p a) y (G.spot L q b) * κ (q, b)),
      ← add_sum_erase _ _ mem, update_self, sum_congr rfl fun q hq => ?_]
    rw [update_of_ne fun k => (mem_erase.1 hq).1 ?_]
    have := ok.spot L _ _ _ _ (by simpa using (mem_erase.1 hq).2) ha k
    exact Prod.ext this.1 this.2
  · rcases (Nat.succ_le_of_lt lt).eq_or_lt with e | e
    · -- Open
      by_cases z : (claim L v I (levels (count L))).X 0 + m'.2 0 = 0
      · refine zero fun c _ _ => ?_
        rw [error_open hR e, z, mul_zero, zero_add]
        exact caught (by omega) fun a => tr ⟨a, (true_open hR e km).2 z⟩
      · refine few G.first 1 (by norm_num) fun c => le_trans (le_of_eq (congrArg _ ?_)) (encard_linear z
          ((claim L v I (levels (count L))).Y 0 * ((claim L v I (levels (count L))).X 0 + m'.2 0) + error L v I))
        ext y
        simp only [Set.mem_setOf_eq]
        rw [error_open hR e, update_self, add_mul, add_assoc]
    · -- a level
      obtain ⟨i, e'⟩ : ∃ i, v.length = G.circ.depth + i := ⟨v.length - G.circ.depth, by omega⟩
      have li : i < levels (count L) := by unfold last at e; omega
      have nz : gap G.node (blocks (count L) (i + 1)) (span (count L) (i + 1)) (claim L v I i) (shownAt I i m') ≠ 0 := fun z => by
        obtain ⟨a, b⟩ := (gap_eq_zero ok.node (levels_pos li) (blocks_le ..) _ _ _).1 z
        rw [← inner_size L v I li, ← error_before e' li.le] at a
        exact tr ⟨not_not.1 fun f => caught (by omega) f a, (true_level hR e' li km).2 b⟩
      refine few G.first 14 le_rfl fun c => ?_
      simp only [error_level hR e' li, update_self]
      refine encard_roots nz ((natDegree_gap ok.node (blocks_le ..) ..).trans ?_)
      have := blocks_le (count L) (i + 1)
      omega

end Pingo.Engine.Proof
