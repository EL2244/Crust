import Aggregate.Circuit.Proof.Fidelity.Gadget
import Aggregate.Circuit.Statement.Fidelity.Fold
import Aggregate.Circuit.Statement.Fidelity.TranscriptMeaning
import Aggregate.Outer.Statement.ClaimFold

open Finset Classical

namespace Aggregate.Iop.Fidelity.Fold

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.ClaimFold

theorem chunks_flatten {α : Type} {n : ℕ} (hn : 0 < n) (f : ℕ) (l : List α) (h : l.length ≤ f) :
    (chunks n f l).flatten = l := by
  induction f generalizing l with
  | zero => simp [chunks, List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]
  | succ f ih =>
    unfold chunks
    split_ifs with he
    · simp [List.isEmpty_iff.1 he]
    · have : l ≠ [] := fun e => he (by simp [e])
      have := List.length_pos_iff.2 this
      rw [List.flatten_cons, ih _ (by simp; omega), List.take_append_drop]

theorem chunks_rel {α β : Type} {r : α → β → Prop} {n : ℕ} (hn : 0 < n) (f : ℕ) (l : List α)
    (h : l.length ≤ f) (ess : List (List β)) (H : List.Forall₂ (List.Forall₂ r) (chunks n f l) ess) :
    List.Forall₂ r l ess.flatten ∧ ess = chunks n f ess.flatten := by
  induction f generalizing l ess with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    cases H; simp [chunks]
  | succ f ih =>
    unfold chunks at H
    split_ifs at H with he
    · cases H; simp [chunks, List.isEmpty_iff.1 he]
    · have : l ≠ [] := fun e => he (by simp [e])
      have hp := List.length_pos_iff.2 this
      cases H with
      | @cons _ e _ es h1 h2 =>
        obtain ⟨a, b⟩ := ih (l.drop n) (by simp; omega) es h2
        have l1 := h1.length_eq
        have l2 := a.length_eq
        simp only [List.length_take, List.length_drop] at l1 l2
        refine ⟨by simpa using List.rel_append h1 a, ?_⟩
        have ne : (e ++ es.flatten).isEmpty = false := by
          cases e with
          | nil => rw [List.length_nil] at l1; omega
          | cons => rfl
        rw [List.flatten_cons, chunks, ne]
        by_cases c : n ≤ l.length
        · have : e.length = n := by omega
          rw [List.take_left' this, List.drop_left' this, ← b]; rfl
        · have z : es.flatten = [] := List.length_eq_zero_iff.1 (by omega)
          have t : e.length ≤ n := by omega
          rw [z] at b
          simp [z, List.take_of_length_le t, List.drop_of_length_le t, ← b]

variable {MU M Cz : ℕ}

theorem fixed_eq (k : Fin (MU + M + 6)) :
    fixedAt ⟨MU, M, 4⟩ Cz k = (zOf MU M Cz k).map fun b => if b then 1 else 0 := by
  have := k.isLt
  unfold fixedAt zOf vars
  dsimp only
  split_ifs <;> first | rfl | omega

theorem down_map {n lo hi : ℕ} (h : hi ≤ n) :
    ((List.finRange n).reverse.filter fun k => decide (lo ≤ k.val ∧ k.val < hi)).map Fin.val =
      down lo hi := by
  rw [down, List.filter_reverse, List.map_reverse]
  congr 1
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ (List.pairwise_lt_range' ..) fun a => ?_
  · exact List.pairwise_map.2 ((List.pairwise_lt_finRange n).filter _)
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_range'_1]
    exact ⟨fun ⟨k, hk, e⟩ => by omega, fun h => ⟨⟨a, by omega⟩, by simp; omega, rfl⟩⟩

theorem order_map : (order MU M Cz).map Fin.val = orderFixed ⟨MU, M, 4⟩ Cz := by
  have e : (fun k : Fin (MU + M + 6) => decide (zOf MU M Cz k = none)) =
      (fun k => (fixedAt ⟨MU, M, 4⟩ Cz k).isNone) ∘ Fin.val := by
    funext k; simp only [Function.comp, fixed_eq]; cases zOf MU M Cz k <;> simp
  unfold order orderFixed
  dsimp only
  rw [e, ← List.filter_map, List.map_append, List.map_append, down_map (by omega),
    down_map (by omega), down_map le_rfl]
  rfl

noncomputable def upd {ι E : Type} (Q : ι → E) (ks : List ι) (rs : List E) : ι → E :=
  (ks.zip rs).foldl (fun Q p => Function.update Q p.1 p.2) Q

theorem upd_cons {ι E : Type} (Q : ι → E) (k : ι) (ks : List ι) (r : E) (rs : List E) :
    upd Q (k :: ks) (r :: rs) = upd (Function.update Q k r) ks rs := rfl

theorem upd_eq {n : ℕ} {α E : Type} (g : α → E) (Q : Fin n → E) (ks : List (Fin n)) (rs : List α)
    (hn : ks.Nodup) (k : Fin n) :
    upd Q ks (rs.map g) k = (((ks.map Fin.val).zip rs).lookup k.val).elim (Q k) g := by
  induction ks generalizing rs Q with
  | nil => simp [upd]
  | cons a ks ih =>
    cases rs with
    | nil => simp [upd]
    | cons r rs =>
      have hn' := List.nodup_cons.1 hn
      rw [List.map_cons, upd_cons, ih _ rs hn'.2]
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
      by_cases h : k = a
      · subst h
        have : ((ks.map Fin.val).zip rs).lookup k.val = none := by
          rw [List.lookup_eq_none_iff]
          intro p hp
          obtain ⟨b, hb, e⟩ := List.mem_map.1 (List.of_mem_zip hp).1
          simp only [bne_iff_ne, ne_eq]
          exact fun c => hn'.1 (by rwa [show k = b from Fin.ext (by omega)])
        simp [this]
      · have : (k.val == a.val) = false := by simpa [Fin.ext_iff] using h
        simp [this, Function.update_apply, h]

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
  {X : Model K R} {σ : ℕ → K}

theorem ev_joined {w : List (Lc R)} (h : w.length = 4) (hw : ∀ a ∈ w, IsWord σ a) :
    ev σ (joined X.O w) = elem X (w.map (vk σ)) := by
  match w, h with
  | [a, b, c, d], _ =>
    have ha : ev σ a = _ := hw a (by simp)
    have hb : ev σ b = _ := hw b (by simp)
    have hc : ev σ c = _ := hw c (by simp)
    have hd : ev σ d = _ := hw d (by simp)
    simp [joined, joinAt, ev_add, ev_scale, elem, sum_range_succ, ← ha, ← hb, ← hc, ← hd]

theorem ev_accAt (i : ℕ) :
    ev σ (accAt X.O i) = elem X ((List.range 4).map fun l => σ (stmt (32 + 4 * i + l))) := by
  rw [accAt, ev_joined (by simp) fun a ha => ?_, List.map_map]
  · congr 2; funext l; exact vk_eq (ev_var _)
  · obtain ⟨l, _, rfl⟩ := List.mem_map.1 ha
    rw [IsWord, vk_eq (ev_var _), ev_var]

theorem horner_sum (g : R) (l : List R) :
    l.foldr (fun x a => a * g + x) 0 = ∑ i ∈ range l.length, g ^ i * l.getD i 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.foldr_cons, ih, List.length_cons, sum_range_succ', sum_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, one_mul, pow_succ]
    congr 1; exact sum_congr rfl fun i _ => by ring

theorem spec_powers (g : Lc R) (xs : List (Lc R)) : Spec X σ (powers X.O g xs) fun c =>
    ev σ c = ∑ i ∈ range xs.length, ev σ g ^ i * (xs.map (ev σ)).getD i 0 := by
  refine (spec_turns_val (ev σ) (fun a x => a * ev σ g + ev σ x) _ _ _ fun b x _ =>
    (spec_mul _ _).bind fun t => .pure fun _ h => by rw [ev_add, h]).mono fun c _ h => ?_
  rw [h, ← List.length_map (f := ev σ), ← horner_sum, List.foldr_map, ← List.foldl_reverse]
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton l a => simp

theorem spec_tieAcc (xs : List (Lc R)) : Spec X σ (tieAcc X.O xs) fun _ =>
    (∀ i < xs.length, ev σ (accAt X.O i) = ev σ (xs.getD i [])) ∧
      ∀ i, 23 ≤ i → i < 32 → σ (stmt i) = 0 := by
  refine (spec_each _ (fun x _ => ev σ (accAt X.O x.2) = ev σ x.1) _ fun x _ =>
    spec_assertEq _ _).bind fun _ => (spec_scope (Φ := fun _ => ∀ i, 23 ≤ i → i < 32 → σ (stmt i) = 0)
      ((spec_seq _ (fun i _ => ev σ (var X.O (stmt i)) = 0) _ fun i _ => spec_zeroK _).bind
        fun _ => .pure fun _ h i a b => ?_)).mono fun _ _ h2 h1 => ⟨fun i hi => ?_, h2⟩
  · simpa using forall_of h i (by rw [List.mem_range'_1]; omega)
  · rw [List.getD_eq_getElem _ _ hi]
    exact forall_of h1 (xs[i], i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))

theorem foldl_mul {α : Type} (g : α → R) (l : List α) (e : R) :
    l.foldl (fun e k => e * g k) e = e * (l.map g).prod := by
  induction l generalizing e with
  | nil => simp
  | cons a l ih => simp [ih, mul_assoc]

theorem spec_eqOf (free : List ℕ) (l : List (Lc R)) : Spec X σ (eqOf X.O free l) fun c =>
    ev σ c = (free.map fun k => ev σ (l.getD k []) + ev σ (accAt X.O k) + 1).prod := by
  refine (spec_turns_val (ev σ)
    (fun e ks => e * (List.map (fun k => ev σ (l.getD k []) + ev σ (accAt X.O k) + 1) ks).prod) _ _ _
    fun b ks _ => spec_flush.bind fun _ => (spec_turns_val (ev σ)
      (fun e k => e * (ev σ (l.getD k []) + ev σ (accAt X.O k) + 1)) _ _ _ fun b k _ =>
        (spec_mul _ _).mono fun _ h1 h => by rw [h, ev_eq1 h1]).mono
          fun _ _ h _ => by rw [h, foldl_mul]).mono fun c h1 h => ?_
  rw [h, foldl_mul, ev_one h1, one_mul]
  conv_rhs => rw [← chunks_flatten (n := 4) (by norm_num) free.length free le_rfl]
  rw [List.map_flatten, List.prod_flatten, List.map_map]
  rfl

theorem prod_free [CharP E 2] (S : Finset (Fin (MU + M + 6))) (hS : ∀ k, zOf MU M Cz k = none → k ∈ S)
    {p q : Fin (MU + M + 6) → E} (hp : Held (zOf MU M Cz) p) (hq : Held (zOf MU M Cz) q) (g : ℕ → E)
    (hg : ∀ k : Fin (MU + M + 6), g (MU + M + 6 - 1 - k) = p k + q k + 1) :
    (((List.range (MU + M + 6)).filter fun k =>
      (fixedAt ⟨MU, M, 4⟩ Cz (MU + M + 6 - 1 - k)).isNone).map g).prod = eqOn S p q := by
  let G (i : ℕ) : E := if (fixedAt ⟨MU, M, 4⟩ Cz i).isNone then g (MU + M + 6 - 1 - i) else 1
  have e1 : eqOn S p q = ∏ k : Fin (MU + M + 6), G k := by
    rw [eqOn, ← prod_subset (subset_univ S) fun k _ hk => ?_]
    · refine prod_congr rfl fun k _ => ?_
      simp only [G, fixed_eq, hg]
      cases h : zOf MU M Cz k with
      | none => simp; ring
      | some b => simp [hp k b h, hq k b h, add_assoc, CharTwo.add_self_eq_zero]
    · simp only [G, fixed_eq]
      cases h : zOf MU M Cz k with
      | none => exact absurd (hS k h) hk
      | some b => simp
  rw [e1, Fin.prod_univ_eq_prod_range G, ← prod_range_reflect, ← List.prod_toFinset _
    (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range, prod_filter]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp only [G, show MU + M + 6 - 1 - (MU + M + 6 - 1 - i) = i by omega]

end Aggregate.Iop.Fidelity.Fold
