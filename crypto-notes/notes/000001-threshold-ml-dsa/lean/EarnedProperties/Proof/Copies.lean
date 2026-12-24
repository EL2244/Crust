import EarnedProperties.Statement.Copies
import RimeEarned.Proof.Until
/-! # What ties credits, states and answered pairs under copies, in both games -/
noncomputable section
namespace EarnedProperties
open Classical Finset Function Common RimeCapped RimeEarned
variable {K : ℕ} {U I : Type} [DecidableEq I] {pr : Price} {par : U → I} {who : List I} {tk : ℕ → Option Dig} {att res : I → ℕ} {p : Purse K U}
  {t : I → Tale K}

/-- par gives the party of a caller, who the party of each state, and tk the token of each state that passed Open and stands. -/
structure Tied (pr : Price) (par : U → I) (who : List I) (tk : ℕ → Option Dig) (att res : I → ℕ) (p : Purse K U) (t : I → Tale K) : Prop where
  own : p.owner.map par = who
  fresh : ∀ h, who.length ≤ h → tk h = none
  top : ∀ u, p.credit u ≤ pr.C
  few : {u | 0 < p.credit u}.Finite
  paid : ∀ i, Under (pr.D * res i) (fun u => if par u = i then p.credit u else 0) (att i + (t i).credits * pr.C)
  capped : ∀ i, ∃ o, att i = K * o ∧ (res i = 0 ∨ 0 < K) ∧
    Under (res i) (fun h => if who[h]? = some i ∧ (tk h).isSome then pr.cap - #(p.sent h) else 0) (pr.cap * (o + (t i).states))
  pairs : ∀ i, #(t i).pairs ≤ res i
  seen : ∃ O : I → Finset (Dig × Fin K), (∀ i, #(O i) ≤ att i ∧ (t i).pairs ⊆ O i) ∧ ∀ h i x, who[h]? = some i → tk h = some x → ∀ j, (x, j) ∈ O i

namespace Tied
theorem start : Tied (K := K) pr par [] (fun _ => none) (fun _ => 0) (fun _ => 0) .empty fun _ => ⟨0, 0, ∅⟩ :=
  ⟨rfl, fun _ _ => rfl, fun _ => Nat.zero_le _, by simp [Purse.empty], fun _ F => by simp [Purse.empty],
    fun _ => ⟨0, rfl, .inl rfl, fun F => by simp⟩, fun _ => le_rfl, ⟨fun _ => ∅, fun _ => ⟨le_rfl, Subset.rfl⟩, fun _ _ _ h => nomatch h⟩⟩
variable (c : Tied pr par who tk att res p t)
include c
theorem within (i : I) : (t i).Within pr (att i) (res i) := by
  obtain ⟨o, e, k, u⟩ := c.capped i
  obtain ⟨O, a, -⟩ := c.seen
  refine ⟨fun Qa Qcp d x y => le_min ((card_le_card (a i).2).trans ((a i).1.trans x)) ((c.pairs i).trans ((Nat.le_div_iff_mul_le d).2 ?_)),
    c.pairs i, (c.paid i).le, k.elim (fun z => z ▸ Nat.zero_le _) fun k => ?_⟩
  · have := (c.paid i).le
    have := Nat.mul_le_mul_right pr.C y
    rw [Nat.mul_comm]; omega
  · rw [e, Nat.mul_div_cancel_left _ k]; exact u.le
theorem party {h : ℕ} {u : U} (o : p.Owns h u) : who[h]? = some (par u) := by
  rw [← c.own, List.getElem?_map, show p.owner[h]? = _ from o]; rfl
/-- A new state with the token x, or none, and the marks σ. It costs a copy unless it has not passed Open. -/
theorem added (u : U) (x : Option Dig) (σ : Finset (Fin K)) {t' : I → Tale K} (hx : ∀ y ∈ x, ∃ h, who[h]? = some (par u) ∧ tk h = some y)
    (e : ∀ i, (t' i).credits = (t i).credits ∧ (t' i).pairs = (t i).pairs ∧ (t i).states ≤ (t' i).states)
    (e' : x.isSome → (t (par u)).states < (t' (par u)).states) :
    Tied pr par (who ++ [par u]) (update tk who.length x) att res { p with owner := p.owner ++ [u], sent := update p.sent who.length σ } t' := by
  have old {h i} (n : h ≠ who.length) (f : (tk h).isSome) : (who ++ [par u])[h]? = some i ↔ who[h]? = some i := by
    rw [List.getElem?_append_left (not_le.1 fun l => by simp [c.fresh h l] at f)]
  refine ⟨by simp [c.own], fun h l => ?_, c.top, c.few, fun i => (e i).1 ▸ c.paid i, fun i => ?_, fun i => (e i).2.1 ▸ c.pairs i, ?_⟩
  · rw [List.length_append, List.length_singleton] at l
    rw [update_of_ne (by omega)]; exact c.fresh h (by omega)
  · obtain ⟨o, a, k, v⟩ := c.capped i
    refine ⟨o, a, k, v.change who.length (fun h n => ?_) ?_⟩
    · by_cases f : (tk h).isSome
      · simp only [update_of_ne n, old n f]; rfl
      · simp [update_of_ne n, f]
    · have m := Nat.mul_le_mul_left pr.cap (Nat.add_le_add_left (e i).2.2 o)
      split_ifs with a b b
      · simp [c.fresh _ le_rfl] at b
      · obtain rfl : par u = i := by simpa using a.1
        have := Nat.mul_le_mul_left pr.cap (show o + (t (par u)).states + 1 ≤ o + (t' (par u)).states by
          have := e' (by simpa using a.2); omega)
        rw [Nat.mul_succ] at this; omega
      · omega
      · omega
  · obtain ⟨O, a, b⟩ := c.seen
    refine ⟨O, fun i => ⟨(a i).1, (e i).2.1 ▸ (a i).2⟩, fun h i y w z => ?_⟩
    by_cases n : h = who.length
    · subst n
      obtain rfl : par u = i := by simpa using w
      obtain ⟨h', w', z'⟩ := hx y (by simpa using z)
      exact b h' _ y w' z'
    · rw [update_of_ne n] at z
      exact b h i y ((old n (by simp [z])).1 w) z
theorem born (u : U) : Tied pr par (who ++ [par u]) tk att res (p.born u) t := by
  have := c.added u none (p.sent who.length) (t' := t) nofun (fun _ => ⟨rfl, rfl, le_rfl⟩) nofun
  rwa [← c.fresh _ le_rfl, update_eq_self, update_eq_self] at this
/-- The credits of some callers of the party i change, and at most n of them are above zero. -/
theorem forked (i : I) (sel : U → Prop) (cr : U → ℕ) (n : ℕ) (same : ∀ u, ¬ sel u → cr u = p.credit u) (at_ : ∀ u, sel u → par u = i) (le : ∀ u, cr u ≤ pr.C)
    (fin : {u | sel u ∧ 0 < cr u}.Finite) (cnt : {u | sel u ∧ 0 < cr u}.ncard ≤ n) {k : ℕ} :
    Tied pr par who tk att res { p with credit := cr, copies := k } (update t i { t i with credits := (t i).credits + n }) := by
  have keep (l : I) : (update t i { t i with credits := (t i).credits + n } l).states = (t l).states ∧
      (update t i { t i with credits := (t i).credits + n } l).pairs = (t l).pairs := by
    rw [update_apply]; split_ifs with e
    · subst e; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  refine ⟨c.own, c.fresh, le, (c.few.union fin).subset fun u hu => ?_, fun l F => ?_, fun l => (keep l).1 ▸ c.capped l, fun l => (keep l).2 ▸ c.pairs l, ?_⟩
  · by_cases s : sel u
    exacts [.inr ⟨s, hu⟩, .inl (lt_of_lt_of_eq hu (same u s))]
  · have a := c.paid l (F.filter (¬ sel ·))
    beta_reduce at a
    rw [← sum_filter_add_sum_filter_not F sel]
    have b : ∑ u ∈ F with ¬ sel u, (if par u = l then cr u else 0) = ∑ u ∈ F with ¬ sel u, if par u = l then p.credit u else 0 :=
      sum_congr rfl fun u hu => by rw [same u (mem_filter.1 hu).2]
    by_cases e : l = i
    · subst e
      have d : ∑ u ∈ F with sel u, (if par u = l then cr u else 0) ≤ n * pr.C := by
        rw [← sum_filter_ne_zero]
        refine (sum_le_card_nsmul _ _ pr.C fun u _ => by split_ifs; exacts [le u, Nat.zero_le _]).trans (Nat.mul_le_mul_right _ (le_trans ?_ cnt))
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun u hu => ?_) fin
        simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hu
        exact ⟨hu.1.2, by have := hu.2; split_ifs at this <;> omega⟩
      simp only [update_self, Nat.add_mul]; omega
    · have d : ∑ u ∈ F with sel u, (if par u = l then cr u else 0) = 0 :=
        sum_eq_zero fun u hu => if_neg fun z => e (z.symm.trans (at_ u (mem_filter.1 hu).2))
      simp only [update_of_ne e]; omega
  · obtain ⟨O, a, b⟩ := c.seen
    exact ⟨O, fun l => ⟨(a l).1, (keep l).2 ▸ (a l).2⟩, b⟩
theorem copy (u : U) (v : ℕ) : Tied pr par who tk att res (p.copy pr u v) (update t (par u) { t (par u) with credits := (t (par u)).credits + 1 }) :=
  c.forked (par u) (· = u) _ 1 (fun _ n => update_of_ne n ..) (fun _ e => e ▸ rfl)
    (fun w => by rw [update_apply]; split_ifs; exacts [min_le_right .., c.top w])
    ((Set.finite_singleton u).subset fun _ h => h.1) ((Set.ncard_le_ncard (fun _ h => h.1) (Set.finite_singleton u)).trans_eq (Set.ncard_singleton u))
/-- The state h is erased. -/
theorem erase (h : ℕ) : Tied pr par who (update tk h none) att res p t := by
  refine ⟨c.own, fun h' l => ?_, c.top, c.few, c.paid, fun l => ?_, c.pairs, ?_⟩
  · rw [update_apply]; split_ifs; exacts [rfl, c.fresh h' l]
  · obtain ⟨o, e, k, v⟩ := c.capped l
    refine ⟨o, e, k, v.mono fun h' => ?_⟩
    by_cases e : h' = h
    · subst e; simp
    · rw [update_of_ne e]
  · obtain ⟨O, a, b⟩ := c.seen
    refine ⟨O, a, fun h' i x w z => b h' i x w ?_⟩
    by_cases e : h' = h
    · subst e; simp at z
    · rwa [update_of_ne e] at z
/-- The state h passes Open. -/
theorem opened {h : ℕ} {u : U} (o : p.Owns h u) (n : tk h = none) (x : Dig) :
    Tied pr par who (update tk h (some x)) (update att (par u) (att (par u) + K)) res (p.earn pr u) t := by
  have w := c.party o
  refine ⟨c.own, fun h' l => ?_, fun v => ?_, (c.few.union (Set.finite_singleton u)).subset fun v hv => ?_, fun l => ?_, fun l => ?_, c.pairs, ?_⟩
  · rw [update_of_ne (by rintro rfl; simp [List.getElem?_eq_none l] at w)]; exact c.fresh h' l
  · simp only [Purse.earn, update_apply]; split_ifs; exacts [min_le_left .., c.top v]
  · by_cases e : v = u
    exacts [.inr e, .inl (by simpa [Purse.earn, update_of_ne e] using hv)]
  · refine (c.paid l).change u (fun v hv => by simp [Purse.earn, update_of_ne hv]) ?_
    by_cases z : par u = l
    · subst z; simp only [Purse.earn, update_self, if_true]; omega
    · simp only [z, if_false, update_of_ne (Ne.symm z), Purse.earn]; omega
  · obtain ⟨d, e, k, v⟩ := c.capped l
    by_cases z : l = par u
    · subst z
      rw [update_self]
      refine ⟨d + 1, by rw [e, Nat.mul_succ], k, v.change h (fun h' hh => by simp [update_of_ne hh, Purse.earn]) ?_⟩
      simp only [n, Nat.add_right_comm d 1, Nat.mul_succ]; split_ifs <;> omega
    · rw [update_of_ne z]
      refine ⟨d, e, k, v.mono fun h' => ?_⟩
      by_cases y : h' = h
      · subst y; simp [w, Ne.symm z]
      · simp [update_of_ne y, Purse.earn]
  · obtain ⟨O, a, b⟩ := c.seen
    refine ⟨update O (par u) (O (par u) ∪ univ.image (x, ·)), fun l => ?_, fun h' l y w' z j => ?_⟩
    · by_cases z : l = par u
      · subst z
        rw [update_self, update_self]
        refine ⟨(card_union_le ..).trans (Nat.add_le_add (a _).1 (card_image_le.trans_eq (by simp))), (a _).2.trans subset_union_left⟩
      · rw [update_of_ne z, update_of_ne z]; exact a l
    · by_cases e : h' = h
      · subst e
        obtain rfl : l = par u := by simpa [w] using w'.symm
        obtain rfl : x = y := by simpa using z
        rw [update_self]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ j))
      · rw [update_of_ne e] at z
        rw [update_apply]; split_ifs with q
        · exact mem_union_left _ (q ▸ b h' l y w' z j)
        · exact b h' l y w' z j
/-- The state h gives the responses of the list js. -/
theorem pay {h : ℕ} {u : U} {x : Dig} {js : List (Fin K)} (o : p.Owns h u) (z : tk h = some x) (r : p.Room pr h js) (s : ¬ p.Short pr u js) :
    Tied pr par who tk att (update res (par u) (res (par u) + js.length)) (p.pay pr h u js)
      (update t (par u) { t (par u) with pairs := (t (par u)).pairs ∪ (js.map (x, ·)).toFinset }) := by
  have w := c.party o
  obtain ⟨r1, r2, r3, r4⟩ := r
  have card : #(p.sent h ∪ js.toFinset) = #(p.sent h) + js.length := by
    rw [card_union_of_disjoint (disjoint_right.2 fun j hj => r4 j (List.mem_toFinset.1 hj)),
      List.toFinset_card_of_nodup (r2.imp fun h => h.ne)]
  refine ⟨c.own, c.fresh, fun v => ?_, c.few.subset fun v hv => ?_, fun l => ?_, fun l => ?_, fun l => ?_, ?_⟩
  · simp only [Purse.pay, update_apply]; split_ifs; exacts [(Nat.sub_le ..).trans (c.top u), c.top v]
  · simp only [Purse.pay, update_apply, Set.mem_ofPred_eq] at hv ⊢; split_ifs at hv with e
    exacts [e ▸ hv.trans_le (Nat.sub_le ..), hv]
  · refine (c.paid l).change u (fun v hv => by simp [Purse.pay, update_of_ne hv]) ?_
    unfold Purse.Short at s
    by_cases z : par u = l
    · subst z; simp only [Purse.pay, update_self, if_true, Nat.mul_add, Nat.mul_comm pr.D js.length]; omega
    · simp only [z, if_false, update_of_ne (Ne.symm z), Purse.pay]; omega
  · obtain ⟨d, e, k, v⟩ := c.capped l
    by_cases y : l = par u
    · subst y
      rw [update_self, update_self]
      obtain ⟨j, -⟩ := List.exists_mem_of_ne_nil js r1
      refine ⟨d, e, .inr j.pos, v.change h (fun h' hh => by simp [update_of_ne hh, Purse.pay]) ?_⟩
      simp only [Purse.pay, update_self, card, w, z, Option.isSome_some, and_self, if_true]; omega
    · rw [update_of_ne y, update_of_ne y]
      refine ⟨d, e, k, v.mono fun h' => ?_⟩
      by_cases y' : h' = h
      · subst y'; simp [w, Ne.symm y]
      · simp [update_of_ne y', Purse.pay]
  · by_cases y : l = par u
    · subst y
      rw [update_self, update_self]
      exact (card_union_le ..).trans (Nat.add_le_add (c.pairs _) ((List.toFinset_card_le _).trans_eq (List.length_map _)))
    · rw [update_of_ne y, update_of_ne y]; exact c.pairs l
  · obtain ⟨O, a, b⟩ := c.seen
    refine ⟨O, fun l => ⟨(a l).1, ?_⟩, b⟩
    by_cases y : l = par u
    · subst y
      rw [update_self]
      refine union_subset (a _).2 fun e he => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
      exact b h _ x w z j
    · rw [update_of_ne y]; exact (a l).2
end Tied
end EarnedProperties
