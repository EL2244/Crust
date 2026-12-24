import Faest.Proof.SepDefs
/-! The calls of the simulator. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal
variable {C : Ctx} {S : Sig} {α : Type} {a : Nat}

namespace Count

theorem known_iff (t : C.Known) (p : C.Key × Block) : (t.lookup p).isSome = true ↔ p ∈ t.map (·.1) := by
  induction t with
  | nil => simp
  | cons e t ih =>
    obtain ⟨q, y⟩ := e
    by_cases h : p = q
    · simp [h]
    · simp only [List.lookup_cons, beq_false_of_ne h, ih, List.map_cons, List.mem_cons, h, false_or]

/-- The points that `learn` adds. -/
def fresh (k : C.Key) : List Block → List (C.Key × Block) → List (C.Key × Block)
  | [], _ => []
  | x :: xs, u => if (k, x) ∈ u then fresh k xs u else fresh k xs ((k, x) :: u) ++ [(k, x)]

theorem learn_calls (k : C.Key) (xs) (t : C.Known) :
    (C.learn (S := S) k xs t).Calls (fresh k xs (t.map (·.1))).length ∧
      All (fun t' => t'.map (·.1) = fresh k xs (t.map (·.1)) ++ t.map (·.1)) (C.learn (S := S) k xs t) := by
  induction xs generalizing t with
  | nil => exact ⟨trivial, rfl⟩
  | cons x xs ih =>
    rw [learn, fresh]
    by_cases h : (k, x) ∈ t.map (·.1)
    · rw [ite_eq_left ((known_iff t _).2 h), ite_eq_left h]; exact ih t
    · rw [ite_eq_right (mt (known_iff t _).1 h), ite_eq_right h]
      refine ⟨atMost_query.2 ⟨fun _ => by simp, fun y => ?_⟩, fun y => ?_⟩
      · simpa [Calls] using (ih (((k, x), y) :: t)).1
      · simpa using (ih (((k, x), y) :: t)).2

theorem learn_asks (P : S.Q → Bool) (k : C.Key) (xs) (t : C.Known) : (C.learn (S := S) k xs t).Asks P 0 := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    rw [learn]; split
    · exact ih t
    · exact atMost_query.2 ⟨fun h => (nomatch h), fun y => ih _⟩

theorem fresh_spec (k : C.Key) (xs) {u : List (C.Key × Block)} (h : u.Nodup) :
    (fresh k xs u ++ u).Nodup ∧ (∀ e ∈ fresh k xs u, e.1 = k ∧ e.2 ∈ xs) ∧ ∀ x ∈ xs, (k, x) ∈ fresh k xs u ++ u := by
  induction xs generalizing u with
  | nil => simpa [fresh] using h
  | cons x xs ih =>
    rw [fresh]; split
    · obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨h1, fun e he => ⟨(h2 e he).1, .tail _ (h2 e he).2⟩, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_append_right _ ‹_›
      · exact h3 y hy
    · obtain ⟨h1, h2, h3⟩ := ih (List.nodup_cons.2 ⟨‹_›, h⟩)
      rw [List.append_assoc]
      refine ⟨h1, fun e he => ?_, fun y hy => ?_⟩
      · rcases List.mem_append.1 he with he | he
        · exact ⟨(h2 e he).1, .tail _ (h2 e he).2⟩
        · rw [List.mem_singleton.1 he]; exact ⟨rfl, .head _⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · simp
        · exact h3 y hy

def num (k : C.Key) (u : List (C.Key × Block)) : Nat := u.countP (·.1 == k)

theorem allBits_length (n) : (allBits n).length = 2 ^ n := by simp [allBits]

theorem snd_nodup {k : C.Key} {u : List (C.Key × Block)} (h : u.Nodup) (hk : ∀ e ∈ u, e.1 = k) : (u.map (·.2)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact h.imp_of_mem fun ha hb hne e => hne (Prod.ext ((hk _ ha).trans (hk _ hb).symm) e)

theorem num_full {k : C.Key} {u : List (C.Key × Block)} (h : u.Nodup) (hx : ∀ x, (k, x) ∈ u) : num k u = 2 ^ 128 := by
  have hn := snd_nodup (k := k) (h.filter (·.1 == k)) fun e he => by simpa using (List.mem_filter.1 he).2
  have h1 := hn.length_le_of_subset (l₂ := allBits 128) fun x _ => mem_allBits x
  have h2 := (allBits_nodup 128).length_le_of_subset (l₂ := (u.filter (·.1 == k)).map (·.2)) fun x _ =>
    List.mem_map.2 ⟨(k, x), List.mem_filter.2 ⟨hx x, by simp⟩, rfl⟩
  rw [allBits_length, List.length_map] at h1 h2
  rw [num, List.countP_eq_length_filter]; omega

theorem num_append {k : C.Key} {v : List (C.Key × Block)} (hv : ∀ e ∈ v, e.1 = k) (u) (j) :
    num j (v ++ u) = (if j = k then v.length else 0) + num j u := by
  rw [num, List.countP_append]; congr 1; split
  · exact List.countP_eq_length.2 fun e he => by simp [*]
  · exact List.countP_eq_zero.2 fun e he => by rw [hv e he]; simpa using Ne.symm ‹_›

theorem sum_one {β : Type} {f f' : β → Nat} {k : β} (h : ∀ j, j ≠ k → f' j = f j) {l : List β} (hl : l.Nodup) (hk : k ∈ l) :
    (l.map f').sum + f k = (l.map f).sum + f' k := by
  induction l with
  | nil => cases hk
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.sum_cons]
    by_cases e : j = k
    · subst e
      rw [List.map_congr_left fun i hi => h i fun e => h1 (e ▸ hi)]; omega
    · have := ih h2 ((List.mem_cons.1 hk).resolve_left (Ne.symm e))
      rw [h j e]; omega

/-- Calls that a later completion may cost. -/
def debt (u : List (C.Key × Block)) : Nat := ((allBits C.P.lam).map fun k => min (num k u) (2 ^ 128 - num k u)).sum

theorem debt_append {k : C.Key} {v : List (C.Key × Block)} (hv : ∀ e ∈ v, e.1 = k) (u) :
    debt (v ++ u) + min (num k u) (2 ^ 128 - num k u) =
      debt u + min (v.length + num k u) (2 ^ 128 - (v.length + num k u)) := by
  have := sum_one (f := fun k => min (num k u) (2 ^ 128 - num k u))
    (f' := fun k => min (num k (v ++ u)) (2 ^ 128 - num k (v ++ u))) (k := k)
    (fun j hj => by simp only [num_append hv, ite_eq_right hj, Nat.zero_add]) (allBits_nodup _) (mem_allBits k)
  simpa only [debt, num_append hv u k, ite_true] using this

theorem mem_cell (x : Block) : x ∈ C.cell x :=
  List.mem_map.2 ⟨x.toNat % 2 ^ C.g, List.mem_range.2 (Nat.mod_lt _ (Nat.two_pow_pos _)), by
    rw [Nat.div_add_mod']; simp⟩

theorem step (k : C.Key) (x : Block) {u u' : List (C.Key × Block)} (h : u.Nodup)
    (hu : (k, x) ∈ u ∧ u' = u ∨ (k, x) ∉ u ∧ u' = (k, x) :: u) :
    let v := fresh k (if 2 ^ 127 < num k u + 2 ^ C.g then allBits _ else C.cell x) u'
    (v ++ u').Nodup ∧ 1 + v.length + debt (v ++ u') ≤ debt u + 2 ^ (C.g + 1) := by
  intro v
  obtain ⟨w, rfl, hw, hw1, hn, hx⟩ : ∃ w : List (C.Key × Block), u' = w ++ u ∧ (∀ e ∈ w, e.1 = k) ∧ w.length ≤ 1 ∧
      u'.Nodup ∧ (k, x) ∈ u' := by
    rcases hu with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact ⟨[], rfl, by simp, by simp, h, h1⟩
    · exact ⟨[(k, x)], rfl, by simp, by simp, List.nodup_cons.2 ⟨h1, h⟩, by simp⟩
  obtain ⟨h1, h2, h3⟩ := fresh_spec k (if 2 ^ 127 < num k u + 2 ^ C.g then allBits _ else C.cell x) hn
  refine ⟨h1, ?_⟩
  have hv : ∀ e ∈ v ++ w, e.1 = k := fun e he => (List.mem_append.1 he).elim (fun he => (h2 e he).1) (hw e)
  have d := debt_append hv u
  have p := Nat.two_pow_pos C.g
  rw [List.append_assoc, List.length_append] at d
  rw [Nat.pow_succ]
  by_cases c : 2 ^ 127 < num k u + 2 ^ C.g
  · have f := num_full (k := k) h1 fun y => h3 y (by rw [ite_eq_left c]; exact mem_allBits y)
    have e := num_append hv u k
    rw [List.append_assoc, ite_eq_left rfl, List.length_append] at e
    change num k (v ++ (w ++ u)) = _ at f
    omega
  · have hn' : (((k, x) :: v).map (·.2)).Nodup := snd_nodup (k := k)
      (List.nodup_cons.2 ⟨fun hm => (List.nodup_append.1 h1).2.2 _ hm _ hx rfl, (List.nodup_append.1 h1).1⟩)
      fun e he => (List.mem_cons.1 he).elim (fun e' => e' ▸ rfl) fun he => (h2 e he).1
    have := hn'.length_le_of_subset (l₂ := C.cell x) fun y hy => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
      rcases List.mem_cons.1 he with rfl | he
      · exact mem_cell x
      · have := (h2 e he).2; rwa [ite_eq_right c] at this
    simp only [List.length_map, List.length_cons, cell, List.length_range] at this
    omega

theorem sim_calls (s) {R : C.RAdv (C.BrkSig a) S α} {n} (hR : R.Uses n) {t : C.Known} (ht : (t.map (·.1)).Nodup) :
    (R.simulate (C.simBrk a s) t).Calls (debt (t.map (·.1)) + 2 ^ (C.g + 1) * n) := by
  induction R generalizing n t with
  | pure x => trivial
  | unif m k ih => exact fun i => ih i (hR i) ht
  | query q k ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 hR
    rcases q with (q | q) | c
    · exact atMost_query.2 ⟨fun h => (nomatch h), fun r => ih r (h2 r) ht⟩
    · exact AtMost.mono (ih _ (h2 _) ht) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h1 rfl; omega⟩
      have p := Nat.two_pow_pos (C.g + 1)
      refine atMost_query.2 ⟨fun _ => by rw [Nat.mul_succ]; omega, fun z => ?_⟩
      show AtMost _ (Prog.bind (if _ then _ else _) _) (_ - 1)
      split
      · have key (x y : Block) := step c.key x ht (u' := (if (t.lookup (c.key, x)).isSome then t else ((c.key, x), y) :: t).map (·.1))
          (by split
              · exact .inl ⟨(known_iff t _).1 ‹_›, rfl⟩
              · exact .inr ⟨mt (known_iff t _).2 ‹_›, rfl⟩)
        have e : num c.key (t.map (·.1)) = t.countP (·.1.1 == c.key) := List.countP_map ..
        rw [e] at key
        generalize (if c.fwd then (c.blk, z) else (z, c.blk)) = xy
        obtain ⟨x, y⟩ := xy
        obtain ⟨k1, k2⟩ := key x y
        simp only [bind_assoc', pure_bind']
        refine AtMost.mono (AtMost.bind_on (learn_calls ..).1 (learn_calls ..).2 fun t' ht' => by
          have := ih z (n := n) (h2 z) (t := t') (ht' ▸ k1)
          rwa [ht'] at this) ?_
        rw [Nat.mul_succ]; omega
      · exact AtMost.mono (ih z (n := n) (t := t) (h2 z) ht) (by rw [Nat.mul_succ]; omega)

theorem sim_asks (s) {R : C.RAdv (C.BrkSig a) S α} {P m} (hR : R.Asks (Sum.elim P fun _ => false) m) (t : C.Known) :
    (R.simulate (C.simBrk a s) t).Asks P m := by
  induction R generalizing m t with
  | pure x => trivial
  | unif j k ih => exact fun i => ih i (hR i) t
  | query q k ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 hR
    rcases q with (q | q) | c
    · exact atMost_query.2 ⟨h1, fun r => ih r (h2 r) t⟩
    · exact ih _ (h2 _) t
    · refine atMost_query.2 ⟨fun h => (nomatch h), fun z => ?_⟩
      show AtMost _ (Prog.bind (if _ then _ else _) _) m
      split
      · generalize (if c.fwd then (c.blk, z) else (z, c.blk)) = xy
        obtain ⟨x, y⟩ := xy
        simp only [bind_assoc', pure_bind']
        exact AtMost.bind0 (learn_asks ..) fun t' => ih z (h2 z) t'
      · exact ih z (h2 z) t

end Count
open Count

theorem unbrk_calls {R : C.RAdv (C.BrkSig a) S α} {T} (hR : R.Uses T) : (C.unbrk a R).Calls (2 ^ (C.g + 1) * T) :=
  AtMost.bind0 (atMost_bits _ 0) fun s => AtMost.map (AtMost.mono (sim_calls s hR (t := []) List.nodup_nil) (by
    have : debt (C := C) [] = 0 := by simp [debt, num, List.map_const']
    simp [this])) _

theorem unbrk_asks {R : C.RAdv (C.BrkSig a) S α} {P m} (hR : R.Asks (Sum.elim P fun _ => false) m) :
    (C.unbrk a R).Asks P m :=
  AtMost.bind0 (atMost_bits _ 0) fun s => AtMost.map (sim_asks s hR []) _

end Faest.Sep
