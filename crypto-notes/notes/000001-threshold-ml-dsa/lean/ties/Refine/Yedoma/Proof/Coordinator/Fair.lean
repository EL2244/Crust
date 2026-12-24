import Refine.Yedoma.Proof.Coordinator.Parts
/-! # The shares of the classes -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Rust yedoma Classical
open Planning
variable {p : Profile}

theorem bang_lt {l : List ℕ} {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h
theorem least_min (l : List ℕ) (turn : ℕ) (h : 0 < l.length) : least l turn < l.length ∧ ∀ j < l.length, l[least l turn]! ≤ l[j]! := by
  have key : ∀ k, let out := (List.range k).foldl (init := turn % l.length) fun out i =>
        if l[(turn + i) % l.length]! < l[out]! then (turn + i) % l.length else out
      out < l.length ∧ ∀ i < k, l[out]! ≤ l[(turn + i) % l.length]! := by
    intro k
    induction k with
    | zero => exact ⟨Nat.mod_lt _ h, nofun⟩
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      split
      · next hl =>
        refine ⟨Nat.mod_lt _ h, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hl.le.trans (ih.2 i hi)
        · exact le_rfl
      · next hl =>
        refine ⟨ih.1, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact ih.2 i hi
        · omega
  refine ⟨(key _).1, fun j hj => ?_⟩
  have := (key l.length).2 ((j + (l.length - turn % l.length)) % l.length) (Nat.mod_lt _ h)
  have ht := Nat.mod_lt turn h
  have e : (turn + (j + (l.length - turn % l.length)) % l.length) % l.length = j := by
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show turn % l.length + (j + (l.length - turn % l.length)) = j + l.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rwa [e] at this
theorem sum_raise (l : List ℕ) (c : ℕ) (h : c < l.length) : (l.modify c (· + 1)).sum = l.sum + 1 := by
  induction l generalizing c with
  | nil => simp at h
  | cons a l ih =>
    cases c with
    | zero => simp; omega
    | succ c => simp [ih c (by simpa using h)]; omega
theorem bang_raise (l : List ℕ) (c j : ℕ) (h : c < l.length) : (l.modify c (· + 1))[j]! = l[j]! + if c = j then 1 else 0 := by
  by_cases hj : j < l.length
  · rw [bang_lt (by simpa using hj), bang_lt hj, List.getElem_modify]; split <;> rfl
  · rw [getElem!_neg (l.modify c (· + 1)) j (by simpa using hj), getElem!_neg l j hj, if_neg (by omega)]; rfl
theorem fill_facts (k : ℕ) (left new : List ℕ) (turn : ℕ) (h : 0 < left.length) (e : new.length = left.length) :
    (fill k left new turn).1.length = new.length ∧ (fill k left new turn).1.sum = new.sum + k ∧
      (∀ j : ℕ, new[j]! ≤ (fill k left new turn).1[j]!) ∧ (fill k left new turn).2 ≤ max turn left.length := by
  induction k generalizing left new turn with
  | zero => simp [fill]
  | succ k ih =>
    have hc := (least_min left turn h).1
    obtain ⟨a, b, c, d⟩ := ih (left.modify (least left turn) (· + 1)) (new.modify (least left turn) (· + 1)) (least left turn + 1)
      (by simpa using h) (by simpa using e)
    rw [sum_raise _ _ (by omega)] at b
    simp only [List.length_modify] at a d
    refine ⟨a, by simp only [fill]; omega, fun j => ?_, by simp only [fill]; omega⟩
    have := c j
    rw [bang_raise _ _ _ (by omega)] at this
    simp only [fill]; omega
theorem sum_le_of_all {l : List ℕ} {most : ℕ} (h : ∀ j < l.length, l[j]! ≤ most) :
    l.sum ≤ l.length * most ∧ (l.sum = l.length * most → l = .replicate l.length most) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h0 : a ≤ most := by simpa using h 0 (by simp)
    obtain ⟨x, y⟩ := ih fun j hj => by simpa using h (j + 1) (by simpa using hj)
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul, List.replicate_succ]
    exact ⟨by omega, fun e => by rw [← y (by omega), show a = most by omega]⟩
theorem fill_even (k : ℕ) (l : List ℕ) (turn most : ℕ) (h : 0 < l.length) (hm : ∀ j < l.length, l[j]! ≤ most)
    (e : l.sum + k = l.length * most) : (fill k l l turn).1 = .replicate l.length most := by
  induction k generalizing l turn with
  | zero => exact (sum_le_of_all hm).2 e
  | succ k ih =>
    obtain ⟨hc, hmin⟩ := least_min l turn h
    have lt : l[least l turn]! < most := by
      by_contra hn
      have : l = .replicate l.length most := by
        apply List.ext_getElem (by simp)
        intro j h1 h2
        have a := hm j h1
        have b := hmin j h1
        rw [bang_lt h1] at a b
        simp only [List.getElem_replicate]; omega
      rw [this] at e
      simp at e
    have := ih (l.modify (least l turn) (· + 1)) (least l turn + 1) (by simpa using h) (fun j hj => by
      rw [bang_raise _ _ _ hc]
      have := hm j (by simpa using hj)
      split
      · next e => subst e; omega
      · omega) (by rw [sum_raise _ _ hc, List.length_modify]; omega)
    simpa [fill] using this
theorem served_facts (size : ℕ) (K F : List (List ℕ)) (ahead : Bool) (most : ℕ) :
    (served size K F ahead most).length = K.length ∧ (served size K F ahead most).sum ≤ size ∧ ∀ x ∈ served size K F ahead most, x ≤ most := by
  unfold served
  generalize K.length = n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.sum_append, List.mem_append,
      List.mem_singleton, List.length_singleton, List.sum_singleton]
    refine ⟨by omega, by omega, ?_⟩
    rintro x (hx | rfl)
    · exact ih.2.2 x hx
    · omega
theorem classes_bounds (hp : p.Valid) : 0 < classes p ∧ classes p ≤ 31 := by
  have := hp.sizes; have := hp.packs
  unfold classes; split <;> omega

/-- What the order needs of the loads. -/
structure Even (p : Profile) (size : ℕ) (load : List ℕ) : Prop where
  length : load.length = classes p
  sum : load.sum ≤ size
  even : ¬ 0 < p.leaders → ∃ e, load = .replicate p.slots e
theorem loads_facts (hp : p.Valid) {size : ℕ} (hs : p.slots ∣ size) {K F : List (List ℕ)} (hK : K.length = classes p) (ahead : Bool) (turn : ℕ) :
    Even p size (loads p size K F ahead turn).1 ∧ (loads p size K F ahead turn).2 ≤ max turn 31 ∧
      (ahead = false → (loads p size K F ahead turn).1.sum = size) := by
  obtain ⟨h0, h31⟩ := classes_bounds hp
  unfold loads
  dsimp only
  obtain ⟨a, b, c⟩ := served_facts size K F ahead (if 0 < p.leaders then size else size / p.slots)
  generalize served size K F ahead _ = load at a b c ⊢
  rw [hK] at a
  have hm : ∀ j < load.length, load[j]! ≤ if 0 < p.leaders then size else size / p.slots := fun j hj => by
    rw [bang_lt hj]; exact c _ (List.getElem_mem hj)
  cases ahead with
  | true =>
    refine ⟨?_, by simp, nofun⟩
    simp only [if_true]
    split
    · next h => exact ⟨a, b, fun h' => (h' h).elim⟩
    · next h =>
      have hc : classes p = p.slots := if_neg h
      refine ⟨by simp, ?_, fun _ => ⟨_, by rw [hc]⟩⟩
      have := hm _ (least_min load 0 (by omega)).1
      rw [if_neg h] at this
      simp only [List.sum_replicate, smul_eq_mul, hc]
      exact (Nat.mul_le_mul_left _ this).trans (Nat.mul_div_le _ _)
  | false =>
    obtain ⟨x, y, -, z⟩ := fill_facts (size - load.sum) load load turn (by omega) rfl
    simp only [Bool.false_eq_true, if_false]
    refine ⟨⟨x.trans a, by omega, fun h => ⟨size / p.slots, ?_⟩⟩, by omega, fun _ => by omega⟩
    have hc : classes p = p.slots := if_neg h
    rw [if_neg h] at hm
    rw [fill_even _ _ _ _ (by omega) hm (by rw [a, hc, Nat.mul_div_cancel' hs]; omega), a, hc]
theorem sum_lack (load : List ℕ) (free : List (List ℕ)) : (List.zipWith (· - ·.length) load free).sum ≤ load.sum := by
  induction load generalizing free with
  | nil => simp
  | cons a l ih => cases free with
    | nil => simp
    | cons f r => have := ih r; simp only [List.zipWith_cons_cons, List.sum_cons]; omega
/-- What the order needs of the new parts of one kind. -/
structure Enough (p : Profile) (load : List ℕ) (free : List (List ℕ)) (made : List ℕ) : Prop where
  length : made.length = classes p
  sum : made.sum ≤ 64
  serve : ∀ c < classes p, load[c]! ≤ free[c]!.length + made[c]!
theorem partsFor_facts (hp : p.Valid) (size : ℕ) (ahead : Bool) {load : List ℕ} {free : List (List ℕ)} (hl : load.length = classes p)
    (hf : free.length = classes p) (hs : load.sum ≤ 64) (k turn : ℕ) :
    Enough p load free (partsFor p size ahead load free k turn).1 ∧ (partsFor p size ahead load free k turn).2 ≤ max turn 31 := by
  obtain ⟨h0, h31⟩ := classes_bounds hp
  unfold partsFor
  dsimp only
  generalize (if ahead = true then _ else _ : ℕ) = goal
  obtain ⟨a, b, c, d⟩ := fill_facts (min (whole goal p.slots) (64 / p.slots * p.slots) - (List.zipWith (· - ·.length) load free).sum)
    (List.zipWith (fun l f => f.length - l) load free) (List.zipWith (· - ·.length) load free) turn (by simp; omega) (by simp)
  have e := sum_lack load free
  have := Nat.div_mul_le_self 64 p.slots
  simp only [List.length_zipWith, hl, hf, min_self] at a d
  refine ⟨⟨a, by omega, fun j hj => ?_⟩, by omega⟩
  have := c j
  rw [bang_lt (by simp; omega), List.getElem_zipWith, ← bang_lt, ← getElem!_pos free j (by omega)] at this
  omega
structure Fair (p : Profile) (size : ℕ) (K F : List (List ℕ)) (s : Shares) : Prop where
  load : Even p size s.load
  kept : Enough p s.load K s.kept
  fresh : Enough p s.load F s.fresh
  turn : s.turn ≤ 32
theorem shares_fair (hp : p.Valid) {size : ℕ} (hs : p.slots ∣ size) (h64 : size ≤ 64) {K F : List (List ℕ)} (hK : K.length = classes p)
    (hF : F.length = classes p) (ahead : Bool) {turn : ℕ} (ht : turn ≤ 32) :
    Fair p size K F (shares p size K F ahead turn) ∧ (ahead = false → (shares p size K F ahead turn).load.sum = size) := by
  obtain ⟨a, b, c⟩ := loads_facts hp hs (F := F) hK ahead turn
  obtain ⟨d, e⟩ := partsFor_facts hp size ahead a.length hK (a.sum.trans h64) 1 (loads p size K F ahead turn).2
  obtain ⟨f, g⟩ := partsFor_facts hp size ahead a.length hF (a.sum.trans h64) 0
    (partsFor p size ahead (loads p size K F ahead turn).1 K 1 (loads p size K F ahead turn).2).2
  exact ⟨⟨a, d, f, by simp only [shares]; omega⟩, c⟩

end Refine.Yedoma.Proof.Coordinator
