import Refine.Yedoma.Proof.Deal.BuiltRun
/-! # Pools and lines on the engine -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Rust yedoma Builder
open yedoma.deal (Late)

theorem built_parts_le (D : Dealing) (g : ℕ) (b : Bool) : D.parts g b ≤ g / 64 + 1 := by
  unfold Dealing.parts upto; split <;> omega
theorem parts_zero {D : Dealing} {g : ℕ} {b : Bool} (h : 0 < card D.preparers) (e : D.parts g b = 0) : g = 0 := by
  unfold Dealing.parts upto at e; split at e <;> omega
theorem pool_small {D : Dealing} (k : D.code.Known) (x : ℕ) (b : Bool) :
    D.size * D.parts (upto x D.code.lines) b ≤ x / 16 + 150 ∧ D.size * upto x D.code.lines ≤ 4 * (x + 25) := by
  have f := known_facts k
  have p := built_parts_le D (upto x D.code.lines) b
  have g : D.code.lines * upto x D.code.lines ≤ x + D.code.lines - 1 := Nat.mul_div_le _ _
  generalize D.parts _ b = r at p
  generalize upto x D.code.lines = g' at *
  unfold Dealing.size
  generalize D.code.lines = e at *
  generalize D.code.words = w at *
  have a : e * r ≤ e * (g' / 64) + e := by nlinarith
  have c : 64 * (e * (g' / 64)) ≤ e * g' := by have := Nat.mul_div_le g' 64; nlinarith
  rw [Nat.mul_assoc, Nat.mul_assoc]
  generalize e * r = y at *
  generalize e * (g' / 64) = z at *
  generalize e * g' = v at *
  obtain ⟨f1, f2, f3, f4, f5⟩ := f
  interval_cases w <;> omega

variable [X : Engine] {E : Sight} {V : Values} {u : Built} {D : Dealing} (B : Builds E) (C : Clear Builder.gates (reading E V))
include B C
theorem gives_pool {s long late} {p : Pool} (h : Dealt D u.net) (sh : ∀ late, Shut D late) (hl : D.load + 4 * (p.lines + 25) < lanes)
    (hs : s < u.net.terms.slots.val ∧ p.slot < u.net.terms.slots.val) (ht : ∀ t ∈ p.turn, t < lanes) :
    (reading E V).Gives (128 * (p.lines / 16 + 150) + 4 * (p.lines + 25)) u (D.pool s long late p) fun a u' => Dealt a.2 u'.net ∧ (∀ late, Shut a.2 late) ∧
      (a.1.map (·.2)).sum = upto p.lines D.code.lines ∧ a.1.length = D.parts (upto p.lines D.code.lines) p.turn.isSome ∧
      ∃ turns, Ran D a.2 long late a.1 turns ∧ ∀ t ∈ p.turn, ∀ x ∈ turns, x = t := by
  unfold Dealing.pool
  have small := pool_small h.sets.1 p.lines p.turn.isSome
  refine C.bind (k₁ := 0) (C.need (by omega)) (by omega) fun _ u0 _ e => ?_
  subst e
  dsimp only
  generalize upto p.lines D.code.lines = g at *
  have zero := parts_zero (g := g) (b := p.turn.isSome) h.sets.2.2.1
  generalize D.parts g p.turn.isSome = r at *
  have cost : ∀ j, ∑ i ∈ Finset.range j, D.size * (128 + (g * (i + 1) / r - g * i / r)) = 128 * (D.size * j) + D.size * (g * j / r) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have : g * j / r ≤ g * (j + 1) / r := Nat.div_le_div_right (by nlinarith)
      obtain ⟨y, e⟩ := Nat.exists_eq_add_of_le this
      rw [Finset.sum_range_succ, ih, e, Nat.add_sub_cancel_left]; ring
  refine (C.foldlM' (fun i (a : List (List ℕ × ℕ) × Dealing) u' => Dealt a.2 u'.net ∧ (∀ late, Shut a.2 late) ∧
    (a.1.map (·.2)).sum = g * i / r ∧ a.1.length = i ∧ ∃ turns, Ran D a.2 long late a.1 turns ∧ ∀ t ∈ p.turn, ∀ x ∈ turns, x = t)
    (fun i => D.size * (128 + (g * (i + 1) / r - g * i / r))) ⟨h, sh, by simp, rfl, [], .nil ⟨rfl, rfl, rfl⟩, by simp⟩ ?_).mono (by
      have : D.size * (g * r / r) ≤ D.size * g := Nat.mul_le_mul_left _ (Nat.div_le_of_le_mul (by rw [Nat.mul_comm]))
      rw [List.length_range, cost]; omega) ?_
  · rintro i hi ⟨runs, D'⟩ u' l ⟨a1, a2, a3, a4, turns, a5, a6⟩
    simp only [List.length_range] at hi
    simp only [List.getElem_range] at *
    have mono : g * i / r ≤ g * (i + 1) / r := Nat.div_le_div_right (by nlinarith)
    have top : g * (i + 1) / r ≤ g := Nat.div_le_of_le_mul (by nlinarith)
    have size : D'.size = D.size := by simp [Dealing.size, a5.same.1]
    have next : ∃ t v, D'.nextTurn p.turn = (t, { D' with turn := v }) ∧ v ≤ D'.turn + 1 ∧ t < lanes ∧ ∀ x ∈ p.turn, t = x := by
      unfold Dealing.nextTurn
      split
      · next t c => exact ⟨_, _, rfl, by simp, ht t c, fun x hx => by rw [c] at hx; exact Option.some.inj hx⟩
      · next c =>
        split
        · exact ⟨_, _, rfl, by simp, by decide, by simp [c]⟩
        · have := Nat.mod_lt D'.turn a1.sets.2.2.1
          have := card_le D'.preparers
          exact ⟨_, _, rfl, le_rfl, by simp only [lanes]; omega, by simp [c]⟩
    obtain ⟨t, v, e, hv, tl, tx⟩ := next
    simp only [e]
    have load : D'.load + D.size * (g * (i + 1) / r - g * i / r) < lanes := by
      rw [a5.load, a3, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' mono]
      have := Nat.mul_le_mul_left D.size top
      omega
    refine C.bind (size ▸ gives_run B C (D := { D' with turn := v }) ⟨a1.sets, ⟨Nat.zero_le _, a1.small.2⟩, a1.entries, a1.bins⟩
      (by have := a1.small.1; simp only; omega) a2 tl (by rw [← size] at load; exact load) (by rwa [(later_within l).terms])) le_rfl
      fun ⟨x, D''⟩ u'' _ ⟨b1, b2, b3⟩ => C.pure ⟨b1, b2, by simp [a3]; omega, by simp [a4], turns ++ [t],
        a5.append ⟨b3.same, b3.length, b3.load, b3.made⟩, fun y hy z hz => ?_⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact a6 y hy z hz
    · rw [List.mem_singleton.1 hz]; exact tx y hy
  · simp only [List.length_range, and_true]
    refine fun a u' _ ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3.trans ?_, a4⟩
    rcases Nat.eq_zero_or_pos r with c | c
    · simp [zero c]
    · exact Nat.mul_div_cancel _ c

theorem gives_lines {s long late} {pools : List Pool} (h : Dealt D u.net) (sh : ∀ late, Shut D late) (hs : s < u.net.terms.slots.val)
    (hp : ∀ p ∈ pools, p.slot < u.net.terms.slots.val ∧ ∀ t ∈ p.turn, t < lanes)
    (hl : D.load + (pools.map fun p => 4 * (p.lines + 25)).sum < lanes) :
    (reading E V).Gives (pools.map fun p => 128 * (p.lines / 16 + 150) + 4 * (p.lines + 25)).sum u (D.lines s long pools late) fun a u' =>
      Dealt a.2 u'.net ∧ Shut a.2 false ∧ Shut a.2 true ∧ D.entries <+: a.2.entries ∧ Extends D a.2 ∧ Covers a.2 a.1 ∧
        Listed D a.2 a.1 long pools late := by
  unfold Dealing.lines
  have kn := h.sets.1
  have f := known_facts kn
  have cost : ∑ j ∈ Finset.range pools.length, (128 * (pools[j]!.lines / 16 + 150) + 4 * (pools[j]!.lines + 25)) =
      (pools.map fun p => 128 * (p.lines / 16 + 150) + 4 * (p.lines + 25)).sum := by
    rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    congr 1
    exact List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]
  refine C.bind (C.foldlM' (fun i (a : List (List ℕ × ℕ) × List (ℕ × ℕ) × ℕ × Dealing) u' => Dealt a.2.2.2 u'.net ∧
    (∀ late, Shut a.2.2.2 late) ∧ a.2.2.1 = (a.1.map (·.2)).sum ∧ a.2.2.1 = ((pools.take i).map (upto ·.lines D.code.lines)).sum ∧
    a.2.1 = (List.range i).map (fun k => (((pools.take k).map (upto ·.lines D.code.lines)).sum, upto pools[k]!.lines D.code.lines)) ∧
    a.2.2.2.entries.length ≤ D.entries.length + ((pools.take i).map (·.lines / 16 + 150)).sum ∧
    a.2.2.2.load ≤ D.load + ((pools.take i).map fun p => 4 * (p.lines + 25)).sum ∧ ∃ turns, Ran D a.2.2.2 long late a.1 turns ∧
    (D.code.lines = 1 → (∀ p ∈ pools, 0 < p.lines ∧ p.turn ≠ none) →
      a.1.length = i ∧ ∀ k < i, a.1[k]!.2 = pools[k]!.lines ∧ turns[k]! = pools[k]!.turn.getD 0))
    (fun j => 128 * (pools[j]!.lines / 16 + 150) + 4 * (pools[j]!.lines + 25)) ⟨h, sh, rfl, rfl, rfl, by simp, by simp, [], .nil ⟨rfl, rfl, rfl⟩, by simp⟩ ?_) cost.le ?_
  · rintro i hi ⟨runs, spans, g, D'⟩ u' l ⟨a1, a2, a3, a4, a5, a6, a7, turns, a8, a9⟩
    simp only at *
    have ht := hp _ (List.getElem_mem hi)
    have room : ((pools.take (i + 1)).map fun p => 4 * (p.lines + 25)).sum ≤ (pools.map fun p => 4 * (p.lines + 25)).sum :=
      ((List.take_sublist _ _).map _).sum_le_sum (by simp)
    have size : D'.size = D.size := by simp [Dealing.size, a8.same.1]
    simp only [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, getElem!_pos pools i hi] at room ⊢
    refine C.bind (gives_pool B C a1 a2 (by omega) (by rw [(later_within l).terms]; exact ⟨hs, ht.1⟩) ht.2) le_rfl
      fun ⟨more, D''⟩ u'' _ ⟨b1, b2, b3, b4, ts, b5, b6⟩ => ?_
    have small := pool_small a1.sets.1 pools[i].lines pools[i].turn.isSome
    have gl : g < lanes := by
      have := a8.load
      have := a1.small.2.2.1
      have : 0 < D.size := by unfold Dealing.size; nlinarith
      nlinarith
    simp only [a8.same.1] at b3 b4 small
    refine C.bind (k₁ := 0) (C.need gl) (by omega) fun _ _ _ e => e ▸ C.pure ⟨b1, b2, by simp [a3, b3], by rw [a4], ?_,
      by rw [b5.length.1, b4]; omega, by rw [b5.load, b3]; omega, turns ++ ts, a8.append b5, fun one all => ?_⟩
    · rw [List.range_succ, List.map_append, ← a5, a4]; simp [hi]
    · obtain ⟨c1, c2⟩ := a9 one all
      obtain ⟨d1, d2⟩ := all _ (List.getElem_mem hi)
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 d2
      have e : upto pools[i].lines D.code.lines = pools[i].lines := by simp [upto, one]
      have l1 : more.length = 1 := by rw [b4, e]; simp [Dealing.parts, d1, ht]
      have l2 := b5.length.2
      have l3 := a8.length.2
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 l1
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 l2
      refine ⟨by simp [c1], fun k hk => ?_⟩
      by_cases c : k < i
      · rw [get_left (c1 ▸ c), get_left (by omega)]; exact c2 k c
      · obtain rfl : k = i := by omega
        have e1 := get_last runs x
        have e2 := get_last turns y
        rw [c1] at e1
        rw [l3, c1] at e2
        rw [e1, e2, getElem!_pos pools k hi, ht]
        exact ⟨by simpa [e] using b3, b6 t ht y (by simp)⟩
  · rintro ⟨runs, spans, g, D'⟩ u' l ⟨a1, a2, a3, a4, a5, a6, a7, turns, a8, a9⟩
    simp only [List.take_length] at *
    subst a3
    refine gives_sound fun s hr => C.pure ⟨a1, a2 _, a2 _, a8.same.2.2, a8.extends,
      a8.covers kn ⟨(a1.isSmall s.calls_lt).2.1, a1.small.2.2.1⟩ _, ⟨rfl, a4, a5⟩, fun w hw x hx => ?_, fun i hi h => a8.all kn hi h,
      fun f hf all w hw => ?_, a6, a7⟩
    · obtain ⟨b1, -, b3, t, m, rfl, b4, -, b5, b6, -⟩ := a8.whole hw hx
      exact ⟨b1, Prod.ext b3 b4.symm, b5, b6⟩
    · obtain ⟨c1, c2⟩ := a9 (by rw [hf]; rfl) all
      obtain ⟨d1, d2⟩ := a8.led hf hw
      refine ⟨d1.trans c1, fun k hk => ?_⟩
      have := d2 k (c1 ▸ hk)
      rwa [(c2 k hk).1, (c2 k hk).2] at this
end Refine.Yedoma.Deal
