import AllLive.Proof.Plan.Facts
/-! # Steering: the pick passes the filter, and the eight candidates differ -/
noncomputable section
namespace AllLive.Proof
open Classical Common Function
open Rime (least cells nearest Cells)

section
variable {α : Type} (f : α → ℤ)
theorem least_foldl (l : List α) (b : α) : ∃ a, l.foldl (fun b a => some (b.elim a fun b => if f a < f b then a else b))
    (some b) = some a ∧ (a = b ∨ a ∈ l) ∧ f a ≤ f b ∧ ∀ x ∈ l, f a ≤ f x := by
  induction l generalizing b with
  | nil => exact ⟨b, rfl, .inl rfl, le_rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨a, e, m, h, h'⟩ := ih (if f x < f b then x else b)
    refine ⟨a, e, ?_, ?_, ?_⟩
    · rcases m with m | m
      · split_ifs at m <;> simp [m]
      · simp [m]
    · split_ifs at h <;> omega
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · split_ifs at h <;> omega
      · exact h' y hy
theorem least_cons (x : α) (l : List α) : ∃ a, least (x :: l) f = some a ∧ a ∈ x :: l ∧ ∀ y ∈ x :: l, f a ≤ f y := by
  obtain ⟨a, e, m, h, h'⟩ := least_foldl f l x
  exact ⟨a, e, List.mem_cons.2 m, List.forall_mem_cons.2 ⟨h, h'⟩⟩
theorem least_spec {l : List α} {a : α} (h : least l f = some a) : a ∈ l ∧ ∀ y ∈ l, f a ≤ f y := by
  cases l with
  | nil => cases h
  | cons x l => obtain ⟨b, e, m⟩ := least_cons f x l; rw [e] at h; exact Option.some.inj h ▸ m
theorem least_eq_none {l : List α} : least l f = none ↔ l = [] := by
  cases l with
  | nil => simp [least]
  | cons x l => obtain ⟨b, e, -⟩ := least_cons f x l; simp [e]
end

theorem choose_filter {r : Row} {t X c j} (h : r.choose t X c = some j) : Filter (c j) := by
  unfold Row.choose at h; simpa using (List.mem_filter.1 (least_spec _ h).1).2
theorem choose_eq_none {r : Row} {t X c} : r.choose t X c = none ↔ ∀ j, ¬ Filter (c j) := by
  unfold Row.choose; rw [least_eq_none]; simp [List.filter_eq_nil_iff]
theorem choose_isSome {r : Row} {t X c} : (r.choose t X c).isSome ↔ ∃ j, Filter (c j) := by
  rw [← Option.ne_none_iff_isSome, Ne, choose_eq_none]; simp

theorem nearest_nodup (off : Vec 6 ℤ) : (nearest off).Nodup :=
  ((List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_finRange _)).sublist (List.take_sublist ..)
theorem length_nearest (off : Vec 6 ℤ) : (nearest off).length = 3 := by simp [nearest]
theorem flip_near {near : List (Fin (6 * 256))} (hn : near.Nodup) (off : Vec 6 ℤ) (m : Fin 8) (e : Fin 3)
    (he : e.val < near.length) :
    Rime.flip near off m near[e.val] = if m.val.testBit e then (if 0 ≤ off near[e.val] then 1 else -1) else 0 := by
  unfold Rime.flip
  congr 1
  refine propext ⟨fun ⟨e', h, h'⟩ => ?_, fun h => ⟨e, h, List.getElem?_eq_getElem he⟩⟩
  obtain ⟨he', h''⟩ := List.getElem?_eq_some_iff.1 h'
  rwa [← show e' = e from Fin.ext (hn.getElem_inj_iff.1 h'')]
theorem flips_injective (off : Vec 6 ℤ) (w : Vec 6 (ZMod 16)) :
    Injective fun (m : Fin 8) (p : Fin (6 * 256)) => w p + (Rime.flip (nearest off) off m p : ℤ) := by
  intro m m' h
  have bit : ∀ e : Fin 3, m.val.testBit e = m'.val.testBit e := fun e => by
    have he : e.val < (nearest off).length := by rw [length_nearest]; exact e.2
    have := add_left_cancel (congrFun h (nearest off)[e.val])
    rw [flip_near (nearest_nodup off) off m e he, flip_near (nearest_nodup off) off m' e he] at this
    revert this
    cases m.val.testBit e <;> cases m'.val.testBit e <;> split_ifs <;> simp_all <;> decide
  exact (by decide : ∀ m m' : Fin 8, (∀ e : Fin 3, m.val.testBit e = m'.val.testBit e) → m = m') m m' bit
/-- The eight candidates of steering differ. -/
theorem cells_injective (A : Mat) (hid : ℕ) (W : Vec 6 Fq) : Injective (cells A hid W).w1 :=
  flips_injective _ _

theorem steers : Steers :=
  ⟨fun _ _ _ _ => ⟨fun _ h => choose_filter h, choose_isSome⟩, cells_injective⟩
end AllLive.Proof
