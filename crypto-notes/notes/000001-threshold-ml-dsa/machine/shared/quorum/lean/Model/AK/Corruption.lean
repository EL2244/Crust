import Model.AK.Call
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {α : Type} {nk cm : Nat}
  {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat}

theorem show_all (l : List (Slot K)) (h : ∀ j ∈ l, t j ≠ none) (f : Bytes → NP K α) : ∀ u, ∃ u', (∀ j ∈ u, j ∉ l → j ∈ u') ∧
    V nk cm F (showAll l f) t u o = V nk cm F (f (sumT t l zeros64)) t u' o := by
  induction l generalizing f with
  | nil => exact fun u => ⟨u, fun _ a _ => a, rfl⟩
  | cons a l ih =>
    intro u
    obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 (h a List.mem_cons_self)
    obtain ⟨u', b, c⟩ := ih (fun j z => h j (List.mem_cons_of_mem _ z)) (fun v => f (xorB (x.take 64) v)) (u.filter (· ≠ a))
    refine ⟨u', fun j y z => b j (List.mem_filter.2 ⟨y, decide_eq_true fun w : j = a => z (w ▸ List.mem_cons_self)⟩)
      fun w => z (List.mem_cons_of_mem _ w), ?_⟩
    rw [showAll, V_show_some e, c]; simp only [sumT, List.foldr_cons, e, tk]
/-- The slot belongs to a party that is not corrupted, or to a shut ciphertext. -/
def Cold (s : NSt K) : Slot K → Prop | .hedge p => p ∉ s.corrupted | .row n c => (treeCall c ∧ isTree n ∧ ¬ s.Hot n) ∨ s.Shut n | _ => False
theorem hslot_warm {a c} (hr : ∀ e ∈ s.rows, ∃ m, e.1 = .base m) (h : ¬ s.Shut a) : ¬ Cold s (s.hslot a c) := by
  unfold NSt.hslot NSt.pslot; split
  · rename_i y; obtain ⟨m, e⟩ := hr _ y
    exact fun z => z.elim (fun w => by rw [show a = .base m from e] at w; exact w.2.1) h
  · split
    · rename_i e g
      exact fun z => z.elim (fun w => w.2.1) fun ⟨m, y, w⟩ => by cases y; exact J.look_of_mem (List.mem_of_find?_eq_some g) w
    · exact fun z => z
theorem parts_warm {n j} (hr : ∀ e ∈ s.rows, ∃ m, e.1 = .base m) (h : s.Hot n) (hj : j ∈ s.parts n) : ¬ Cold s j := by
  cases n <;> first | exact h.elim | simp only [NSt.parts, List.mem_cons, List.not_mem_nil, or_false] at hj
  · rw [hj]; exact fun z => z h
  · rw [hj]; exact fun z => z.elim (fun w => w.2.2 h) fun ⟨m, y, _⟩ => by rw [y] at h; exact h
  · exact hj.elim (fun e => e ▸ hslot_warm hr h.1) fun e => e ▸ hslot_warm hr h.2
theorem hot_lab (lb) (n : KN K) : NSt.Hot { s with lab := lb } n ↔ s.Hot n := by
  cases n with
  | der n c => exact hot_lab lb n
  | _ => exact Iff.rfl
theorem cold_lab (lb) (j : Slot K) : Cold { s with lab := lb } j ↔ Cold s j := by
  cases j <;> first | exact Iff.rfl | exact or_congr (and_congr_right fun _ => and_congr_right fun _ => not_congr (hot_lab ..)) Iff.rfl

end E2E.AK
