import Rime.Estimates.Repair.Proof.ToolLastStep
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

theorem Read.other {Z : Type} {V : Z → Type} {z z' : Z} {T T' : Tab V} {v : V z} (h : Read z T v T') (ne : z' ≠ z) :
    T' z' = T z' := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · exact update_of_ne ne _ _
theorem again_snoc {s : Book K L D} {l l' : L} {d d' : D} {c : K.CT} {y : Key}
    (h : ({ s with made := s.made ++ [(l, d, c, y)] } : Book K L D).again l' d' = none) : s.again l' d' = none ∧ ¬(l = l' ∧ d = d') := by
  simp only [Book.again, Option.map_eq_none_iff, List.find?_append, Option.or_eq_none_iff, List.find?_cons, List.find?_nil] at h ⊢
  refine ⟨h.1, fun e => ?_⟩
  have := h.2; simp [e] at this
def Fresh (s : Book K L D) (T : Tb L D) : Prop :=
  (∀ l, l ∉ s.keys → T (.inl l) = none) ∧ ∀ l d, s.again l d = none → T (.inr (l, d)) = none
variable (a b) in
def Good (t : St K L D) : Prop :=
  t.1.keys.length ≤ a ∧ (∀ p ∈ t.2.2.2, p.1 < a ∧ p.2 < b) ∧ (t.2.2.1 = true → t.2.2.2 ≠ []) ∧ Fresh t.1 t.2.1
theorem good_init : Good a b (init K : St K L D) :=
  ⟨Nat.zero_le _, by simp [init], by simp [init], fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem add_length {s : Book K L D} {l : L} (g : l ∈ s.keys ∨ s.keys.length < a) (h : s.keys.length ≤ a) :
    (s.add l).keys.length ≤ a := by
  unfold Book.add; split_ifs with m
  · exact h
  · simpa using g.resolve_left m
theorem mem_add {s : Book K L D} {l l' : L} : l' ∈ (s.add l).keys ↔ l' ∈ s.keys ∨ l' = l := by
  unfold Book.add; split_ifs with m
  · exact ⟨.inl, fun h => h.elim id fun e => e ▸ m⟩
  · simp
theorem keep_good {uf : ℕ → ℕ → Bool} {st : Bool} {x : Lasting K L D} {t : St K L D} (ht : Good a b t) {r}
    (hr : r ∈ (world K a b uf st x t).support) : Good a b r.2 := by
  obtain ⟨s, T, f, e⟩ := t
  obtain ⟨hl, he, hf, hT1, hT2⟩ := ht
  obtain ⟨y, s', T', f', e'⟩ := r
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩
  · obtain ⟨h1, h⟩ := mem_key hr
    simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    rcases h with ⟨rfl, rfl⟩ | ⟨g, rfl, x, hx, -⟩
    · exact ⟨hl, he, hf, hT1, hT2⟩
    · refine ⟨add_length g hl, he, hf, fun l' hl' => ?_, fun l' d' h' => ?_⟩
      · have n : l' ∉ s.keys ∧ l' ≠ l := by simpa [mem_add, not_or] using hl'
        rw [hx.other (by simpa using n.2)]; exact hT1 l' n.1
      · rw [hx.other (by simp)]; exact hT2 l' d' h'
  · rcases mem_enc hr with h | ⟨ha, hk, hc, x, m, T₁, h1, h2, -, hbook, hflag, hslip⟩
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨hl, he, hf, hT1, hT2⟩
    · dsimp only at hbook hflag hslip h2; subst hbook hflag hslip
      have fr (q : K.CT × Key) : Fresh ({ s with made := s.made ++ [(l, d, q)] } : Book K L D) T' := by
        obtain ⟨c, z⟩ := q
        refine ⟨fun l' hl' => ?_, fun l' d' h' => ?_⟩
        · have n : l' ≠ l := fun e => hl' (e ▸ hk)
          rw [h2.other (by simp), h1.other (by simpa using n)]; exact hT1 l' hl'
        · obtain ⟨h', n⟩ := again_snoc h'
          rw [h2.other (z' := .inr (l', d')) (fun h => n (by simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩)),
            h1.other (by simp)]
          exact hT2 l' d' h'
      dsimp only
      by_cases g : (K.enc (K.gen x).1 m.1).1 ∈ s.met l ∨ K.dec (K.gen x).2 (K.enc (K.gen x).1 m.1).1 ≠ (K.enc (K.gen x).1 m.1).2
      · rw [if_pos g]
        refine ⟨hl, fun p hp => ?_, fun _ => List.cons_ne_nil _ _, fr _⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hk) hl, hc⟩
        · exact he p hp
      · rw [if_neg g]
        refine ⟨hl, he, fun h => hf ?_, fr _⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        exact h.resolve_right fun c => g (.inl c)
  · obtain ⟨h1, h⟩ := mem_dec hr
    simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
    rcases h with ⟨rfl, rfl⟩ | ⟨hk, rfl, ⟨-, -, -, -, rfl⟩ | ⟨-, x, hx, -⟩⟩
    · exact ⟨hl, he, hf, hT1, hT2⟩
    · exact ⟨hl, he, hf, hT1, hT2⟩
    · refine ⟨hl, he, hf, fun l' hl' => ?_, fun l' d' h' => ?_⟩
      · have n : l' ≠ l := fun e => hl' (e ▸ hk)
        rw [hx.other (by simpa using n)]; exact hT1 l' hl'
      · rw [hx.other (by simp)]; exact hT2 l' d' h'
end Rime.Estimates.Repair.Last
