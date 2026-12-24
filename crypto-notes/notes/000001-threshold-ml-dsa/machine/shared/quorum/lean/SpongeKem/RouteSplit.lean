import SpongeKem.RouteDef
/-! One oracle and two oracles give the same run, until a point is asked of both. -/
namespace Threshold.Moulin.Ora.Rt
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open E2E.SK (All)
variable {u : List Big} {D : Dist Tbl} {v w : Rat} {α β : Type}

theorem Val_bind (T : TP α) (f : α → TP β) (φ) (s) : Val u φ (T.bind f) s = Val u (fun a t => Val u φ (f a) t) T s := by
  induction T generalizing s with
  | ret a => rfl
  | ask q k ih => cases q <;> simp only [Prog.bind, Val, ih]
  | coin d k ih => simp only [Prog.bind, Val, ih]
theorem Val_test {φ : α → Two → Rat} (h : ∀ a, Test (φ a)) (T : TP α) : Test (Val u φ T) := by
  intro s
  induction T generalizing s with
  | ret a => exact h a s
  | ask q k ih =>
    cases q <;> simp only [Val] <;> split <;>
      first | exact ⟨zero_le_one', Rat.le_refl⟩ | exact ⟨E_nonneg _ fun _ => (ih _ _).1, E_le_const _ zero_le_one' fun _ _ => (ih _ _).2⟩
  | coin d k ih => exact ⟨E_nonneg _ fun _ => (ih _ _).1, E_le_const _ zero_le_one' fun _ _ => (ih _ _).2⟩
theorem pt_ne {x y : J} (h : x ≠ y) : pt x.1 ≠ pt y.1 := fun e => h (Subtype.ext (congrArg (·.2.1) e))
theorem patch_some {l : Table J Big} {x : J} {b} (h : look l x = some b) (j) : patch l j (pt x.1) = b.y := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    simp only [look] at h
    split at h
    · next c => cases h; rw [patch, c, setAt_self]
    · next c => rw [patch, setAt_ne _ _ (pt_ne (Ne.symm c)), ih h]
theorem patch_none {l : Table J Big} {x : J} (h : look l x = none) (j b) : patch l (setAt j (pt x.1) b.y) = patch ((x, b) :: l) j := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [look] at h
    split at h
    · cases h
    · next c => rw [patch, ih h]; exact setAt_comm _ (pt_ne (Ne.symm c)) _ _
/-- t holds both tables. -/
structure Merge (t : Table Pt Big) (s : Two) : Prop where
  free : ∀ p, (¬ ∃ x : J, p = .h x.1 ∧ look s.2 x ≠ none) → look t p = look s.1 p
  side : ∀ x b, look s.2 x = some b → look t (.h x.1) = some b
theorem over_one {a b : Rat} (h : a ≤ 1) (k : 0 ≤ b) : a ≤ b + 1 := by grind
theorem split (h : Laws u D v w) {g : α → Rat} (hg : Test g) (T : TP α) : ∀ t s, Merge t s →
    ((onto un T).run (lazy u) t).E (fun r => g r.1) ≤
      D.E (fun j => ((onto (fd (patch s.2 j)) T).run (lazy u) s.1).E fun r => g r.1) + Val u (fun _ _ => 0) T s := by
  induction T with
  | ret a => intro t s _; simp only [onto, Prog.run, E_pure, Val, E_const, h.mass, Rat.one_mul, Rat.add_zero]; exact Rat.le_refl
  | coin d k ih =>
    intro t s m
    simp only [onto, Prog.run, E_bind, Val]
    rw [E_comm, ← E_add]
    exact E_mono _ fun b => ih b t s m
  | ask q k ih =>
    intro t s m
    have full := over_one (E_test_le_one ((onto un (.ask q k)).run (lazy u) t) (g := fun r => g r.1) fun _ => hg _)
      (E_nonneg D (f := fun j => ((onto (fd (patch s.2 j)) (.ask q k)).run (lazy u) s.1).E fun r => g r.1) fun _ => E_nonneg _ fun _ => (hg _).1)
    cases q with
    | inl p =>
      rw [Val]
      split
      · exact full
      next c =>
      have e := m.free p c
      simp only [onto, un, fd, askA, Prog.bind, Prog.run, E_bind]
      cases e' : look s.1 p with
      | some b => simp only [E_lazy_some (e.trans e'), E_lazy_some e']; exact ih _ t s m
      | none =>
        simp only [E_lazy_none (e.trans e'), E_lazy_none e']
        rw [E_comm, ← E_add]
        refine E_mono _ fun b => ih _ _ ((p, b) :: s.1, s.2) ⟨fun p' c' => ?_, fun x y c' => ?_⟩
        · simp only [look, m.free p' c']
        · rw [look, if_neg fun z => c ⟨x, z, by rw [c']; nofun⟩]; exact m.side x y c'
    | inr x =>
      rw [Val]
      split
      · exact full
      next c =>
      have c := Classical.not_not.1 c
      simp only [onto, un, fd, Prog.bind, Prog.run, E_bind]
      cases e' : look s.2 x with
      | some b => simp only [E_lazy_some (m.side x b e'), E_lazy_some e', patch_some e']; exact ih _ t s m
      | none =>
        have e := (m.free (.h x.1) fun ⟨y, a, b⟩ => b (by rw [← e', Subtype.ext (Pt.h.inj a)])).trans c
        rw [E_lazy_none e, E_lazy_none e', h.again x, ← E_add]
        refine E_mono _ fun b => ?_
        simp only [patch_none e', patch_some (l := (x, b) :: s.2) (x := x) (b := b) (by simp [look])]
        refine ih _ _ (s.1, (x, b) :: s.2) ⟨fun p' c' => ?_, fun y z c' => ?_⟩
        · rw [look, if_neg fun z => c' ⟨x, z.symm, by simp [look]⟩]
          refine m.free p' fun ⟨y, a, k⟩ => c' ⟨y, a, ?_⟩
          simp only [look]; split
          · nofun
          · exact k
        · simp only [look] at c' ⊢
          split at c'
          · next a => rw [if_pos (by rw [a])]; exact c'
          · next a => rw [if_neg fun z => a (Subtype.ext (Pt.h.inj z))]; exact m.side y z c'
theorem under_un (Ω : Pt → Big) (T : TP α) (g : α → Rat) :
    (under Ω (onto un T)).E g = (under Ω (onto (fd fun p => (Ω (.h p.2.1)).y) T)).E g := by
  induction T with
  | ret a => rfl
  | coin d k ih => simp only [onto, under_coin, ih]
  | ask q k ih => cases q <;> simp only [onto, un, fd, askA, Prog.bind, under_ask, ih]
end Threshold.Moulin.Ora.Rt
