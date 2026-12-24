import Model.PP.FactsPass
set_option linter.unusedSectionVars false
namespace E2E.PP
open Lean.Grind MM Fields Classical
open E2E.PE (mach Inv Le mem_hon upd_eq emit_tr emit_join step_le take_prefix)
attribute [local irreducible] Par.sendP Par.conv Par.testP view Par.test Par.Form Par.task
  Par.out Par.falseTags secOf FitS Par.onW Par.onQ Par.outP
variable {R : Par} {ω ω' : Om} {t : RunSt}

theorem emit_state (s : RunSt) (J i tr) (e : (R.emit ω s J i tr).1 = (R.emit ω' s J i tr).1) :
    (R.emit ω s J i tr).2 = (R.emit ω' s J i tr).2 := by
  unfold Par.emit at e ⊢; split
  · rfl
  · rename_i c; simp only [c, if_false, RunOut.msg.injEq] at e; simp only [e]
theorem emit_ne (s : RunSt) (J i tr) : (R.emit ω s J i tr).1 ≠ .quiet ∧ ∀ j, (R.emit ω s J i tr).1 ≠ .complaint j := by
  unfold Par.emit; split <;> exact ⟨nofun, fun _ => nofun⟩

theorem step_state (x : RunIn) (e : (R.step ω t x).1 = (R.step ω' t x).1) : (R.step ω t x).2 = (R.step ω' t x).2 := by
  cases x with
  | peek i J => simp only [Par.step]; split <;> rfl
  | join i J =>
    simp only [Par.step] at e ⊢; split
    · rename_i c; rw [if_pos c, if_pos c] at e; exact emit_state _ _ _ _ e
    · rfl
  | fin i => simp only [Par.step]; split <;> (try split) <;> rfl
  | reply i y =>
    simp only [Par.step] at e ⊢; split
    · rfl
    · rename_i J z; simp only [z] at e
      have a := emit_ne (R := R) (ω := ω) t J i (t.tr i ++ [y]); have b := emit_ne (R := R) (ω := ω') t J i (t.tr i ++ [y])
      have d := emit_state (R := R) (ω := ω) (ω' := ω') t J i (t.tr i ++ [y])
      generalize R.emit ω t J i (t.tr i ++ [y]) = E₁ at a d e ⊢
      generalize R.emit ω' t J i (t.tr i ++ [y]) = E₂ at b d e ⊢
      split
      · rfl
      · rename_i c; simp only [c, if_false] at e
        by_cases o : ¬ (R.Form i (t.tr i).length y ∧ R.Own ω J i (t.tr i) y) <;>
          by_cases o' : ¬ (R.Form i (t.tr i).length y ∧ R.Own ω' J i (t.tr i) y) <;>
          cases f : R.falseTags t.tags J i (t.tr i) y <;> by_cases g : R.test ((t.tr i).map (·.com)) y.com <;>
          simp only [if_pos, if_neg, o, o', f, g, if_true, if_false, not_false_eq_true] at e ⊢ <;>
          first | rfl | exact d e | exact absurd e.symm b.1 | exact absurd e a.1

def Cmp (R : Par) (t₁ u : RunSt) : Prop := ∀ j J, u.join j = some J → t₁.join j = some J ∧ j ∈ R.hon R.places ∧
  ∀ r, r ≤ 16 → r ≤ (u.tr j).length → (u.tr j).take r = (t₁.tr j).take r
section
variable (k : R.pk) {t₁ : RunSt} {c0 : List Common} (s : Struct R t₁ c0)
include k s
theorem cmp_of {u : RunSt} (hu : Inv R ω u) (le : Le u t₁ ∨ Le t₁ u) : Cmp R t₁ u := fun j J e => by
  have hj : j ∈ R.hon R.places := mem_hon.2 (hu.hon j J e)
  rcases le with le | le
  · exact ⟨le.join j J e, hj, fun r _ b => (take_prefix (le.tr j) b).symm⟩
  · obtain ⟨J', z⟩ := s.joined j hj
    have := le.join j J' z; rw [e] at this; cases this
    exact ⟨z, hj, fun r a _ => take_prefix (le.tr j) (by have := s.long hj; omega)⟩
omit s in
theorem send_same {u : RunSt} (c : Cmp R t₁ u) (ss : SameSend R ω t₁ ω') {i J} (e : u.join i = some J) {tr : List Reply}
    (p : tr <+: u.tr i) (l : tr.length ≤ 16) :
    R.send (view R.C ω' i J) J.key i tr = R.send (view R.C ω i J) J.key i tr := by
  obtain ⟨a1, a2, a3⟩ := c i J e
  have := ss i a2 tr.length l
  rw [← a3 _ l p.length_le, take_prefix p (Nat.le_refl _), List.take_length, viewAt_eq a1, viewAt_eq a1] at this
  rw [send_eq k, send_eq k, this]
omit s in
theorem emit_same {u : RunSt} (c : Cmp R t₁ u) (ss : SameSend R ω t₁ ω') (v : RunSt) {i J} (e : u.join i = some J)
    {tr : List Reply} (p : tr <+: u.tr i) (l : tr.length ≤ R.stop i) :
    R.emit ω' v J i tr = R.emit ω v J i tr ∨ ∃ o f o' f' cs, (R.emit ω v J i tr).1 = .pass o cs f ∧
      (R.emit ω' v J i tr).1 = .pass o' cs f' ∧ (R.emit ω' v J i tr).2 = (R.emit ω v J i tr).2 := by
  unfold Par.emit
  by_cases z : tr.length = R.stop i ∧ R.keeps i
  · simp only [z, and_self, if_true]; exact .inr ⟨_, _, _, _, _, rfl, rfl, trivial⟩
  · have : tr.length ≤ 16 := by
      by_cases iS : i ∈ R.S
      · have := stop_S k iS
        exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (by omega) fun w => z ⟨by omega, (keeps_iff k i).2 iS⟩)
      · rw [stop_N k iS] at l; exact l
    simp only [z, if_false, send_same k c ss e p this]; exact .inl trivial
theorem step_same (hi : Inv R ω t) (ss : SameSend R ω t₁ ω') (sp : SamePeek R ω ω') (x : RunIn) (le : Le (R.step ω t x).2 t₁ ∨ Le t₁ t) :
    R.step ω' t x = R.step ω t x ∨ ∃ o f o' f' cs, (R.step ω t x).1 = .pass o cs f ∧
      (R.step ω' t x).1 = .pass o' cs f' ∧ (R.step ω' t x).2 = (R.step ω t x).2 := by
  have l1 := step_le hi ω x
  have c : Cmp R t₁ (R.step ω t x).2 := cmp_of k s (hi.step x) (le.imp id fun z => z.trans l1)
  have nd := no_disclose (ω := ω) k hi s le
  cases x with
  | peek i J =>
    have e : ∀ v, R.send v .nil i [] = { give := R.pDeal v i } := fun v => by rw [send_eq k]; unfold Par.sendP; rfl
    simp only [Par.step, e]; split
    · rename_i z; rw [sp i z.1 J]; exact .inl rfl
    · exact .inl rfl
  | join i J =>
    simp only [Par.step] at c ⊢; split
    · rename_i z; rw [if_pos z] at c
      exact emit_same k c ss _ (by rw [emit_join]; exact upd_eq _ _ _) List.nil_prefix (Nat.zero_le _)
    · exact .inl rfl
  | fin i =>
    simp only [Par.step] at nd ⊢; split
    · exact .inl rfl
    · rename_i J z; simp only [z] at nd
      split
      · rename_i w; rw [if_pos w] at nd; exact absurd rfl (nd _)
      · exact .inl rfl
  | reply i y =>
    have jn := l1.join i; have tp := l1.tr i
    simp only [Par.step] at c jn tp ⊢; split
    · exact .inl rfl
    · rename_i J z; simp only [z] at c jn tp
      split
      · exact .inl rfl
      · rename_i w; simp only [w, if_false] at c jn tp
        have l0 : (t.tr i).length < R.stop i := by omega
        have l : (t.tr i).length ≤ 16 := by
          by_cases iS : i ∈ R.S
          · rw [stop_S k iS] at l0; omega
          · rw [stop_N k iS] at l0; omega
        have o : R.Own ω' J i (t.tr i) y = R.Own ω J i (t.tr i) y := by
          unfold Par.Own; rw [send_same k c ss (jn J rfl) tp l]
        rw [o]
        split
        · exact .inl rfl
        · rename_i w2; simp only [w2, if_false] at c
          split
          · exact .inl rfl
          · rename_i w3; simp only [w3] at c
            split
            · rename_i w4; simp only [w4, if_true] at c
              exact emit_same k c ss _ (by rw [emit_join]; exact z) (by rw [emit_tr, upd_eq]; exact List.prefix_rfl)
                (by simp; omega)
            · exact .inl rfl
theorem view_later {u : RunSt} (le : Le t₁ u) {j : Id} (hj : j ∈ R.hon R.S) (w : Om) : R.viewAt w u j = R.viewAt w t₁ j := by
  obtain ⟨J, z⟩ := s.joined j (hon_places hj)
  rw [viewAt_eq z, viewAt_eq (le.join j J z)]
theorem later_eq {u : RunSt} (le : Le t₁ u) {j : Id} (hj : j ∈ R.hon R.S) (w : Om) (c : List Common) :
    R.outAt w u c j = R.outAt w t₁ c j := by
  obtain ⟨J, z⟩ := s.joined j (hon_places hj)
  have v : R.viewAt w u j = R.viewAt w t₁ j := by rw [viewAt_eq z, viewAt_eq (le.join j J z)]
  have l := s.long (hon_places hj)
  have e := take_prefix (le.tr j) l
  rw [outAt_eq k, outAt_eq k]; unfold atW atQ
  rw [v, ← onW_take R _ j (u.tr j) (m := 16) (by omega), ← onQ_take R _ j (u.tr j) (m := 16) (by omega), e,
    onW_take R _ j _ (by omega), onQ_take R _ j _ (by omega)]
end

end E2E.PP
