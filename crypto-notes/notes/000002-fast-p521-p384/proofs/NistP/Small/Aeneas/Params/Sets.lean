import NistP.Small.Aeneas.Params.Shape
/-! # The sets of routines and the word CHOICE -/
namespace NistP.Small.Aeneas.Param
open _root_.Aeneas _root_.Aeneas.Std WP fastp Result

def pairs {n} (r : Std.Array routines.Routine n) : List (ℕ × ℕ) := r.val.map fun x => (x.number.val, x.stack.val)
@[irreducible] def pages (stack : ℕ) : ℕ := (stack + 20543) / 4096
/-- The word after i turns of choice -/
def wordOf (w : ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ
  | 0 => w
  | i + 1 => let x := l.getD i (0, 0)
    (wordOf w l i ||| x.1 <<< (8 * (i + 2)) % 2 ^ 64) ||| if i < 2 ∧ x.1 ≠ 0 then pages x.2 <<< (8 * i) % 2 ^ 64 else 0

theorem turns (r : Std.Array routines.Routine 5#usize) (w : U64) (h : ∀ x ∈ pairs r, x.2 < 2 ^ 20) : field.Field.choice_loop r w 0#usize ⦃ y => y.val = wordOf w.val (pairs r) 5 ⦄ := by
  unfold field.Field.choice_loop
  apply loop.spec_decr_nat (fun x => 5 - x.2.val) (fun x => x.2.val ≤ 5 ∧ x.1.val = wordOf w.val (pairs r) x.2.val)
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    simp only at hi hv
    unfold field.Field.choice_loop.body
    dsimp only
    split
    · have lt : i.val < 5 := by scalar_tac
      step as ⟨x, ex⟩
      have g : (pairs r).getD i.val (0, 0) = (x.number.val, x.stack.val) := by simp [pairs, ex, List.getElem?_eq_getElem (show i.val < r.val.length by simpa using lt)]
      have b : x.stack.val < 2 ^ 20 := h (x.number.val, x.stack.val) (List.mem_map.2 ⟨x, ex ▸ List.getElem_mem _, rfl⟩)
      simp only [lift, bind_tc_ok]
      step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
      apply spec_bind (show _ ⦃ (z : U64) => z.val = wordOf w.val (pairs r) (i.val + 1) ⦄ by
        have k : (v ||| i4).val = wordOf w.val (pairs r) i.val ||| x.number.val <<< (8 * (i.val + 2)) % 2 ^ 64 := by rw [UScalar.val_or, hv, e4, e3, e2]; simp [U64.size, U64.numBits]
        rw [wordOf]; simp only [g]
        by_cases c : i.val < 2; swap
        · rw [if_neg (by scalar_tac), if_neg fun q => c q.1, Nat.or_zero]; exact (spec_ok _).2 k
        rw [if_pos (by scalar_tac)]
        by_cases d : x.number.val = 0
        · rw [if_neg (by simp; scalar_tac), if_neg fun q => q.2 d, Nat.or_zero]; exact (spec_ok _).2 k
        rw [if_pos (by simp; scalar_tac), if_pos ⟨c, d⟩]
        step as ⟨i5, e5⟩; step as ⟨i6, e6⟩; step as ⟨i7, e7⟩; step as ⟨i9, e9⟩; step as ⟨i10, e10⟩
        have p : i7.val = pages x.stack.val := by unfold pages; omega
        rw [UScalar.val_or, k, e10, e9, ← p]; simp [U64.size, U64.numBits])
      intro z ez
      step as ⟨i5, e5⟩
      exact ⟨by omega, by rw [e5, ez], by omega⟩
    · have : i.val = 5 := by scalar_tac
      rw [this] at hv; exact (spec_ok _).2 hv
  · exact ⟨by simp, by simp [wordOf]⟩

/-- The word CHOICE of each set is that of `choiceOf`, and names the routines that the set has. -/
def Listed (t : List (List (List (ℕ × ℕ)))) (a : List (List ℕ)) : Prop := ∀ s < 15, ∀ w < 2,
  let l := (t.getD s []).getD w []
  (∀ x ∈ l, x.2 < 2 ^ 20) ∧ wordOf (((a.getD s []).getD w 0) <<< 56 % 2 ^ 64) l 5 = choiceOf (w == 1) s ∧ (a.getD s []).getD w 0 = choiceOf (w == 1) s / 2 ^ 56 ∧
    ∀ c < 5, (l.getD c (0, 0)).1 = choiceOf (w == 1) s / 256 ^ (c + 2) % 256
instance (t a) : Decidable (Listed t a) := by unfold Listed; infer_instance

theorem sets_spec : routines.SETS ⦃ t => Listed (t.val.map (·.val.map pairs)) (routines.AHEAD.val.map (·.val.map (·.val))) ⦄ := by
  unfold routines.SETS routines.AHEAD
  simp only [routines.NO, routines.r, bind_tc_ok, spec_ok, pairs, Std.Array.make_val, Std.Array.repeat_val, List.map_cons, List.map_nil, List.map_replicate, UScalar.ofNatCore_val_eq]
  unfold Listed; decide +kernel

variable {f : field.Field} {w s : ℕ} (hw : f.bits.val / 521 = w) (w2 : w < 2) (hs : f.set.val = s) (s13 : s < 15)
include hw w2 hs s13

theorem row_spec {β} (k : Std.Array routines.Routine 5#usize → Result β) {Q} (h : ∀ r, (∀ x ∈ pairs r, x.2 < 2 ^ 20) →
      wordOf ((choiceOf (w == 1) s / 2 ^ 56) <<< 56 % 2 ^ 64) (pairs r) 5 = choiceOf (w == 1) s → (∀ c < 5, ((pairs r).getD c (0, 0)).1 = choiceOf (w == 1) s / 256 ^ (c + 2) % 256) → k r ⦃ Q ⦄)
    {t : Std.Array (Std.Array (Std.Array routines.Routine 5#usize) 2#usize) 15#usize} (l : Listed (t.val.map (·.val.map pairs)) (routines.AHEAD.val.map (·.val.map (·.val)))) (i : Usize) (e : i.val = w)
    (a : Std.Array (Std.Array routines.Routine 5#usize) 2#usize) (ea : t.val[s]? = some a) : (do let r ← a.index_usize i; k r) ⦃ Q ⦄ := by
  step as ⟨r, er⟩
  obtain ⟨a1, a2, a3, a4⟩ := l s s13 w w2
  have g : ((t.val.map (·.val.map pairs)).getD s []).getD w [] = pairs r := by simp [ea, er, e, List.getElem?_eq_getElem (show w < a.val.length by simpa using w2)]
  rw [g] at a1 a2 a4
  exact h r a1 (a3 ▸ a2) a4

theorem ahead_spec (i : Usize) (e : i.val = w) {β} (k : Usize → Result β) {Q} (h : ∀ x : Usize, x.val = choiceOf (w == 1) s / 2 ^ 56 → k x ⦃ Q ⦄) :
    (do let a ← routines.AHEAD.index_usize f.set; let x ← a.index_usize i; k x) ⦃ Q ⦄ := by
  obtain ⟨t, -, l⟩ := spec_imp_exists sets_spec
  step as ⟨a, ea⟩; step as ⟨x, ex⟩
  refine h x (Eq.trans ?_ (l s s13 w w2).2.2.1)
  simp [ex, ea, e, hs, List.getElem?_eq_getElem (show s < routines.AHEAD.val.length by simpa using s13), List.getElem?_eq_getElem (show w < (routines.AHEAD.val[s]'(by simpa using s13)).val.length by simpa using w2)]

theorem choice_spec : field.Field.choice f ⦃ y => y.val = choiceOf (w == 1) s ⦄ := by
  unfold field.Field.choice
  apply spec_bind sets_spec; intro t l
  step as ⟨i, e⟩; step as ⟨a, ea⟩
  refine row_spec hw w2 hs s13 _ (fun r b c _ => ?_) l i (e.trans hw) a (by simp [ea, hs])
  refine ahead_spec hw w2 hs s13 i (e.trans hw) _ fun x ex => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨v, ev⟩
  refine spec_mono (turns r v b) fun y ey => ?_
  rw [ey, ← c, ev, ← ex]; simp [U64.size, U64.numBits]

theorem routine_spec (code : U64) (a : 31 ≤ code.val) (b : code.val ≤ 35) : field.Field.routine f code ⦃ r => r.number.val = choiceOf (w == 1) s / 256 ^ (code.val - 29) % 256 ⦄ := by
  unfold field.Field.routine
  apply spec_bind sets_spec; intro t l
  step as ⟨i, e⟩; step as ⟨x, ex⟩
  simp only [base_eq, lift, bind_tc_ok]
  step as ⟨j, ej⟩
  refine row_spec hw w2 hs s13 _ (fun r _ _ c => ?_) l i (e.trans hw) x (by simp [ex, hs])
  have k : (UScalar.cast .Usize j).val = code.val - 31 := by rw [← ej]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega)
  step as ⟨y, ey⟩
  have := c (code.val - 31) (by omega)
  rw [show code.val - 31 + 2 = code.val - 29 by omega] at this
  rw [← this]; simp [pairs, ey, k, List.getElem?_eq_getElem (show code.val - 31 < r.val.length by simp; omega)]

end NistP.Small.Aeneas.Param
