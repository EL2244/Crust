import Refine.OgiveGame.Proof.Holds
/-! # The part of a place -/
noncomputable section
namespace Refine.Ogive.Play.Committing
open Classical Finset Function Common
variable {ρ : Row}

theorem model_m (ρ : Row) : (model ρ).m = ρ.m := rfl
theorem bracket_val (n : ℕ) (i : Fin 768) (x : Fin 768 → ZMod (model ρ).span) (h : x i = n) :
    ρ.bracket n = ((model ρ).bracket x i).val := by
  unfold Row.bracket _root_.Ogive.Row.bracket
  have e : (x i).val = n % (model ρ).span := by rw [h, ZMod.val_natCast]
  rw [ZMod.val_natCast, e]
  by_cases c : ρ.L = 0
  · have s : (model ρ).span = q := if_pos c
    have m : (model ρ).m = 1024 := if_pos c
    have : n % q < q := Nat.mod_lt _ (by decide)
    rw [if_pos c, if_pos (show (model ρ).L = 0 from c), s, m]
    unfold q at *
    omega
  · have s : (model ρ).span = ρ.m := (if_neg c).trans (if_neg c).symm
    rw [if_neg c, if_neg (show ¬ (model ρ).L = 0 from c), s, model_m, Nat.mod_mod]
theorem subMod_val {m : ℕ} [NeZero m] (a b : ZMod m) : subMod a.val b.val m = (a - b).val := by
  have := b.val_lt
  rw [subMod, sub_eq_add_neg, ZMod.val_add, ZMod.neg_val', Nat.add_mod_mod]
  congr 1
  omega
theorem upTo_vals {m n : ℕ} (x : Fin n → ZMod m) (y : ℕ → ℕ) (h : ∀ i : Fin n, y i = (x i).val) : upTo n y = vals x := by
  refine List.ext_getElem (by simp [upTo, vals]) fun i a b => ?_
  simpa [upTo, vals] using h ⟨i, by simpa [vals] using b⟩
/-- w holds the values v by place. -/
def Shows (w : ℕ → ℕ) (v : (model ρ).Value) : Prop := ∀ p : Fin (6 * 256), w p = (v p).val
theorem Shows.low {w} {v : (model ρ).Value} (h : Shows w v) (i : Fin 768) : _root_.Ogive.half 768 false v (by decide) i = (w i : ℕ) := by
  have := h ⟨i, by omega⟩
  simp only [_root_.Ogive.half, Bool.false_eq_true, if_false, Nat.add_zero] at this ⊢
  rw [this, ZMod.natCast_zmod_val]
theorem Shows.high {w} {v : (model ρ).Value} (h : Shows w v) (i : Fin 768) :
    _root_.Ogive.half 768 true v (by decide) i = (w (i + 768) : ℕ) := by
  have := h ⟨i + 768, by omega⟩
  simp only [_root_.Ogive.half, if_true] at this ⊢
  rw [this, ZMod.natCast_zmod_val]
theorem partAt_eq (f : Shape) (p : Fin f.places) (v : Fin f.groups → (model ρ).Value) (w : List (ℕ → ℕ))
    (h : List.Forall₂ (fun w e => Shows w (v e)) w (own f p)) :
    ρ.partAt (formOf f) p w.head! w.getLast! = vals ((model ρ).part f v p) := by
  refine upTo_vals _ _ fun i => ?_
  cases f with
  | three =>
    obtain _ | ⟨a, _ | ⟨b, _ | _⟩⟩ := h
    rename_i x y
    rw [if_neg (by simp [formOf])]
    show (if p.val = 0 then subMod (ρ.bracket (x i + y i)) (ρ.bracket (y (i + 768))) ρ.m
      else if p.val = 1 then subMod (ρ.bracket (y (i + 768) + x (i + 768))) (ρ.bracket (x i)) ρ.m
      else (ρ.bracket (y i) + ρ.bracket (x (i + 768))) % ρ.m) = _
    have lo {w} {e} (h : Shows w (v e)) := bracket_val (w i) i _ (h.low i)
    have hi {w} {e} (h : Shows w (v e)) := bracket_val (w (i + 768)) i _ (h.high i)
    fin_cases p
    · rw [if_pos rfl, hi b, bracket_val (x i + y i) i (_root_.Ogive.half 768 false (v 0) + _root_.Ogive.half 768 false (v 2))
        (by rw [Pi.add_apply, Nat.cast_add]; exact congrArg₂ _ (a.low i) (b.low i))]
      exact subMod_val (m := (model ρ).m) _ _
    · rw [if_neg (by decide), if_pos rfl, lo a, bracket_val (y (i + 768) + x (i + 768)) i
        (_root_.Ogive.half 768 true (v 0) + _root_.Ogive.half 768 true (v 1))
        (by rw [Pi.add_apply, Nat.cast_add]; exact congrArg₂ _ (b.high i) (a.high i))]
      exact subMod_val (m := (model ρ).m) _ _
    · rw [if_neg (by decide), if_neg (by decide), lo b, hi a]
      exact (ZMod.val_add (n := (model ρ).m) _ _).symm
  | pairs s =>
    obtain _ | ⟨a, _ | _⟩ := h
    rename_i x
    rw [if_pos (by cases s <;> simp [formOf])]
    show ρ.bracket (x (i + 768 * (p.val % 2))) = _
    rw [(by decide : ∀ p : Fin 4, Ogive.Pairs.groupOf p = ![0, 0, 1, 1] p)] at a
    rw [(by decide : ∀ p : Fin 4, p.val % 2 = ![0, 1, 0, 1] p) p]
    fin_cases p
    · exact bracket_val (x i) i _ (a.low i)
    · exact bracket_val (x (i + 768)) i _ (a.high i)
    · exact bracket_val (x i) i _ (a.low i)
    · exact bracket_val (x (i + 768)) i _ (a.high i)
theorem plus_vals {m n : ℕ} [NeZero m] (x y : Fin n → ZMod m) : plus m (vals x) (vals y) = vals (x + y) := by
  refine List.ext_getElem (by simp [plus, vals]) fun i a b => ?_
  simp [plus, vals, ZMod.val_add]
end Refine.Ogive.Play.Committing
