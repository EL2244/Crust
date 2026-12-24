import Cost.Proof.Judge
import Common.Hardness
/-! # Control: codes are one to one

Each instance of Data keeps values apart when the codes of the parts do, so decode gives back the coded value. -/
noncomputable section
namespace Cost
open Classical Common Val Function
open Data (code)
variable {α β Q Q' : Type} {n : ℕ}

class Faithful (α : Type) [Data α] : Prop where inj : Injective (code : α → Val)
theorem code_inj [Data α] [Faithful α] {a b : α} (e : code a = code b) : a = b := Faithful.inj e
theorem decode_faithful [Data α] [Nonempty α] [Faithful α] (a : α) : decode (code a) = a :=
  leftInverse_invFun Faithful.inj a
instance (priority := low) Inj.ofFaithful [Data α] [h : Faithful α] : Inj α := ⟨h.inj⟩
instance : Faithful ℕ := ⟨fun _ _ e => num.inj e⟩
instance : Faithful Unit := ⟨fun _ _ _ => rfl⟩
instance : Faithful Bool := ⟨fun a b e => by have := num.inj e; revert this; cases a <;> cases b <;> simp⟩
instance : Faithful Prop := ⟨fun a b e => by
  have := num.inj e; by_cases ha : a <;> by_cases hb : b <;> simp_all⟩
instance : Faithful ℤ := ⟨fun a b e => by
  have h := pair.inj e; have h1 := num.inj h.1; have h2 := num.inj h.2
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp only [ha, hb, if_true, if_false] at h1 <;> omega⟩
instance : Faithful (Fin n) := ⟨fun _ _ e => Fin.ext (num.inj e)⟩
instance [NeZero n] : Faithful (ZMod n) := ⟨fun _ _ e => ZMod.val_injective n (num.inj e)⟩
variable [Data α] [Data β] [Faithful α] [Faithful β]
instance : Faithful (α × β) := ⟨fun _ _ e => Prod.ext (code_inj (pair.inj e).1) (code_inj (pair.inj e).2)⟩
instance : Faithful (α ⊕ β) := ⟨by
  rintro (a | a) (b | b) e <;> have h := pair.inj e
  exacts [congrArg _ (code_inj h.2), absurd (num.inj h.1) (by decide), absurd (num.inj h.1) (by decide),
    congrArg _ (code_inj h.2)]⟩
instance : Faithful (Option α) := ⟨by
  rintro (_ | a) (_ | b) e
  exacts [rfl, Val.noConfusion e, Val.noConfusion e, congrArg _ (code_inj (pair.inj e).2)]⟩
instance : Faithful (Except α β) := ⟨by
  rintro (a | a) (b | b) e <;> have h := pair.inj e
  exacts [congrArg _ (code_inj h.2), absurd (num.inj h.1) (by decide), absurd (num.inj h.1) (by decide),
    congrArg _ (code_inj h.2)]⟩
instance : Faithful (List α) := ⟨fun l l' e => by
  induction l generalizing l' with
  | nil => cases l' with | nil => rfl | cons b l' => exact Val.noConfusion e
  | cons a l ih => cases l' with
    | nil => exact Val.noConfusion e
    | cons b l' => rw [code_inj (pair.inj e).1, ih l' (pair.inj e).2]⟩
instance : Faithful (Fin n → α) := ⟨fun _ _ e => List.ofFn_injective (code_inj (α := List α) e)⟩
instance : Faithful Bytes := ⟨fun y y' e => by
  have back (z : Bytes) : Nat.digits 256 (Nat.ofDigits 256 (z.map Fin.val ++ [1])) = z.map Fin.val ++ [1] :=
    Nat.digits_ofDigits 256 (by decide) _ (fun l hl => by
      rcases List.mem_append.1 hl with h | h
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h; exact b.isLt
      · simp at h; omega) fun _ => by simp
  have := (back y).symm.trans ((congrArg _ (num.inj e)).trans (back y'))
  exact List.map_injective_iff.2 Fin.val_injective (List.append_cancel_right this)⟩
instance : Faithful (Fin n → Fin 256) := ⟨fun _ _ e => List.ofFn_injective (code_inj (α := Bytes) e)⟩
instance {V : Q → Type} {V' : Q' → Type} [∀ x, Data (V x)] [∀ x, Data (V' x)] [∀ x, Faithful (V x)]
    [∀ x, Faithful (V' x)] : ∀ x, Faithful (Two V V' x)
  | .inl x => inferInstanceAs (Faithful (V x)) | .inr x => inferInstanceAs (Faithful (V' x))
/-- The instances and outputs of the lattice problems have one-to-one codes. -/
theorem problems_faithful : Injective (code : Mat × Vec 6 Fq → Val) ∧ Injective (code : Vec 5 Fq × Vec 6 Fq → Val) ∧
    Injective (code : Bytes × Vec 6 (ZMod 16) × Vec 5 Fq → Val) ∧ Injective (code : Out → Val) ∧
    ∀ N, Injective (code : Mat × Vec 6 Fq × (Fin N → Hint) → Val) :=
  ⟨Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj, fun _ => Faithful.inj⟩
/-- The code of an instance of MLWE lists the values of A and of b, and holds nothing else. -/
theorem mlwe_code (A : Mat) (b : Vec 6 Fq) : code (A, b) = pair
    (code (List.ofFn fun i => List.ofFn fun j => List.ofFn fun k => (A i j k).val)) (code (List.ofFn fun i => (b i).val)) := by
  have list {γ δ : Type} [Data γ] [Data δ] {m : ℕ} (f : Fin m → γ) (g : Fin m → δ) (h : ∀ i, code (f i) = code (g i)) :
      code (List.ofFn f) = code (List.ofFn g) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ]
      exact congrArg₂ pair (h 0) (ih _ _ fun i => h i.succ)
  exact congrArg₂ pair (list _ _ fun i => list _ _ fun j => list _ _ fun k => rfl) (list _ _ fun _ => rfl)
end Cost
