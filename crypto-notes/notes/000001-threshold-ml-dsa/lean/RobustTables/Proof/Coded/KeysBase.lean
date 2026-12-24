import RobustTables.Statement.Coded.Codes
import Cost.Proof.Control.Data
import Cost.Proof.Table

/-! # Codes are one to one: numbers, vectors, sets, forms, views and labels -/
noncomputable section
namespace RobustTables.Coded
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open Cost (Data Val Faithful code_inj)
open Cost.Data (code)
open RobustTools (Mask)
variable {p : Profile}

theorem number_inj : Injective number := fun a b e => by
  have back (v : Val) : Nat.digits 2 (number v) = v.path.map Bool.toNat ++ [1] :=
    Nat.digits_ofDigits 2 (by decide) _ (fun l hl => by
      rcases List.mem_append.1 hl with h | h
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h; exact b.toNat_lt
      · simp at h; omega) fun _ => by simp
  have h := List.append_cancel_right ((back a).symm.trans ((congrArg _ e).trans (back b)))
  have h' : a.path = b.path := List.map_injective_iff.2 (fun x y h => by cases x <;> cases y <;> simp_all) h
  exact (Cost.path_inj (l := []) (l' := []) (by rw [h'])).1
theorem length_path (v : Val) : v.path.length ≤ 2 * v.size := by
  induction v with
  | num n =>
    have (l : List Bool) : (l.flatMap fun b => [true, b]).length = 2 * l.length := by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
    simp only [Val.path, Val.size, List.length_cons, List.length_append, this, Nat.size_eq_bits_len, List.length_nil]; omega
  | pair a b ih ih' => simp only [Val.path, Val.size, List.length_cons, List.length_append]; omega
theorem size_number (v : Val) : (number v).size ≤ 2 * v.size + 1 := by
  refine Nat.size_le.2 ((Nat.ofDigits_lt_base_pow_length (by decide) fun l hl => ?_).trans_le (Nat.pow_le_pow_right (by decide) ?_))
  · rcases List.mem_append.1 hl with h | h
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h; exact b.toNat_lt
    · simp at h; omega
  · simpa using length_path v
theorem rank_inj {W : Type} [Data W] [Faithful W] : Injective (rank (W := W)) := fun _ _ e => code_inj (number_inj e)

section General
variable {α ι W K : Type}
scoped instance (priority := low) vecFaithful [Fintype ι] [Data α] [Faithful α] : @Faithful (ι → α) ⟨fun g => code (univ.toList.map g)⟩ :=
  @Faithful.mk _ ⟨fun g => code (univ.toList.map g)⟩ fun f g e => funext fun i =>
    List.map_inj_left.1 (code_inj (α := List α) e) i (by simp)
scoped instance [LinearOrder α] [Data α] [Faithful α] : Faithful (Finset α) := ⟨fun s t e => by
  have := code_inj (α := List α) e
  rw [← Finset.sort_toFinset s (· ≤ ·), this, Finset.sort_toFinset]⟩
scoped instance {n : ℕ} : Faithful (Sym2 (Fin n)) := ⟨fun s t e => Sym2.ext fun j => by
  have := code_inj (α := Finset (Fin n)) e
  simpa using congrArg (j ∈ ·) this⟩
scoped instance {β : Ring → Type} [∀ c, Data (β c)] [∀ c, Faithful (β c)] : Faithful ((c : Ring) → β c) := ⟨fun f g e => by
  have := code_inj (α := β .key × β .wide × β .lane × β .word) e
  simp only [Prod.mk.injEq] at this
  funext c; cases c <;> simp [this]⟩
scoped instance : Faithful Mask := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
variable [Data W] [Data K] [Faithful W] [Faithful K]
scoped instance : Faithful (Lin W K) := ⟨fun a b e => by cases a; cases b; cases code_inj (α := K × List (K × W)) e; rfl⟩
scoped instance : Faithful (Row W K) := ⟨fun a b e => by cases a; cases b; cases code_inj (α := List (Lin W K × Lin W K) × Lin W K) e; rfl⟩
scoped instance : Faithful (Sheet W K) := ⟨fun a b e => by cases a; cases b; cases code_inj (α := List (Row W K) × ℕ × List (Row (W ⊕ ℕ) K) × List ℕ) e; rfl⟩
scoped instance : Faithful (Rule W) := ⟨fun a => by
  induction a with
  | num n => intro b e; cases b <;> first | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)
  | cell y => intro b e; cases b <;> first | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)
  | _ x y ih ih' =>
    intro b e
    cases b <;> first
      | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done)
      | (have h := Val.pair.inj (Val.pair.inj e).2; rw [ih h.1, ih' h.2])⟩
end General

scoped instance : Faithful Item := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance : Faithful Position := ⟨fun a b e => by cases a; cases b; cases code_inj (α := ℕ × Moulin.Digits × ℕ) e; rfl⟩
scoped instance : Faithful (Listing p) := ⟨fun a b e => by cases a; cases b; cases code_inj (α := Finset p.Party × Bytes × ℕ × List Position) e; rfl⟩
scoped instance : Faithful (View p) := ⟨fun a b e => by cases a; cases b; cases code_inj (α := Listing p × Toss × List (List Fp × ℕ)) e; rfl⟩
scoped instance : Faithful (Label p) := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
/-- Calls other than the ideal Commit. -/
theorem call_inj {a b : Call p} (ha : ∀ n s, a ≠ .commit n s) (e : code a = code b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl (ha _ _) | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)

end RobustTables.Coded
