import Cost.Proof.Control.Count
/-! # Control: sizes and paths are what the class says

A key's path has at most 2 size turns, a string of bytes has its bits, and a cost bounds some path when each call has a
reply that fits ρ. A reduction pays for its input, and its four codes are among the short ones. -/
noncomputable section
namespace Cost
open Classical Common Val
open Data (code)
variable {I Q α β I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] (E : Library)

theorem Val.length_path : ∀ v : Val, v.path.length ≤ 2 * v.size
  | .num n => by
    have : (n.bits.flatMap fun b => [true, b]).length = 2 * n.size := by
      rw [← Nat.size_eq_bits_len]; induction n.bits with
      | nil => rfl
      | cons b l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, ih, List.length_nil]; omega
    simp only [path, size, List.length_cons, List.length_append, this, List.length_nil]; omega
  | .pair a b => by
    have := length_path a; have := length_path b
    simp only [path, size, List.length_cons, List.length_append]; omega
/-- Ends is not empty when each call has a reply that fits ρ. -/
theorem Ends.some {ρ : ℕ} (hρ : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) {P : β → ℕ → Prop} (m : Run β) {j : ℕ}
    (h : Ends R' E ρ P m j) : ∃ a k, j ≤ k ∧ P a k := by
  induction m generalizing j with
  | ret a => exact ⟨a, j, le_rfl, h⟩
  | draw l k ih => obtain ⟨b, hb⟩ := l.support_nonempty; exact ih b (h b hb)
  | ask x k ih =>
    rcases x with x | z
    · obtain ⟨⟨y, hy⟩, h⟩ := h; obtain ⟨r, hr⟩ := hρ y
      exact (ih _ (h y hy r hr)).imp fun _ => Exists.imp fun _ p => ⟨le_of_add_le_left p.1, p.2⟩
    · obtain ⟨r, hr⟩ := (E.law z.1 z.2).support_nonempty
      exact (ih r (h r hr)).imp fun _ => Exists.imp fun _ p => ⟨le_of_add_le_left p.1, p.2⟩
/-- A call that is no code breaks each cost. -/
theorem junk_call_refused {ρ n u : ℕ} {v : Val} (hv : ¬ Codes Q' v) (P : Val → ℕ → Prop) : ¬ Pays R' E ρ .ask v u n P :=
  fun h => hv h.1
variable [Data I] [Nonempty I] [Data Q] [∀ x, Nonempty (R x)] [∀ x, Data (R x)] [Data α] [Data I'] [Data α']
theorem input_is_paid (M : Reduction) (o : Q → Bool) (A : I → Prog Q R α) (ι ρ b T : ℕ) (ok : Val → Prop)
    (h : M.Costs I' α' R' E o ρ b A ι T ok) (i : I') (hi : (code i).size ≤ ι)
    (hρ : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) : (code i).size ≤ T := by
  obtain ⟨r, k, hk, hr, -⟩ := Ends.some E hρ _ (h i hi)
  omega
/-- At most 2^(20 s) reductions have s bits of text or less. -/
theorem card_reductions (s : ℕ) : Nat.card {M : Reduction // M.size ≤ s} ≤ 2 ^ (20 * s) := by
  let C := {c : Code // c.size ≤ s}
  let f (M : {M : Reduction // M.size ≤ s}) : C × C × C × C := have h := M.2
    (⟨M.1.first, by unfold Reduction.size at h; omega⟩, ⟨M.1.ans, by unfold Reduction.size at h; omega⟩,
      ⟨M.1.host, by unfold Reduction.size at h; omega⟩, ⟨M.1.last, by unfold Reduction.size at h; omega⟩)
  have inj : Function.Injective f := fun ⟨⟨_, _, _, _⟩, _⟩ ⟨⟨_, _, _, _⟩, _⟩ e => by
    simp only [f, C, Prod.mk.injEq, Subtype.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl
  refine (Nat.card_le_card_of_injective f inj).trans ?_
  have := card_short s
  simp only [Nat.card_prod]
  calc _ ≤ 2 ^ (5 * s) * (2 ^ (5 * s) * (2 ^ (5 * s) * 2 ^ (5 * s))) := by gcongr
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
/-- A string of n bytes has a code of 8 n + 2 bits, so an answer of the hash has 2,050. -/
theorem bytes_size (y : Bytes) : (code y).size = 8 * y.length + 2 := by
  have lt := Nat.ofDigits_lt_base_pow_length (b := 256) (l := y.map Fin.val) (by decide) fun d hd => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hd; exact b.isLt
  have e : (256 : ℕ) ^ y.length = 2 ^ (8 * y.length) := by rw [pow_mul]; rfl
  show Nat.size _ + 1 = _
  rw [Nat.ofDigits_append, Nat.ofDigits_singleton, mul_one, List.length_map] at *
  generalize Nat.ofDigits 256 (y.map Fin.val) = x at *
  have a := Nat.size_le.2 (show x + 256 ^ y.length < 2 ^ (8 * y.length + 1) by rw [pow_succ, ← e]; omega)
  have b := Nat.lt_size.2 (show 2 ^ (8 * y.length) ≤ x + 256 ^ y.length by rw [← e]; omega)
  omega
theorem out_size (y : Out) : (code y).size = 2050 := (bytes_size (List.ofFn y)).trans (by rw [List.length_ofFn])
end Cost
