import Proof.Frodo.Contracts
import Spec.ArmStatements
import Witness.Determined

/-!
# What the postconditions of the aarch64 statements leave open

Two memories that have the postcondition of a call agree in the regions that it writes, but for the
bytes of `free`. These are the stack frame, the bytes of the table that hold neither operand nor
term, and the bytes between the end of a squeezed row and the start of the next.
-/

namespace FrodoAsm.Witness.ArmDetermined

open FrodoAsm.Arm Spec.Arm Frodo

abbrev Bytes := List (BitVec 8)

def leaves {c mc pc sp ra args ws pre post} (_ : call_correct c mc pc sp ra args ws pre post)
    (free : BitVec 64 → Prop) : Prop :=
  ∀ m0 z m z' m', pre m0 → post z m → post z' m' → ∀ r ∈ ws, ∀ i, i < r.2 →
    ¬free (r.1 + BitVec.ofNat 64 i) → m (r.1 + BitVec.ofNat 64 i) = m' (r.1 + BitVec.ofNat 64 i)

/-- The `k` bytes below the stack pointer. -/
def stack (sp : BitVec 64) (k : Nat) (a : BitVec 64) : Prop :=
  ∃ o, o < k ∧ a = sp - BitVec.ofNat 64 k + BitVec.ofNat 64 o

/-- The bytes of the table that the contracts speak of. -/
def used (layout : Layout) (n o : Nat) : Prop :=
  match layout with
  | .Mla => o < 32 * n
  | .Dot => o < 32 * n ∧ o % 128 < 96 ∨ 32 * n + 240 ≤ o

/-- The other bytes of the table at `table`. -/
def spare (layout : Layout) (table : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  ∃ o, o < 32 * n + 256 ∧ ¬used layout n o ∧ a = table + BitVec.ofNat 64 o

/-- The bytes of `L` rows at `out` after the blocks of each. -/
def gaps (out : BitVec 64) (L stride blocks : Nat) (a : BitVec 64) : Prop :=
  ∃ o, o < L * stride ∧ 168 * blocks ≤ o % stride ∧ a = out + BitVec.ofNat 64 o

/-! ## Lemmas -/

local macro "each_region" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  repeat' apply And.intro))

variable {x y g k : Bytes} {a : BitVec 64} {m m' : Memory} {len n o : Nat}

theorem nth_of_word (h : word x (o / 2) = word y (o / 2)) : nth o x = nth o y := by
  have := (nth (2 * (o / 2)) x).isLt
  have := (nth (2 * (o / 2)) y).isLt
  apply BitVec.eq_of_toNat_eq
  unfold word at h
  rcases (by omega : o = 2 * (o / 2) ∨ o = 2 * (o / 2) + 1) with e | e <;> rw [e] <;> omega

theorem byte (ho : o < len) (h : nth o (load_list a len m) = nth o (load_list a len m')) :
    m (a + BitVec.ofNat 64 o) = m' (a + BitVec.ofNat 64 o) := by
  rwa [nth_load_list a m ho, nth_load_list a m' ho] at h

theorem byte_of_lanes (ho : o < 8 * len) (h : memory_words a len m = memory_words a len m') :
    m (a + BitVec.ofNat 64 o) = m' (a + BitVec.ofNat 64 o) := by
  have e := congrArg (fun l => (nth (o / 8) l).toNat) h
  simp only [nth_memory_words a _ (show o / 8 < len by omega)] at e
  have lt (m : Memory) := Nat.mod_eq_of_lt (load_nat_lt (a + BitVec.ofNat 64 (8 * (o / 8))) 8 m)
  replace e := (lt m).symm.trans (e.trans (lt m'))
  have b (m : Memory) := byte_digit_load_nat (a + BitVec.ofNat 64 (8 * (o / 8))) 8 m (o % 8) (by omega)
  rw [← Nat.div_add_mod o 8, ← add_ofNat_add_ofNat, ← b m, ← b m', e]

theorem part {i l : Nat} (h : subrange x i (i + l) = subrange y i (i + l)) (h1 : i ≤ o)
    (h2 : o < i + l) : nth o x = nth o y := by
  have e := congrArg (nth (o - i)) h
  rwa [nth_subrange _ (by omega), nth_subrange _ (by omega), Nat.add_sub_cancel' h1] at e

/-- Two tables for one operand and one key schedule agree at every byte that is used. -/
theorem table_unique {layout : Layout} {c : Bool} (hn : valid_n n) (ho : o < 32 * n + 256)
    (hu : used layout n o) (h : holds_operand layout x g n) (ht : holds_terms layout x k c n)
    (h' : holds_operand layout y g n) (ht' : holds_terms layout y k c n) : nth o x = nth o y := by
  have h4 : n % 4 = 0 := by rcases hn with rfl | rfl | rfl <;> rfl
  have term (i : Nat) (hi : i < n) := part (o := o) ((ht i hi).trans (ht' i hi).symm)
  cases layout <;> simp only [used, term_at] at hu term
  · by_cases hlo : o % 32 < 16
    · exact term (o / 32) (by omega) (by omega) (by omega)
    · have e := (h (o % 32 / 2 - 8) (o / 32) (by omega) (by omega)).trans
        (h' _ _ (by omega) (by omega)).symm
      exact nth_of_word (by rwa [show 16 * (o / 32) + 8 + (o % 32 / 2 - 8) = o / 2 by omega] at e)
  · by_cases hend : 32 * n + 240 ≤ o
    · have e := (h.2 (o / 2 - (16 * n + 120)) (by omega)).trans (h'.2 _ (by omega)).symm
      exact nth_of_word (by rwa [Nat.add_sub_cancel' (by omega)] at e)
    by_cases hlo : o % 128 < 64
    · exact term (4 * (o / 128) + o % 128 / 16) (by omega) (by omega) (by omega)
    · have e := (h.1 (o % 128 / 4 - 16) (4 * (o / 128) + o % 4) (by omega) (by omega)).trans
        (h'.1 _ _ (by omega) (by omega)).symm
      rw [show 128 * ((4 * (o / 128) + o % 4) / 4) + 64 + 4 * (o % 128 / 4 - 16) +
        (4 * (o / 128) + o % 4) % 4 = o by omega] at e
      exact BitVec.eq_of_toNat_eq (Int.natCast_inj.1 e)

theorem used_of {layout} (ho : o < 32 * n + 256) (h : ¬spare layout a n (a + BitVec.ofNat 64 o)) :
    used layout n o :=
  Classical.byContradiction fun hu => h ⟨o, ho, hu, rfl⟩

theorem states_unique {p : Nat} {m0 : Memory} (ho : o < 200 * p)
    (h : permuted (memory_words a (25 * p) m0) (memory_words a (25 * p) m))
    (h' : permuted (memory_words a (25 * p) m0) (memory_words a (25 * p) m')) :
    m (a + BitVec.ofNat 64 o) = m' (a + BitVec.ofNat 64 o) :=
  byte_of_lanes (by omega) (permuted_unique h h' (by rw [memory_words_length]; omega))

/-! ## The statements -/

variable {mc X T S K A B : Bytes} {W : List (BitVec 64)} {layout : Layout} {c : Bool}
  {pc sp ra out s rows table rk st rc : BitVec 64} {first p count stride blocks L f : Nat}

theorem sample_leaves (h : sample_correct mc) : ∀ c sep,
    leaves (h a table len X T pc sp ra c sep) fun _ => False := by
  rintro c - _ _ _ _ _ ⟨rfl, -⟩ hp hp'
  each_region
  exact fun i hi _ => byte hi (nth_of_word (samples_unique hp hp' _
    (by rw [bytes_eq_load, length_load_list]; omega)).2)

theorem prep_leaves (h : prep_correct mc layout) : ∀ hn sep,
    leaves (h table s rk n c S K pc sp ra hn sep) (spare layout table n) := by
  rintro hn - _ _ _ _ _ - hp hp'
  each_region
  exact fun i hi h => byte hi (table_unique hn hi (used_of hi h) hp.1 hp.2 hp'.1 hp'.2)

theorem as_tile_leaves (h : as_tile_correct mc layout count) : ∀ c sep,
    leaves (h out table rk st rc n first p S K W pc sp ra c sep) (stack sp 464) := by
  rintro - - _ _ _ _ _ ⟨-, rfl, -⟩ hp hp'
  each_region
  · exact fun i hi _ => byte hi (nth_of_word (is_as_unique hp.1 hp'.1 _ (by omega)))
  · exact fun i hi _ => states_unique hi hp.2 hp'.2
  · exact fun i hi h => absurd ⟨i, hi, rfl⟩ h

theorem sa_tile_leaves (h : sa_tile_correct mc layout) : ∀ c sep,
    leaves (h out table rk st rc n first p S K W pc sp ra c sep)
      fun a => stack sp 464 a ∨ layout = .Dot ∧ spare .Dot table n a := by
  rintro c - _ _ _ _ _ ⟨-, rfl, -⟩ hp hp'
  have tile (i) (hi : i < 128) :=
    byte hi (nth_of_word (is_sa_tile_unique hp.2.2.1 hp'.2.2.1 _ (by omega)))
  have states (i) (hi : i < 200 * p) := states_unique hi hp.2.2.2 hp'.2.2.2
  cases layout <;> simp only [sa_tile_writes] <;> each_region
  · exact fun i hi _ => tile i hi
  · exact fun i hi _ => states i hi
  · exact fun i hi h => absurd (.inl ⟨i, hi, rfl⟩) h
  · exact fun i hi _ => tile i hi
  · exact fun i hi h => byte hi (table_unique c.1 hi (used_of hi fun s => h (.inr ⟨trivial, s⟩))
      hp.1 hp.2.1 hp'.1 hp'.2.1)
  · exact fun i hi _ => states i hi
  · exact fun i hi h => absurd (.inl ⟨i, hi, rfl⟩) h

theorem rows_as_leaves (h : rows_as_correct mc layout f) : ∀ c sep,
    leaves (h out rows table stride n A S pc sp ra c sep) (stack sp f) := by
  rintro - - _ _ _ _ _ - hp hp'
  refine List.forall_mem_cons.2 ⟨fun i hi _ => ?_, fun r hr i hi h => ?_⟩
  · exact byte hi (nth_of_word (is_as_unique hp hp' _ (by dsimp only at hi; omega)))
  · unfold frame at hr
    split at hr
    · cases hr
    · cases List.mem_singleton.1 hr
      exact absurd ⟨i, hi, rfl⟩ h

theorem rows_sa_leaves (h : rows_sa_correct mc layout) : ∀ c sep,
    leaves (h out rows table stride first n count B A S pc sp ra c sep) fun _ => False := by
  rintro c - _ _ _ _ _ - hp hp'
  each_region
  exact fun i hi _ => byte hi (nth_of_word (adds_rows_unique c.1 hp hp' _ (by omega)))

theorem squeeze_leaves (h : squeeze_correct mc L f) : ∀ c sep,
    leaves (h out st rc stride blocks W pc sp ra c sep)
      fun a => stack sp f a ∨ gaps out L stride blocks a := by
  rintro - - _ _ _ _ _ - hp hp'
  each_region
  · intro i hi h
    have hlt : i % stride < 168 * blocks := Nat.lt_of_not_le fun hle => h (.inr ⟨i, hi, hle, rfl⟩)
    have hr : i / stride < L := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hi)
    have e := Nat.div_add_mod' i stride
    exact byte hi (part ((hp _ hr).trans (hp' _ hr).symm) (by omega) (by omega))
  · exact fun i hi h => absurd (.inl ⟨i, hi, rfl⟩) h

theorem keccak_leaves (h : keccak_correct mc f) : ∀ sep,
    leaves (h a rc W pc sp ra sep) (stack sp f) := by
  rintro - _ _ _ _ _ - hp hp'
  each_region
  · exact fun i hi _ => byte_of_lanes (len := 25) hi (hp.trans hp'.symm)
  · exact fun i hi h => absurd ⟨i, hi, rfl⟩ h

end FrodoAsm.Witness.ArmDetermined
