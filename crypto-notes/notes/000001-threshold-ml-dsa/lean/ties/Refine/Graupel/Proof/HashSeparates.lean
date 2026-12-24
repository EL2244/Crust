import Refine.Graupel.Statement.Hash
import Refine.Graupel.Proof.Lists
import Refine.Graupel.Proof.Wire
import Refine.Graupel.Proof.Session
import Mathlib.Data.Nat.Digits.Lemmas
import Fips204.Proof.Keccak
/-! # Distinct inputs give distinct strings -/
noncomputable section
namespace Refine.Graupel.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Finset
open Fips204.Keccak hiding State

theorem leftEncode_eq (x : ℕ) : leftEncode x = .ofNat 256 (max (Nat.digits 256 x).length 1) ::
    ((if x = 0 then [0] else (Nat.digits 256 x).reverse).map (.ofNat 256)) := by
  (rewrite [Fips204.Keccak.leftEncode_fun]; beta_reduce)
  split
  · rename_i h; subst h; simp
  · rename_i h
    have : (Nat.digits 256 x).length ≠ 0 := by simpa [Nat.digits_eq_nil_iff_eq_zero] using h
    simp [max_eq_left (Nat.one_le_iff_ne_zero.2 this)]
theorem tail_length (x : ℕ) : (if x = 0 then [0] else (Nat.digits 256 x).reverse).length = max (Nat.digits 256 x).length 1 := by
  split
  · rename_i h; subst h; simp
  · rename_i h
    have : (Nat.digits 256 x).length ≠ 0 := by simpa [Nat.digits_eq_nil_iff_eq_zero] using h
    simp [max_eq_left (Nat.one_le_iff_ne_zero.2 this)]
theorem tail_value (x : ℕ) : Nat.ofDigits 256 (((if x = 0 then [0] else (Nat.digits 256 x).reverse).map
    (Fin.ofNat 256)).map Fin.val).reverse = x := by
  split
  · rename_i h; subst h; simp
  · rw [List.map_map, ← List.map_reverse, List.reverse_reverse, List.map_congr_left (g := id), List.map_id, Nat.ofDigits_digits]
    intro d hd
    exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by norm_num) hd)
theorem leftEncode_prefix {x y : ℕ} {u v : Bytes} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : leftEncode x ++ u = leftEncode y ++ v) : x = y ∧ u = v := by
  have lx : (Nat.digits 256 x).length ≤ 8 := (Nat.digits_length_le_iff (by norm_num) _).2 (by simpa using hx)
  have ly : (Nat.digits 256 y).length ≤ 8 := (Nat.digits_length_le_iff (by norm_num) _).2 (by simpa using hy)
  rw [leftEncode_eq, leftEncode_eq, List.cons_append, List.cons_append, List.cons.injEq] at h
  have e : max (Nat.digits 256 x).length 1 = max (Nat.digits 256 y).length 1 := by
    have := congrArg Fin.val h.1
    simp only [Fin.ofNat, Nat.mod_eq_of_lt (show max (Nat.digits 256 x).length 1 < 256 by omega),
      Nat.mod_eq_of_lt (show max (Nat.digits 256 y).length 1 < 256 by omega)] at this
    exact this
  obtain ⟨a, b⟩ := List.append_inj h.2 (by rw [List.length_map, List.length_map, tail_length, tail_length, e])
  exact ⟨by rw [← tail_value x, a, tail_value], b⟩
theorem encodeString_prefix {a b u v : Bytes} (ha : a.length < 2 ^ 61) (hb : b.length < 2 ^ 61)
    (h : Fips204.Keccak.encodeString a ++ u = Fips204.Keccak.encodeString b ++ v) : a = b ∧ u = v := by
  simp only [Fips204.Keccak.encodeString, List.append_assoc] at h
  obtain ⟨e, h⟩ := leftEncode_prefix (by omega) (by omega) h
  exact List.append_inj h (by omega)
theorem flat_inj : ∀ {l l' : List Bytes}, (∀ a ∈ l, a.length < 2 ^ 61) → (∀ a ∈ l', a.length < 2 ^ 61) →
    l.flatMap Fips204.Keccak.encodeString = l'.flatMap Fips204.Keccak.encodeString → l = l'
  | [], [], _, _, _ => rfl
  | [], a :: l, _, _, h => by simp [Fips204.Keccak.encodeString, leftEncode] at h
  | a :: l, [], _, _, h => by simp [Fips204.Keccak.encodeString, leftEncode] at h
  | a :: l, b :: l', h1, h2, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨e, h⟩ := encodeString_prefix (h1 a (by simp)) (h2 b (by simp)) h
    rw [e, flat_inj (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h]

/-! ## Lengths -/
theorem vals_len {n m : ℕ} (v : Fin n → ZMod m) : (vals v).length = n := List.length_ofFn
theorem card_le' {n : ℕ} (S : Finset (Fin n)) : #S ≤ n := by simpa using S.card_le_univ
theorem entries_le {β : Type} {n : ℕ} (L : Fin n → Option β) : (entries L).length ≤ n := by
  rw [entries_length (on_support L)]; exact card_le' _
theorem row_entries_le {n m : ℕ} (L : Fin n → Option (Fin m → Fin 256)) : (row (entries L)).length ≤ m * n := by
  rw [row_length]; exact Nat.mul_le_mul_left _ (entries_le L)
theorem numbers_le (S : Finset Party) : (numbers S).length ≤ 128 := by rw [numbers_length]; exact card_le' S
theorem attemptBytes_le (I : Finset Attempt) : (attemptBytes I).length ≤ 56 := by rw [attemptBytes_length]; exact card_le' I
theorem taskBytes_le (h : Digest) (t : Task) : (taskBytes h t).length ≤ 193 := by
  have := numbers_le t.signers; simp [taskBytes]; omega
theorem flatMap_length {α β : Type} (f : α → List β) (k : ℕ) : ∀ l : List α, (∀ a ∈ l, (f a).length = k) →
    (l.flatMap f).length = k * l.length
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a (by simp), flatMap_length f k l fun x hx => h x (by simp [hx]),
      List.length_cons]; ring
theorem pack5 (x : ℕ) : (pack P4 [x]).length = 5 := by rw [pack_length, List.length_singleton]; decide
theorem valuesBytes_length (v : ByAttempt (Fin P4)) : (valuesBytes v).length = 5 * (entries v).length :=
  flatMap_length _ 5 _ fun _ _ => pack5 _
theorem limbs_length (x : RQ) :
    ((List.finRange 6).flatMap fun i => (vals (coefficients x)).map (· % primes i)).length = 15360 * 6 := by
  rw [flatMap_length _ 15360 _ fun _ _ => by rw [List.length_map, vals_len], List.length_finRange]
theorem ringBytes_length (x : RQ) : (ringBytes x).length = 322560 := by
  rw [ringBytes, pack_length, limbs_length]; decide

/-! ## Each encoding is injective -/
theorem flatMap_inj {α β : Type} (f g : α → List β) : ∀ l : List α, (∀ a ∈ l, (f a).length = (g a).length) →
    l.flatMap f = l.flatMap g → ∀ a ∈ l, f a = g a
  | [], _, _ => by simp
  | a :: l, h, e => by
    obtain ⟨e1, e2⟩ := List.append_inj e (h a (by simp))
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [e1, flatMap_inj f g l (fun x hx => h x (by simp [hx])) e2 b hb]
theorem flatMap_inj' {α β : Type} (f : α → List β) (k : ℕ) (hk : 0 < k) (hl : ∀ a, (f a).length = k)
    (hf : Function.Injective f) : ∀ {l l' : List α}, l.flatMap f = l'.flatMap f → l = l'
  | [], [], _ => rfl
  | [], a :: l, e => by have := congrArg List.length e; simp [hl] at this; omega
  | a :: l, [], e => by have := congrArg List.length e; simp [hl] at this; omega
  | a :: l, b :: l', e => by
    obtain ⟨e1, e2⟩ := List.append_inj e (by rw [hl, hl])
    rw [hf e1, flatMap_inj' f k hk hl hf e2]
theorem vals_inj {n m : ℕ} [NeZero m] {u v : Fin n → ZMod m} (h : vals u = vals v) : u = v :=
  funext fun i => ZMod.val_injective m (congrFun (List.ofFn_injective h) i)
theorem listed_inj {n m : ℕ} {L L' : Fin n → Option (Fin m → Fin 256)} (hm : 0 < m) (hs : support L = support L')
    (e : row (entries L) = row (entries L')) : L = L' :=
  entries_inj (on_support L) (hs ▸ on_support L') (row_inj hm e)
theorem byParty_inj {m : ℕ} {I : Finset Attempt} {S : Finset Party} {x x' : Attempt → ByParty (Fin m → Fin 256)}
    (h : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a)) (h' : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x' a))
    (e : byParty x = byParty x') : x = x' := by
  funext a j
  cases hx : x a j with
  | none =>
    have := (h a j).not.1 (by simp [hx])
    exact (Option.not_isSome_iff_eq_none.1 ((h' a j).not.2 this)).symm
  | some v =>
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 ((h' a j).2 ((h a j).1 (by simp [hx])))
    rw [hv', List.ofFn_injective ((byParty_piece h hx).symm.trans (e ▸ byParty_piece h' hv'))]
theorem bodies_inj {t t' : Task} {x x' : Bodies} (hn : t.signers.Nonempty) (h : Shaped t x) (h' : Shaped t' x')
    (es : t.signers = t'.signers) (e : bodiesBytes t x = bodiesBytes t' x') : x = x' := by
  have l := congrArg List.length e
  rw [bodiesBytes_length h, bodiesBytes_length h', ← es] at l
  have ee : t.extra = t'.extra := Fin.ext (by have := Nat.eq_of_mul_eq_mul_right (by omega) l; omega)
  obtain rfl : t = t' := by cases t; cases t'; simp_all
  have on {y : Bodies} (hy : Shaped t y) (a) : On (fun j => j ∈ t.signers ∧ a ∈ ({a | t.Has a} : Finset Attempt)) (y a).2 :=
    fun j => by simpa using (hy a).1 j
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [byParty_length (on h), byParty_length (on h')])
  have e3 := flatMap_inj _ _ _ (fun a _ => by simp only [pack_length, vals_len]) e2
  funext a
  refine Prod.ext ?_ (congrFun (byParty_inj (on h) (on h') e1) a)
  by_cases ha : t.Has a
  · refine vals_inj (pack_inj (by simp only [vals_len]) ?_ ?_ (e3 a (by simp [ha]))) <;>
    · intro y hy; simp only [vals, List.mem_ofFn] at hy; obtain ⟨i, rfl⟩ := hy; exact ZMod.val_lt _
  · rw [(h a).2 ha, (h' a).2 ha]
theorem values_inj {v v' : ByAttempt (Fin P4)} (hs : support v = support v') (e : valuesBytes v = valuesBytes v') :
    v = v' :=
  entries_inj (on_support v) (hs ▸ on_support v') (flatMap_inj' _ 5 (by omega) (fun _ => pack5 _) (fun a b h => Fin.ext
    (by simpa using pack_inj (m := P4) (u := [a.val]) (v := [b.val]) rfl (by simp) (by simp) h)) e)
theorem zq_ext {x y : ZQ} (h : ∀ i, x.val % primes i = y.val % primes i) : x = y := by
  apply ZMod.val_injective
  have : x.val ≡ y.val [MOD Q] := by
    have := (Nat.modEq_list_map_prod_iff (l := List.finRange 6) (s := primes) (a := x.val) (b := y.val)
      (by decide +kernel)).2 fun i _ => h i
    rwa [show ((List.finRange 6).map primes).prod = Q by decide +kernel] at this
  exact Nat.ModEq.eq_of_lt_of_lt this (ZMod.val_lt x) (ZMod.val_lt y)
theorem limbs_lt (x : RQ) : ∀ y ∈ (List.finRange 6).flatMap fun i => (vals (coefficients x)).map (· % primes i),
    y < 2 ^ 28 := by
  intro y hy
  simp only [List.mem_flatMap, List.mem_map] at hy
  obtain ⟨i, -, a, -, rfl⟩ := hy
  have : ∀ i, 0 < primes i ∧ primes i < 2 ^ 28 := by decide +kernel
  exact (Nat.mod_lt _ (this i).1).trans (this i).2
theorem ringBytes_inj {x y : RQ} (e : ringBytes x = ringBytes y) : x = y := by
  have e1 := flatMap_inj _ _ _ (fun _ _ => by simp only [List.length_map, vals_len])
    (pack_inj (by rw [limbs_length, limbs_length]) (limbs_lt x) (limbs_lt y) e)
  refine coefficients.injective (funext fun k => zq_ext fun i => ?_)
  have := e1 i (List.mem_finRange i)
  simp only [vals, List.map_ofFn] at this
  exact congrFun (List.ofFn_injective this) k
theorem two_inj {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (e : two a = two b) : a = b := by
  have := congrArg number e
  rwa [two, two, number_le, number_le, Nat.mod_eq_of_lt (b := 256 ^ 2) ha, Nat.mod_eq_of_lt (b := 256 ^ 2) hb] at this
theorem party_inj {i j : Party} (e : party i = party j) : i = j :=
  Fin.ext (by have := two_inj (by omega) (by omega) e; omega)
theorem attempt_inj {a b : Attempt} (e : two a = two b) : a = b := Fin.ext (two_inj (by omega) (by omega) e)

/-! ## The hash -/
variable {E : Evaluator}
/-- The label of the constructor of an input, empty for inputs that are not hashed. -/
def kind : HashInput E → String
  | .sharing .. | .block _ => "" | .task .. => "graupel/task" | .batch .. => "graupel/session" | .blocks .. => "graupel/batch"
  | .bodies .. => "graupel/view-bodies" | .request .. => "graupel/opening-view" | .openers .. => "graupel/view-openers"
  | .values .. => "graupel/view-values" | .ciphertext _ => "graupel/ciphertext"
  | .half _ => "graupel/ciphertext-half" | .lock .. => "graupel/lock-ciphertexts"
theorem short (x : HashInput E) : ∀ y ∈ hashInput x, y.1 = kind x ∧ ∀ a ∈ ascii y.1 :: y.2, a.length < 2 ^ 61 := by
  intro y hy
  cases x with
  | sharing | block => simp [hashInput] at hy
  | task h t => obtain rfl := Option.some.inj hy; have := taskBytes_le h t; simp [kind, ascii]; omega
  | batch tid L c =>
    obtain rfl := Option.some.inj hy
    have := numbers_le (support L); have := row_entries_le L; simp [kind, ascii]; omega
  | blocks sid l => obtain rfl := Option.some.inj hy; simp [kind, ascii]
  | bodies v x =>
    simp only [hashInput] at hy
    split at hy
    · rename_i h
      obtain rfl := Option.some.inj hy
      have := numbers_le h.choose.signers; have := bodiesBytes_length h.choose_spec.2
      have h1 := card_le' h.choose.signers; have h2 := h.choose.extra.2
      have : 7 * (h.choose.extra.val + 1) * (64 * #h.choose.signers + 2688) ≤ 56 * (64 * 128 + 2688) :=
        Nat.mul_le_mul (by omega) (by omega)
      simp [kind, ascii]; omega
    · simp at hy
  | request v I μ =>
    simp only [hashInput] at hy
    split at hy
    · obtain rfl := Option.some.inj hy; have := attemptBytes_le I; simp [kind, ascii]; omega
    · simp at hy
  | openers v x =>
    simp only [hashInput] at hy
    split at hy
    · rename_i h
      obtain rfl := Option.some.inj hy
      have h0 := byParty_length h
      generalize ({a | ∃ j, (x a j).isSome} : Finset Attempt) = I at *
      generalize ({j | ∃ a, (x a j).isSome} : Finset Party) = S at *
      have := numbers_le S; have := attemptBytes_le I
      have : 48 * #I * #S ≤ 48 * 56 * 128 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (card_le' I)) (card_le' S)
      simp [kind, ascii]; omega
    · simp at hy
  | values v x =>
    obtain rfl := Option.some.inj hy
    have := attemptBytes_le (support x); have := valuesBytes_length x; have := entries_le x; simp [kind, ascii]; omega
  | ciphertext ct => obtain rfl := Option.some.inj hy; simp [kind, ascii, ringBytes_length]
  | half c => obtain rfl := Option.some.inj hy; simp [kind, ascii, ringBytes_length]
  | lock v l => obtain rfl := Option.some.inj hy; simp [kind, ascii]

def place' : HashInput E → Fin 11
  | .sharing .. | .block _ => 8 | .task .. => 0 | .batch .. => 1 | .blocks .. => 2 | .bodies .. => 3 | .request .. => 4
  | .openers .. => 5 | .values .. => 6 | .ciphertext _ => 7 | .half _ => 9 | .lock .. => 10
def labels : Fin 11 → String := !["graupel/task", "graupel/session", "graupel/batch", "graupel/view-bodies",
  "graupel/opening-view", "graupel/view-openers", "graupel/view-values", "graupel/ciphertext", "",
  "graupel/ciphertext-half", "graupel/lock-ciphertexts"]
theorem kind_eq (x : HashInput E) : kind x = labels (place' x) := by cases x <;> rfl
theorem labels_inj : ∀ i j, ascii (labels i) = ascii (labels j) → i = j := by decide
theorem ofFn_inj {n : ℕ} {a b : Fin n → Fin 256} (h : List.ofFn a = List.ofFn b) : a = b := List.ofFn_injective h

theorem hash_separates (x x' : HashInput E) : ∀ y ∈ hashInput x, ∀ y' ∈ hashInput x', hashBytes y = hashBytes y' → x = x' := by
  intro y hy y' hy' e
  obtain ⟨k, s⟩ := short x y hy
  obtain ⟨k', s'⟩ := short x' y' hy'
  obtain ⟨e1, e2⟩ := List.cons.inj (flat_inj s s' e)
  rw [k, k', kind_eq, kind_eq] at e1
  have e0 := labels_inj _ _ e1
  clear s s' k k' e e1
  rw [Option.mem_def] at hy hy'
  cases x <;> cases x' <;> first | cases hy; done | cases hy'; done | (cases e0; done) | skip
  · cases hy; cases hy'
    rename_i h t h' t'
    have e3 : taskBytes h t = taskBytes h' t' := (List.cons.inj e2).1
    have e4 := e3
    simp only [taskBytes, List.append_assoc] at e4
    obtain rfl := ofFn_inj (List.append_inj e4 (by simp)).1
    rw [taskBytes_inj e3]
  · cases hy; cases hy'
    simp only [List.cons.injEq, and_true] at e2
    obtain ⟨a, b, c, d⟩ := e2
    rw [ofFn_inj a, listed_inj (by omega) (numbers_inj b) c, ofFn_inj d]
  · cases hy; cases hy'
    obtain ⟨a, b⟩ := List.cons.inj e2
    rw [ofFn_inj a, List.map_injective_iff.2 (fun _ _ => ofFn_inj) b]
  · simp only [hashInput] at hy hy'
    split at hy <;> cases hy
    split at hy' <;> cases hy'
    rename_i h h'
    simp only [List.cons.injEq, and_true] at e2
    obtain ⟨a, b, c⟩ := e2
    rw [ofFn_inj a, bodies_inj h.choose_spec.1 h.choose_spec.2 h'.choose_spec.2 (numbers_inj b) c]
  · simp only [hashInput] at hy hy'
    split at hy <;> cases hy
    split at hy' <;> cases hy'
    simp only [List.cons.injEq, and_true] at e2
    obtain ⟨a, b, c⟩ := e2
    rw [ofFn_inj a, attemptBytes_inj b, c]
  · simp only [hashInput] at hy hy'
    split at hy <;> cases hy
    split at hy' <;> cases hy'
    rename_i h h'
    simp only [List.cons.injEq, and_true] at e2
    obtain ⟨a, b, c, d⟩ := e2
    rw [← attemptBytes_inj b, ← numbers_inj c] at h'
    rw [ofFn_inj a, byParty_inj h h' d]
  · cases hy; cases hy'
    simp only [List.cons.injEq, and_true] at e2
    obtain ⟨a, b, c⟩ := e2
    rw [ofFn_inj a, values_inj (attemptBytes_inj b) c]
  · cases hy; cases hy'
    simp only [List.cons.injEq, and_true] at e2
    rw [Prod.ext (ringBytes_inj e2.1) (ringBytes_inj e2.2)]
  · cases hy; cases hy'
    rw [ringBytes_inj (List.cons.inj e2).1]
  · cases hy; cases hy'
    obtain ⟨a, b⟩ := List.cons.inj e2
    rw [ofFn_inj a, List.ofFn_injective (List.map_injective_iff.2 (fun _ _ => ofFn_inj) b)]

/-! ## The PRF -/
theorem useName_inj (u u' : Use) (h : ascii (useName u) = ascii (useName u')) : u = u' := by
  cases u <;> cases u' <;> first | rfl | exact absurd h (by decide)
theorem padName_inj (m m' : Masked) (h : padName m = padName m') : m = m' := by
  cases m <;> cases m' <;> first | rfl | exact absurd h (by decide)
theorem useName_le (u : Use) : (ascii (useName u)).length ≤ 7 := by cases u <;> decide
theorem prf_short (x : PrfInput) : ∀ a ∈ (prfInput x).2, a.length < 2 ^ 61 := by
  cases x with
  | pad => simp [prfInput, party, two]
  | gate => simp [prfInput, party, two]
  | coins i s u c => have := useName_le u; simp [prfInput, party, two]; omega
theorem context_ext {c c' : Context} (a : List.ofFn c.view = List.ofFn c'.view) (b : two c.attempt = two c'.attempt)
    (d : List.ofFn c.ciphertexts = List.ofFn c'.ciphertexts) : c = c' := by
  cases c; cases c'; simp only [Context.mk.injEq]; exact ⟨ofFn_inj a, attempt_inj b, ofFn_inj d⟩
theorem prf_separates (x x' : PrfInput) (e1 : (prfInput x).1 = (prfInput x').1)
    (e : parts (prfInput x).2 = parts (prfInput x').2) : x = x' := by
  have e2 := flat_inj (prf_short x) (prf_short x') e
  cases x <;> cases x' <;> simp only [prfInput, List.cons.injEq, and_true, reduceCtorEq, and_false] at e1 e2
  · obtain ⟨a, b, c, d, f⟩ := e2
    rw [party_inj a, party_inj b, padName_inj _ _ e1, context_ext c d f]
  · obtain ⟨a, b, c, d⟩ := e2
    rw [party_inj a, party_inj b, ofFn_inj c, party_inj d]
  · obtain ⟨a, b, c, d, f, g⟩ := e2
    rw [party_inj a, ofFn_inj b, useName_inj _ _ c, context_ext f d g]
theorem separates : Separates := ⟨fun _ => hash_separates, prf_separates⟩
end Refine.Graupel.Hash
