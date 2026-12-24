import Refine.OwnKeysHash.Statement
import Refine.OwnKeys.Proof.Pack
import Mathlib.Data.Nat.Digits.Lemmas
import Fips204.Proof.Keccak
/-! # Distinct inputs give distinct strings -/
noncomputable section
namespace Refine.OwnKeysHash
open Aeneas Aeneas.Std Rust Fips204.Keccak
open Common (Bytes)
open Refine.OwnKeys (Value pack Word Long Key epochBytes entryBytes tableString batchString)

/-! ## encode_string is a prefix code -/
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
    (h : encodeString a ++ u = encodeString b ++ v) : a = b ∧ u = v := by
  simp only [encodeString, List.append_assoc] at h
  obtain ⟨e, h⟩ := leftEncode_prefix (by omega) (by omega) h
  exact List.append_inj h (by omega)
theorem flat_inj : ∀ {l l' : List Bytes}, (∀ a ∈ l, a.length < 2 ^ 61) → (∀ a ∈ l', a.length < 2 ^ 61) →
    l.flatMap encodeString = l'.flatMap encodeString → l = l'
  | [], [], _, _, _ => rfl
  | [], a :: l, _, _, h => by simp [encodeString, leftEncode] at h
  | a :: l, [], _, _, h => by simp [encodeString, leftEncode] at h
  | a :: l, b :: l', h1, h2, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨e, h⟩ := encodeString_prefix (h1 a (by simp)) (h2 b (by simp)) h
    rw [e, flat_inj (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h]

/-! ## Fields -/
theorem array_iff {n : Usize} {a b : Array U8 n} : bytes a.val = bytes b.val ↔ a = b :=
  ⟨fun h => Aeneas.Std.Array.ext _ _ (bytes_inj.1 h), fun h => h ▸ rfl⟩
theorem slice_iff {a b : Slice U8} : bytes a.val = bytes b.val ↔ a = b :=
  ⟨fun h => (Slice.eq_iff a b).2 (bytes_inj.1 h), fun h => h ▸ rfl⟩
theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : le n a = le n b) : a = b := by
  have := congrArg number h
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem u64_iff {a b : U64} : le 8 a.val = le 8 b.val ↔ a = b :=
  ⟨fun h => UScalar.eq_of_val_eq (le_inj (by scalar_tac) (by scalar_tac) h), fun h => h ▸ rfl⟩
theorem pack_iff {a b : Value} : pack a = pack b ↔ a = b :=
  ⟨fun h => @Refine.OwnKeys.pack_injective (by constructor <;> intros <;> exact .fail .panic) _ _ h, fun h => h ▸ rfl⟩
theorem pack_len (v : Value) : (pack v).length = 32 := by simp [pack]
theorem val_length {n : Usize} (a : Array U8 n) : a.val.length = n.val := a.property
theorem array_length {n : Usize} (a : Array U8 n) : (bytes a.val).length = n.val := by simp [a.property]

/-! ## The ten labels -/
def uses : List String := ["context", "release", "announce", "seed", "table", "batch", "secret", "expand", "mask", "wrap"]
set_option maxRecDepth 20000 in
theorem labels_nodup : (uses.map fun u => ascii ("own-key-timelock/" ++ u)).Nodup := by decide
theorem label_mem (x : Input) : x.parts.1 ∈ uses := by cases x <;> simp [Input.parts, uses]
theorem short_parts {x : Input} (h : x.Short) : ∀ a ∈ x.parts.2, a.length < 2 ^ 61 := by
  intro a ha
  cases x <;> simp only [Input.parts, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    simp only [Input.Short, Refine.OwnKeys.Short] at h <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (simp only [bytes_length]; exact h) | simp [pack_len]

theorem inputs : ∀ x x' : Input, x.Short → x'.Short → strings x.parts.1 x.parts.2 = strings x'.parts.1 x'.parts.2 → x = x' := by
  intro x x' h h' e
  have e1 : x.parts.1 = x'.parts.1 := List.inj_on_of_nodup_map labels_nodup (label_mem x) (label_mem x')
    (congrArg Prod.fst e)
  have e2 : x.parts.2 = x'.parts.2 := flat_inj (short_parts h) (short_parts h') (congrArg Prod.snd e)
  cases x <;> cases x' <;> simp only [Input.parts] at e1 e2 <;> (try simp at e1) <;>
    simp only [List.cons.injEq, and_true, array_iff, slice_iff, u64_iff, pack_iff] at e2 <;> simp only [e2]

/-! ## Epochs, tables and batches -/
theorem epoch_length (e : own_key_timelock.table.Epoch) : (epochBytes e).length = 113 := by
  simp [epochBytes]
theorem epochs : Function.Injective epochBytes := by
  rintro ⟨c, n, m, k, r⟩ ⟨c', n', m', k', r'⟩ h
  simp only [epochBytes] at h
  obtain ⟨h, h5⟩ := List.append_inj' h rfl
  obtain ⟨h, h4⟩ := List.append_inj' h (by simp)
  obtain ⟨h, h3⟩ := List.append_inj' h (by simp)
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
  have ek : k = k' := UScalar.eq_of_val_eq (le_inj (by have := Usize.bounds_eq; norm_num; scalar_tac)
    (by have := Usize.bounds_eq; norm_num; scalar_tac) h4)
  have er : r = r' := by cases r <;> cases r' <;> simp_all
  rw [array_iff.1 h1, u64_iff.1 h2, array_iff.1 h3, ek, er]

theorem entryBytes_ne (o : Option (Key × Word)) : entryBytes o ≠ [] := by cases o <;> simp [entryBytes]
theorem entries_inj : ∀ {l l' : List (Option (Key × Word))}, l.flatMap entryBytes = l'.flatMap entryBytes → l = l'
  | [], [], _ => rfl
  | [], o :: l, h => by
    have := congrArg List.length h; simp only [List.flatMap_cons, List.length_append, List.flatMap_nil, List.length_nil] at this
    have := List.length_pos_iff.2 (entryBytes_ne o); omega
  | o :: l, [], h => by
    have := congrArg List.length h; simp only [List.flatMap_cons, List.length_append, List.flatMap_nil, List.length_nil] at this
    have := List.length_pos_iff.2 (entryBytes_ne o); omega
  | o :: l, o' :: l', h => by
    simp only [List.flatMap_cons] at h
    cases o with
    | none => cases o' with
      | none => simp only [entryBytes, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h; rw [entries_inj h]
      | some b => simp [entryBytes] at h
    | some a => cases o' with
      | none => simp [entryBytes] at h
      | some b =>
        simp only [entryBytes, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
        obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
        obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp)
        rw [entries_inj h4, Prod.ext (array_iff.1 h1) (array_iff.1 h3)]
theorem tables {N : ℕ} (cx : Long) (salt : Word) (cx' : Long) (salt' : Word) (t t' : ℕ) (e e' : Fin N → Option (Key × Word)) (ht : t < 256)
    (ht' : t' < 256) (h : tableString cx salt t e = tableString cx' salt' t' e') : cx = cx' ∧ salt = salt' ∧ t = t' ∧ e = e' := by
  simp only [tableString] at h
  obtain ⟨h, h4⟩ := List.append_inj h (by simp)
  obtain ⟨h, h3⟩ := List.append_inj' h (by simp)
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨array_iff.1 h1, array_iff.1 h2, le_inj (by simpa using ht) (by simpa using ht') h3, List.ofFn_injective (entries_inj h4)⟩

theorem views_inj : ∀ {l l' : List U64}, l.length = l'.length →
    l.flatMap (fun u => le 8 u.val) = l'.flatMap (fun u => le 8 u.val) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | u :: l, u' :: l', hl, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [u64_iff.1 h1, views_inj (by simpa using hl) h2]
theorem batches (epoch epoch' : own_key_timelock.table.Epoch) (i i' : ℕ) (salt salt' : Option Word) (views views' : List U64)
    (items items' : Bytes) (hi : i < 2 ^ 64) (hi' : i' < 2 ^ 64) (hv : views.length < 2 ^ 64) (hv' : views'.length < 2 ^ 64)
    (h : batchString epoch i salt views items = batchString epoch' i' salt' views' items') :
    epoch = epoch' ∧ i = i' ∧ salt = salt' ∧ views = views' ∧ items = items' := by
  simp only [batchString, List.append_assoc] at h
  obtain ⟨h1, h⟩ := List.append_inj h (by rw [epoch_length, epoch_length])
  obtain ⟨h2, h⟩ := List.append_inj h (by simp)
  have es : salt = salt' ∧ le 8 views.length ++ (views.flatMap (fun u => le 8 u.val) ++ items) =
      le 8 views'.length ++ (views'.flatMap (fun u => le 8 u.val) ++ items') := by
    cases salt with
    | none => cases salt' with
      | none => simpa using h
      | some b => simp at h
    | some a => cases salt' with
      | none => simp at h
      | some b =>
        simp only [Option.elim, List.cons_append, List.cons.injEq, true_and] at h
        obtain ⟨h3, h4⟩ := List.append_inj h (by simp)
        exact ⟨by rw [array_iff.1 h3], h4⟩
  obtain ⟨h5, h⟩ := List.append_inj es.2 (by simp)
  have ev : views.length = views'.length := le_inj (by simpa using hv) (by simpa using hv') h5
  obtain ⟨h6, h7⟩ := List.append_inj h (by simp [List.length_flatMap, ev])
  exact ⟨epochs h1, le_inj (by simpa using hi) (by simpa using hi') h2, es.1, views_inj ev h6, h7⟩

theorem separates : Separates := ⟨inputs, epochs, fun {_} => tables, batches⟩
end Refine.OwnKeysHash
