import Refine.Nunatak.Statement.Steps
/-! # Packed values and their readings: facts on bytes alone -/
noncomputable section
namespace Refine.Nunatak
open Common Rust _root_.Nunatak _root_.Nunatak.Protocol

theorem le_snoc (k N : ℕ) : le (k + 1) N = le k N ++ [Fin.ofNat 256 (N / 256 ^ k)] := by
  simp [le, List.range_succ]

theorem number_append (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := by
  induction x with
  | nil => simp [number]
  | cons a x ih => rw [List.cons_append, number_cons, number_cons, ih, List.length_cons, pow_succ']; ring

theorem number_digit (x : Bytes) (m : ℕ) (h : m < x.length) : number x / 256 ^ m % 256 = (x[m]).val := by
  induction x generalizing m with
  | nil => simp at h
  | cons a x ih =>
    have := a.isLt
    cases m with
    | zero => rw [number_cons]; simp
    | succ m =>
      rw [number_cons, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by norm_num),
        Nat.div_eq_of_lt this, Nat.zero_add, ih m (by simpa using h)]
      simp

theorem sum_digits (b : ℕ) {n : ℕ} (v : Fin n → ℕ) :
    ∑ i, v i * 2 ^ (b * i.val) = Nat.ofDigits (2 ^ b) (List.ofFn v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, Nat.ofDigits_cons, ← ih, Finset.mul_sum]
    simp only [Fin.val_zero, Nat.mul_zero, pow_zero, Nat.mul_one, Fin.val_succ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.mul_succ, pow_add]; ring

theorem bitPack_eq (b : ℕ) {n : ℕ} (v : Fin n → ℕ) :
    bitPack b v = le (n * b / 8) (Nat.ofDigits (2 ^ b) (List.ofFn v)) := by
  unfold bitPack le
  rw [sum_digits]
  apply List.ext_getElem <;> simp

@[simp] theorem bitPack_length (b : ℕ) {n : ℕ} (v : Fin n → ℕ) : (bitPack b v).length = n * b / 8 := by
  simp [bitPack]

theorem ofDigits_digit (b : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ b) (i : ℕ) (hi : i < l.length) :
    Nat.ofDigits (2 ^ b) l / 2 ^ (b * i) % 2 ^ b = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := h a (by simp)
    rw [Nat.ofDigits_cons]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt ha]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (b * i), pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add,
        ih (fun x hx => h x (by simp [hx])) i (by simpa using hi)]
      simp

theorem ofDigits_lt (b : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ b) : Nat.ofDigits (2 ^ b) l < 2 ^ (b * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have := ih fun x hx => h x (by simp [hx])
    rw [Nat.ofDigits_cons, List.length_cons, Nat.mul_succ, pow_add]
    nlinarith

/-- A window of bits below place T does not see what is added from place T on. -/
theorem window_add (N M T s b : ℕ) (h : s + b ≤ T) : (N + 2 ^ T * M) / 2 ^ s % 2 ^ b = N / 2 ^ s % 2 ^ b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 2 ^ (s + b + r) * M = 2 ^ s * (2 ^ b * (2 ^ r * M)) by ring, Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_mod_self_left]

theorem window_mod (N T s b : ℕ) (h : s + b ≤ T) : N % 2 ^ T / 2 ^ s % 2 ^ b = N / 2 ^ s % 2 ^ b := by
  conv_rhs => rw [← Nat.mod_add_div N (2 ^ T)]
  rw [window_add _ _ _ _ _ h]

theorem bitsAt_lt (b : ℕ) (x : Bytes) (a i : ℕ) : bitsAt b x a i < 2 ^ b := Nat.mod_lt _ (by positivity)

theorem bitsAt_pack {b n : ℕ} (p x : Bytes) (v : Fin n → ℕ) (a : ℕ) (ha : p.length = a) (hv : ∀ i, v i < 2 ^ b)
    (h8 : 8 ∣ n * b) (i : Fin n) : bitsAt b (p ++ (bitPack b v ++ x)) a i = v i := by
  subst ha
  obtain ⟨k, hk⟩ := h8
  have hl : ∀ y ∈ List.ofFn v, y < 2 ^ b := by simpa [List.mem_ofFn] using hv
  have hlt := ofDigits_lt b _ hl
  have e : (256 : ℕ) ^ k = 2 ^ (n * b) := by rw [hk, pow_mul]; rfl
  rw [List.length_ofFn, Nat.mul_comm] at hlt
  unfold bitsAt
  rw [List.drop_left, number_append, bitPack_length, bitPack_eq, number_le, hk, Nat.mul_div_cancel_left _ (by norm_num),
    e, Nat.mod_eq_of_lt hlt, window_add _ _ _ _ _ (by have := i.isLt; nlinarith),
    ofDigits_digit b _ hl i (by simp)]
  simp

theorem residuesAt_pack {b n : ℕ} (p x : Bytes) (v : Fin n → Fq) (a : ℕ) (ha : p.length = a) (hb : q ≤ 2 ^ b)
    (h8 : 8 ∣ n * b) : residuesAt b n (p ++ (bitPack b (fun i => (v i).val) ++ x)) a = some v := by
  have h := bitsAt_pack (b := b) p x (fun i => (v i).val) a ha (fun i => lt_of_lt_of_le (ZMod.val_lt _) hb) h8
  unfold residuesAt
  rw [if_pos fun i hi => by rw [h ⟨i, hi⟩]; exact ZMod.val_lt _]
  congr 1
  funext i
  rw [h i, ZMod.natCast_zmod_val]

@[simp] theorem length_fieldBytes (y : GF) : (fieldBytes y).length = 32 := by simp [fieldBytes]
@[simp] theorem length_tagBytes (τ : Tag) : (tagBytes τ).length = 27 := by simp [tagBytes]

theorem fieldAt_bytes (p x : Bytes) (y : GF) (a : ℕ) (ha : p.length = a) : fieldAt (p ++ (fieldBytes y ++ x)) a = y := by
  subst ha
  unfold fieldAt
  rw [List.drop_left, List.take_left' (length_fieldBytes y), fieldBytes, number_le,
    Nat.mod_eq_of_lt (by have := gfCode_lt y; norm_num at this ⊢; exact this), gfOf_gfCode]

@[simp] theorem body1_length (m : Msg1 etaMac) : (body1 m).length = 800 := by simp [body1, fieldBytes]
@[simp] theorem body2_length (m : Msg2 etaMac) : (body2 m).length = 3872 := by simp [body2, fieldBytes]
@[simp] theorem body3_length (m : Msg3) : (body3 m).length = 8123 := by simp [body3]
@[simp] theorem body4_none : body4 none = [0] := rfl
@[simp] theorem body4_length (m : Msg4) : (body4 (some m)).length = 6972 := by
  obtain ⟨lo, psi, τ, u, m⟩ := m; simp [body4]
theorem body4_head (m : Msg4) (x : Bytes) : (body4 (some m) ++ x).head? = some 1 := by
  obtain ⟨lo, psi, τ, u, m⟩ := m; simp [body4]

theorem nibbles_pack (η : Eta) (x : Bytes) :
    (fun k : Fin (6 * 256) => (bitsAt 4 (bitPack 4 (fun k => (η k).val) ++ x) 0 k : ZMod 16)) = η := by
  funext k
  have := bitsAt_pack (b := 4) [] x (fun k => (η k).val) 0 rfl (fun i => ZMod.val_lt _) (by norm_num) k
  rw [List.nil_append] at this
  rw [this, ZMod.natCast_zmod_val]

theorem read1_body1 (m : Msg1 etaMac) (x : Bytes) : read1 (body1 m ++ x) = m := by
  unfold read1 body1
  rw [List.append_assoc]
  exact Prod.ext (nibbles_pack _ _) (fieldAt_bytes _ _ _ _ (by simp))

theorem read2_body2 (m : Msg2 etaMac) (x : Bytes) : read2 (body2 m ++ x) = m := by
  unfold read2 body2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [List.append_assoc]; exact nibbles_pack _ _
  · simp only [List.append_assoc]; exact fieldAt_bytes _ _ _ _ (by simp)
  · funext k
    rw [List.append_assoc _ (bitPack 16 _)]
    dsimp only
    rw [bitsAt_pack _ x _ 800 (by simp [fieldBytes]) (fun i => (m.2.2 i).isLt) (by norm_num) k]
    exact Fin.ext (Nat.mod_eq_of_lt (m.2.2 k).isLt)

theorem read3_body3 (m : Msg3) (x : Bytes) : read3 (body3 m ++ x) = some m := by
  obtain ⟨⟨psi, psi'⟩, τ⟩ := m
  set A := bitPack 23 fun k => (psi' k).val
  set B := bitPack 23 fun i => (psi i).val
  set C := bitPack 24 fun r => (τ r).val
  have e : body3 ((psi, psi'), τ) ++ x = A ++ (B ++ (C ++ x)) := by simp [body3, tagBytes, A, B, C]
  have h1 := residuesAt_pack (b := 23) [] (B ++ (C ++ x)) psi' 0 rfl (by norm_num [q]) (by norm_num)
  rw [List.nil_append] at h1
  have h2 := residuesAt_pack (b := 23) A (C ++ x) psi 4416 (by simp [A]) (by norm_num [q]) (by norm_num)
  have h3 := residuesAt_pack (b := 24) (A ++ B) x τ 8096 (by simp [A, B]) (by norm_num [q]) (by norm_num)
  rw [List.append_assoc] at h3
  unfold read3
  rw [e, h1, h2, h3]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem read4_body4 (hi : Vec 6 (Fin (2 ^ 16))) (m : Msg4) (x : Bytes)
    (hr : ∀ k, 128 * (hi k).val + (m.1 k).val < q) (hm : ∀ i, -171 ≤ m.2.2.2.2 i ∧ m.2.2.2.2 i ≤ 170) :
    read4 hi (body4 (some m) ++ x) = some m := by
  obtain ⟨lo, psi, τ, u, m⟩ := m
  dsimp only at hr hm
  set A := bitPack 7 fun k => (lo k).val
  set B := bitPack 23 fun i => (psi i).val
  set C := bitPack 24 fun r => (τ r).val
  set D := bitPack 3 fun i => (u i).val
  set E := bitPack 9 fun i => (m i + 171).toNat
  have e : body4 (some (lo, psi, τ, u, m)) ++ x = [1] ++ (A ++ (B ++ (C ++ (D ++ (E ++ x))))) := by
    simp [body4, tagBytes, A, B, C, D, E]
  have h1 : ∀ k : Fin (6 * 256), bitsAt 7 ([1] ++ (A ++ (B ++ (C ++ (D ++ (E ++ x)))))) 1 k = (lo k).val :=
    bitsAt_pack _ _ _ 1 rfl (fun i => (lo i).isLt) (by norm_num)
  have h2 := residuesAt_pack (b := 23) ([1] ++ A) (C ++ (D ++ (E ++ x))) psi 1345 (by simp [A])
    (by norm_num [q]) (by norm_num)
  have h3 := residuesAt_pack (b := 24) ([1] ++ A ++ B) (D ++ (E ++ x)) τ 5025 (by simp [A, B])
    (by norm_num [q]) (by norm_num)
  have h4 := bitsAt_pack (b := 3) ([1] ++ A ++ B ++ C) (E ++ x) (fun i => (u i).val) 5052 (by simp [A, B, C])
    (fun i => ZMod.val_lt _) (by norm_num)
  have h5 := bitsAt_pack (b := 9) ([1] ++ A ++ B ++ C ++ D) x (fun i => (m i + 171).toNat) 5532 (by simp [A, B, C, D])
    (fun i => by have := hm i; omega) (by norm_num)
  simp only [List.append_assoc] at h2 h3 h4 h5
  unfold read4
  rw [e, if_pos ⟨fun k => by rw [h1]; exact hr k, fun i hi => by rw [h5 ⟨i, hi⟩]; have := hm ⟨i, hi⟩; omega⟩, h2, h3]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq, true_and]
  refine ⟨funext fun k => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · rw [h1]; exact Fin.ext (Nat.mod_eq_of_lt (lo k).isLt)
  · rw [h4, ZMod.natCast_zmod_val]
  · rw [h5]; have := hm i; omega

@[simp] theorem tag_length (L : Link) (p : String) (d : Bytes) : (L.tag p d).length = 32 := by simp [Link.tag]
@[simp] theorem seal_length (L : Link) (p : String) (log b : Bytes) : (L.seal p log b).length = b.length + 32 := by
  simp [Link.seal]
@[simp] theorem header_length (sid : Bytes) (n : ℕ) (msg : Bytes) :
    (header sid n msg).length = sid.length + 12 + msg.length := by simp [header]; omega
theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : le n a = le n b) : a = b := by
  rw [← Nat.mod_eq_of_lt ha, ← Nat.mod_eq_of_lt hb, ← number_le, h, number_le]
/-- A transcript names its batch, its attempt, its message and what follows them. -/
theorem header_inj {sid sid' msg msg' x x' : Bytes} {n n' : ℕ} (hs : sid.length = 64) (hs' : sid'.length = 64)
    (hn : n < 2 ^ 32) (hn' : n' < 2 ^ 32) (hm : msg.length < 2 ^ 64) (hm' : msg'.length < 2 ^ 64)
    (h : header sid n msg ++ x = header sid' n' msg' ++ x') : sid = sid' ∧ n = n' ∧ msg = msg' ∧ x = x' := by
  simp only [header, List.append_assoc] at h
  obtain ⟨h1, h⟩ := List.append_inj h (by omega)
  obtain ⟨h2, h⟩ := List.append_inj h (by simp)
  obtain ⟨h3, h⟩ := List.append_inj h (by simp)
  have := le_inj (n := 8) (by norm_num at hm ⊢; exact hm) (by norm_num at hm' ⊢; exact hm') h3
  obtain ⟨h4, h⟩ := List.append_inj h this
  exact ⟨h1, le_inj (n := 4) (by norm_num at hn ⊢; exact hn) (by norm_num at hn' ⊢; exact hn') h2, h4, h⟩
theorem sealed_iff (L : Link) (p : String) (log x : Bytes) :
    L.Sealed p log x ↔ x.drop (x.length - 32) = L.tag p (log ++ x.take (x.length - 32)) := by
  unfold Link.Sealed Link.seal
  conv_lhs => lhs; rw [← List.take_append_drop (x.length - 32) x]
  exact List.append_right_inj _
theorem sealed_seal (L : Link) (p : String) (log b : Bytes) : L.Sealed p log (L.seal p log b) := by
  unfold Link.Sealed
  rw [seal_length, Nat.add_sub_cancel, Link.seal, List.take_left]; rfl

end Refine.Nunatak
