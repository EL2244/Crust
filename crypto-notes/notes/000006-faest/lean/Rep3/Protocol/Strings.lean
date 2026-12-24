import Rep3.Protocol.Defs
/-! Strings of bits, and indices modulo 3. `bitAt` is `getD · false`, under a name that `simp` leaves alone. -/
namespace Faest.Rep3.Three
open List (range)

/-! ## Parties -/
@[simp] theorem p11 : ∀ c : Party, c + 1 + 1 = c + 2 := by decide
@[simp] theorem p12 : ∀ c : Party, c + 1 + 2 = c := by decide
@[simp] theorem p21 : ∀ c : Party, c + 2 + 1 = c := by decide
@[simp] theorem p22 : ∀ c : Party, c + 2 + 2 = c + 1 := by decide
@[simp] theorem ne01 : ∀ c : Party, ¬ c = c + 1 := by decide
@[simp] theorem ne02 : ∀ c : Party, ¬ c = c + 2 := by decide
@[simp] theorem ne10 : ∀ c : Party, ¬ c + 1 = c := by decide
@[simp] theorem ne20 : ∀ c : Party, ¬ c + 2 = c := by decide
@[simp] theorem ne12 : ∀ c : Party, ¬ c + 1 = c + 2 := by decide
@[simp] theorem ne21 : ∀ c : Party, ¬ c + 2 = c + 1 := by decide
theorem party_cases : ∀ c i : Party, i = c ∨ i = c + 1 ∨ i = c + 2 := by decide

/-! ## Sums of strings -/
variable {a b c : Bits} {n : Nat}

def bitAt (l : Bits) (i : Nat) : Bool := l.getD i false
theorem getD_eq_bitAt (l : Bits) (i) : l.getD i false = bitAt l i := rfl
@[simp] theorem bitAt_nil (i) : bitAt [] i = false := rfl
theorem bitAt_of_le {i} (h : a.length ≤ i) : bitAt a i = false := by simp [bitAt, h]
theorem bitAt_of_lt {i} (h : i < a.length) : bitAt a i = a[i] := by simp [bitAt, h]
@[simp] theorem bitAt_drop (l : Bits) (n i) : bitAt (l.drop n) i = bitAt l (n + i) := by simp [bitAt]
@[simp] theorem bitAt_range (f : Nat → Bool) (n i) : bitAt ((range n).map f) i = (decide (i < n) && f i) := by
  by_cases h : i < n <;> simp [bitAt, h]
@[simp] theorem bitAt_toBits (x : BitVec n) (i) : bitAt (toBits x) i = x.getLsbD i := toBits_getD x i

theorem bits_ext (hl : a.length = b.length) (h : ∀ i, i < a.length → bitAt a i = bitAt b i) : a = b :=
  List.ext_getElem hl fun i x y => by rw [← bitAt_of_lt x, ← bitAt_of_lt y, h i x]

@[simp] theorem length_xor (a b : Bits) : (a ⊻ b).length = min a.length b.length := List.length_zipWith
@[simp] theorem nil_xor (a : Bits) : [] ⊻ a = [] := rfl
@[simp] theorem xor_nil (a : Bits) : a ⊻ [] = [] := List.zipWith_nil_right
@[simp] theorem cons_xor (x y : Bool) (a b : Bits) : (x :: a) ⊻ (y :: b) = (x ^^ y) :: (a ⊻ b) := rfl

theorem bitAt_xor (h : a.length = b.length) (i) : bitAt (a ⊻ b) i = (bitAt a i ^^ bitAt b i) := by
  by_cases l : i < a.length
  · rw [bitAt_of_lt (by simp; omega), bitAt_of_lt l, bitAt_of_lt (h ▸ l)]; exact List.getElem_zipWith
  · rw [bitAt_of_le (by simp; omega), bitAt_of_le (by omega), bitAt_of_le (by omega)]; rfl

theorem xorBits_comm (a b : Bits) : a ⊻ b = b ⊻ a := List.zipWith_comm_of_comm Bool.xor_comm
theorem xorBits_assoc (a b c : Bits) : a ⊻ b ⊻ c = a ⊻ (b ⊻ c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons x a ih => cases b <;> cases c <;> simp [ih]
/-- For `ac_rfl`. -/
instance : Std.Commutative xorBits := ⟨xorBits_comm⟩
instance : Std.Associative xorBits := ⟨xorBits_assoc⟩

theorem xor_cancel (h : a.length = b.length) : a ⊻ b ⊻ b = a :=
  bits_ext (by simp [h]) fun i _ => by rw [bitAt_xor (by simp [h]), bitAt_xor h]; simp
theorem xor_cancel_left (h : a.length = b.length) : a ⊻ (a ⊻ b) = b := by
  rw [xorBits_comm a, xorBits_comm a, xor_cancel h.symm]
theorem xor_right_cancel (ha : a.length = c.length) (hb : b.length = c.length) (h : a ⊻ c = b ⊻ c) : a = b := by
  rw [← xor_cancel ha, h, xor_cancel hb]
theorem drop_xor (a b : Bits) (n) : (a ⊻ b).drop n = a.drop n ⊻ b.drop n := List.drop_zipWith
theorem append_xor (h : a.length = b.length) (c d : Bits) : (a ++ c) ⊻ (b ++ d) = (a ⊻ b) ++ (c ⊻ d) := List.zipWith_append h
theorem map_xor {ι : Type} (l : List ι) (f g : ι → Bool) : l.map f ⊻ l.map g = l.map fun i => f i ^^ g i := by
  induction l <;> simp [*]

@[simp] theorem length_fit (n) (l : Bits) : (fit n l).length = n := by simp [fit]
@[simp] theorem bitAt_fit (n) (l : Bits) (i) : bitAt (fit n l) i = (decide (i < n) && bitAt l i) := bitAt_range ..
@[simp] theorem fit_zero (l : Bits) : fit 0 l = [] := rfl
theorem fit_self (h : a.length = n) : fit n a = a := bits_ext (by simp [h]) fun i l => by simp at l; simp [l]
theorem fit_append (h : a.length = n) (b : Bits) : fit n (a ++ b) = a := bits_ext (by simp [h]) fun i l => by
  simp at l; rw [bitAt_fit]; simp [bitAt, l, List.getElem?_append_left (h ▸ l)]
theorem xor_zeros (h : a.length = n) : a ⊻ fit n [] = a := bits_ext (by simp [h]) fun i _ => by rw [bitAt_xor (by simp [h])]; simp
@[simp] theorem ofBits_fit (n) (l : Bits) : ofBits n (fit n l) = ofBits n l :=
  ofBits_congr fun i h => by simp only [getD_eq_bitAt, bitAt_fit, h, decide_true, Bool.true_and]

theorem decode_xorBits (F : Subfield) (h : a.length = b.length) : F.decode (a ⊻ b) = F.decode a + F.decode b :=
  F.decode_xor fun i _ => bitAt_xor h i
theorem decode_zeros (F : Subfield) (h : ∀ i, bitAt a i = false) : F.decode a = 0 := by
  simpa using F.decode_xor (l := a) (m := a) (n := a) fun i _ => by simp only [getD_eq_bitAt, h]; rfl
theorem encode_xorBits (F : Subfield) (x y : K) : F.encode x ⊻ F.encode y = F.encode (x + y) := (F.encode_add x y).symm

/-! ## Elements of `K` -/

theorem element_eq_decode (l : Bits) (n) : element l n = Subfield.big.decode (l.drop (128 * n)) := by simp [element, Subfield.decode]
theorem element_xor (h : a.length = b.length) (n) : element (a ⊻ b) n = element a n + element b n := by
  simp only [element_eq_decode, drop_xor]; exact decode_xorBits _ (by simp [h])
theorem element_of_le (h : a.length ≤ 128 * n) : element a n = 0 := by
  rw [element_eq_decode, List.drop_eq_nil_of_le h]; exact decode_zeros _ fun _ => rfl
@[simp] theorem element_nil (n) : element [] n = 0 := element_of_le (Nat.zero_le _)
theorem getLsbD_element (l : Bits) (n i) : (element l n).val.getLsbD i = (decide (i < 128) && bitAt l (128 * n + i)) := by
  rw [← bitAt_drop]; exact getLsbD_ofBits ..
theorem element_ext (hl : a.length = b.length) (h : ∀ n, 128 * n < a.length → element a n = element b n) : a = b :=
  bits_ext hl fun i l => by
    have := congrArg (·.val.getLsbD (i % 128)) (h (i / 128) (by omega))
    simpa only [getLsbD_element, Nat.div_add_mod, Nat.mod_lt i (by decide : 0 < 128), decide_true, Bool.true_and] using this

@[simp] theorem elements_nil : elements [] = [] := rfl
theorem elements_cons (x : K) (l) : elements (x :: l) = toBits x.val ++ elements l := List.flatMap_cons
@[simp] theorem length_elements (l : List K) : (elements l).length = 128 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [elements_cons, ih]; omega
@[simp] theorem element_elements (l : List K) (n) : element (elements l) n = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    cases n with
    | zero => simp [elements_cons, element]
    | succ n =>
      rw [List.getD_cons_succ, ← ih, elements_cons, element, element, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, drop_toBits_append]
@[simp] theorem elements_single_inj {x y : K} : elements [x] = elements [y] ↔ x = y :=
  ⟨fun h => by simpa using congrArg (element · 0) h, fun h => by rw [h]⟩

/-! ## The messages of a layer -/
variable {ps : List Product} {p : Product}

@[simp] theorem pack_nil (f) : pack [] f = [] := rfl
theorem pack_cons (p ps f) : pack (p :: ps) f = p.field.encode (f p) ++ pack ps f := List.flatMap_cons
@[simp] theorem packedSize_nil : packedSize [] = 0 := rfl
theorem packedSize_cons (p ps) : packedSize (p :: ps) = p.field.size + packedSize ps := by simp [packedSize]
@[simp] theorem length_pack (ps f) : (pack ps f).length = packedSize ps := by
  induction ps <;> simp [pack_cons, packedSize_cons, *]
@[simp] theorem length_maskedPart (ps w) : (maskedPart ps w).length = packedSize (maskedOf ps) := length_pack ..

theorem pack_congr {f g : Product → K} (h : ∀ p ∈ ps, p.field.proj (f p) = p.field.proj (g p)) : pack ps f = pack ps g := by
  induction ps with
  | nil => rw [pack_nil, pack_nil]
  | cons p ps ih =>
    rw [pack_cons, pack_cons, ih fun q m => h q (.tail _ m), ← Subfield.encode_proj, h p (.head _), Subfield.encode_proj]

theorem unpack_xor (h : a.length = b.length) (n : Name) : unpack ps (a ⊻ b) n = unpack ps a n + unpack ps b n := by
  induction ps generalizing a b with
  | nil => simp [unpack]
  | cons p ps ih =>
    simp only [unpack, drop_xor]; split
    · exact decode_xorBits _ h
    · exact ih (by simp [h])
theorem unpack_of_not_mem {n : Name} (h : n ∉ ps.map (·.name)) (l) : unpack ps l n = 0 := by
  induction ps generalizing l with
  | nil => rw [unpack]
  | cons p ps ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [unpack, ite_eq_right (Ne.symm h.1), ih h.2]

theorem unpack_tail {q} (nd : ((q :: ps).map (·.name)).Nodup) (m : p ∈ ps) (l) :
    unpack (q :: ps) l p.name = unpack ps (l.drop q.field.size) p.name := by
  rw [unpack, ite_eq_right fun e => (List.nodup_cons.1 nd).1 (List.mem_map.2 ⟨p, m, e.symm⟩)]

theorem unpack_pack (nd : (ps.map (·.name)).Nodup) (m : p ∈ ps) (f) : unpack ps (pack ps f) p.name = p.field.proj (f p) := by
  induction m with
  | head => rw [unpack, ite_eq_left rfl, pack_cons, Subfield.decode_append _ _ (by simp)]; rfl
  | tail q m ih => rw [unpack_tail nd m, pack_cons, List.drop_left' (by simp), ih (List.nodup_cons.1 nd).2]
theorem proj_unpack (nd : (ps.map (·.name)).Nodup) (m : p ∈ ps) (l) : p.field.proj (unpack ps l p.name) = unpack ps l p.name := by
  induction m generalizing l with
  | head => simp [unpack]
  | tail q m ih => rw [unpack_tail nd m, ih (List.nodup_cons.1 nd).2]
theorem pack_unpack (nd : (ps.map (·.name)).Nodup) (h : a.length = packedSize ps) : pack ps (unpack ps a ·.name) = a := by
  induction ps generalizing a with
  | nil => exact (List.eq_nil_of_length_eq_zero h).symm
  | cons q ps ih =>
    rw [packedSize_cons] at h
    rw [pack_cons, pack_congr (g := (unpack ps (a.drop q.field.size) ·.name)) fun p m => by rw [unpack_tail nd m],
      ih (List.nodup_cons.1 nd).2 (by simp [h]), unpack, ite_eq_left rfl, ← Subfield.decode_take _ a (Nat.le_refl _),
      Subfield.encode_decode _ (by simp [h]), List.take_append_drop]
theorem unpack_ext (nd : (ps.map (·.name)).Nodup) (ha : a.length = packedSize ps) (hb : b.length = packedSize ps)
    (h : ∀ p ∈ ps, unpack ps a p.name = unpack ps b p.name) : a = b := by
  rw [← pack_unpack nd ha, ← pack_unpack nd hb]; exact pack_congr fun p m => by rw [h p m]

@[simp] theorem mem_maskedOf : p ∈ maskedOf ps ↔ p ∈ ps ∧ p.masked = true := List.mem_filter
theorem nodup_maskedOf (nd : (ps.map (·.name)).Nodup) : ((maskedOf ps).map (·.name)).Nodup := (List.filter_sublist.map _).nodup nd
theorem unpack_maskedPart (nd : (ps.map (·.name)).Nodup) (m : p ∈ ps) (hm : p.masked = true) (w) :
    unpack (maskedOf ps) (maskedPart ps w) p.name = unpack ps w p.name := by
  rw [maskedPart, unpack_pack (nodup_maskedOf nd) (mem_maskedOf.2 ⟨m, hm⟩), proj_unpack nd m]

/-! ## The hash -/

@[simp] theorem hash_nil (keys : Bits) : hash keys [] = 0 := rfl
theorem hash_xor (h : a.length = b.length) (keys : Bits) : hash keys (a ⊻ b) = hash keys a + hash keys b := by
  simp only [hash, length_xor, h, Nat.min_self, element_xor h, ← total_add]
  exact total_congr fun _ _ => Lean.Grind.Semiring.left_distrib ..

theorem length_hashed (m : Manner) (v) : (m.hashed v).length = if v.length = 0 then 0 else v.length + m.extra := by
  unfold Manner.hashed; cases v <;> simp

end Faest.Rep3.Three
