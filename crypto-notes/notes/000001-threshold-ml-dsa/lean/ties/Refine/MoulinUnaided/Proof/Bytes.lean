import Refine.MoulinUnaided.Statement.Signing
import Refine.MoulinUnaided.Proof.LeftEncode
/-! # Packing, parts, counted lists and pads -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin Classical

theorem ofDigits_ofFn (b w N : ℕ) : Nat.ofDigits b (List.ofFn fun j : Fin w => N / b ^ j.val % b) = N % b ^ w := by
  induction w generalizing N with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, pow_succ', Nat.mod_mul, ← ih (N / b)]
    simp [pow_succ', Nat.div_div_eq_div_mul]
theorem ofDigits_lt {B : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < B) : Nat.ofDigits B l < B ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']
    calc x + B * Nat.ofDigits B l < B * (Nat.ofDigits B l + 1) := by rw [mul_add]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ this
theorem ofDigits_at {B : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < B) (i : ℕ) (hi : i < l.length) :
    Nat.ofDigits B l / B ^ i % B = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    rw [Nat.ofDigits_cons]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt hx]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, zero_add]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) i (by simpa using hi)
@[simp] theorem length_pack (bits l) : (pack bits l).length = (l.length * bits + 7) / 8 := by simp [pack]
@[simp] theorem length_unpack (bits n y) : (unpack bits n y).length = n := by simp [unpack]
theorem unpack_lt {bits n y x} (h : x ∈ unpack bits n y) : x < 2 ^ bits := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h; exact Nat.mod_lt _ (by positivity)
theorem number_pack {bits l} (h : ∀ x ∈ l, x < 2 ^ bits) :
    Nat.ofDigits 256 ((pack bits l).map Fin.val) = Nat.ofDigits (2 ^ bits) l := by
  have : (pack bits l).map Fin.val =
      List.ofFn fun j : Fin ((l.length * bits + 7) / 8) => Nat.ofDigits (2 ^ bits) l / 256 ^ j.val % 256 := by
    simp [pack, List.map_ofFn, Function.comp_def]
  rw [this, ofDigits_ofFn, Nat.mod_eq_of_lt ((ofDigits_lt h).trans_le ?_)]
  rw [← pow_mul, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by rw [mul_comm bits]; omega)
theorem unpack_pack {bits l} (h : ∀ x ∈ l, x < 2 ^ bits) : unpack bits l.length (pack bits l) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [unpack, List.getElem_ofFn, number_pack h, pow_mul]
  exact ofDigits_at h i h2
theorem bitsOf_P : bitsOf P = 44 := by unfold bitsOf; norm_num
theorem bitsOf_q : bitsOf q = 23 := by unfold bitsOf; norm_num
theorem val_lt_bits {m} [NeZero m] (x : ZMod m) : x.val < 2 ^ bitsOf m :=
  x.val_lt.trans_le (Nat.le_pow_clog (by norm_num) _)
theorem fits_one {f : Form} {y} : Fits [f] y ↔ f.Holds y := by
  simp only [Fits, len, List.map, List.sum_cons, List.sum_nil, add_zero, cut, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨fun ⟨h1, h2⟩ => by rwa [List.take_of_length_le h1.le] at h2, fun h => ?_⟩
  have : y.length = f.len := by rw [h.1]; simp [Form.len, Form.read]
  exact ⟨this, by rwa [List.take_of_length_le this.le]⟩
section
variable {m : ℕ} [NeZero m] (count : ∀ n, 8 * ((n * bitsOf m + 7) / 8) / bitsOf m = n)
include count
theorem read_pack (v : List (ZMod m)) : readMod m (packMod v) = v := by
  have h : ∀ x ∈ v.map ZMod.val, x < 2 ^ bitsOf m := by simpa using fun x _ => val_lt_bits x
  have := unpack_pack h
  simp only [List.length_map] at this
  simp [readMod, packMod, count, this, Function.comp_def]
theorem pack_read {n y} (h : Fits [.mod m n] y) : (readMod m y).length = n ∧ packMod (readMod m y) = y := by
  obtain ⟨h1, h2⟩ := fits_one.1 h
  have hl : y.length = (n * bitsOf m + 7) / 8 := by rw [h1]; simp [Form.read, Form.mod]
  refine ⟨by simp [readMod, hl, count], ?_⟩
  have : ((unpack (bitsOf m) n y).map (Nat.cast : ℕ → ZMod m)).map ZMod.val = unpack (bitsOf m) n y := by
    rw [List.map_map]
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
    exact ZMod.val_cast_of_lt ((h2 x hx).resolve_left (NeZero.ne m))
  simp only [readMod, packMod, hl, count, this]; exact h1.symm
end
theorem fits_pack {m} [NeZero m] (v : List (ZMod m)) : Fits [.mod m v.length] (packMod v) := by
  have h : ∀ x ∈ v.map ZMod.val, x < 2 ^ bitsOf m := by simpa using fun x _ => val_lt_bits x
  have := unpack_pack h
  simp only [List.length_map] at this
  refine fits_one.2 ⟨by simp only [Form.read, Form.mod, packMod, this], fun x hx => .inr ?_⟩
  simp only [Form.read, Form.mod, packMod, this, List.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx; exact a.val_lt
theorem count_P (n : ℕ) : 8 * ((n * bitsOf P + 7) / 8) / bitsOf P = n := by rw [bitsOf_P]; omega
theorem count_q (n : ℕ) : 8 * ((n * bitsOf q + 7) / 8) / bitsOf q = n := by rw [bitsOf_q]; omega

@[simp] theorem length_le (w x) : (le w x).length = w := by simp [le]; omega
theorem le_inj {w x y} (hx : x < 256 ^ w) (hy : y < 256 ^ w) (h : le w x = le w y) : x = y := by
  have e : (256 : ℕ) ^ w = 2 ^ (8 * w) := by rw [pow_mul]; rfl
  have f z (hz : z < 256 ^ w) : unpack (8 * w) 1 (le w z) = [z] := by
    rw [le, Nat.mod_eq_of_lt hz]; exact unpack_pack (l := [z]) (by simpa [← e] using hz)
  have := f x hx; rw [h, f y hy] at this; simpa using this.symm
theorem leftEncode_inj {x y a b} (hx : x < 2 ^ 72) (hy : y < 2 ^ 72) (h : leftEncode x ++ a = leftEncode y ++ b) :
    x = y ∧ a = b := by
  have w z (hz : z < 2 ^ 72) : max 1 (Nat.clog 256 (z + 1)) < 256 ∧ z < 256 ^ max 1 (Nat.clog 256 (z + 1)) := by
    have : Nat.clog 256 (z + 1) ≤ 9 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
    exact ⟨by omega, (Nat.le_pow_clog (by norm_num) (z + 1)).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right ..))⟩
  simp only [leftEncode, List.cons_append, List.cons.injEq] at h
  have e : max 1 (Nat.clog 256 (x + 1)) = max 1 (Nat.clog 256 (y + 1)) := by
    have := congrArg Fin.val h.1
    rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (w x hx).1, Nat.mod_eq_of_lt (w y hy).1] at this
  obtain ⟨h1, h2⟩ := List.append_inj h.2 (by simp [e])
  have hy' := (w y hy).2
  rw [← e] at h1 hy'
  exact ⟨le_inj (w x hx).2 hy' (List.reverse_injective h1), h2⟩
theorem encode_cons (p ps) : encode (p :: ps) = leftEncode (8 * p.length) ++ (p ++ encode ps) := by simp [encode]
theorem encode_inj : ∀ {ps ps' : List Bytes}, (∀ p ∈ ps, p.length < 2 ^ 61) → (∀ p ∈ ps', p.length < 2 ^ 61) →
    ps.length = ps'.length → encode ps = encode ps' → ps = ps'
  | [], [], _, _, _, _ => rfl
  | p :: ps, p' :: ps', hl, hl', hn, h => by
    have := hl p List.mem_cons_self; have := hl' p' List.mem_cons_self
    rw [encode_cons, encode_cons] at h
    obtain ⟨h1, h2⟩ := leftEncode_inj (by omega) (by omega) h
    obtain ⟨rfl, h3⟩ := List.append_inj h2 (by omega)
    rw [encode_inj (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun x hx => hl' x (List.mem_cons_of_mem _ hx))
      (by simpa using hn) h3]
theorem decode_encode {ps : List Bytes} (h : ∀ p ∈ ps, p.length < 2 ^ 61) : decode ps.length (encode ps) = some ps := by
  have ex : ∃ ps' : List Bytes, ps'.length = ps.length ∧ encode ps' = encode ps ∧ ∀ p ∈ ps', p.length < 2 ^ 61 := ⟨ps, rfl, rfl, h⟩
  rw [decode, dif_pos ex]
  exact congrArg some (encode_inj h ex.choose_spec.2.2 ex.choose_spec.1.symm ex.choose_spec.2.1.symm).symm
theorem rising_counted {l : List ℕ} (hl : l.length < 256) (h : ∀ x ∈ l, x < 256) (hp : l.Pairwise (· < ·)) :
    rising (counted l) = some l := by
  have e : (l.map (Fin.ofNat 256)).map Fin.val = l := by
    rw [List.map_map]; exact (List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h x hx)).trans (List.map_id _)
  have p : (l.map (Fin.ofNat 256)).Pairwise (· < ·) := by
    rw [← e, List.pairwise_map] at hp; exact hp
  simp only [counted, rising, Fin.val_ofNat, Nat.mod_eq_of_lt hl, List.length_map, true_and, p, if_true, e]
theorem inverts : Inverts :=
  ⟨fun v => ⟨read_pack count_P v, fits_pack v⟩, fun v => ⟨read_pack count_q v, fits_pack v⟩, fun _ _ => pack_read count_P,
    fun _ => decode_encode, fun _ => rising_counted⟩

theorem padsCancel : PadsCancel := by
  intro O ps ch s input m n h
  set z := fun i => (ch i).zero O s input m n
  set N := ps.signers.length
  let x (i j : ℕ) : Fin n → ZMod m := filled m n ((ch i).shared O s input j)
  have hz i (hi : i < N) : z i = ∑ j ∈ Finset.range N, if i < j then x i j else if j < i then -x i j else 0 := by
    obtain ⟨h1, h2, h3, -⟩ := h i (List.mem_range.2 hi)
    simp only [z, Chan.zero, h3, if_true, h1, h2]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi)]
    simp only [lt_irrefl, if_false, zero_add, Parties.others, Parties.places]
    rw [← List.sum_toFinset _ (List.nodup_range.erase _)]
    refine Finset.sum_congr (by ext j; simp [List.Nodup.mem_erase_iff List.nodup_range, N]) fun j hj => ?_
    have := (Finset.mem_erase.1 hj).1
    split_ifs <;> first | rfl | omega
  have sym i j (hi : i < N) (hj : j < N) : x i j = x j i := by
    obtain ⟨h1, h2, -, h5⟩ := h i (List.mem_range.2 hi)
    obtain ⟨h1', h2', -⟩ := h j (List.mem_range.2 hj)
    simp only [x, Chan.shared, h1, h2, h1', h2', h5 j (List.mem_range.2 hj), min_comm, max_comm]
  have : ((ps.places .signers).map z).sum = ∑ i ∈ Finset.range N, z i := by
    rw [← List.sum_toFinset _ (by exact List.nodup_range)]; congr 1; ext; simp [Parties.places, N]
  rw [this, Finset.sum_congr rfl fun i hi => hz i (Finset.mem_range.1 hi)]
  have split i j : (if i < j then x i j else if j < i then -x i j else 0) =
      (if i < j then x i j else 0) - if j < i then x i j else 0 := by split_ifs <;> first | omega | simp
  simp only [split, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then x i j else 0), sub_eq_zero]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [sym i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)]
end Refine.MoulinUnaided.Wire
