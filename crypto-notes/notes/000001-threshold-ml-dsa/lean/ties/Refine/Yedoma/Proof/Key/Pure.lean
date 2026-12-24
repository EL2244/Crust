import Refine.Yedoma.Statement.Key
import Refine.Yedoma.Proof.Profile
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Wire
/-! # Byte forms of groups and shares -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open _root_.seed_engine (keys.Keys Abort)
open Refine.SeedEngine (Matches Words64 orOrder orElse pack split unpack unpackQ digest Either originBytes)
open Refine.SeedEngine.Seal (delta)
open Refine.SeedEngine.Proof
open Common (Bytes q)

theorem key_val : profile.KEY.val = 2816 := by simp [profile.KEY]
@[step] theorem group_bytes_spec : key.GROUP_BYTES ⦃ r => r.val = 4584 ⦄ := by
  unfold key.GROUP_BYTES
  step*

/-! ## Packed values -/
@[simp] theorem pack_length (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := by simp [pack]
theorem split_length (w n x : ℕ) : (split w n x).length = n := by rw [split, List.length_map, List.length_range]
theorem number_append (a b : Bytes) : number (a ++ b) = number a + 256 ^ a.length * number b := by
  simp [number, Nat.ofDigits_append]
theorem pow_bytes {n m : ℕ} (h : n = 8 * m) : (2 : ℕ) ^ n = 256 ^ m := by rw [h, pow_mul]; norm_num
theorem pack_append {w m : ℕ} {a : List ℕ} (b : List ℕ) (hm : a.length * w = 8 * m) (ha : ∀ x ∈ a, x < 2 ^ w) :
    pack w (a ++ b) = pack w a ++ pack w b := by
  have lt := Put.ofDigits_lt ha
  have e : (2 ^ w) ^ a.length = 256 ^ m := by rw [← pow_mul]; exact pow_bytes (by rw [mul_comm]; exact hm)
  rw [pow_mul, e] at lt
  have p : 0 < 256 ^ m := by positivity
  simp only [pack, List.length_append, Nat.ofDigits_append, e]
  rw [show ((a.length + b.length) * w + 7) / 8 = m + (b.length * w + 7) / 8 by rw [add_mul, hm]; omega, Put.le_add, Put.le_high,
    show (a.length * w + 7) / 8 = m by omega, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt lt, zero_add]
theorem digit_of {B : ℕ} (hB : 0 < B) (R : ℕ) : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), (∀ x ∈ l, x < B) →
    (Nat.ofDigits B l + B ^ l.length * R) / B ^ i % B = l[i]
  | x :: l, 0, _, h => by
    have := h x (by simp)
    simp only [Nat.ofDigits_cons, List.length_cons, pow_zero, Nat.div_one, List.getElem_cons_zero]
    rw [pow_succ', mul_assoc, add_assoc, ← mul_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
  | x :: l, i + 1, hi, h => by
    have := h x (by simp)
    simp only [Nat.ofDigits_cons, List.length_cons, List.getElem_cons_succ]
    rw [pow_succ' B l.length, mul_assoc, add_assoc, ← mul_add, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt this, zero_add]
    exact digit_of hB R l i (by simpa using hi) fun y hy => h y (by simp [hy])
theorem number_pack {w m : ℕ} {l : List ℕ} (hm : l.length * w = 8 * m) (h : ∀ x ∈ l, x < 2 ^ w) :
    number (pack w l) = Nat.ofDigits (2 ^ w) l := by
  have lt := Put.ofDigits_lt h
  rw [pow_bytes (n := w * l.length) (m := m) (by rw [mul_comm]; exact hm)] at lt
  rw [pack, number_le, show (l.length * w + 7) / 8 = m by omega, Nat.mod_eq_of_lt lt]
theorem split_pack {w m n : ℕ} {l : List ℕ} (rest : Bytes) (hl : l.length = n) (hm : n * w = 8 * m) (h : ∀ x ∈ l, x < 2 ^ w) :
    split w n (number (pack w l ++ rest)) = l := by
  subst hl
  have e : 256 ^ (pack w l).length = (2 ^ w) ^ l.length := by
    rw [pack_length, show (l.length * w + 7) / 8 = m by omega, ← pow_mul]; exact (pow_bytes (by rw [mul_comm]; exact hm)).symm
  rw [number_append, number_pack hm h, e]
  refine List.ext_getElem (by simp [split]) fun i _ hi => ?_
  simp only [split, List.getElem_map, List.getElem_range]
  rw [pow_mul]; exact digit_of (by positivity) _ l i hi h
theorem q_lt : q < 2 ^ 23 := by decide
theorem unpackQ_pack {n m : ℕ} {l : List ℕ} (h : Residues q n l) (hm : n * 23 = 8 * m) : unpackQ n (pack 23 l) = some l := by
  have s : ∀ x ∈ l, x < 2 ^ 23 := fun x hx => (h.2 x hx).trans q_lt
  have e := split_pack [] h.1 hm s
  rw [List.append_nil] at e
  have lt := Put.ofDigits_lt s
  rw [unpackQ, unpack, if_pos ⟨by rw [pack_length, h.1], by rw [number_pack (h.1 ▸ hm) s, ← h.1]; exact lt⟩, e, Option.filter_some,
    if_pos (by simpa using h.2)]
theorem unpackQ_residues {n b l} (h : unpackQ n b = some l) : Residues q n l := by
  refine ⟨Take.unpackQ_length h, ?_⟩
  rw [unpackQ, Option.filter_eq_some_iff] at h
  simpa using h.2

/-! ## Digests -/
theorem array_ext {α : Type} {N : Usize} {a b : Array α N} (h : a.val = b.val) : a = b := Aeneas.Std.Array.ext _ _ h
theorem bytes_tagOf {b : Bytes} (h : 64 ≤ b.length) : bytes (tagOf b).val = b.take 64 := by
  refine (show _ = List.ofFn (n := 64) (fix 64 b) from bytes_arr 64#usize (fix 64 b)).trans ?_
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_take]; omega) fun i h1 h2 => ?_
  rw [List.length_ofFn] at h1
  rw [List.getElem_ofFn, List.getElem_take, fix, List.getD_eq_getElem _ _ (show i < b.length by omega)]
theorem tagOf_eq {a : Tag} {b : Bytes} (h : bytes a.val = b.take 64) : tagOf b = a := by
  have l : 64 ≤ b.length := by
    have := congrArg List.length h
    simp at this; omega
  exact array_ext (bytes_injective (by rw [bytes_tagOf l, h]))
theorem tagOf_bytes (a : Tag) (rest : Bytes) : tagOf (bytes a.val ++ rest) = a :=
  tagOf_eq (List.take_left' (by simp)).symm
theorem tagOf_nil : tagOf [] = Array.repeat 64#usize 0#u8 := by
  refine array_ext (bytes_injective ?_)
  refine (show _ = List.ofFn (n := 64) (fix 64 []) from bytes_arr 64#usize (fix 64 [])).trans ?_
  rw [show (Array.repeat 64#usize 0#u8).val = List.replicate 64 0#u8 from Array.repeat_val .., bytes, List.map_replicate, ← List.ofFn_const]
  rfl

/-! ## Polynomials end to end -/
@[simp] theorem flat_nil : flat [] = [] := rfl
@[simp] theorem flat_cons (a : Mldsa.Poly) (v) : flat (a :: v) = nats a.val ++ flat v := rfl
theorem flat_append (u v : List Mldsa.Poly) : flat (u ++ v) = flat u ++ flat v := by simp [flat]
@[simp] theorem group_flat_length (v : List Mldsa.Poly) : (flat v).length = 256 * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [ih]; omega
theorem flat_get : ∀ (v : List Mldsa.Poly) (i j : ℕ), i < v.length → j < 256 → (flat v)[256 * i + j]! = ((v[i]!).val[j]!).val
  | a :: v, 0, j, _, hj => by
    have l : j < a.val.length := by simpa using hj
    rw [flat_cons, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj)]
    simp [nats, List.getElem?_eq_getElem l]
  | a :: v, i + 1, j, hi, hj => by
    have := flat_get v i j (by simpa using hi) hj
    simp only [List.getElem!_eq_getElem?_getD] at this ⊢
    rw [flat_cons, List.getElem?_append_right (by simp; omega)]
    simpa [show 256 * (i + 1) + j - 256 = 256 * i + j by omega] using this
theorem vq_flat (v : List Mldsa.Poly) (n : ℕ) (h : n ≤ v.length) : Mldsa.vq v n = polys n (flat v) := by
  unfold Mldsa.vq polys Mldsa.rq
  refine congrArg Vector.ofFn (funext fun i => congrArg Vector.ofFn (funext fun j => ?_))
  rw [flat_get v i j (by omega) j.2]
theorem allRed_iff {v : List Mldsa.Poly} : Mldsa.AllRed v v.length ↔ ∀ x ∈ flat v, x < q := by
  constructor
  · intro h x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < 256 * v.length := by simpa using hk
    have := h.2 (k / 256) (by omega) (k % 256) (by omega)
    rw [← flat_get v _ _ (by omega) (by omega), show 256 * (k / 256) + k % 256 = k by omega, getElem!_pos (flat v) k hk] at this
    exact this
  · refine fun h => ⟨le_rfl, fun i hi j hj => ?_⟩
    have hk : 256 * i + j < (flat v).length := by simp; omega
    rw [← flat_get v i j hi hj, getElem!_pos (flat v) _ hk]
    exact h _ (List.getElem_mem hk)

/-! ## Round trips -/
theorem Profile.bytes_length (p : Profile) : p.bytes.length = 8 := by simp [Profile.bytes]
theorem Group.bytes_length' {G : Group} (h : G.rho.length = 32) (ht : G.t.length = 1536) : G.bytes.length = 4584 := by
  simp [Group.bytes, Profile.bytes_length, h, ht]
theorem Group.bytes_length {G : Group} (h : G.Formed) : G.bytes.length = 4584 := Group.bytes_length' h.2.1 h.2.2.1.1
theorem Group.decode_bytes (G : Group) (h : G.Formed) : Group.decode G.bytes = .ok G := by
  obtain ⟨p, holders, kid, rho, t⟩ := G
  have hl := Group.bytes_length h
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3
  have l8 := Profile.bytes_length p
  have e8 : (Group.bytes ⟨p, holders, kid, rho, t⟩).take 8 = p.bytes := by
    simp only [Group.bytes, List.append_assoc]; exact List.take_left' l8
  have d8 : (Group.bytes ⟨p, holders, kid, rho, t⟩).drop 8 = Rust.bytes holders.val ++ (Rust.bytes kid.val ++ (rho ++ pack 23 t)) := by
    simp only [Group.bytes, List.append_assoc]; exact List.drop_left' l8
  have d72 : (Group.bytes ⟨p, holders, kid, rho, t⟩).drop 72 = Rust.bytes kid.val ++ (rho ++ pack 23 t) := by
    rw [show 72 = 8 + 64 from rfl, ← List.drop_drop, d8]; exact List.drop_left' (by simp)
  have d136 : (Group.bytes ⟨p, holders, kid, rho, t⟩).drop 136 = rho ++ pack 23 t := by
    rw [show 136 = 72 + 64 from rfl, ← List.drop_drop, d72]; exact List.drop_left' (by simp)
  have d168 : (Group.bytes ⟨p, holders, kid, rho, t⟩).drop 168 = pack 23 t := by
    rw [show 168 = 136 + 32 from rfl, ← List.drop_drop, d136]; exact List.drop_left' h2
  rw [Group.decode, if_neg (by simp [hl]), e8, d8, d72, d136, d168, Profile.decode_bytes h1, unpackQ_pack (m := 4416) h3 rfl,
    tagOf_bytes, tagOf_bytes, List.take_left' h2]
  simp only [orElse, Bind.bind, Except.bind]
  rw [if_pos h4]; rfl
theorem drop_rows : ∀ (l : List (List ℕ)) (i : ℕ), (∀ x ∈ l, x.length = 2816) →
    (l.flatMap (pack 10)).drop (3520 * i) = (l.drop i).flatMap (pack 10)
  | _, 0, _ => rfl
  | [], _ + 1, _ => by simp
  | x :: l, i + 1, h => by
    have e : (pack 10 x).length = 3520 := by rw [pack_length, h x (by simp)]
    rw [List.flatMap_cons, show 3520 * (i + 1) = 3520 + 3520 * i by omega, ← List.drop_drop, List.drop_left' e, List.drop_succ_cons]
    exact drop_rows l i fun y hy => h y (by simp [hy])
theorem rows_length : ∀ (l : List (List ℕ)), (∀ x ∈ l, x.length = 2816) → (l.flatMap (pack 10)).length = 3520 * l.length
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.length_append, pack_length, h x (by simp), rows_length l fun y hy => h y (by simp [hy])]
    simp; omega
theorem Share.vectors_length {s : Share} (h : s.Formed) : s.vectors.length = 352 * (23 + 10 * s.group.profile.slots) := by
  rw [Share.vectors, List.length_append, pack_length, h.2.2.1.1, rows_length _ fun x hx => (h.2.2.2.2 x hx).1, h.2.2.2.1]; omega
theorem Share.ofVectors_vectors (s : Share) (h : s.Formed) :
    Share.ofVectors s.group s.me s.vectors = .ok { s with origin := .Run, setup := tagOf [] } := by
  have hl := Share.vectors_length h
  obtain ⟨-, h2, h3, h4, h5⟩ := h
  have e1 : split 23 2816 (number s.vectors) = s.long := split_pack (m := 8096) _ h3.1 rfl fun x hx => (h3.2 x hx).trans q_lt
  have e2 : ((List.range s.group.profile.slots).map fun i => split 10 2816 (number (s.vectors.drop (352 * (23 + 10 * i))))) = s.short := by
    refine List.ext_getElem (by simp [h4]) fun i _ hi => ?_
    have m := h5 _ (List.getElem_mem hi)
    simp only [List.getElem_map, List.getElem_range]
    rw [show 352 * (23 + 10 * i) = 8096 + 3520 * i by omega, ← List.drop_drop, Share.vectors,
      List.drop_left' (by rw [pack_length, h3.1]), drop_rows _ _ fun x hx => (h5 x hx).1, List.drop_eq_getElem_cons hi, List.flatMap_cons]
    exact split_pack (m := 3520) _ m.1 rfl fun x hx => (m.2 x hx).trans (by decide)
  simp only [Share.ofVectors, e1, e2]
  rw [if_pos ⟨h2, hl, h3.2, fun l hl => (h5 l hl).2⟩]
theorem Share.ofVectors_formed {G : Group} {me b s} (hG : G.Formed) (h : Share.ofVectors G me b = .ok s) :
    s.Formed ∧ s.group = G ∧ s.me = me ∧ s.setup = tagOf [] := by
  simp only [Share.ofVectors] at h
  have l1 := split_length 23 2816 (number b)
  have l2 : ∀ l ∈ (List.range G.profile.slots).map fun i => split 10 2816 (number (b.drop (352 * (23 + 10 * i)))), l.length = 2816 := by
    intro l hl
    obtain ⟨i, -, e⟩ := List.mem_map.1 hl
    rw [← e]; exact split_length ..
  have l3 : ((List.range G.profile.slots).map fun i => split 10 2816 (number (b.drop (352 * (23 + 10 * i))))).length = G.profile.slots := by
    rw [List.length_map, List.length_range]
  generalize split 23 2816 (number b) = long at *
  generalize ((List.range G.profile.slots).map fun i => split 10 2816 (number (b.drop (352 * (23 + 10 * i))))) = short at *
  split at h
  · rename_i c
    obtain rfl := Except.ok.inj h
    exact ⟨⟨hG, c.1, ⟨l1, c.2.2.1⟩, l3, fun l hl => ⟨l2 l hl, c.2.2.2 l hl⟩⟩, rfl, rfl, rfl⟩
  · cases h
theorem originOf_bytes (o) : originOf (originBytes o) = .ok o := by
  have h : ∃ x, originBytes x = originBytes o := ⟨o, rfl⟩
  rw [originOf, dif_pos h, Store.originBytes_inj h.choose_spec]
theorem Share.body_length {s : Share} (h : s.Formed) : s.body.length = 4650 + 352 * (23 + 10 * s.group.profile.slots) := by
  simp [Share.body, Group.bytes_length h.1, Share.vectors_length h, Store.originBytes_length]; omega
theorem Share.bytes_length {s : Share} (h : s.Formed) : s.bytes.length = 4714 + 352 * (23 + 10 * s.group.profile.slots) := by
  simp [Share.bytes, Share.body_length h]; omega
theorem Share.bound_length (s : Share) (l) : (s.bound l).length = 64 := by simp [Share.bound, digest, Mldsa.read]
theorem Share.bind_fits {s : Share} {k} (o) (h : s.Matches k) : (s.bind o (delta k)).Fits k :=
  ⟨h, (bytes_tagOf (Share.bound_length ..).ge).trans (List.take_of_length_le (Share.bound_length ..).le)⟩
theorem Share.decode_bytes (s : Share) (h : s.Formed) : Share.decode s.bytes = .ok s := by
  have hl := Share.bytes_length h
  have lg := Group.bytes_length h.1
  have lv := Share.vectors_length h
  have lo := Store.originBytes_length s.origin
  have hme : s.me < 256 := by have := h.2.1; have := h.1.1.sizes; omega
  have e1 : s.bytes.take 4584 = s.group.bytes := by simp only [Share.bytes, Share.body, List.append_assoc]; exact List.take_left' lg
  have d1 : s.bytes.drop 4584 = le 1 s.me ++ (s.vectors ++ (originBytes s.origin ++ Rust.bytes s.setup.val)) := by
    simp only [Share.bytes, Share.body, List.append_assoc]; exact List.drop_left' lg
  have e2 : s.bytes[4584]!.val = s.me := by
    have : s.bytes[4584]? = (s.bytes.drop 4584)[0]? := by simp
    rw [List.getElem!_eq_getElem?_getD, this, d1]
    simp [le, Nat.mod_eq_of_lt hme]
  have d2 : s.bytes.drop 4585 = s.vectors ++ (originBytes s.origin ++ Rust.bytes s.setup.val) := by
    rw [show 4585 = 4584 + 1 from rfl, ← List.drop_drop, d1]; exact List.drop_left' (by simp)
  have d3 : s.bytes.drop (s.bytes.length - 129) = originBytes s.origin ++ Rust.bytes s.setup.val := by
    rw [show s.bytes.length - 129 = 4585 + s.vectors.length by omega, ← List.drop_drop, d2]; exact List.drop_left' rfl
  have d4 : s.bytes.drop (s.bytes.length - 64) = Rust.bytes s.setup.val := by
    rw [show s.bytes.length - 64 = s.bytes.length - 129 + 65 by omega, ← List.drop_drop, d3]; exact List.drop_left' lo
  rw [Share.decode, if_neg (by omega), e1, e2, d2, d3, d4, Group.decode_bytes _ h.1, List.take_left' (by omega), List.take_left' lo]
  simp only [Bind.bind, Except.bind, Share.ofVectors_vectors s h, originOf_bytes]
  have := tagOf_bytes s.setup []
  rw [List.append_nil] at this
  rw [this]; rfl

end Refine.Yedoma
