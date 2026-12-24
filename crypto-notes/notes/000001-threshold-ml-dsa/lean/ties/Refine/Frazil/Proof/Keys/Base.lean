import Refine.Frazil.Statement.Keys
import Refine.Frazil.Proof.Profile
import Refine.SeedEngine.Proof.Keys
import Refine.Frazil.Proof.Keys.Delta
import Refine.SeedEngine.Proof.Wire
import Refine.SeedEngine.Proof.Wide
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Fq.Base
import Refine.Mldsa.Proof.Parts
/-! # Packed values, flattened arrays and the sizes of stored forms -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.key (Group Share)
open frazil.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA power2Round)
open Refine.Mldsa (vq AllRed IsMatrix Gives used matrixOf read)
open Refine.SeedEngine.Large (P RedP)

namespace Keys
theorem rows' : Rows := rows_holds
theorem numbers' : Numbers := numbers_holds
theorem large_P : seed_engine.large.P ⦃ r => r.val = P ⦄ := by
  unfold seed_engine.large.P
  step*
theorem umax (W : Words64) : Usize.max = 2 ^ 64 - 1 := Take.usize_max W

/-! ## Packed values -/
theorem le_number (b : Bytes) : le b.length (number b) = b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number b) / 256 = number b by omega, ih]
    congr 1
    exact Fin.ext (by simp [Fin.ofNat])
theorem split_succ (w c n : ℕ) : split w (c + 1) n = n % 2 ^ w :: split w c (n / 2 ^ w) := by
  simp only [split, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, pow_zero, Nat.div_one, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, pow_add, Nat.div_div_eq_div_mul, Nat.mul_comm]
theorem ofDigits_split (w c : ℕ) {n : ℕ} (h : n < 2 ^ (w * c)) : Nat.ofDigits (2 ^ w) (split w c n) = n := by
  induction c generalizing n with
  | zero => simp [split] at h ⊢; omega
  | succ c ih =>
    rw [split_succ, Nat.ofDigits_cons, ih, Nat.mod_add_div]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← pow_add]
    exact h
theorem split_ofDigits {w : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ w) : split w l.length (Nat.ofDigits (2 ^ w) l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (by simp)
    rw [List.length_cons, split_succ, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hx, Nat.zero_add, ih fun y hy => h y (by simp [hy])]
theorem split_lt (w c n : ℕ) : ∀ x ∈ split w c n, x < 2 ^ w := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.mod_lt _ (Nat.two_pow_pos w)
theorem split_length (w c n : ℕ) : (split w c n).length = c := by simp [split]
theorem pack_length (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := by simp [pack]
theorem number_pack {w : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ w) : number (pack w l) = Nat.ofDigits (2 ^ w) l := by
  have lt := Put.ofDigits_lt h
  rw [pack, number_le, Nat.mod_eq_of_lt]
  rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]
  exact lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_comm w]; omega))
theorem split_pack {w : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ w) : split w l.length (number (pack w l)) = l := by
  rw [number_pack h, split_ofDigits h]
theorem pack_inj {w : ℕ} {a b : List ℕ} (ha : ∀ x ∈ a, x < 2 ^ w) (hb : ∀ x ∈ b, x < 2 ^ w) (hl : a.length = b.length)
    (e : pack w a = pack w b) : a = b := by rw [← split_pack ha, e, hl, split_pack hb]
/-- Bytes with no fill bit are the packed form of their values. -/
theorem pack_split {w c : ℕ} {b : Bytes} (h : 8 * b.length = c * w) : pack w (split w c (number b)) = b := by
  have lt : number b < 2 ^ (w * c) := by
    have := number_lt b
    rw [Nat.mul_comm w, ← h, pow_mul]; exact this
  rw [pack, ofDigits_split _ _ lt, split_length, show (c * w + 7) / 8 = b.length by omega, le_number]
theorem unpackQ_some {c b l} (h : unpackQ c b = some l) : l.length = c ∧ (∀ x ∈ l, x < q) ∧ pack 23 l = b := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  unfold unpack at h1
  split at h1
  · rename_i e
    cases h1
    exact ⟨split_length .., by simpa using h2, by rw [pack, ofDigits_split _ _ e.2, split_length, ← e.1, le_number]⟩
  · cases h1
theorem unpackQ_pack {l : List ℕ} (h : ∀ x ∈ l, x < q) : unpackQ l.length (pack 23 l) = some l := by
  have h' : ∀ x ∈ l, x < 2 ^ 23 := fun x hx => (h x hx).trans (by norm_num)
  rw [unpackQ, unpack, if_pos ⟨pack_length .., number_pack h' ▸ Put.ofDigits_lt h'⟩, split_pack h']
  simpa [Option.filter] using h
theorem map_mod {w : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ w) : l.map (· % 2 ^ w) = l :=
  (List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h x hx)).trans (List.map_id _)
theorem nats_lt {ty : UScalarTy} {l : List (UScalar ty)} {m : ℕ} (h : ∀ x ∈ l, x.val < m) : ∀ y ∈ nats l, y < m := fun _ hy => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact h x hx
theorem nats_inj {ty : UScalarTy} {a b : List (UScalar ty)} (h : nats a = nats b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => UScalar.eq_of_val_eq e) h

/-! ## Lists of blocks of one length -/
theorem flat_length {α β : Type} {f : α → List β} {n : ℕ} {l : List α} (h : ∀ x ∈ l, (f x).length = n) : (l.flatMap f).length = n * l.length := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => n) h]; simp [Nat.mul_comm]
theorem flat_inj {α β : Type} {f : α → List β} {n : ℕ} {good : α → Prop} (hl : ∀ x, good x → (f x).length = n)
    (hi : ∀ x y, good x → good y → f x = f y → x = y) : ∀ {a b : List α}, (∀ x ∈ a, good x) → (∀ x ∈ b, good x) → a.length = b.length →
    a.flatMap f = b.flatMap f → a = b
  | [], [], _, _, _, _ => rfl
  | x :: a, y :: b, ha, hb, l, e => by
    obtain ⟨e1, e2⟩ := List.append_inj (by simpa using e : f x ++ a.flatMap f = f y ++ b.flatMap f)
      ((hl x (ha x (by simp))).trans (hl y (hb y (by simp))).symm)
    rw [hi x y (ha x (by simp)) (hb y (by simp)) e1,
      flat_inj hl hi (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) (by simpa using l) e2]
theorem take_succ_flat {α β : Type} [Inhabited α] (f : α → List β) (l : List α) {i : ℕ} (h : i < l.length) :
    (l.take (i + 1)).flatMap f = (l.take i).flatMap f ++ f l[i]! := by
  rw [List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem h, getElem!_pos l i h]; simp
theorem flat_chunks {α : Type} (n : ℕ) : ∀ (l : List (List α)) (y : List α), y.length = n * l.length →
    (∀ i (h : i < l.length), l[i] = (y.drop (n * i)).take n) → l.flatten = y
  | [], y, hy, _ => by simpa using hy.symm
  | x :: l, y, hy, h => by
    have := flat_chunks n l (y.drop n) (by rw [List.length_drop, hy, List.length_cons, Nat.mul_succ]; omega) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      rw [List.getElem_cons_succ] at this
      rw [this, List.drop_drop, Nat.mul_succ, Nat.add_comm]
    have h0 := h 0 (by simp)
    rw [List.flatten_cons, this, show x = _ from h0]; simp
theorem flattened {T : Type} {N : Usize} (s : Slice (Array T N)) (h : N.val * s.val.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = s.val.flatMap (·.val) ⦄ := by
  unfold core.slice.SliceArray.as_flattened
  have l : (s.val.flatMap (·.val)).length ≤ Usize.max := (flat_length fun x _ => x.property).trans_le h
  rw [dif_pos l, spec_ok, Slice.from_val]
theorem flattened_mut {T : Type} {N : Usize} (s : Slice (Array T N)) (h : N.val * s.val.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened_mut s ⦃ r back => r.val.length = N.val * s.val.length ∧
      ∀ y : Slice T, y.val.length = N.val * s.val.length → (back y).val.length = s.val.length ∧ (back y).val.flatMap (·.val) = y.val ⦄ := by
  unfold core.slice.SliceArray.as_flattened_mut
  step with flattened s h as ⟨r, hr⟩
  refine ⟨by rw [hr, flat_length fun x _ => x.property], fun y hy => ⟨by simp, ?_⟩⟩
  rw [List.flatMap_def]
  refine flat_chunks N.val _ _ (by simpa using hy) fun i hi => ?_
  have hi' : i < s.val.length := by simpa using hi
  have l : ((y.val.drop (N.val * i)).take N.val).length = N.val := by
    have := Nat.mul_le_mul_left N.val (show i + 1 ≤ s.val.length from hi')
    rw [List.length_take, List.length_drop, Nat.mul_succ] at *; omega
  simp only [Slice.from_val, List.getElem_map, List.getElem_mapIdx]
  split
  · simp
  · exact absurd l ‹_›
theorem push_byte (n : Usize) (h : n.val < 256) : le 1 n.val = [byte (UScalar.cast .U8 n)] := by
  rw [← le_one, UScalar.cast_val_eq, Nat.mod_eq_of_lt (show n.val < 2 ^ UScalarTy.U8.numBits from (by omega : _ < 2 ^ 8))]
theorem full_slice {T : Type} {N : Usize} (a : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
theorem vec_at {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ :=
  spec_mono (alloc.vec.Vec.index_usize_spec v i h) fun _ e => by rw [e, getElem!_pos]
theorem grown {a b : List U8} {x : Bytes} (h : bytes a = bytes b ++ x) : a.length = b.length + x.length := by
  simpa using congrArg List.length h

/-! ## Sizes -/
theorem sizes {p : Profile} (h : Tabled p) : p.n.val ≤ 25 ∧ 1 ≤ p.slots.val ∧ p.slots.val ≤ 9 ∧ storedLanes p ≤ 11 ∧ deg p ≤ 8 ∧ heldBits p ≤ 22 := by
  have := h.sizes; have := h.lanes_le; have := h.deg_le; have := heldBits_le p
  unfold storedLanes; split_ifs <;> omega
theorem _root_.Refine.Frazil.GroupOn.mono {R S : Profile → Prop} {g : Group} (h : GroupOn R g) (s : S g.profile) : GroupOn S g :=
  ⟨s, h.t, h.pk, h.tr, h.matrix, h.spare⟩
theorem _root_.Refine.Frazil.ShareOn.mono {R S : Profile → Prop} {sh : Share} (h : ShareOn R sh) (s : S sh.group.profile) : ShareOn S sh :=
  ⟨h.group.mono s, h.me, h.vectors⟩
theorem _root_.Refine.Frazil.Listed.read {p : Profile} (h : Listed p) : Read p := ⟨h.toTabled, h.unsigned, namedSet_zero h.bare.naming⟩
theorem profileBytes_length (p : Profile) : (profileBytes p).length = 5 := by simp [profileBytes]
theorem profile_inj {p p' : Profile} (h : Read p) (h' : Read p') (e : profileBytes p = profileBytes p') : p = p' :=
  profileBytes_on h.1 h'.1 (h.2.1.trans h'.2.1.symm) (h.2.2.trans h'.2.2.symm) e
/-! ## Keys of either kind -/
section
variable {on : Option seed_engine.family.Family} {k : seed_engine.keys.Keys}
theorem bare_plain (h : k.«seal» = none) : bare k = k := by cases k; cases h; rfl
theorem _root_.Refine.Frazil.EitherBy.bare (h : EitherBy on k) : FitBy on (Keys.bare k) := by
  rcases h with h | ⟨rfl, h⟩
  · rwa [bare_plain h.plain]
  · exact h.fit.by
theorem _root_.Refine.Frazil.EitherBy.marked (h : EitherBy on k) : Marked k := h.elim (·.marked) (·.2.marks.1)
theorem _root_.Refine.Frazil.EitherBy.valid (h : EitherBy on k) : Valid k.terms := h.bare.valid
theorem _root_.Refine.Frazil.EitherBy.me (h : EitherBy on k) : k.me.val < k.terms.n.val := h.bare.me
theorem _root_.Refine.Frazil.EitherBy.pairs (h : EitherBy on k) : k.pairs.val.length = k.terms.n.val := h.bare.pairs
theorem _root_.Refine.Frazil.EitherBy.plain (h : EitherBy on k) (e : k.«seal» = none) : FitBy on k := bare_plain e ▸ h.bare
instance : Coe (FitBy on k) (EitherBy on k) := ⟨.inl⟩
theorem _root_.Refine.SeedEngine.Fit.eitherBy (h : Fit k) : EitherBy none k := .inl h.by
theorem _root_.Refine.SeedEngine.Either.by (h : Either k) : EitherBy none k := .inr ⟨rfl, h⟩
theorem keptOf_plain (e : k.«seal» = none) : keptOf k = stored k := by simp [keptOf, e]
theorem ownOf_plain (sh : Share) (e : k.«seal» = none) : ownOf sh k = none := by simp [ownOf, e]
theorem kept_spec (W : Words64) (h : EitherBy on k) (e : k.«seal».isSome) : seed_engine.keys.Keys.digest k ⦃ r => bytes r.val.val = Seal.delta k ⦄ :=
  let ⟨_, e⟩ := Option.isSome_iff_exists.1 e; delta_spec W h.bare h.marked e
theorem keys_sealed (k : seed_engine.keys.Keys) : seed_engine.sealed.Keys.sealed k = ok k.«seal».isSome := sealed_eq k
end
/-- The bytes of one plane, and of all vectors. -/
def planeBytes (p : Profile) : ℕ := deg p * 352 * heldBits p
def vectorSize (p : Profile) : ℕ := storedLanes p * 3680 + p.slots.val * planeBytes p + 784
theorem plane_le {p : Profile} (h : Tabled p) : planeBytes p ≤ 61952 := by
  obtain ⟨-, -, -, -, a, b⟩ := sizes h
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right 352 a) b).trans (by norm_num)
theorem vectorSize_le {p : Profile} (h : Tabled p) : vectorSize p < 2 ^ 20 := by
  obtain ⟨-, -, a, b, -⟩ := sizes h
  have := Nat.mul_le_mul a (plane_le h)
  unfold vectorSize; omega
theorem plane_eq (p : Profile) : (deg p * 2816 * heldBits p + 7) / 8 = planeBytes p := by
  rw [show deg p * 2816 * heldBits p = 8 * planeBytes p by unfold planeBytes; ring]; omega
theorem vectorBytes_length {sh : Share} (h : FitVectors sh.group.profile sh.lanes.val sh.ring.val sh.gamma.val) :
    (vectorBytes sh).length = vectorSize sh.group.profile := by
  rw [vectorBytes, List.length_append, List.length_append,
    flat_length (n := 3680) fun x hx => by rw [pack_length, nats_length, (h.lane.2 x hx).1],
    flat_length (n := planeBytes sh.group.profile) fun x hx => by rw [pack_length, nats_length, (h.ring.2 x hx).1, plane_eq],
    pack_length, nats_length, h.gamma.1, h.lane.1, h.ring.1, vectorSize, Nat.mul_comm 3680, Nat.mul_comm (planeBytes _)]
theorem both_val : profile.BOTH.val = 2816 := by unfold profile.BOTH; rfl
theorem gamma_val : profile.GAMMA.val = 128 := by unfold profile.GAMMA; rfl
theorem five_val : profile.PROFILE_BYTES.val = 5 := by unfold profile.PROFILE_BYTES; rfl
theorem vector_bytes_spec (W : Words64) (p : Profile) (h : Tabled p) : key.vector_bytes p ⦃ r => r.val = vectorSize p ⦄ := by
  unfold key.vector_bytes
  obtain ⟨-, -, -, small, -, -, held, -⟩ := numbers' W p h
  have lane := stored_lanes_on h
  obtain ⟨-, -, s9, l9, d8, h22⟩ := sizes h
  have := umax W
  have := both_val
  have := gamma_val
  have pl := plane_le h
  have := Nat.mul_le_mul s9 pl
  step with lane as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  step with small as ⟨e, he⟩
  have hm := he.2.1
  step as ⟨c, hc⟩
  rw [both_val] at hc
  step with held as ⟨w, hw⟩
  step with Wide.bytes_spec W c w (by omega) (by omega) as ⟨n, hn⟩
  rw [hc, hm, hw, plane_eq] at hn
  step as ⟨a5, h5⟩
  step as ⟨a6, h6⟩
  step with Wide.bytes_spec W profile.GAMMA 49#usize (by omega) (by simp) as ⟨g, hg⟩
  step as ⟨r, hr⟩
  rw [hr, h6, h5, ha1, ha, hn, hg, vectorSize]
  simp [gamma_val]
end Keys

@[step] theorem group_bytes_spec : key.GROUP_BYTES ⦃ r => r.val = 4645 ⦄ := by
  unfold key.GROUP_BYTES
  have := Keys.five_val
  have := @usize_big
  step*
theorem caps_val : nats key.CAPS.val = [138100, 1912958658] := by unfold key.CAPS; rfl

end Refine.Frazil.Proof
