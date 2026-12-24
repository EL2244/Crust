import Refine.RimeEarned.Proof.Groups.Record
import Refine.RimeEarned.Proof.Groups.Body
import Refine.RimeEarned.Proof.Groups.Deal.Grid
import Refine.Mldsa.Proof.EncodeBase
/-! # The store, the keyed tag and the place of a party -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
open Deal Signed
omit [rime_earned.Ext] in
theorem Deal.holding_length (h3 : Three ρ) {i : ℕ} (hi : i < ρ.N) : (holding ρ (2 ^ i)).length = seeds ρ := by
  have n := h3.nums
  have a32 : all ρ.N < 2 ^ 32 := lt_of_bits fun u b => by rw [testBit_all, decide_eq_true_iff] at b; omega
  have sub : 2 ^ i &&& all ρ.N = 2 ^ i := sub_iff.2 fun u b => by
    rw [Nat.testBit_two_pow, decide_eq_true_iff] at b; rw [testBit_all, decide_eq_true_iff]; omega
  have bits (u : ℕ) : (all ρ.N ^^^ 2 ^ i).testBit u = ((all ρ.N).testBit u && !(2 ^ i).testBit u) := by
    rw [Nat.testBit_xor, testBit_all, Nat.testBit_two_pow]
    by_cases c : i = u
    · subst c; simp [hi]
    · simp [c]
  have one : size (2 ^ i) = 1 := size_pow (by omega)
  have e : size (all ρ.N ^^^ 2 ^ i) = ρ.N - 1 := by
    have := size_or (A := 2 ^ i) (B := all ρ.N ^^^ 2 ^ i) (bits_ext fun u => by
      rw [Nat.testBit_and, bits]; cases (2 ^ i).testBit u <;> simp)
    rw [show 2 ^ i ||| (all ρ.N ^^^ 2 ^ i) = all ρ.N from bits_ext fun u => by
      have := sub_iff.1 sub u
      rw [Nat.testBit_or, bits]; revert this; cases (2 ^ i).testBit u <;> simp, one] at this
    have z : size (all ρ.N) = ρ.N := by rw [size, members_all (by omega), List.length_range]
    omega
  rw [holding, filter_ordered a32 sub (by omega) bits, List.length_map, ordered_length, e, one, seeds]
theorem Deal.keys_spec {v k pair share} (h3 : Three k.ρ) (hv : HasBody v k pair share) (i room : Usize) (hi : i.val = k.i ∧ k.i < k.ρ.N) :
    groups.store.Body.keys v i room ⦃ r => bytes r.val = ((List.range k.ρ.N).erase k.i).flatMap pair ∧ r.val.length = 32 * (k.ρ.N - 1) ⦄ := by
  have := @usize_big
  have n := h3.nums
  have lp : v.pairs.val.length = k.ρ.N := hv.pairs.1
  unfold groups.store.Body.keys groups.store.Body.keys_loop
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine index_loop _ (fun j (r : alloc.vec.Vec U8) => bytes r.val = ((List.range j).erase k.i).flatMap pair ∧
    r.val.length = 32 * (if k.i < j then j - 1 else j)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' r hj en ⟨a1, a2⟩
    have hj : j.val < k.ρ.N := by simpa [lp] using hj
    unfold groups.store.Body.keys_loop.body
    simp only [en, bind_tc_ok, lift]
    show (if (j != i) = true then _ else _) ⦃ _ ⦄
    by_cases c : j.val = k.i
    · rw [if_neg (c := (j != i) = true) (by simp [UScalar.eq_equiv, c, hi.1])]
      refine (spec_ok _).2 ⟨_, rfl, ?_, by rw [a2]; split_ifs <;> omega⟩
      rw [a1, List.range_succ, c, List.erase_append_right _ (by simp), List.erase_of_not_mem (by simp)]; simp
    · rw [if_pos (c := (j != i) = true) (by simp [UScalar.eq_equiv, c, hi.1])]
      refine spec_bind (vec_index _ j (by omega)) fun a ha => ?_
      refine spec_bind (append_spec r _ (by rw [array_len, a2]; split_ifs <;> simp <;> omega)) fun w ⟨hw, lw⟩ => (spec_ok _).2
        ⟨_, rfl, ?_, by rw [lw, array_len, a2]; split_ifs <;> simp <;> omega⟩
      rw [hw, a1, Array.val_to_slice, ha, hv.pairs.2 _ hj c, List.range_succ, List.erase_append]
      split_ifs with d
      · simp
      · rw [List.erase_of_not_mem d, List.erase_of_not_mem (by simpa using Ne.symm c)]; simp
  · rintro it it' r en ⟨a1, a2⟩
    unfold groups.store.Body.keys_loop.body
    simp only [en, bind_tc_ok]
    simp only [vec_len_val, lp] at a1 a2
    exact (spec_ok _).2 ⟨_, rfl, a1, by rw [a2, if_pos hi.2]⟩
theorem Deal.join_loop (v : alloc.vec.Vec (Array U8 32#usize)) (out : alloc.vec.Vec U8) (h : out.val.length + 32 * v.val.length ≤ 2 ^ 20) :
    groups.store.Body.bytes_loop0 ⟨0#usize, v.len⟩ v out
      ⦃ r => bytes r.val = bytes out.val ++ (v.val.map (bytes ·.val)).flatten ∧ r.val.length = out.val.length + 32 * v.val.length ⦄ := by
  have := @usize_big
  unfold groups.store.Body.bytes_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ ((v.val.take j).map (bytes ·.val)).flatten ∧
    r.val.length = out.val.length + 32 * j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' r hj en ⟨a1, a2⟩
    have hj : j.val < v.val.length := by simpa using hj
    unfold groups.store.Body.bytes_loop0.body
    simp only [en, bind_tc_ok, lift]
    refine spec_bind (vec_index _ j hj) fun a ha => ?_
    refine spec_bind (append_spec r _ (by rw [array_len, a2]; simp; omega)) fun w ⟨hw, lw⟩ => (spec_ok _).2
      ⟨_, rfl, ?_, by rw [lw, array_len, a2]; simp; omega⟩
    rw [hw, a1, Array.val_to_slice, ha, take_succ_get _ _ hj]; simp
  · rintro it it' r en ⟨a1, a2⟩
    unfold groups.store.Body.bytes_loop0.body
    simp only [en, bind_tc_ok]
    simp only [vec_len_val, List.take_length] at a1 a2
    exact (spec_ok _).2 ⟨_, rfl, a1, a2⟩
theorem Deal.pack_loop (w : alloc.vec.Vec Poly) {y} (hw : Words 7 w.val y) (hy : ∀ p < 1792, y p < 2 ^ 20) (out : alloc.vec.Vec U8)
    (e a : Usize) (he : e.val = 7) (ha : a.val + 4480 = out.val.length) :
    groups.store.Body.bytes_loop1 ⟨0#usize, e⟩ w out a ⦃ r => Mldsa.Written r.val out.val a.val (packed 20 7 y) ⦄ := by
  have lw : w.val.length = 7 := hw.1
  have : out.val.length ≤ Usize.max := out.property
  unfold groups.store.Body.bytes_loop1
  refine index_loop _ (fun j (z : alloc.vec.Vec Poly × alloc.vec.Vec U8) => z.1 = w ∧
    Mldsa.Written z.2.val out.val a.val (packed 20 j y)) _ _ _ _ (by simp) ⟨rfl, Mldsa.Written.nil _ (by show _ ≤ out.val.length; omega)⟩ ?_ ?_
  · rintro l it it' ⟨w', u⟩ hl en ⟨a1, a2⟩
    dsimp only at a1 a2
    have hl : l.val < 7 := he ▸ hl
    unfold groups.store.Body.bytes_loop1.body
    simp only [en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, a1]
    refine spec_bind (vec_index w l (by omega)) fun z hz => ?_
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    refine spec_bind (pack_next (z := u.slice) 20#u32 (by decide) a2 z (fun c hc => ?_) (fun c hc => hz ▸ hw.at hl hc) i1
      (by show _ = _ + 640 * _; omega) (by show _ + 640 ≤ _; omega)) fun s hs => (spec_ok _).2 ⟨_, rfl, rfl, hs⟩
    have := hy (256 * l.val + c) (by omega)
    rw [← hw.at hl hc, ← hz] at this
    exact_mod_cast this
  · rintro it it' ⟨w', u⟩ en ⟨a1, a2⟩
    unfold groups.store.Body.bytes_loop1.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, he ▸ a2⟩
theorem Deal.bytes_spec {c v k pair share} (hc : IsClass c k.ρ) (hv : HasBody v k pair share) (i : Usize) (hi : i.val = k.i ∧ k.i < k.ρ.N) :
    groups.store.Body.bytes v c i ⦃ r => bytes r.val = ((List.range k.ρ.N).erase k.i).flatMap pair ++ k.own ++
      (holding k.ρ (2 ^ k.i)).flatMap k.shared ++ packed 20 k.ρ.l share ++ bytes v.drawn.val ∧ r.val.length = storeLen k.ρ - 48 ⦄ := by
  have := @usize_big
  have n := hc.three.nums
  have ls : v.seeds.shared.val.length = seeds k.ρ := by simpa [holding_length hc.three hi.2] using congrArg List.length hv.shared
  unfold groups.store.Body.bytes
  refine spec_bind (size_spec hc) fun room _ => spec_bind (keys_spec hc.three hv i room hi) fun o ⟨o1, o2⟩ => ?_
  simp only [whole_index, bind_tc_ok]
  refine spec_bind (append_spec o _ (by rw [array_len, o2]; simp; omega)) fun o' ⟨ho, lo⟩ => ?_
  have lo : o'.val.length = 32 * k.ρ.N := by rw [lo, array_len, o2]; simp; omega
  refine spec_bind (join_loop _ o' (by omega)) fun v2 ⟨e2, l2⟩ => spec_bind (class_l hc) fun l hl => ?_
  have l2' : v2.len.val = v2.val.length := by simp
  have b2 : v2.val.length ≤ 2 ^ 20 := by omega
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have h5 : i5.val = v2.val.length + 4480 := by simpa [h4, hl] using h5
  step as ⟨v3, e3⟩
  obtain ⟨t, e3, lt⟩ : ∃ t, v3.val = v2.val ++ t ∧ t.length = 4480 := by
    rw [e3, h5]; generalize 4480 = g; exact ⟨List.replicate g 0#u8, by simp [List.resize], by simp⟩
  refine spec_bind (class_l hc) fun l' hl' => spec_bind (pack_loop _ hv.share.1 hv.share.2 v3 l' _ hl' (by rw [e3, List.length_append]; omega)) fun v4 e4 => ?_
  have l4 : v4.val.length = v2.val.length + 4480 := by rw [e4.length, e3, List.length_append, lt]
  refine spec_bind (append_spec v4 _ (by rw [array_len, l4]; simp; omega)) fun v5 ⟨e5, l5⟩ => (spec_ok _).2
    ⟨?_, by rw [l5, array_len, l4, storeLen]; simp; omega⟩
  have lp : (packed 20 7 share).length = 4480 := packed_length _ _ _ (by norm_num)
  rw [e5, e4.1, e3, lp, bytes_append, vec_len_val, List.take_left' (by simp), List.drop_of_length_le (by simp [lt]), e2, ho, o1,
    hv.shared, Array.val_to_slice, Array.val_to_slice, hv.own, n.2.1, List.append_nil, List.flatMap_def (l := holding _ _)]
theorem write_spec {x y v k pair share} (h : IsRecord x y) (e : k.ρ = y.d.ρ) (i : Usize) (hi : i.val = k.i ∧ k.i < k.ρ.N)
    (hv : HasBody v k pair share) : groups.store.write x i v
      ⦃ r => bytes r.val = y.write k pair share (bytes v.drawn.val) ∧ r.length = storeLen k.ρ ⦄ := by
  have := @usize_big
  have c : IsClass x.class k.ρ := e ▸ h.cls
  have n := c.three.nums
  have sl : 48 ≤ storeLen k.ρ ∧ storeLen k.ρ ≤ 2 ^ 19 := by unfold storeLen; omega
  unfold groups.store.write
  refine spec_bind (record_name h) fun nm hn => spec_bind (Deal.bytes_spec c hv i hi) fun o ⟨o1, o2⟩ => ?_
  refine spec_bind (tag_spec nm i (by omega) _ (by simp [Slice.length, o2]; omega)) fun t ht => ?_
  simp only [whole_index, bind_tc_ok]
  refine spec_bind (append_spec o _ (by rw [array_len, o2]; simp; omega)) fun o' ⟨ho, lo⟩ => ?_
  rw [array_len, o2] at lo
  unfold groups.store.label
  have n16 : groups.store.NAME.val = 16 := by unfold groups.store.NAME; rfl
  simp only [bind_assoc, lift, bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨s, hs, hs'⟩
  have hs' : s.val.length = 14 := by rw [hs]; simp; omega
  refine spec_bind (join_spec _ _ (by simp [Slice.length, hs']; omega)) fun lb hlb => ?_
  have ll : lb.val.length = 16 := by simp [hlb, hs']
  refine spec_bind (append_spec o' _ (by rw [lo, deref_val, ll]; simp; omega)) fun r ⟨hr, lr⟩ => (spec_ok _).2
    ⟨?_, by show r.val.length = _; rw [lr, lo, deref_val, ll]; simp; omega⟩
  have ci : (UScalar.cast .U16 i).val = k.i := by rw [UScalar.cast_val_eq, hi.1]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)
  rw [hr, ho, Array.val_to_slice, ht, deref_val, deref_val, o1, hlb, bytes_append, Array.val_to_slice, u16_to_le,
    ci, hs, hn, hi.1, Record.write, Record.tag, Record.label, ← hn]
  simp [h1, n16, bytes_take]
theorem seal_spec (C : Laws φ) (host) (kind : U8) (b : alloc.vec.Vec U8) (hb : b.length ≤ 2 ^ 20) :
    groups.store.seal host kind b ⦃ r => bytes r.val = keyed φ (bytes host.val) kind.val (bytes b.val) ⦄ := by
  have := @usize_big
  have hb : b.val.length ≤ 2 ^ 20 := hb
  unfold groups.store.seal groups.store.keyed
  simp only [lift, bind_tc_ok, bind_assoc, whole_index]
  refine spec_bind (h_spec _ "sealed" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (part_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by simp [l2, l1, l0, Slice.length]; omega)) fun f3 ⟨h3, _⟩ => ?_
  refine spec_bind (secret_spec C h3 _) fun t ht => ?_
  refine spec_mono (append_spec b _ (by rw [array_len]; simp; omega)) fun r ⟨hr, _⟩ => ?_
  rw [hr, Array.val_to_slice, ht, keyed, le_one]
  simp [Head.hash]
theorem party_of_spec (C : Laws φ) {x d} (h : IsDesc x d) (seed) : groups.describe.Description.party_of x seed
    ⦃ (Gives (fun r i => r.val = i ∧ i < d.ρ.N) · (d.partyOf φ (bytes seed.val))) ⦄ := by
  have := @usize_big
  have n := h.cls.three.nums
  have both (j : Usize) (hj : j.val < d.ρ.N) : groups.describe.Description.both x j ⦃ r => bytes r.val = d.both j.val ⦄ := by
    have lb : x.bytes.val.length = d.keysAt + 4160 * d.ρ.N := by rw [← h.len, ← h.text, bytes_length]
    have ka : d.keysAt = 77 + 2592 * x.dealt.toNat := by rw [Description.keysAt, h.dealt]; cases d.dealt <;> rfl
    have := Bool.toNat_le x.dealt
    have id : ext.IDENTITY.val = 2592 := by unfold ext.IDENTITY; rfl
    have ke : ext.KEM.val = 1568 := by unfold ext.KEM; rfl
    have bs := bool_size x.dealt
    unfold groups.describe.Description.both groups.describe.Description.keys_at groups.describe.HEAD groups.describe.ENROLMENT
    simp only [bind_assoc, lift, bind_tc_ok]
    step as ⟨a1, e1⟩; step as ⟨a2, e2⟩; step as ⟨a3, e3⟩; step as ⟨a4, e4⟩; step as ⟨a5, e5⟩
    rw [bs, id] at e1
    step as ⟨a6, e6⟩
    rw [e5, id, ke] at e6
    step as ⟨a7, e7⟩; step as ⟨a8, e8⟩; step as ⟨a9, e9⟩
    step as ⟨s, hs, _⟩
    rw [hs, List.slice, bytes_take, bytes_drop, h.text, Description.both, part]
    congr 2 <;> omega
  unfold groups.describe.Description.party_of Description.partyOf
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (enrol_spec C seed) fun r hr => ?_
  rcases cases_of hr with ⟨e, w, rfl, ew, hr⟩ | ⟨e, rfl, ew⟩ <;> rw [ew]
  swap
  · exact (spec_ok _).2 rfl
  show _ ⦃ (Gives _ · (must .fault ((List.range d.ρ.N).find? (d.both · = w)))) ⦄
  have hr : bytes e.val = w := hr
  have place : groups.describe.Description.place_of x e.deref ⦃ r => r.val ≤ d.ρ.N ∧ (r.val < d.ρ.N → d.both r.val = w) ∧
      (r.val = d.ρ.N → ∀ j < d.ρ.N, d.both j ≠ w) ⦄ := by
    unfold groups.describe.Description.place_of groups.describe.Description.place_of_loop
    refine spec_bind (class_n h.cls) fun f hf => spec_bind (class_n h.cls) fun n' hn => ?_
    refine index_loop _ (fun k (r : Usize) => r.val ≤ d.ρ.N ∧ (r.val < d.ρ.N → d.both r.val = w) ∧ (r.val = d.ρ.N → ∀ j < k, d.both j ≠ w))
      _ _ _ _ (by simp) ⟨hf.le, by omega, by simp⟩ ?_ ?_
    · rintro j it it' r hj en ⟨a1, a2, a3⟩
      unfold groups.describe.Description.place_of_loop.body
      simp only [en, bind_tc_ok]
      refine spec_bind (both j (by omega)) fun s hs => ?_
      step as ⟨b, hb⟩
      rw [← bytes_inj, hs, deref_val, hr] at hb
      split_ifs with c
      · exact (spec_ok _).2 ⟨_, rfl, by omega, fun _ => hb.1 c, by omega⟩
      · refine (spec_ok _).2 ⟨_, rfl, a1, a2, fun q l hl => ?_⟩
        by_cases g : l = j.val
        · rw [g]; exact fun q => c (hb.2 q)
        · exact a3 q l (by omega)
    · rintro it it' r en a
      unfold groups.describe.Description.place_of_loop.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ a⟩
  refine spec_bind place fun r ⟨a1, a2, a3⟩ => spec_bind (class_n h.cls) fun n' hn => ?_
  split_ifs with c
  · have c : r.val < d.ρ.N := hn ▸ c
    have : (List.range d.ρ.N).find? (d.both · = w) = some r.val := by
      rw [List.find?_range_eq_some]
      exact ⟨by simpa using a2 c, by simpa using c, fun l hl => by simpa [← a2 c] using (h.valid _ c l hl).symm⟩
    rw [this]; exact (spec_ok _).2 ⟨rfl, c⟩
  · have c : ¬ r.val < d.ρ.N := hn ▸ c
    rw [List.find?_eq_none.2 fun l hl => by simpa using a3 (by omega) l (List.mem_range.1 hl)]
    exact (spec_ok _).2 rfl
end Refine.RimeEarned.Groups
