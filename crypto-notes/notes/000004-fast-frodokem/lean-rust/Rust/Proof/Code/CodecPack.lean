import Rust.Proof.Code.Sha3
import Rust.Proof.Code.CodecBits
import Rust.Proof.Math.Be64
import Rust.Proof.Math.Packing
import Rust.Proof.Math.Params

/-! The functions of frodo::codec meet their Verus contracts. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [Outside] [Contracts]

@[step] theorem frodo.codec.swap_block_loop_spec (y x : Aeneas.Std.Slice Std.U8) (i : Std.Usize)
    (h1 : y.length = 32) (h2 : x.length = 32) (h3 : i.val ≤ 16)
    (h4 : ∀ t : Int, 0 ≤ t ∧ t < i.val → swapped (by8 y.val) (by8 x.val) t) :
    fastfrodo.frodo.codec.swap_block_loop y x i ⦃ y' => Seq.len (by8 y'.val) = 32 ∧
      ∀ t : Int, 0 ≤ t ∧ t < 16 → swapped (by8 y'.val) (by8 x.val) t ⦄ := by
  unfold fastfrodo.frodo.codec.swap_block_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => 16 - i.val)
    (inv := fun (y, i) => y.length = 32 ∧ i.val ≤ 16 ∧
      ∀ t : Int, 0 ≤ t ∧ t < i.val → swapped (by8 y.val) (by8 x.val) t) _ _ _ _ ⟨h1, h3, h4⟩
  rintro ⟨y, i⟩ ⟨h1, h3, h4⟩
  unfold fastfrodo.frodo.codec.swap_block_loop.body
  step*
  refine ⟨by scalar_tac, by scalar_tac, fun t ht ht' => ?_, by scalar_tac⟩
  have := h4 t
  have hi : i.val < 16 := by scalar_tac
  simp only [swapped] at *
  grind

@[step] theorem frodo.codec.swap_block_spec (y : Aeneas.Std.Slice Std.U8) (x : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 y.val) = 32)
    (h2 : Seq.len (by8 x.val) = 32) :
    fastfrodo.frodo.codec.swap_block y x ⦃ y' =>
      Seq.len (by8 y'.val) = 32 ∧
      (∀ (i : Int), 0 ≤ i ∧ i < 16 → swapped (by8 y'.val) (by8 x.val) i) ⦄ := by
  unfold fastfrodo.frodo.codec.swap_block
  step*

@[step] theorem frodo.codec.swap_bytes_loop_spec (to_ from_ : Aeneas.Std.Slice Std.U8) (at_ : Std.Usize)
    (h1 : to_.length = from_.length) (h2 : from_.length % 32 = 0) (h3 : at_.val ≤ from_.length) (h4 : at_.val % 32 = 0)
    (h5 : ∀ t : Int, 0 ≤ t ∧ 2 * t < at_.val → swapped (by8 to_.val) (by8 from_.val) t) :
    fastfrodo.frodo.codec.swap_bytes_loop to_ from_ at_ ⦃ y' => Seq.len (by8 y'.val) = Seq.len (by8 from_.val) ∧
      ∀ t : Int, 0 ≤ t ∧ 2 * t < from_.length → swapped (by8 y'.val) (by8 from_.val) t ⦄ := by
  unfold fastfrodo.frodo.codec.swap_bytes_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => from_.length - i.val)
    (inv := fun (to_, at_) => to_.length = from_.length ∧ at_.val ≤ from_.length ∧ at_.val % 32 = 0 ∧
      ∀ t : Int, 0 ≤ t ∧ 2 * t < at_.val → swapped (by8 to_.val) (by8 from_.val) t) _ _ _ _ ⟨h1, h3, h4, h5⟩
  rintro ⟨to_, at_⟩ ⟨h1, h3, h4, h5⟩
  unfold fastfrodo.frodo.codec.swap_bytes_loop.body
  step*
  · have hlt : at_.val < from_.length := by scalar_tac
    obtain ⟨l, hin, hout⟩ := splice s_post2 s_post3 y1_post3 s_post4 y1_post4 (y2 := y2) (by scalar_tac) (by omega)
    have hw := window __post3 x1_post2 (by omega)
    refine ⟨by omega, by omega, by omega, fun t ht ht' => ?_, by omega⟩
    by_cases c : 2 * t < at_.val
    · have := h5 t ⟨ht, c⟩
      simp only [swapped] at *
      rw [hout, hout] <;> first | exact this | omega
    · obtain ⟨u, rfl⟩ : ∃ u : Int, t = at_.val / 2 + u := ⟨t - at_.val / 2, by omega⟩
      have := y2_post1 u (by omega) (by omega)
      simp only [swapped] at *
      rw [show 2 * ((at_.val : Int) / 2 + u) = at_.val + 2 * u by omega, Int.add_assoc, hin, hin, ← hw, ← hw] <;>
        first | exact this | omega

@[step] theorem frodo.codec.swap_bytes_spec (to_ : Aeneas.Std.Slice Std.U8) (from_ : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 to_.val) = Seq.len (by8 from_.val))
    (h2 : Seq.len (by8 from_.val) % 32 = 0) :
    fastfrodo.frodo.codec.swap_bytes to_ from_ ⦃ to_' =>
      Seq.len (by8 to_'.val) = Seq.len (by8 from_.val) ∧
      (∀ (i : Int), 0 ≤ i ∧ i < ((Seq.len (by8 from_.val) / 2 : Nat) : Int) → Seq.index (by8 to_'.val) (2 * i) = Seq.index (by8 from_.val) (2 * i + 1) ∧ Seq.index (by8 to_'.val) (2 * i + 1) = Seq.index (by8 from_.val) (2 * i)) ⦄ := by
  unfold fastfrodo.frodo.codec.swap_bytes
  step*
  exact ⟨by assumption, fun i h0 hi => to_'_post1 i h0 (by scalar_tac)⟩

@[step] theorem frodo.codec.join15_spec (x : Std.U64)  :
    fastfrodo.frodo.codec.join15 x ⦃ r =>
      r.val < 1152921504606846976 ∧
      (∀ (l : Int), 0 ≤ l ∧ l < 4 → (part15 r.bv l).toNat = (quarter x.bv l).toNat % 32768) ⦄ := by
  unfold fastfrodo.frodo.codec.join15
  step*
  have := join15_bits x.bv t.bv (i5 ||| i6).bv (by simp [*, fastfrodo.frodo.codec.LOW15]) (by simp [*])
  exact ⟨this.1, fun l a b => this.2 l ⟨a, b⟩⟩

@[step] theorem frodo.codec.split15_spec (r : Std.U64)
    (h1 : r.val < 1152921504606846976) :
    fastfrodo.frodo.codec.split15 r ⦃ x =>
      (∀ (l : Int), 0 ≤ l ∧ l < 4 → quarter x.bv l = part15 r.bv l) ⦄ := by
  unfold fastfrodo.frodo.codec.split15
  step*
  exact fun l a b => split15_bits r.bv t.bv (i4 ||| i6).bv h1 (by simp [*]) (by simp [*, fastfrodo.frodo.codec.LOW15]) l ⟨a, b⟩

@[step] theorem frodo.codec.swap4_spec (x : Std.U64)  :
    fastfrodo.frodo.codec.swap4 x ⦃ r =>
      (∀ (l : Int), 0 ≤ l ∧ l < 4 → ((quarter r.bv l).toNat : Int) = 256 * (((quarter x.bv l).toNat % 256 : Nat) : Int) + (((quarter x.bv l).toNat / 256 : Nat) : Int)) ⦄ := by
  unfold fastfrodo.frodo.codec.swap4
  step*
  exact fun l a b => swap4_bits x.bv (i1 ||| i3).bv (by simp [*, fastfrodo.frodo.codec.LOW8]) l ⟨a, b⟩

@[step] theorem frodo.codec.reverse_bytes_spec (x : Std.U64)  :
    fastfrodo.frodo.codec.reverse_bytes x ⦃ r =>
      (∀ (k : Int), 0 ≤ k ∧ k < 8 → asU 8 ((r.bv >>> (asU 64 (8 * k)).toNat &&& 0xff#64).toNat : Int) = be64_byte x.bv k) ∧
      r.bv = reversed x.bv ⦄ := by
  unfold fastfrodo.frodo.codec.reverse_bytes
  step*
  have e : (i18 ||| i19).bv = reversed x.bv := by simp [*, reversed]
  have := lemma_reversed_bytes x.bv
  rw [← e] at this
  exact ⟨fun k a b => this k ⟨a, b⟩, e⟩

@[step] theorem frodo.codec.load_be64_spec (m : Aeneas.Std.Slice Std.U8) (at_ : Std.Usize)
    (h1 : (at_.val : Int) + 8 ≤ (Seq.len (by8 m.val) : Int)) :
    fastfrodo.frodo.codec.load_be64 m at_ ⦃ r =>
      r.bv = be64_at (by8 m.val) (at_.val : Int) ⦄ := by
  unfold fastfrodo.frodo.codec.load_be64
  step*
  simp only [*, lemma_reversed_load]

@[step] theorem frodo.codec.store_be64_spec (m : Aeneas.Std.Slice Std.U8) (at_ : Std.Usize) (v : Std.U64)
    (h1 : (at_.val : Int) + 8 ≤ (Seq.len (by8 m.val) : Int)) :
    fastfrodo.frodo.codec.store_be64 m at_ v ⦃ m' =>
      Seq.len (by8 m'.val) = Seq.len (by8 m.val) ∧
      (∀ (j : Int), (at_.val : Int) ≤ j ∧ j < (at_.val : Int) + 8 → Seq.index (by8 m'.val) j = be64_byte v.bv (j - (at_.val : Int))) ∧
      (∀ (j : Int), 0 ≤ j ∧ j < (Seq.len (by8 m.val) : Int) ∧ ¬((at_.val : Int) ≤ j ∧ j < (at_.val : Int) + 8) → Seq.index (by8 m'.val) j = Seq.index (by8 m.val) j) ⦄ := by
  unfold fastfrodo.frodo.codec.store_be64
  step*
  all_goals grind

@[step] theorem frodo.codec.unpack_group_spec (d : Std.Usize) (o : Aeneas.Std.Slice Std.U8) (g : Std.Usize)
    (h1 : d.val = 15 ∨ d.val = 16)
    (h2 : d.val = 15 → 15 * (g.val : Int) + 15 ≤ (Seq.len (by8 o.val) : Int))
    (h3 : d.val = 16 → 16 * (g.val : Int) + 16 ≤ (Seq.len (by8 o.val) : Int)) :
    fastfrodo.frodo.codec.unpack_group d o g ⦃ r =>
      (∀ (l : Int), 0 ≤ l ∧ l < 4 → ((quarter r.1.bv l).toNat : Int) = field d.val (by8 o.val) (8 * (g.val : Int) + l)) ∧
      (∀ (l : Int), 0 ≤ l ∧ l < 4 → ((quarter r.2.bv l).toNat : Int) = field d.val (by8 o.val) (8 * (g.val : Int) + 4 + l)) ⦄ := by
  unfold fastfrodo.frodo.codec.unpack_group
  step*
  · exact lt_of_eq_of_lt (congrArg BitVec.toNat high_post1) (lt60 (x := x.bv >>> 4) (by bits64))
  · exact lt_of_eq_of_lt (congrArg BitVec.toNat low_post1) (lt60 (x := y.bv &&& 0xfffffffffffffff#64) (by bits64))
  · have hd : d.val = 15 := by scalar_tac
    have hw := window __post3 w1_post2 (by scalar_tac)
    have e1 := be64_shift hw (b := 0) (by omega) (by omega)
    have e2 := be64_shift hw (b := 7) (by omega) (by omega)
    rw [show ((i.val : Nat) : Int) + 0 = 15 * g.val by omega] at e1
    rw [show ((i.val : Nat) : Int) + 7 = 15 * g.val + 7 by omega] at e2
    have := lemma_group15 (by8 o.val) g.val high.bv low.bv (high_post1.trans (congrArg (fun z : u64 => z >>> (4 : Nat)) (x_post.trans e1)))
      (low_post1.trans (congrArg (· &&& 0xfffffffffffffff#64) (y_post.trans e2)))
    exact ⟨fun l p q => i1_post l p q ▸ this.1 l ⟨p, q⟩, fun l p q => i2_post l p q ▸ this.2 l ⟨p, q⟩⟩
  · have hd : d.val = 16 := by scalar_tac
    have hw := window __post3 w1_post2 (by scalar_tac)
    have e1 := le64_shift hw (b := 0) (by omega) (by omega)
    have e2 := le64_shift hw (b := 8) (by omega) (by omega)
    rw [show ((i.val : Nat) : Int) + 0 = 2 * (8 * g.val) by omega] at e1
    rw [show ((i.val : Nat) : Int) + 8 = 2 * (8 * g.val + 4) by omega] at e2
    rw [hd]
    have a := lemma_group16 (by8 o.val) (8 * g.val) x.bv i1.bv (by rw [x_post, ← e1]; rfl) fun l h => i1_post l h.1 h.2
    have b := lemma_group16 (by8 o.val) (8 * g.val + 4) y.bv i2.bv (by rw [y_post, ← e2]; rfl) fun l h => i2_post l h.1 h.2
    exact ⟨fun l p q => a l ⟨p, q⟩, fun l p q => b l ⟨p, q⟩⟩

@[step] theorem frodo.codec.pack_group15_spec (y : Aeneas.Std.Slice Std.U8) (x : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 y.val) = 15)
    (h2 : Seq.len (by8 x.val) = 16) :
    fastfrodo.frodo.codec.pack_group15 y x ⦃ y' =>
      Seq.len (by8 y'.val) = 15 ∧
      (∀ (l : Int), 0 ≤ l ∧ l < 4 → ((part15 (be64_at (by8 y'.val) 0 >>> 4) l).toNat : Int) = word (by8 x.val) l % 32768) ∧
      (∀ (l : Int), 0 ≤ l ∧ l < 4 → ((part15 (be64_at (by8 y'.val) 7 &&& 0xfffffffffffffff#64) l).toNat : Int) = word (by8 x.val) (4 + l) % 32768) ⦄ := by
  unfold fastfrodo.frodo.codec.pack_group15
  step*
  obtain ⟨f1, f2, f3⟩ := group15_bits high.bv low.bv front.bv back.bv (by assumption) (by assumption) (by simp [*]) (by simp [*])
  have r1 := lemma_be64_round_trip front.bv (by8 y'.val) 0 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have r2 := lemma_be64_round_trip back.bv (by8 y'.val) 7 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have q0 := lemma_quarters (by8 x.val) 0
  have q4 := lemma_quarters (by8 x.val) 4
  rw [r1, r2, f1, f2]
  grind

@[step] theorem frodo.codec.pack_loop_spec (out words : Aeneas.Std.Slice Std.U8) (groups g : Std.Usize)
    (h1 : 16 * groups.val = words.length) (h2 : 15 * groups.val = out.length) (h3 : g.val ≤ groups.val)
    (h4 : ∀ e : Int, 0 ≤ e ∧ e < 8 * g.val → word (by8 words.val) e % 32768 = field 15 (by8 out.val) e) :
    fastfrodo.frodo.codec.pack_loop out words groups g ⦃ out' => out'.length = out.length ∧
      ∀ e : Int, 0 ≤ e ∧ e < 8 * groups.val → word (by8 words.val) e % 32768 = field 15 (by8 out'.val) e ⦄ := by
  unfold fastfrodo.frodo.codec.pack_loop
  apply loop.spec_decr_nat (measure := fun (_, g) => groups.val - g.val)
    (inv := fun (o, g) => o.length = out.length ∧ g.val ≤ groups.val ∧
      ∀ e : Int, 0 ≤ e ∧ e < 8 * g.val → word (by8 words.val) e % 32768 = field 15 (by8 o.val) e) _ _ _ _ ⟨rfl, h3, h4⟩
  rintro ⟨o, g⟩ ⟨h0, h3, h4⟩
  unfold fastfrodo.frodo.codec.pack_loop.body
  step*
  · scalar_tac
  · have hlt : g.val < groups.val := by scalar_tac
    obtain ⟨l, hin, hout⟩ := splice s_post2 s_post3 y1_post3 s_post4 y1_post4 (y2 := y2) (by scalar_tac) (by omega)
    have hw := window __post3 x1_post2 (by omega)
    generalize split_at_mut_back _ = o' at *
    have e1 := be64_shift (fun j a b => (hin j a b).symm) (b := 0) (by omega) (by omega)
    have e2 := be64_shift (fun j a b => (hin j a b).symm) (b := 7) (by omega) (by omega)
    have g15 := lemma_group15 (by8 o'.val) g.val _ _ rfl rfl
    have ear := lemma_earlier_groups15 (by8 o.val) (by8 o'.val) g.val fun j hj => hout j hj.1 (by omega)
    rw [show ((i1.val : Nat) : Int) + 0 = 15 * g.val by omega] at e1
    rw [show ((i1.val : Nat) : Int) + 7 = 15 * g.val + 7 by omega] at e2
    rw [show ((i.val : Nat) : Int) = 2 * (8 * g.val) by omega] at hw
    have ws := word_shift hw
    rw [e1] at y2_post1; rw [e2] at y2_post2
    refine ⟨by omega, by omega, fun e he he' => ?_, by omega⟩
    by_cases c : e < 8 * g.val
    · rw [ear e ⟨he, c⟩]; exact h4 e ⟨he, c⟩
    · obtain ⟨u, rfl⟩ : ∃ u : Int, e = 8 * g.val + u := ⟨e - 8 * g.val, by omega⟩
      rw [← ws u (by omega) (by omega)]
      by_cases c4 : u < 4
      · rw [← g15.1 u (by omega), y2_post1 u (by omega) c4]
      · obtain ⟨v, rfl⟩ : ∃ v : Int, u = 4 + v := ⟨u - 4, by omega⟩
        rw [← Int.add_assoc, ← g15.2 v (by omega), y2_post2 v (by omega) (by omega)]

@[step] theorem frodo.codec.pack_spec (set : fastfrodo.frodo.params.ParamSet) (out : Aeneas.Std.Slice Std.U8) (words : Aeneas.Std.Slice Std.U8) (n1 : Nat) (n2 : Nat)
    (h1 : Seq.len (by8 words.val) = 2 * (n1 * n2))
    (h2 : n1 * n2 % 16 = 0)
    (h3 : 8 * Seq.len (by8 out.val) = (params (vParamSet set)).log_q * (n1 * n2)) :
    fastfrodo.frodo.codec.pack set out words ⦃ out' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      (by8 out'.val) = pack (params (vParamSet set)) (mat (params (vParamSet set)) (by8 words.val) n1 n2) n1 n2 ∧
      holds_fields (params (vParamSet set)) (by8 words.val) (by8 out'.val) ((n1 * n2 : Nat) : Int) ⦄ := by
  have hp := lemma_params (vParamSet set)
  have hw := lemma_width (vParamSet set) (n1 * n2)
  have fin : ∀ o : Seq u8, Seq.len o = Seq.len (by8 out.val) →
      holds_fields (params (vParamSet set)) (by8 words.val) o ((n1 * n2 : Nat) : Int) →
      Seq.len o = Seq.len (by8 out.val) ∧
      o = pack (params (vParamSet set)) (mat (params (vParamSet set)) (by8 words.val) n1 n2) n1 n2 ∧
      holds_fields (params (vParamSet set)) (by8 words.val) o ((n1 * n2 : Nat) : Int) :=
    fun o l h => ⟨l, (lemma_holds_fields _ _ _ n1 n2 (by omega) h).2, h⟩
  generalize n1 * n2 = m at *
  unfold fastfrodo.frodo.codec.pack
  split <;> rename_i hl
  · have hv : (vParamSet set).level = .N640 := by simp [vParamSet, vLevel, hl]
    have hq : (params (vParamSet set)).log_q = 15 := by simp [params, hv, column]
    simp only [hv, column, ite_true] at hp hw
    rw [hq] at h3
    step as ⟨groups, hg⟩
    apply WP.spec_mono (frodo.codec.pack_loop_spec out words groups 0#usize (by scalar_tac) (by scalar_tac) (by simp) (by intro e he; simp at he; omega))
    rintro o ⟨l, h⟩
    refine fin _ (by scalar_tac) fun e he => ?_
    rw [hp.1, hq, mod_ne (by omega)]; exact h e (by scalar_tac)
  all_goals
    have hq : (params (vParamSet set)).log_q = 16 := by simp [params, vParamSet, vLevel, hl, column]
    rw [hq] at h3
    apply WP.spec_mono (frodo.codec.swap_bytes_spec out words (by omega) (by omega))
    rintro o ⟨l, h⟩
    refine fin _ (by omega) (lemma_swapped _ _ _ _ hq fun i hi => ?_)
    obtain ⟨a, b⟩ := h i (by omega)
    rw [a, b, word]; omega

@[step] theorem frodo.codec.store_group_spec (w : Aeneas.Std.Slice Std.U8) (x : Std.U64) (y : Std.U64)
    (h1 : Seq.len (by8 w.val) = 16) :
    fastfrodo.frodo.codec.store_group w x y ⦃ w' =>
      Seq.len (by8 w'.val) = 16 ∧
      (∀ (l : Int), 0 ≤ l ∧ l < 4 → word (by8 w'.val) l = ((quarter x.bv l).toNat : Int)) ∧
      (∀ (l : Int), 0 ≤ l ∧ l < 4 → word (by8 w'.val) (4 + l) = ((quarter y.bv l).toNat : Int)) ⦄ := by
  unfold fastfrodo.frodo.codec.store_group
  step*
  have a := lemma_stored (by8 w.val) (by8 w1.val) 0 x.bv (by omega) (by omega) (by omega) (by grind) (by grind)
  have b := lemma_stored (by8 w1.val) (by8 w'.val) 4 y.bv (by omega) (by omega) (by omega) (by grind) (by grind)
  grind

@[step] theorem frodo.codec.unpack_loop_spec (words o : Aeneas.Std.Slice Std.U8) (groups g : Std.Usize)
    (h1 : 16 * groups.val = words.length) (h2 : 15 * groups.val = o.length) (h3 : g.val ≤ groups.val)
    (h4 : ∀ e : Int, 0 ≤ e ∧ e < 8 * g.val → word (by8 words.val) e = field 15 (by8 o.val) e) :
    fastfrodo.frodo.codec.unpack_loop words o groups g ⦃ words' => words'.length = words.length ∧
      ∀ e : Int, 0 ≤ e ∧ e < 8 * groups.val → word (by8 words'.val) e = field 15 (by8 o.val) e ⦄ := by
  unfold fastfrodo.frodo.codec.unpack_loop
  apply loop.spec_decr_nat (measure := fun (_, g) => groups.val - g.val)
    (inv := fun (ws, g) => ws.length = words.length ∧ g.val ≤ groups.val ∧
      ∀ e : Int, 0 ≤ e ∧ e < 8 * g.val → word (by8 ws.val) e = field 15 (by8 o.val) e) _ _ _ _ ⟨rfl, h3, h4⟩
  rintro ⟨ws, g⟩ ⟨h0, h3, h4⟩
  unfold fastfrodo.frodo.codec.unpack_loop.body
  step*
  · scalar_tac
  · have hlt : g.val < groups.val := by scalar_tac
    obtain ⟨l, hin, hout⟩ := splice s_post2 s_post3 w1_post3 s_post4 w1_post4 (y2 := w2) (by scalar_tac) (by omega)
    generalize split_at_mut_back _ = w' at *
    rw [show ((i.val : Nat) : Int) = 2 * (8 * g.val) by omega] at hin hout
    have sh := word_shift fun j a b => (hin j a b).symm
    refine ⟨by omega, by omega, fun e he he' => ?_, by omega⟩
    by_cases c : e < 8 * g.val
    · rw [← h4 e ⟨he, c⟩]; simp only [word]; rw [hout, hout] <;> omega
    · obtain ⟨u, rfl⟩ : ∃ u : Int, e = 8 * g.val + u := ⟨e - 8 * g.val, by omega⟩
      rw [← sh u (by omega) (by omega)]
      by_cases c4 : u < 4
      · rw [w2_post1 u (by omega) c4]; exact x_post u (by omega) c4
      · obtain ⟨v, rfl⟩ : ∃ v : Int, u = 4 + v := ⟨u - 4, by omega⟩
        rw [← Int.add_assoc, w2_post2 v (by omega) (by omega)]; exact x_post1 v (by omega) (by omega)

@[step] theorem frodo.codec.unpack_spec (set : fastfrodo.frodo.params.ParamSet) (words : Aeneas.Std.Slice Std.U8) (o : Aeneas.Std.Slice Std.U8) (n1 : Nat) (n2 : Nat)
    (h1 : Seq.len (by8 words.val) = 2 * (n1 * n2))
    (h2 : n1 * n2 % 16 = 0)
    (h3 : 8 * Seq.len (by8 o.val) = (params (vParamSet set)).log_q * (n1 * n2)) :
    fastfrodo.frodo.codec.unpack set words o ⦃ words' =>
      Seq.len (by8 words'.val) = Seq.len (by8 words.val) ∧
      mat (params (vParamSet set)) (by8 words'.val) n1 n2 = unpack (params (vParamSet set)) (by8 o.val) n1 n2 ⦄ := by
  have hp := lemma_params (vParamSet set)
  have hw := lemma_width (vParamSet set) (n1 * n2)
  have fin : ∀ w : Seq u8, holds_fields (params (vParamSet set)) w (by8 o.val) ((n1 * n2 : Nat) : Int) →
      mat (params (vParamSet set)) w n1 n2 = unpack (params (vParamSet set)) (by8 o.val) n1 n2 :=
    fun w h => (lemma_holds_fields _ _ _ n1 n2 h3 h).1
  generalize n1 * n2 = m at *
  unfold fastfrodo.frodo.codec.unpack
  split <;> rename_i hl
  · have hv : (vParamSet set).level = .N640 := by simp [vParamSet, vLevel, hl]
    have hq : (params (vParamSet set)).log_q = 15 := by simp [params, hv, column]
    simp only [hv, column, ite_true] at hp hw
    step*
    · refine ⟨by scalar_tac, fin _ fun e he => ?_⟩
      have hb := lemma_field_bound 15 (by8 o.val) e
      have h15 : (pow2 15 : Int) = 32768 := by have := hp.1; rwa [q, hq] at this
      rw [hp.1, hq, mod_ne (by omega)]; grind
  all_goals
    have hq : (params (vParamSet set)).log_q = 16 := by simp [params, vParamSet, vLevel, hl, column]
    rw [hq] at h3
    step*
    exact ⟨by omega, fin _ (lemma_swapped _ _ _ _ hq (by grind [word]))⟩

@[step] theorem frodo.codec.transpose4_spec (a : Std.U64) (b : Std.U64) (c : Std.U64) (d : Std.U64)  :
    fastfrodo.frodo.codec.transpose4 a b c d ⦃ r =>
      is_column r.1.bv a.bv b.bv c.bv d.bv 0 ∧
      is_column r.2.1.bv a.bv b.bv c.bv d.bv 1 ∧
      is_column r.2.2.1.bv a.bv b.bv c.bv d.bv 2 ∧
      is_column r.2.2.2.bv a.bv b.bv c.bv d.bv 3 ⦄ := by
  unfold fastfrodo.frodo.codec.transpose4
  step*
  have bv : ∀ x : Std.U64, Std.U64.bv x = UScalar.bv x := fun _ => rfl
  have low : UScalar.bv fastfrodo.frodo.codec.LOW16 = 0xffff0000ffff#64 := by unfold fastfrodo.frodo.codec.LOW16; rfl
  simp only [bv] at *
  have n5 : UScalar.bv i5 = ~~~0xffff0000ffff#64 := by rw [i5_post, ← low]; rfl
  have n12 : UScalar.bv i12 = ~~~0xffff0000ffff#64 := by rw [i12_post, ← low]; rfl
  have := lemma_transpose4 a.bv b.bv c.bv d.bv t0.bv t1.bv t2.bv t3.bv
    (by simp only [t0_post1, i_post1, i1_post1, i2_post1, low])
    (by simp only [t1_post1, i3_post1, i4_post1, i6_post1, n5, low])
    (by simp only [t2_post1, i7_post1, i8_post1, i9_post1, low])
    (by simp only [t3_post1, i10_post1, i11_post1, i13_post1, n12, low])
  simp only [r0_post1, r1_post1, r2_post1, r3_post1, i14_post1, i15_post1, i16_post1, i17_post1, i18_post1, i19_post1, i20_post1, i21_post1]
  exact this

@[step] theorem frodo.codec.store_column_spec (row : Aeneas.Std.Slice Std.U8) (i : Std.Usize) (v : Std.U64) (d : Nat) (b : Seq u8) (k : Int)
    (h1 : 8 * (i.val : Int) + 8 ≤ (Seq.len (by8 row.val) : Int))
    (h2 : is_column_upto (by8 row.val) d b k (4 * (i.val : Int)))
    (h3 : ∀ (l : Int), 0 ≤ l ∧ l < 4 → ((quarter v.bv l).toNat : Int) = field d b (8 * (4 * (i.val : Int) + l) + k)) :
    fastfrodo.frodo.codec.store_column row i v ⦃ row' =>
      Seq.len (by8 row'.val) = Seq.len (by8 row.val) ∧
      is_column_upto (by8 row'.val) d b k (4 * (i.val : Int) + 4) ⦄ := by
  unfold fastfrodo.frodo.codec.store_column
  step*
  exact ⟨by assumption, lemma_column_stored (by8 row.val) (by8 row'.val) d b k (4 * i.val) v.bv (by omega) (by omega) (by assumption)
    (fun j hj => by rw [row'_post1 j (by omega) (by omega), show ((i1.val : Nat) : Int) = 2 * (4 * i.val) by omega])
    (fun j hj => row'_post2 j hj.1 hj.2.1 (by omega)) h2 h3⟩

theorem frodo.codec.unpack_columns_loop_spec (d n : Std.Usize) (b : Aeneas.Std.Slice Std.U8) (h : Std.Usize) (o0 o1 o2 o3 : Aeneas.Std.Slice Std.U8) (i : Std.Usize)
    (h1 : d.val = 15 ∨ d.val = 16) (h2 : h.val = 0 ∨ h.val = 4) (h3 : n.val ≤ 1344) (h4 : n.val % 4 = 0)
    (h5 : b.length = d.val * n.val) (h6 : 4 * i.val ≤ n.val)
    (h7 : (o0.length = 2 * n.val ∧ is_column_upto (by8 o0.val) d.val (by8 b.val) ((h.val : Int) + 0) (4 * (i.val : Int))) ∧
      (o1.length = 2 * n.val ∧ is_column_upto (by8 o1.val) d.val (by8 b.val) ((h.val : Int) + 1) (4 * (i.val : Int))) ∧
      (o2.length = 2 * n.val ∧ is_column_upto (by8 o2.val) d.val (by8 b.val) ((h.val : Int) + 2) (4 * (i.val : Int))) ∧
      (o3.length = 2 * n.val ∧ is_column_upto (by8 o3.val) d.val (by8 b.val) ((h.val : Int) + 3) (4 * (i.val : Int)))) :
    fastfrodo.frodo.codec.unpack_columns_loop d n b h o0 o1 o2 o3 i ⦃ p0 p1 p2 p3 =>
      (p0.length = 2 * n.val ∧ is_column_upto (by8 p0.val) d.val (by8 b.val) ((h.val : Int) + 0) (n.val : Int)) ∧
      (p1.length = 2 * n.val ∧ is_column_upto (by8 p1.val) d.val (by8 b.val) ((h.val : Int) + 1) (n.val : Int)) ∧
      (p2.length = 2 * n.val ∧ is_column_upto (by8 p2.val) d.val (by8 b.val) ((h.val : Int) + 2) (n.val : Int)) ∧
      (p3.length = 2 * n.val ∧ is_column_upto (by8 p3.val) d.val (by8 b.val) ((h.val : Int) + 3) (n.val : Int)) ⦄ := by
  unfold fastfrodo.frodo.codec.unpack_columns_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, i) => n.val - i.val)
    (inv := fun (p0, p1, p2, p3, i) => 4 * i.val ≤ n.val ∧
      (p0.length = 2 * n.val ∧ is_column_upto (by8 p0.val) d.val (by8 b.val) ((h.val : Int) + 0) (4 * (i.val : Int))) ∧
      (p1.length = 2 * n.val ∧ is_column_upto (by8 p1.val) d.val (by8 b.val) ((h.val : Int) + 1) (4 * (i.val : Int))) ∧
      (p2.length = 2 * n.val ∧ is_column_upto (by8 p2.val) d.val (by8 b.val) ((h.val : Int) + 2) (4 * (i.val : Int))) ∧
      (p3.length = 2 * n.val ∧ is_column_upto (by8 p3.val) d.val (by8 b.val) ((h.val : Int) + 3) (4 * (i.val : Int)))) _ _ _ _ ⟨h6, h7⟩
  rintro ⟨p0, p1, p2, p3, i⟩ ⟨h6, ⟨l0, c0⟩, ⟨l1, c1⟩, ⟨l2, c2⟩, ⟨l3, c3⟩⟩
  unfold fastfrodo.frodo.codec.unpack_columns_loop.body
  step
  split
  · have hb : 4 * d.val * i.val + 4 * d.val ≤ b.length ∧ 4 * d.val * i.val ≤ 64 * 1344 := by
      have : i.val < n.val / 4 := by scalar_tac
      rcases h1 with h1 | h1 <;> rw [h5, h1] <;> omega
    step as ⟨i2, i2_post⟩
    try any_goals scalar_tac
    rw [← i2_post] at hb
    step as ⟨i3, i3_post⟩
    try any_goals scalar_tac
    step as ⟨w_, w, _, _, _, __post3⟩
    try any_goals scalar_tac
    step as ⟨w1, w_', _, _, w1_post2, _⟩
    try any_goals scalar_tac
    have hw : by8 w1.val = Seq.subrange (by8 b.val) (((4 * d.val : Nat) : Int) * i.val) (((4 * d.val : Nat) : Int) * i.val + ((4 * d.val : Nat) : Int)) := by
      rw [w1_post2, __post3, window_eq _ _ _ (by scalar_tac), i3_post, i2_post]; push_cast; rfl
    have hl : Seq.len (by8 w1.val) = 4 * d.val := by scalar_tac
    step with frodo.codec.unpack_group_spec d w1 0#usize h1 (by scalar_tac) (by scalar_tac) as ⟨x0, y0, hx0, hy0⟩
    step with frodo.codec.unpack_group_spec d w1 1#usize h1 (by scalar_tac) (by scalar_tac) as ⟨x1, y1, hx1, hy1⟩
    step with frodo.codec.unpack_group_spec d w1 2#usize h1 (by scalar_tac) (by scalar_tac) as ⟨x2, y2, hx2, hy2⟩
    step with frodo.codec.unpack_group_spec d w1 3#usize h1 (by scalar_tac) (by scalar_tac) as ⟨x3, y3, hx3, hy3⟩
    have key : ∃ w0 w11 w2 w3 : Std.U64, (if h = 0#usize then ok (x0, x1, x2, x3) else ok (y0, y1, y2, y3) : Result _) = ok (w0, w11, w2, w3) ∧
        ∀ l : Int, 0 ≤ l → l < 4 → ((quarter w0.bv l).toNat : Int) = field d.val (by8 w1.val) (h.val + l) ∧
          ((quarter w11.bv l).toNat : Int) = field d.val (by8 w1.val) (8 + (h.val + l)) ∧
          ((quarter w2.bv l).toNat : Int) = field d.val (by8 w1.val) (16 + (h.val + l)) ∧
          ((quarter w3.bv l).toNat : Int) = field d.val (by8 w1.val) (24 + (h.val + l)) := by
      split
      · refine ⟨_, _, _, _, rfl, fun l a c => ?_⟩
        have : h.val = 0 := by scalar_tac
        grind
      · refine ⟨_, _, _, _, rfl, fun l a c => ?_⟩
        have : h.val = 4 := by scalar_tac
        grind
    obtain ⟨w0, w11, w2, w3, e, hq⟩ := key
    rw [e]
    step as ⟨r0, r1, r2, r3, hr0, hr1, hr2, hr3⟩
    rw [i2_post] at hb
    have col := fun (r : u64) (l : Int) (a : 0 ≤ l) (c : l < 4) (hc : is_column r w0.bv w11.bv w2.bv w3.bv l) =>
      lemma_column d.val (by8 b.val) (by8 w1.val) i.val r _ _ _ _ l (h.val + l) h1 (by omega) (by omega)
        (by simp only [len_by8]; have := hb.1; simp only [Aeneas.Std.Slice.length] at this; exact_mod_cast this) hw hc
        (hq l a c).1 (hq l a c).2.1 (hq l a c).2.2.1 (hq l a c).2.2.2
    have hi : 4 * i.val + 4 ≤ n.val := by scalar_tac
    step with frodo.codec.store_column_spec p0 i r0 d.val (by8 b.val) (h.val + 0) (by scalar_tac) c0 (col _ 0 (by omega) (by omega) (by assumption))
    step with frodo.codec.store_column_spec p1 i r1 d.val (by8 b.val) (h.val + 1) (by scalar_tac) c1 (col _ 1 (by omega) (by omega) (by assumption))
    step with frodo.codec.store_column_spec p2 i r2 d.val (by8 b.val) (h.val + 2) (by scalar_tac) c2 (col _ 2 (by omega) (by omega) (by assumption))
    step with frodo.codec.store_column_spec p3 i r3 d.val (by8 b.val) (h.val + 3) (by scalar_tac) c3 (col _ 3 (by omega) (by omega) (by assumption))
    step as ⟨i4, i4_post⟩
    rw [show 4 * ((i4.val : Nat) : Int) = 4 * i.val + 4 by omega]
    and_intros <;> first | assumption | scalar_tac
  · have : 4 * (i.val : Int) = n.val := by scalar_tac
    rw [this] at c0 c1 c2 c3
    step*

@[step] theorem frodo.codec.unpack_columns_spec (d : Std.Usize) (n : Std.Usize) (b : Aeneas.Std.Slice Std.U8) (h : Std.Usize) (o0 : Aeneas.Std.Slice Std.U8) (o1 : Aeneas.Std.Slice Std.U8) (o2 : Aeneas.Std.Slice Std.U8) (o3 : Aeneas.Std.Slice Std.U8)
    (h1 : d.val = 15 ∨ d.val = 16)
    (h2 : h.val = 0 ∨ h.val = 4)
    (h3 : n.val ≤ 1344)
    (h4 : n.val % 4 = 0)
    (h5 : d.val = 15 → (Seq.len (by8 b.val) : Int) = 15 * (n.val : Int))
    (h6 : d.val = 16 → (Seq.len (by8 b.val) : Int) = 16 * (n.val : Int))
    (h7 : (Seq.len (by8 o0.val) : Int) = 2 * (n.val : Int))
    (h8 : (Seq.len (by8 o1.val) : Int) = 2 * (n.val : Int))
    (h9 : (Seq.len (by8 o2.val) : Int) = 2 * (n.val : Int))
    (h10 : (Seq.len (by8 o3.val) : Int) = 2 * (n.val : Int)) :
    fastfrodo.frodo.codec.unpack_columns d n b h o0 o1 o2 o3 ⦃ o0' o1' o2' o3' =>
      ((Seq.len (by8 o0'.val) : Int) = 2 * (n.val : Int) ∧ is_column_upto (by8 o0'.val) d.val (by8 b.val) ((h.val : Int) + 0) (n.val : Int)) ∧
      ((Seq.len (by8 o1'.val) : Int) = 2 * (n.val : Int) ∧ is_column_upto (by8 o1'.val) d.val (by8 b.val) ((h.val : Int) + 1) (n.val : Int)) ∧
      ((Seq.len (by8 o2'.val) : Int) = 2 * (n.val : Int) ∧ is_column_upto (by8 o2'.val) d.val (by8 b.val) ((h.val : Int) + 2) (n.val : Int)) ∧
      ((Seq.len (by8 o3'.val) : Int) = 2 * (n.val : Int) ∧ is_column_upto (by8 o3'.val) d.val (by8 b.val) ((h.val : Int) + 3) (n.val : Int)) ⦄ := by
  unfold fastfrodo.frodo.codec.unpack_columns
  apply WP.spec_mono (frodo.codec.unpack_columns_loop_spec d n b h o0 o1 o2 o3 0#usize h1 h2 h3 h4
    (by rcases h1 with h1 | h1 <;> simp_all <;> omega) (by simp) (by simp_all [is_column_upto]; omega))
  rintro ⟨p0, p1, p2, p3⟩ hp
  simp_all

@[step] theorem frodo.codec.unpack_rows_spec (set : fastfrodo.frodo.params.ParamSet) (d : Std.Usize) (n : Std.Usize) (bt : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Slice Std.U8)
    (h1 : n.val = (params (vParamSet set)).n)
    (h2 : d.val = (if (vParamSet set).level = .N640 then 15#64 else 16#64).toNat)
    (h3 : Seq.len (by8 bt.val) = 16 * (params (vParamSet set)).n)
    (h4 : Seq.len (by8 b.val) = packed_len (params (vParamSet set))) :
    fastfrodo.frodo.codec.unpack_rows set d n bt b ⦃ bt' =>
      Seq.len (by8 bt'.val) = Seq.len (by8 bt.val) ∧
      all_reduced (params (vParamSet set)) (by8 bt'.val) ∧
      mat (params (vParamSet set)) (by8 bt'.val) 8 (params (vParamSet set)).n = transpose (unpack (params (vParamSet set)) (by8 b.val) (params (vParamSet set)).n 8) ⦄ := by
  have hp := lemma_params (vParamSet set)
  have hn : (d.val = 15 ∧ n.val = 640 ∨ d.val = 16 ∧ n.val = 976 ∨ d.val = 16 ∧ n.val = 1344) ∧
      b.length = d.val * n.val ∧ (params (vParamSet set)).log_q = d.val := by
    rcases hl : (vParamSet set).level <;> simp_all [params, column]
  obtain ⟨hn, hb, hq⟩ := hn
  have hbt : bt.length = 16 * n.val := by scalar_tac
  have hdn : d.val * n.val ≤ 16 * 1344 := by rcases hn with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ <;> simp [a, c]
  unfold fastfrodo.frodo.codec.unpack_rows
  clear hp h2 h3 h4
  have hn' : n.val ≤ 1344 ∧ n.val % 4 = 0 ∧ 0 < n.val ∧ (d.val = 15 ∨ d.val = 16) := by omega
  have hb' : (d.val = 15 → b.length = 15 * n.val) ∧ (d.val = 16 → b.length = 16 * n.val) :=
    ⟨fun h => h ▸ hb, fun h => h ▸ hb⟩
  clear hn
  step* <;> try scalar_tac
  simp only [len_by8] at *
  obtain ⟨e6, l6⟩ := o6_post4 o61 o71 (by scalar_tac) (by scalar_tac)
  obtain ⟨e5, l5⟩ := o5_post4 o51 _ (by scalar_tac) (l6.trans (by scalar_tac))
  obtain ⟨e4, l4⟩ := o4_post4 o41 _ (by scalar_tac) (l5.trans (by scalar_tac))
  obtain ⟨e3, l3⟩ := o3_post4 o31 _ (by scalar_tac) (l4.trans (by scalar_tac))
  obtain ⟨e2, l2⟩ := o2_post4 o21 _ (by scalar_tac) (l3.trans (by scalar_tac))
  obtain ⟨e1, l1⟩ := o1_post4 o11 _ (by scalar_tac) (l2.trans (by scalar_tac))
  obtain ⟨e0, l0⟩ := o0_post4 o01 _ (by scalar_tac) (l1.trans (by scalar_tac))
  have z0 : is_column_upto (by8 o01.val) d.val (by8 b.val) 0 n.val := by assumption
  have z1 : is_column_upto (by8 o11.val) d.val (by8 b.val) 1 n.val := by assumption
  have z2 : is_column_upto (by8 o21.val) d.val (by8 b.val) 2 n.val := by assumption
  have z3 : is_column_upto (by8 o31.val) d.val (by8 b.val) 3 n.val := by assumption
  have z4 : is_column_upto (by8 o41.val) d.val (by8 b.val) 4 n.val := by assumption
  have z5 : is_column_upto (by8 o51.val) d.val (by8 b.val) 5 n.val := by assumption
  have z6 : is_column_upto (by8 o61.val) d.val (by8 b.val) 6 n.val := by assumption
  have z7 : is_column_upto (by8 o71.val) d.val (by8 b.val) 7 n.val := by assumption
  have := lemma_columns (params (vParamSet set)) _ (by8 b.val) n.val
    [by8 o01.val, by8 o11.val, by8 o21.val, by8 o31.val, by8 o41.val, by8 o51.val, by8 o61.val, by8 o71.val]
    (by omega) (by rw [hq, len_by8, show b.val.length = d.val * n.val from hb]; ring) rfl
    (show by8 (split_at_mut_back _).val = _ by rw [e0, e1, e2, e3, e4, e5, e6]; simp only [by8_append]; rfl) (by
      intro k hk
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      all_goals
        rw [hq]
        first
          | exact ⟨by show Seq.len (by8 o01.val) = _; scalar_tac, z0⟩ | exact ⟨by show Seq.len (by8 o11.val) = _; scalar_tac, z1⟩
          | exact ⟨by show Seq.len (by8 o21.val) = _; scalar_tac, z2⟩ | exact ⟨by show Seq.len (by8 o31.val) = _; scalar_tac, z3⟩
          | exact ⟨by show Seq.len (by8 o41.val) = _; scalar_tac, z4⟩ | exact ⟨by show Seq.len (by8 o51.val) = _; scalar_tac, z5⟩
          | exact ⟨by show Seq.len (by8 o61.val) = _; scalar_tac, z6⟩ | exact ⟨by show Seq.len (by8 o71.val) = _; scalar_tac, z7⟩)
  exact ⟨by simpa using l0, this.2 h1, h1 ▸ this.1⟩

@[step] theorem frodo.codec.unpack_transposed_spec (set : fastfrodo.frodo.params.ParamSet) (bt : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Slice Std.U8)
    (h1 : Seq.len (by8 bt.val) = 16 * (params (vParamSet set)).n)
    (h2 : Seq.len (by8 b.val) = packed_len (params (vParamSet set))) :
    fastfrodo.frodo.codec.unpack_transposed set bt b ⦃ bt' =>
      Seq.len (by8 bt'.val) = Seq.len (by8 bt.val) ∧
      all_reduced (params (vParamSet set)) (by8 bt'.val) ∧
      mat (params (vParamSet set)) (by8 bt'.val) 8 (params (vParamSet set)).n = transpose (unpack (params (vParamSet set)) (by8 b.val) (params (vParamSet set)).n 8) ⦄ := by
  unfold fastfrodo.frodo.codec.unpack_transposed
  split <;> step with frodo.codec.unpack_rows_spec <;> simp_all [params, vParamSet, vLevel, column]

end FrodoAsm.Verus.Kem
