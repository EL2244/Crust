import Refine.MoulinUnaided.Statement.Wire
import Refine.MoulinUnaided.Proof.CoreField
import Refine.MoulinCore.Proof.Stream.Draw
/-! # The streams of moulin-core, in the readings of the statement -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_core Classical

/-- The words that one draw of a value modulo m reads: up to the first below m, and at most the largest size. -/
def wordsRead (m : ℕ) (f : Xof) : ℕ :=
  if h : ∃ i < Usize.max, Wire.word (Wire.bitsOf m) f i < m then Nat.find h + 1 else Usize.max
/-- The value that the draw gives: its last word, or 0 if no word lies below m. -/
def drawn (m : ℕ) (f : Xof) : ZMod m :=
  if ∃ i < Usize.max, Wire.word (Wire.bitsOf m) f i < m then (Wire.word (Wire.bitsOf m) f (wordsRead m f - 1) : ℕ) else 0
theorem drawn_of_first {m i : ℕ} {f : Xof} (hi : i < Usize.max) (lt : Wire.word (Wire.bitsOf m) f i < m)
    (ge : ∀ k < i, ¬ Wire.word (Wire.bitsOf m) f k < m) :
    wordsRead m f = i + 1 ∧ drawn m f = (Wire.word (Wire.bitsOf m) f i : ℕ) := by
  have h : ∃ i < Usize.max, Wire.word (Wire.bitsOf m) f i < m := ⟨i, hi, lt⟩
  have e : Nat.find h = i := (Nat.find_eq_iff h).2 ⟨⟨hi, lt⟩, fun k hk c => ge k hk c.2⟩
  have w : wordsRead m f = i + 1 := by rw [wordsRead, dif_pos h, e]
  exact ⟨w, by rw [drawn, if_pos h, w]; rfl⟩

theorem yields_opened (rate : Usize) (h : 8 ≤ rate.val) (f : Xof) : Yields (hash.opened rate f) f :=
  ⟨by simp [hash.opened], by simpa [hash.opened] using h, funext fun i => by simp [hash.opened]⟩
theorem digits_sum (g : ℕ → ℕ) (w : ℕ) : Nat.ofDigits 256 (List.ofFn fun b : Fin w => g b) = ∑ i ∈ Finset.range w, g i * 256 ^ i := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.ofFn_succ_last, Nat.ofDigits_append, Finset.sum_range_succ, ← ih]
    simp [mul_comm]
theorem word_eq (b i : ℕ) (f : Xof) : Wire.word b f i = f.word b ((b + 7) / 8) i :=
  congrArg (· % 2 ^ b) (digits_sum (fun k => (f ((b + 7) / 8 * i + k)).val) _)
variable {s : hash.Stream} {f : Xof}
open Refine.Moulin in
theorem value_yields {F : Type} {I : field.Scalar F} {m : ℕ} (L : Refine.Moulin.Laws I m) (h : Yields s f)
    (hb : Wire.bitsOf m = m.log2 + 1) {w : ℕ} (hw : w = (Wire.bitsOf m + 7) / 8) (h3 : w = 3 ∨ w = 6) :
    hash.Stream.value I s ⦃ r => (L.good r.1 ∧ L.val r.1 = drawn m f) ∧ Yields r.2 (f.past (w * wordsRead m f)) ⦄ := by
  replace h : StreamIs s f := ⟨h.le, h.room, h.eq⟩
  have we (i) : Wire.word (Wire.bitsOf m) f i = f.word (Wire.bitsOf m) w i := hw ▸ word_eq ..
  by_cases c : ∃ i < Usize.max, Wire.word (Wire.bitsOf m) f i < m
  · obtain ⟨i, hi, lt⟩ := c
    have e : ∃ i, f.word (Wire.bitsOf m) w i < m := ⟨i, we i ▸ lt⟩
    have small : Nat.find e < Usize.max := (Nat.find_min' e (we i ▸ lt)).trans_lt hi
    obtain ⟨e1, e2⟩ := drawn_of_first small ((we _).symm ▸ Nat.find_spec e) fun k hk => (we k).symm ▸ Nat.find_min e hk
    refine spec_mono (value_spec L h hb hw h3 e small) fun r ⟨a, b, d⟩ => ⟨⟨a, by rw [b, e2, we]⟩, ?_⟩
    rw [e1]; exact ⟨d.le, d.room, d.eq⟩
  · rw [drawn, if_neg c, wordsRead, dif_neg c]
    obtain ⟨b, eb, hb'⟩ := spec_imp_exists L.bits_eq
    obtain ⟨mm, em, rfl⟩ := spec_imp_exists L.modulus
    have bb : Wire.bitsOf mm.val = b.val := by omega
    have one (N : Usize) (hN : N.val = w) : hash.Stream.draw_within N s mm b core.num.Usize.MAX ⦃ r =>
        r.1 = mm ∧ StreamIs r.2.1 (f.past (w * Usize.max)) ⦄ := by
      subst hN
      exact draw_within_none N h mm b _ (by omega) (by omega) (by omega) fun i hi lt =>
        c ⟨i, by simpa using hi, by rw [we, bb]; exact lt⟩
    unfold hash.Stream.value hash.Stream.value_within
    simp only [eb, em, bind_tc_ok, LawfulMonad.bind_assoc]
    have : b.val ≤ 48 := by omega
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    refine spec_bind (Pₘ := fun r : hash.Stream × Usize × U64 => r.2.2 = mm ∧ StreamIs r.1 (f.past (w * Usize.max))) ?_ ?_
    · rcases h3 with c | c
      · obtain rfl : i2 = 3#u32 := by scalar_tac
        exact spec_bind (one 3#usize c.symm) fun ⟨_, _, _⟩ c => (spec_ok _).2 c
      · obtain rfl : i2 = 6#u32 := by scalar_tac
        exact spec_bind (one 6#usize c.symm) fun ⟨_, _, _⟩ c => (spec_ok _).2 c
    rintro ⟨s', _, x⟩ ⟨rfl, c2⟩
    obtain ⟨y, ey, hy⟩ := spec_imp_exists (L.reduce x)
    simp only [Std.uncurry_apply_pair, ey, bind_tc_ok]
    exact (spec_ok _).2 ⟨hy.1, hy.2.trans (ZMod.natCast_self _), c2.le, c2.room, c2.eq⟩
theorem bits_of_p : Wire.bitsOf P = 44 := by decide +kernel
theorem bits_of_q : Wire.bitsOf q = 23 := by decide +kernel
theorem fill_yields (h : Yields s f) (out : Slice U8) :
    hash.Stream.fill s out ⦃ r => bytes r.2.val = f.first out.val.length ∧ Yields r.1 (f.past out.val.length) ⦄ := 
  spec_mono (Refine.Moulin.fill_spec ⟨h.le, h.room, h.eq⟩ out) fun _ r => ⟨r.1, r.2.le, r.2.room, r.2.eq⟩
theorem bytes_yields (N : Usize) (h : Yields s f) :
    hash.Stream.bytes N s ⦃ r => bytes r.1.val = f.first N.val ∧ Yields r.2 (f.past N.val) ⦄ := 
  spec_mono (Refine.Moulin.bytes_spec N ⟨h.le, h.room, h.eq⟩) fun _ r => ⟨r.1, r.2.le, r.2.room, r.2.eq⟩
theorem value_p (h : Yields s f) : hash.Stream.value field.Fp.Insts.Moulin_coreFieldScalar s ⦃ r =>
    Word r.1 (drawn P f) ∧ Yields r.2 (f.past (6 * wordsRead P f)) ⦄ :=
  spec_mono (value_yields Refine.Moulin.fpLaws h (by decide +kernel) (by rw [bits_of_p]) (.inr rfl)) fun _ r => ⟨.ofp r.1, r.2⟩
theorem value_q (h : Yields s f) : hash.Stream.value field.Fq.Insts.Moulin_coreFieldScalar s ⦃ r =>
    Word r.1 (drawn q f) ∧ Yields r.2 (f.past (3 * wordsRead q f)) ⦄ :=
  spec_mono (value_yields Refine.Moulin.fqLaws h (by decide +kernel) (by rw [bits_of_q]) (.inl rfl)) fun _ r => ⟨.ofq r.1, r.2⟩

variable [X : moulin_unaided.Ext]
theorem g_yields (l : Str) (p : Slice (Slice U8)) :
    hash.g l p ⦃ r => Yields r (X.g (hash.labelled l) (encoded (parts p.val))) ⦄ := (spec_ok _).2 (yields_opened _ (by decide) _)
theorem g_under_yields (k : Slice U8) (l : Str) (p : Slice (Slice U8)) :
    hash.g_under k l p ⦃ r => Yields r (X.g (hash.labelled l) (encoded (bytes k.val :: parts p.val))) ⦄ :=
  (spec_ok _).2 (yields_opened _ (by decide) _)
theorem prf_yields (k : Slice U8) (l : Str) (p : Slice (Slice U8)) :
    hash.prf k l p ⦃ r => Yields r (X.prf (bytes k.val) (hash.labelled l) (encoded (parts p.val))) ⦄ :=
  (spec_ok _).2 (yields_opened _ (by decide) _)
theorem hash_gives (l : Str) (p : Slice (Slice U8)) :
    hash.hash l p ⦃ d => bytes d.val = List.ofFn (X.hash (encoded (hash.labelled l :: parts p.val))) ⦄ :=
  (spec_ok _).2 (by simp [arr, bytes, unbytes, Function.comp_def, -List.ofFn_succ]; rfl)
theorem hash_owned_gives (l : Str) (p : Slice (alloc.vec.Vec U8)) :
    hash.hash_owned l p ⦃ d => bytes d.val = List.ofFn (X.hash (encoded (hash.labelled l :: owned p.val))) ⦄ :=
  (spec_ok _).2 (by simp [arr, bytes, unbytes, Function.comp_def, -List.ofFn_succ]; rfl)
end Refine.MoulinUnaided
