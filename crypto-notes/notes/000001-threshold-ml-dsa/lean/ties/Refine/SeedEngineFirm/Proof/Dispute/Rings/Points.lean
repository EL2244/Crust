import Refine.SeedEngineFirm.Proof.Dispute.Laws
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Ring.Loans
/-! # Eight words as a small value -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {P : Plan} {b : field.Base} {m : ℕ}

/-- The sizes of small values by class, and which words the reading counts. -/
structure Sizes (C : Dead R T) (m : ℕ) : Prop where
  parts : C.parts = if C.Wide then m else 1
  width : C.width = [1, 3, 2, 3].getD C.cls 0
  top : C.top = [2 ^ m, q, 1021, 2 ^ 22].getD C.cls 0
  pad : ∀ l k, C.ofCoords (l ++ List.replicate k 0) = C.ofCoords l
  trim : C.Wide → ∀ l : List ℕ, C.ofCoords ((l.take C.parts).map (· % 2 ^ 22)) = C.ofCoords l
theorem Algebra.sized (A : Algebra C P) (width : C.width = [1, 3, 2, 3].getD C.cls 0)
    (trim : C.Wide → ∀ l : List ℕ, C.ofCoords ((l.take C.parts).map (· % 2 ^ 22)) = C.ofCoords l) : Sizes C (deg P) :=
  ⟨A.sizes.2.2.1, width, A.sizes.2.1, fun l k => A.sizes.2.2.2 _ _ fun i => by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
    split
    · rfl
    · rw [List.getElem?_eq_none (by omega)]; split <;> rfl, trim⟩
/-- The laws that each class proves by itself. -/
structure Core (C : Dead R T) (P : Plan) (b : field.Base) : Prop extends Sizes C (deg P) where
  sub : ∀ a a' x y, Near C a x → Near C a' y → field.Base.sub b a a' ⦃ r => C.IsPt r (x - y) ⦄
  mul : ∀ a a' x y, Near C a x → Near C a' y → field.Base.mul b a a' ⦃ r => C.IsPt r (x * y) ⦄
  inverse : ∀ a x, Near C a x → field.Base.inverse b a ⦃ r => C.IsPt r (Ring.inverse x) ⦄
  holder : ∀ j : Usize, j.val < P.terms.n.val → field.Base.holder b j ⦃ r => C.IsPt r (C.point j.val) ⦄
  slot : ∀ s : Usize, s.val < P.terms.slots.val → field.Base.slot b P.terms s ⦃ r => C.IsPt r (C.slot P.terms s.val) ⦄
  power : ∀ k : Usize, k.val < (if C.cls = 0 ∨ C.Wide then deg P else 1) → field.Base.power b k ⦃ r => C.IsPt r (C.z ^ k.val) ⦄
  lane : ∀ ring planes (count i : Usize) d v, C.narrow ring → planes = 1 ∨ planes = deg P → IsVec (deg P) planes ring count.val d v → v.There →
    (∀ h l, v = .two h l → h ≤ 22) → i.val < count.val → field.Base.lane b d count i ⦃ r => C.IsPt r ((C.lanes v).getD i.val 0) ⦄
  factor : ∀ a w, ¬ C.Wide → IsFactor (deg P) (classAt C.whole) a w → a.val < C.top ∧ small C a.val = C.pick w
  wideFactor : ∀ a w, C.Wide → IsWideFactor (deg P) a w → Near C a (C.pick w)

/-! ## Words -/
theorem class_eq (x y : firm.pads.Class) : firm.pads.Class.Insts.CoreCmpPartialEqClass.eq x y = ok (decide (x = y)) := by
  cases x <;> cases y <;> simp [firm.pads.Class.Insts.CoreCmpPartialEqClass.eq, read_discriminant, firm.pads.Class.read_discriminant]
theorem class_spec (r : Ring) : program.firm.class r = ok (classAt r) := by cases r <;> rfl
theorem base_of (h : Valid P.terms) (r : Ring) (e : classOf r = C.cls) : field.Base.of P.terms r ⦃ b => IsBase C P b ⦄ := by
  unfold field.Base.of
  rw [class_spec, bind_tc_ok]
  exact spec_bind (SeedEngine.Proof.small_spec _ h) fun s hs => (spec_ok _).2 ⟨by simp only [classAt, e, Dead.cls], hs⟩
theorem IsBase.wide (h : IsBase C P b) : b.«class» = .Wide ↔ C.Wide := by
  rw [h.1, classAt, Dead.Wide, Dead.cls]
  cases C.whole <;> simp [classOf]
theorem nats_eight (a : Array U64 8#usize) : (nats a.val).length = 8 := by simp
theorem word_at (a : Array U64 8#usize) (i : Usize) (h : i.val < 8) : Array.index_usize a i ⦃ r => r.val = (nats a.val)[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun r e => by
    rw [e, getElem!_pos (nats a.val) _ (by simpa using h)]; simp [nats]
theorem pt_nats (a : U32) : field.pt a ⦃ r => nats r.val = a.val :: List.replicate 7 0 ⦄ := by
  unfold field.pt
  simp only [lift, bind_tc_ok, spec_ok]
  simp [nats, Array.make]
theorem zeros_nats : nats (Array.repeat 8#usize 0#u64).val = List.replicate 8 0 := by simp [nats]
theorem cut_plain (h : b.«class» ≠ .Wide) (a : Array U64 8#usize) (n : Usize) : field.Base.cut b a n ⦃ r => r = a ⦄ := by
  unfold field.Base.cut field.Base.cut_loop
  simp only [class_eq, h, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
  refine index_loop _ (fun _ x => x = a) _ _ _ _ le_rfl rfl (fun i it it' s hi => absurd hi (by simp)) fun it it' s e hs => ?_
  simp only [field.Base.cut_loop.body, e, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem cut_wide (h : b.«class» = .Wide) (a : Array U64 8#usize) (n : Usize) (hn : n.val < 64) :
    field.Base.cut b a n ⦃ r => nats r.val = (nats a.val).map (· % 2 ^ n.val) ⦄ := by
  unfold field.Base.cut field.Base.cut_loop
  simp only [class_eq, h, decide_true, if_true, bind_tc_ok]
  refine spec_mono (fill_loop _ (fun j (v : U64) => v.val = (nats a.val)[j]! % 2 ^ n.val) _ _ a (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' x _ hi e _ h2
    have hi : i.val < 8 := hi
    simp only [field.Base.cut_loop.body, e, lift, bind_tc_ok]
    refine spec_bind (Batch.Proof.mask_spec n hn) fun k hk => spec_bind (word_at x i hi) fun y hy => ?_
    refine spec_bind (Array.update_spec x i _ (by simpa using hi)) fun z hz => (spec_ok _).2 ⟨y &&& k, ?_, by rw [hz]⟩
    have := h2 i.val (.inr le_rfl)
    rw [getElem!_pos x.val _ (by simpa using hi), getElem!_pos a.val _ (by simpa using hi)] at this
    rw [Scalar.and_low hk, hy, getElem!_pos (nats x.val) _ (by simpa using hi), getElem!_pos (nats a.val) _ (by simpa using hi)]
    simp [nats, this]
  · intro it it' x e
    simp only [field.Base.cut_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < 8 := by simpa using h1
    have := hr.1 j (by simp) hj
    rw [getElem!_pos r.val _ (by simpa using hj), getElem!_pos (nats a.val) _ (by simpa using hj)] at this
    simpa [nats] using this
theorem bits_val : field.BITS.val = 22 := by unfold field.BITS; rfl

/-! ## Points -/
theorem isPt_clear {a y} (h : C.IsPt a y) (c : ℕ) (hc : C.parts ≤ c) : (nats a.val)[c]! = 0 := by
  obtain ⟨l, ⟨e, -⟩, e'⟩ := h
  rw [e', List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_replicate]
  split <;> rfl
theorem Sizes.near (S : Sizes C m) {a y} (h : C.IsPt a y) : Near C a y := by
  refine ⟨?_, isPt_clear h⟩
  unfold Loose
  split
  · obtain ⟨l, hl, e⟩ := h
    rw [e, S.pad, hl.2.2]
  · exact h
theorem Near.isPt {a y} (h : Near C a y) (w : ¬ C.Wide) : C.IsPt a y := by simpa only [Loose, if_neg w] using h.1
theorem Loose.isPt {a y} (h : Loose C a y) (w : ¬ C.Wide) : C.IsPt a y := by simpa only [Loose, if_neg w] using h
/-- Outside the ring over 2^22 a point is its first word. -/
theorem Sizes.one (S : Sizes C m) (w : ¬ C.Wide) {a y} :
    C.IsPt a y ↔ ∃ c < C.top, nats a.val = c :: List.replicate 7 0 ∧ small C c = y := by
  have p := S.parts
  rw [if_neg w] at p
  refine ⟨fun ⟨l, ⟨h1, h2, h3⟩, e⟩ => ?_, fun ⟨c, h1, h2, h3⟩ => ⟨[c], ⟨p.symm, by simpa using h1, h3⟩, by rw [h2, p]; rfl⟩⟩
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (h1.trans p)
  exact ⟨c, h2 c (by simp), by rw [e, p]; rfl, h3⟩
theorem isPt_zero (A : Algebra C P) {a : Array U64 8#usize} (h : nats a.val = List.replicate 8 0) : C.IsPt a 0 :=
  ⟨_, A.zero.1, by rw [h, ← List.replicate_add]; congr 1; have := A.shape.2.1; omega⟩
theorem isPt_coords (A : Algebra C P) {a y} (h : C.IsPt a y) :
    C.Coords (C.coords y) y ∧ nats a.val = C.coords y ++ List.replicate (8 - C.parts) 0 := by
  obtain ⟨l, hl, e⟩ := h
  rw [A.coords l y hl]; exact ⟨hl, e⟩
theorem split_at {l : List ℕ} {k : ℕ} (hl : l.length = 8) (h : ∀ c, k ≤ c → l[c]! = 0) : l = l.take k ++ List.replicate (8 - k) 0 := by
  conv_lhs => rw [← List.take_append_drop k l]
  congr 1
  refine List.eq_replicate_iff.2 ⟨by simp [hl], fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h (k + i) (by omega)
  rw [getElem!_pos l _ (by simp at hi; omega)] at this
  rw [List.getElem_drop]; exact this
/-- The low 22 bits of the first words are the coordinates. -/
theorem Sizes.coords (S : Sizes C m) (A : Algebra C P) (w : C.Wide) {a : Array U64 8#usize} {y} (h : Loose C a y) :
    C.Coords (((nats a.val).take C.parts).map (· % 2 ^ 22)) y := by
  have c : C.cls = 3 := w
  refine ⟨by have := A.shape.2.1; simp; omega, fun x hx => ?_, by rw [S.trim w]; simpa only [Loose, if_pos w] using h⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  have : C.top = 2 ^ 22 := by rw [S.top, c]; simp only [List.getD_cons_succ, List.getD_cons_zero]
  rw [this]; exact Nat.mod_lt z (Nat.two_pow_pos 22)
theorem Sizes.cut (S : Sizes C m) (A : Algebra C P) (hb : IsBase C P b) {a y} (h : Near C a y) :
    field.Base.cut b a field.BITS ⦃ r => C.IsPt r y ⦄ := by
  by_cases w : C.Wide
  · refine spec_mono (cut_wide (hb.wide.2 w) a _ (by rw [bits_val]; norm_num)) fun r e => ⟨_, S.coords A w h.1, ?_⟩
    rw [e, bits_val]
    conv_lhs => rw [split_at (nats_eight a) h.2]
    simp
  · exact spec_mono (cut_plain (mt hb.wide.1 w) a _) fun r e => e ▸ h.isPt w
theorem Sizes.pt (S : Sizes C m) (A : Algebra C P) (a : U32) (h : C.Wide ∨ a.val < C.top) :
    field.pt a ⦃ r => Near C r (small C a.val) ∧ (a.val < C.top → C.IsPt r (small C a.val)) ⦄ := by
  refine spec_mono (pt_nats a) fun r e => ?_
  obtain ⟨p1, p8, -⟩ := A.shape
  have k (h : a.val < C.top) : C.IsPt r (small C a.val) := by
    refine ⟨[a.val] ++ List.replicate (C.parts - 1) 0, ⟨by simp; omega, fun c hc => ?_, S.pad _ _⟩, ?_⟩
    · rcases List.mem_append.1 hc with hc | hc
      · rwa [List.mem_singleton.1 hc]
      · rw [List.eq_of_mem_replicate hc]; omega
    · rw [e, List.append_assoc, ← List.replicate_add, show C.parts - 1 + (8 - C.parts) = 7 by omega]; rfl
  refine ⟨?_, k⟩
  by_cases w : C.Wide
  · refine ⟨by rw [Loose, if_pos w, e]; exact S.pad [a.val] 7, fun c hc => ?_⟩
    obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rw [e, List.getElem!_cons_succ, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  · exact S.near (k (h.resolve_left w))

end Refine.SeedEngineFirm.Dispute
