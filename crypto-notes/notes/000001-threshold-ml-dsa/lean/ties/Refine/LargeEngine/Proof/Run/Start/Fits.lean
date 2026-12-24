import Refine.LargeEngine.Proof.Run.Gather
/-! The caller's vectors against the sizes that a plan names. -/
noncomputable section
namespace Refine.LargeEngine.Start
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false

/-- The data has a reading in this ring and in these sizes. -/
def Fits (d : base.Data) (ρ : Ring) (planes count : ℕ) : Prop := ∃ v, IsData d v ∧ Sized v ρ planes count
theorem _root_.Refine.LargeEngine.IsData.fits {d : base.Data} {v : Vector} (h : IsData d v) {ρ : Ring} {planes count : ℕ} :
    Fits d ρ planes count ↔ Sized v ρ planes count := by
  refine ⟨?_, fun s => ⟨v, h, s⟩⟩
  rintro ⟨_, h', g, rfl, rfl, rfl⟩
  rcases v with _ | ⟨σ, g'⟩ <;> cases d <;> cases ρ <;> first | exact h'.elim | exact h.elim | skip
  all_goals cases σ <;> first | exact h.elim | exact ⟨_, rfl, (Holds.agree h' h).1, (Holds.agree h' h).2.1⟩

theorem top_bits {ty : UScalarTy} (l : List (UScalar ty)) {n w : ℕ} (hl : l.length = n / 64 + 1) (hw : w = (nats l).getD (n / 64) 0)
    (h : w < 2 ^ 64) : w >>> (n % 64) = 0 ↔ ∀ i, n ≤ i → lane .Bit l i = 0 := by
  refine ⟨fun e i hi => ?_, fun e => Nat.eq_of_testBit_eq fun j => ?_⟩
  · by_cases c : i / 64 = n / 64
    · have := congrArg (·.testBit (i % 64 - n % 64)) e
      simp only [Nat.testBit_shiftRight, Nat.zero_testBit, show n % 64 + (i % 64 - n % 64) = i % 64 by omega] at this
      simp only [lane, c, ← hw, this, Bool.toNat_false]
    · exact lane_past (by simp only [per]; omega)
  · rw [Nat.testBit_shiftRight, Nat.zero_testBit]
    by_cases c : n % 64 + j < 64
    · have := e (n + j) (by omega)
      simp only [lane, show (n + j) / 64 = n / 64 by omega, show (n + j) % 64 = n % 64 + j by omega, ← hw] at this
      revert this
      cases w.testBit (n % 64 + j) <;> simp
    · exact Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

section
variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [L : HeldLaws H ρ] (x : Planes Self (UScalar ty))
/-- Plane c of the words of x. -/
abbrev planeIn (ρ : Ring) (c : ℕ) : List (UScalar ty) := (x.data.val.drop (c * wordsFor ρ x.count.val)).take (wordsFor ρ x.count.val)

theorem fits_loop0_spec (n : Usize) (hn : n.val = 0 ∨ ρ = .Bit ∧ n = x.planes ∧ ¬ 64 ∣ x.count.val ∧
      x.data.val.length = x.planes.val * wordsFor ρ x.count.val) :
    run.fits_loop0 H ⟨0#usize, n⟩ x.count x.planes x.count x.data 0#u64 ⦃ r =>
      (r.val = 0 ↔ ∀ c < n.val, ∀ i, x.count.val ≤ i → lane ρ (planeIn x ρ c) i = 0) ⦄ := by
  unfold run.fits_loop0
  refine index_loop _ (fun k (s : U64) => s.val = 0 ↔ ∀ c < k, ∀ i, x.count.val ≤ i → lane ρ (planeIn x ρ c) i = 0) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro c it it' s hc e h
    obtain ⟨rfl, rfl, h64, hl⟩ := hn.resolve_left (by omega)
    simp only [run.fits_loop0.body, e, bind_tc_ok]
    step with Calls.Planes.plane_words H.BaseInst x c hl hc as ⟨p, hp⟩
    have room := succ_mul_le (n := wordsFor .Bit x.count.val) hc
    have lp : p.val.length = x.count.val / 64 + 1 := by
      rw [hp, List.length_take, List.length_drop, hl, min_eq_left (by omega), wordsFor_bit]; omega
    step as ⟨a, ea⟩
    step with Calls.Base.word_spec H.BaseInst p a rfl (by omega) as ⟨w, ew⟩
    step as ⟨b, eb⟩
    step as ⟨y, ey⟩
    simp only [lift, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, h, ey, eb, top_bits p.val lp (ea ▸ ew) w.hBounds, hp]
    simp only [Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq]
  · intro it it' s e h
    simp only [run.fits_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩

theorem fits_loop1_spec (n : Usize) (a : U64) (hn : n.val = 0 ∨ ρ = .Q ∧ n.val = x.data.val.length) :
    run.fits_loop1 H ⟨0#usize, n⟩ x.data a ⦃ r => (r.val = 0 ↔ a.val = 0 ∧ ∀ i < n.val, lane ρ x.data.val i < size ρ) ⦄ := by
  unfold run.fits_loop1
  refine index_loop _ (fun k (s : U64) => s.val = 0 ↔ a.val = 0 ∧ ∀ i < k, lane ρ x.data.val i < size ρ) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro i it it' s hi e h
    obtain ⟨rfl, hl⟩ := hn.resolve_left (by omega)
    obtain rfl : ty = .U32 := L.kind
    simp only [run.fits_loop1.body, e, bind_tc_ok, lift]
    have hq : (UScalar.cast .U64 mldsa.ring.Q).val = 8380417 := by simp [mldsa.ring.Q]
    step as ⟨m, em⟩
    step with Calls.Base.get_spec H.BaseInst x.data.deref i (by simp [per, alloc.vec.Vec.deref]; omega) as ⟨v, ev⟩
    step as ⟨y, ey⟩
    refine ⟨_, rfl, ?_⟩
    have lt := lane_lt_word (ρ := .Q) x.data.val i.val
    have ev' : v.val = lane .Q x.data.val i.val % 2 ^ 64 := by simpa [alloc.vec.Vec.deref] using ev
    have key : y.val = 0 ↔ lane .Q x.data.val i.val < size .Q := by
      rw [ey, core.num.U64.wrapping_sub_val_eq, Nat.shiftRight_eq_div_pow]
      simp only [size, q, UScalarTy.numBits, UScalar.size] at lt ⊢
      omega
    rw [UScalar.val_or, Nat.or_eq_zero_iff, h, key]
    simp only [Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, forall_eq, and_assoc]
  · intro it it' s e h
    simp only [run.fits_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩

omit L in
theorem holds_some (hp : x.planes.val < 2 ^ 16) (hc : x.count.val < 2 ^ 44) (hl : x.data.val.length = x.planes.val * wordsFor ρ x.count.val) :
    (∃ g, Holds ρ x g) ↔ (∀ c < x.planes.val, ∀ i, x.count.val ≤ i → lane ρ (planeIn x ρ c) i = 0) ∧ Reduced ρ x.data.val := by
  refine ⟨fun ⟨g, h⟩ => ⟨fun c k i hi => ?_, h.reduced⟩, fun h => ⟨⟨x.planes.val, x.count.val, fun c i => lane ρ (planeIn x ρ c) i⟩,
    rfl, rfl, ⟨hp, hc⟩, hl, fun c k => plane_self ?_ ((h.2.drop _).take _) (h.1 c k)⟩⟩
  · rw [planeIn, h.count]; exact (h.plane c (h.planes ▸ k)).outside i (h.count ▸ hi)
  · have := succ_mul_le (a := x.planes.val) (n := wordsFor ρ x.count.val) k
    simp only [List.length_take, List.length_drop, hl]; omega

theorem fits_spec (d : base.Data) (planes count : Usize) (hp : planes.val < 2 ^ 16) (hc : count.val < 2 ^ 44) :
    run.fits H d planes count ⦃ b => (b = true ↔ Fits d ρ planes.val count.val) ⦄ := by
  have : Fact Words64 := ⟨Laws.words64 H.BaseInst⟩
  have um := Calls.wide
  unfold run.fits
  step as ⟨o, ho⟩
  cases o with
  | none => simpa [Fits, Sized] using fun g a _ => (ho g a).elim
  | some x =>
    have key : Fits d ρ planes.val count.val ↔ (∃ g, Holds ρ x g) ∧ x.planes = planes ∧ x.count = count := by
      simp only [Fits, Sized, ho.2]
      refine ⟨?_, fun ⟨⟨g, h⟩, a, b⟩ => ⟨_, ⟨g, rfl, h⟩, g, rfl, a ▸ h.planes.symm, b ▸ h.count.symm⟩⟩
      rintro ⟨_, ⟨g, rfl, h⟩, _, ⟨⟩, a, b⟩
      exact ⟨⟨g, h⟩, UScalar.eq_of_val_eq (h.planes.trans a), UScalar.eq_of_val_eq (h.count.trans b)⟩
    rw [key]
    have none0 : ∀ count, run.fits_loop0 H ⟨0#usize, 0#usize⟩ count x.planes x.count x.data 0#u64 = ok 0#u64 := fun _ => Build.eq_ok <| by
      unfold run.fits_loop0
      refine index_loop _ (fun _ (s : U64) => s = 0#u64) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp at hi) fun it it' s e h => ?_
      simp only [run.fits_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h⟩
    obtain ⟨z, none1, -⟩ := spec_imp_exists (fits_loop1_spec H x 0#usize 0#u64 (.inl rfl))
    dsimp only
    by_cases e1 : x.planes = planes
    swap
    · simp [e1, none0, none1]
    by_cases e2 : x.count = count
    swap
    · subst e1; simp [e2, none0, none1]
    subst e1 e2
    obtain ⟨w, ew, hw⟩ := spec_imp_exists (Laws.words (B := H.BaseInst) x.count)
    have := Nat.mul_le_mul hp.le ((wordsFor_le ρ _).trans hc.le)
    simp only [if_true, ew, bind_tc_ok, Build.mul_eq x.planes w (by rw [hw]; omega)]
    by_cases e3 : x.data.val.length = x.planes.val * wordsFor ρ x.count.val
    swap
    · have : x.data.len ≠ word (x.planes.val * w.val) := fun e => e3 (by
        have := congrArg (·.val) e
        rw [Build.word_val (by rw [hw]; omega), hw] at this
        simpa using this)
      have n : ¬ ∃ g, Holds ρ x g := fun ⟨g, h⟩ => e3 (by rw [h.length, h.planes, h.count])
      simp [this, none0, none1, n]
    have : x.data.len = word (x.planes.val * w.val) := by rw [Build.len_eq, e3, hw]
    simp only [this, decide_true, if_true, Laws.ring (B := H.BaseInst), bind_tc_ok, Build.ringEq, Build.multiple_eq x.count 64#usize (by simp),
      and_true, holds_some x hp hc e3]
    have past : ρ ≠ .Bit ∨ 64 ∣ x.count.val → ∀ c i, x.count.val ≤ i → lane ρ (planeIn x ρ c) i = 0 := fun h c i hi => by
      refine lane_past ((Nat.mul_le_mul_left _ (List.length_take_le ..)).trans ?_)
      by_cases b : ρ = .Bit
      · have := h.resolve_left (by simp [b])
        subst b
        simp only [per, wordsFor_bit]; omega
      · rw [per_of_ne b, wordsFor_of_ne b]; omega
    obtain ⟨n, en, hn⟩ : ∃ n : Usize, (if decide (ρ = .Bit) = true then if decide ((64#usize).val ∣ x.count.val) = true then ok 0#usize
        else ok x.planes else ok 0#usize) = ok n ∧ (n.val = 0 ∧ (ρ ≠ .Bit ∨ 64 ∣ x.count.val) ∨ ρ = .Bit ∧ n = x.planes ∧ ¬ 64 ∣ x.count.val) := by
      by_cases a : ρ = .Bit <;> by_cases b : 64 ∣ x.count.val <;> simp [a, b]
    obtain ⟨m, em, hm⟩ : ∃ m : Usize, (if decide (ρ = .Q) = true then ok (word (x.planes.val * w.val)) else ok 0#usize) = ok m ∧
        (m.val = 0 ∧ ρ ≠ .Q ∨ ρ = .Q ∧ m.val = x.data.val.length) := by
      by_cases a : ρ = .Q <;> simp [a, ← this]
    rw [en, em, bind_tc_ok]
    step with fits_loop0_spec H x n (hn.imp (·.1) fun h => ⟨h.1, h.2.1, h.2.2, e3⟩) as ⟨a, ha⟩
    step with fits_loop1_spec H x m a (hm.imp (·.1) id) as ⟨b, hb⟩
    simp only [ct.open, spec_ok, decide_eq_true_eq, UScalar.eq_equiv, hb, ha, show (0#u64).val = 0 from rfl]
    refine and_congr ?_ ?_
    · rcases hn with ⟨h, h'⟩ | ⟨-, rfl, -⟩
      · simpa [h] using fun c _ => past h' c
      · rfl
    · rcases hm with ⟨h, h'⟩ | ⟨rfl, h⟩
      · simpa [h] using reduced_of_ne L.kind h' _
      · exact ⟨fun k => reduced_of_lt (by simpa [per, h] using k), fun k i _ => k i⟩
end

theorem fits_at_spec [Fact Words64] (all : Slice base.Data) (i : Usize) (ρ : Ring) (planes count : Usize) (h : ρ ≠ .Huge)
    (hp : planes.val < 2 ^ 16) (hc : count.val < 2 ^ 44) : run.fits_at all i ρ planes count ⦃ b =>
      (b = true ↔ ∃ d ∈ all.val[i.val]?, Fits d ρ planes.val count.val) ⦄ := by
  unfold run.fits_at
  dsimp only
  split
  · have hi : i.val < all.val.length := by scalar_tac
    simp only [List.getElem?_eq_getElem hi, Option.mem_def, Option.some.injEq, exists_eq_left', Build.sidx all i hi, bind_tc_ok]
    cases ρ
    exacts [fits_spec onBit _ _ _ hp hc, fits_spec onSmall _ _ _ hp hc, fits_spec onWide _ _ _ hp hc, fits_spec onQ _ _ _ hp hc, (h rfl).elim]
  · simp [List.getElem?_eq_none (show all.val.length ≤ i.val by scalar_tac)]

end Refine.LargeEngine.Start
