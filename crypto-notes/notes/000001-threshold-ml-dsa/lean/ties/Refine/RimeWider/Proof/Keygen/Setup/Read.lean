import Refine.RimeWider.Proof.Keygen.Setup.Calls
/-! # The tests of enrolments, and the places of pieces -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
namespace Describing

/-! ## Places -/
theorem idxOf_filter (p : ℕ → Bool) {n m : ℕ} (hm : m < n) (h : p m) :
    ((List.range n).filter p).idxOf m = ((List.range m).filter p).length := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  rw [List.range_add, List.filter_append, List.idxOf_append_of_notMem (by simp), List.range_succ_eq_map]
  simp [h]
theorem places_of_spec (holders : Slice U64) (j : U16) {l : List Parties} (h : IsSets holders.val l)
    (hl : ∀ S ∈ l, S ⊆ Finset.Icc 1 64) (hn : l.length < 2 ^ 31) : keygen.places_of holders j
      ⦃ v => v.val.length = l.length ∧ ∀ m ∈ holding l {j.val}, (v.val[m]!).val = (holding l {j.val}).idxOf m ⦄ := by
  have len : holders.val.length = l.length := by simpa using congrArg List.length h
  let p : ℕ → Bool := fun m => ({j.val} : Parties) ⊆ l[m]!
  unfold keygen.places_of keygen.places_of_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun place hp => ?_
  refine index_loop _ (fun k (s : alloc.vec.Vec U32 × U32) => s.1.val.length = l.length ∧
    s.2.val = ((List.range k).filter p).length ∧ ∀ m < k, p m → (s.1.val[m]!).val = ((List.range m).filter p).length)
    _ _ _ _ (by simp) ⟨by rw [hp.1]; simpa using len, by simp, by simp⟩ ?_ ?_
  · rintro m it it' ⟨v, c⟩ hm e ⟨h1, h2, h3⟩
    have hm : m.val < l.length := by simpa [len] using hm
    dsimp only at h1 h2 h3
    have few : c.val ≤ m.val := by rw [h2]; simpa using List.length_filter_le p (List.range m.val)
    simp only [keygen.places_of_loop.body, e, bind_tc_ok]
    refine spec_bind (AllLive.Tie.slice_index holders m (by omega)) fun s hs => spec_bind (has_spec s j) fun b hb => ?_
    rw [hs, (h.get hl hm).2] at hb
    have hb : b = true ↔ p m.val := by simp [p, hb]
    split_ifs with c1
    · step as ⟨old, back, _, hback⟩
      step as ⟨c', hc'⟩
      refine ⟨_, rfl, by simp [hback, h1], ?_, fun k hk pk => ?_⟩
      · rw [hc', h2, List.range_succ, List.filter_append]; simp [hb.1 c1]
      · have : (back c).val = v.val.set m.val c := by simp [hback]
        dsimp only
        rw [this, AllLive.Tie.get_set _ _ _ _ (by omega)]
        split_ifs with c2
        · rw [h2, c2]
        · exact h3 k (by omega) pk
    · have np : ¬ p m.val := fun k => c1 (hb.2 k)
      refine (spec_ok _).2 ⟨_, rfl, h1, ?_, fun k hk pk => h3 k ?_ pk⟩
      · rw [h2, List.range_succ, List.filter_append]; simp [np]
      · by_contra c3
        exact np ((show k = m.val by omega) ▸ pk)
  · rintro it it' ⟨v, c⟩ e ⟨h1, -, h3⟩
    simp only [keygen.places_of_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun m hm => ?_⟩
    have ⟨m1, m2⟩ := mem_holding.1 hm
    have pm : p m := by simpa [p] using m2
    rw [h3 m (by simpa [len] using m1) pm]
    exact (idxOf_filter p m1 pm).symm

/-! ## Enrolments -/
variable (b : Slice U8) (ρ : Row) (hl : b.val.length = 69 + 4160 * ρ.N) (hN : ρ.N ≤ 64)
include hl hN
theorem repeats_spec (j : Usize) (hj : j.val < ρ.N) : keygen.repeats b j ⦃ y => y = true ↔ ∃ l ∈ Finset.Ico 1 (j.val + 1),
    Alike (Description.enrolment ⟨ρ, bytes b.val, false⟩ (j.val + 1)) (Description.enrolment ⟨ρ, bytes b.val, false⟩ l) ⦄ := by
  have big := usize_big
  unfold keygen.repeats keygen.repeats_loop
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  rw [ha] at ha1
  step as ⟨a2, ha2⟩
  step as ⟨s, hs⟩
  refine index_loop _ (fun k (y : Bool) => y = true ↔ ∃ l ∈ Finset.Ico 1 (k + 1),
    Alike (Description.enrolment ⟨ρ, bytes b.val, false⟩ (j.val + 1)) (Description.enrolment ⟨ρ, bytes b.val, false⟩ l)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' y hk e h
    simp only [keygen.repeats_loop.body, e, bind_tc_ok, IDENTITY_val]
    step as ⟨c, hc⟩
    step as ⟨c1, hc1⟩
    rw [hc] at hc1
    step as ⟨c2, hc2⟩
    step as ⟨o, ho⟩
    step as ⟨c3, hc3⟩
    refine spec_bind (range_part b s c3 (n := 2592) (by simp [hc3]) (by omega)) fun x1 e1 => ?_
    step as ⟨c4, hc4⟩
    refine spec_bind (range_part b o c4 (n := 2592) (by simp [hc4]) (by omega)) fun x2 e2 => ?_
    rw [slice_eq, bind_tc_ok]
    step as ⟨c5, hc5⟩
    step as ⟨c6, hc6⟩
    step as ⟨c7, hc7⟩
    refine spec_bind (range_part b c5 c7 (n := 1568) (by omega) (by omega)) fun x3 e3 => ?_
    step as ⟨c8, hc8⟩
    step as ⟨c9, hc9⟩
    step as ⟨c10, hc10⟩
    refine spec_bind (range_part b c8 c10 (n := 1568) (by omega) (by omega)) fun x4 e4 => ?_
    rw [slice_eq, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have alike : Alike (Description.enrolment ⟨ρ, bytes b.val, false⟩ (j.val + 1)) (Description.enrolment ⟨ρ, bytes b.val, false⟩ (k.val + 1)) ↔
        x1.val = x2.val ∨ x3.val = x4.val := by
      simp only [Alike, Description.enrolment, Nat.add_sub_cancel, part_drop]
      rw [part_take _ _ (by omega), part_take _ _ (by omega), ← bytes_inj, ← bytes_inj (a := x3.val), e1, e2, e3, e4]
      simp only [bytes_part]
      rw [show s.val = 69 + 4160 * j.val by omega, show o.val = 69 + 4160 * k.val by omega,
        show c5.val = 69 + 4160 * j.val + 2592 by omega, show c8.val = 69 + 4160 * k.val + 2592 by omega]
    simp only [Bool.or_eq_true, decide_eq_true_eq, h, or_assoc, ← alike]
    constructor
    · rintro (⟨l, h1, h2⟩ | h2)
      · exact ⟨l, by simp only [Finset.mem_Ico] at h1 ⊢; omega, h2⟩
      · exact ⟨_, by simp, h2⟩
    · rintro ⟨l, h1, h2⟩
      by_cases c : l = k.val + 1
      · exact .inr (c ▸ h2)
      · exact .inl ⟨l, by simp only [Finset.mem_Ico] at h1 ⊢; omega, h2⟩
  · intro it it' y e h
    simp only [keygen.repeats_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The test of party j's enrolment. -/
def test (φ : Fns) (d : Description) (j : ℕ) : Except Why Unit := do
  need (φ.valid ((d.enrolment j).drop 2592)) (.party j)
  need (∀ l ∈ Finset.Ico 1 j, ¬ Alike (d.enrolment j) (d.enrolment l)) .nobody
variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem enrolled_spec (j : Usize) (hj : j.val < ρ.N) :
    keygen.enrolled b j ⦃ (Gives (fun _ _ => True) · (test φ ⟨ρ, bytes b.val, false⟩ (j.val + 1))) ⦄ := by
  have big := usize_big
  unfold keygen.enrolled test
  rw [IDENTITY_val]
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  rw [ha] at ha1
  step as ⟨a2, ha2⟩
  step as ⟨s, hs⟩
  step as ⟨c, hc⟩
  step as ⟨c1, hc1⟩
  step as ⟨c2, hc2⟩
  refine spec_bind (range_part b c c2 (n := 1568) (by omega) (by omega)) fun x e => ?_
  refine spec_bind (hX.valid x (by show x.val.length = _; rw [e]; exact part_length _ (by omega))) fun y hy => ?_
  have ex : bytes x.val = (Description.enrolment ⟨ρ, bytes b.val, false⟩ (j.val + 1)).drop 2592 := by
    simp only [Description.enrolment, Nat.add_sub_cancel, part_drop]
    rw [e, bytes_part, show c.val = 69 + 4160 * j.val + 2592 by omega]
  rw [ex] at hy
  split_ifs with c3
  · rw [need_bind_pos (hy ▸ c3)]
    refine spec_bind (repeats_spec b ρ hl hN j hj) fun z hz => ?_
    split_ifs with c4
    · rw [need_neg (by obtain ⟨l, h1, h2⟩ := hz.1 c4; exact fun k => k l h1 h2)]
      exact (spec_ok _).2 rfl
    · rw [need_pos fun l h1 h2 => c4 (hz.2 ⟨l, h1, h2⟩)]
      exact (spec_ok _).2 trivial
  · rw [need_bind_neg (hy ▸ c3)]
    simp only [lift, bind_tc_ok]
    refine spec_bind (cast16 j (by omega)) fun i hi => (spec_ok _).2 ?_
    show Why.party _ = _
    rw [hi]
theorem all_enrolled_spec (n : Usize) (hn : n.val = ρ.N) :
    keygen.all_enrolled b n ⦃ (Gives (fun _ _ => True) · (ρ.parties.forM (test φ ⟨ρ, bytes b.val, false⟩))) ⦄ := by
  unfold keygen.all_enrolled keygen.all_enrolled_loop
  refine index_loop _ (fun k (y : Res Unit) => Gives (fun _ _ => True) y ((List.range' 1 k).forM (test φ ⟨ρ, bytes b.val, false⟩)))
    _ _ _ _ (by simp) trivial ?_ ?_
  · intro k it it' y hk e h
    simp only [keygen.all_enrolled_loop.body, e, bind_tc_ok]
    rw [forM_succ]
    obtain ⟨u, u', rfl, e2, -⟩ | ⟨w, rfl, e2⟩ := h.cases
    · simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
      rw [e2, ok_bind]
      exact spec_bind (enrolled_spec b ρ hl hN hX k (by omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
    · simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
      rw [e2, error_bind]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · intro it it' y e h
    simp only [keygen.all_enrolled_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [Row.parties, ← hn]; exact h⟩
end Describing
end Refine.RimeWider
