import Refine.RimeWider.Proof.Share.Base
/-! # The weights of pieces and of groups -/
noncomputable section
namespace Refine.RimeWider.Share
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range)

theorem mul_long (x y : I64) {v : ℤ} (h : x.val * y.val = v) (hv : |v| < 2 ^ 63) : x * y ⦃ r => r.val = v ⦄ := by
  have := abs_lt.1 hv
  exact spec_mono (IScalar.mul_spec (x := x) (y := y) (by rw [h, IScalar.min_IScalarTy_I64_eq]; simp [I64.min, I64.numBits]; omega)
    (by rw [h, IScalar.max_IScalarTy_I64_eq]; simp [I64.max, I64.numBits]; omega)) fun _ e => e.trans h
theorem abs_cast {n : ℕ} {B : ℤ} (h : (n : ℤ) < B) : |(n : ℤ)| < B := by rwa [abs_of_nonneg (by positivity)]
theorem next_long (it : core.ops.range.Range I64) : core.iter.range.IteratorRange.next core.iter.range.StepI64 it
    ⦃ (o : Option I64) (it' : core.ops.range.Range I64) => (if it.start.val < it.end.val then
      o = some it.start ∧ it'.start.val = it.start.val + 1 else o = none ∧ it'.start = it.start) ∧ it'.end = it.end ⦄ := by
  have e1 : core.iter.range.StepI64.partialOrdInst.lt it.start it.end = ok (decide (it.start.val < it.end.val)) := rfl
  have e2 : core.iter.range.StepI64.cloneInst.clone it.start = ok it.start := rfl
  unfold core.iter.range.IteratorRange.next
  rw [e1, e2]
  by_cases h : it.start.val < it.end.val
  · have h1 : it.start.val + 1 ≤ IScalar.max .I64 := by scalar_tac
    simp only [h, decide_true, if_true, bind_tc_ok]
    have key : core.iter.range.IScalarStep.forward_checked it.start 1#usize ⦃ o => ∃ n, o = some n ∧ n.val = it.start.val + 1 ⦄ := by
      unfold core.iter.range.IScalarStep.forward_checked
      rw [dif_pos (by simpa using h1)]
      exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    refine spec_bind key ?_
    rintro _ ⟨n, rfl, hn⟩
    simp [hn]
  · simp [h]
/-- A loop on 0..n of signed words. I k s holds before the turn k. -/
theorem long_loop {σ : Type} (body : core.ops.range.Range I64 × σ → Result (ControlFlow (core.ops.range.Range I64 × σ) σ))
    (I : ℕ → σ → Prop) (b : I64) (n : ℕ) (hn : b.val = n) (s : σ) (h0 : I 0 s)
    (hs : ∀ (i : I64) (k : ℕ) it it' s, i.val = k → k < n →
      core.iter.range.IteratorRange.next core.iter.range.StepI64 it = ok (some i, it') → I k s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (k + 1) s' ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next core.iter.range.StepI64 it = ok (none, it') →
      body (it, s) ⦃ r => r = done s ⦄) : loop body (⟨0#i64, b⟩, s) ⦃ I n ⦄ := by
  refine loop.spec_decr_nat (fun x : core.ops.range.Range I64 × σ => ((n : ℤ) - x.1.start.val).toNat)
    (fun x => x.1.end = b ∧ ∃ k : ℕ, k ≤ n ∧ x.1.start.val = k ∧ I k x.2) _ _ _ ?_ ⟨rfl, 0, by omega, rfl, h0⟩
  rintro ⟨it, c⟩ ⟨h1, k, hk, h2, h3⟩
  dsimp only at h1 h2 h3
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (next_long it)
  rw [h1, hn, h2] at e1
  split at e1
  · next hlt =>
    obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ k it it' c h2 (by omega) e h3) ?_
    rintro _ ⟨s', rfl, h4⟩
    dsimp only at e1 e2 ⊢
    exact ⟨⟨e2.trans h1, k + 1, by omega, by rw [e1]; simp, h4⟩, by omega⟩
  · next hlt =>
    obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' c e) ?_
    rintro _ rfl
    exact (show k = n by omega) ▸ h3

theorem choose_spec (n k : I64) (a b : ℕ) (hn : n.val = a) (hk : k.val = b) (ha : a ≤ 64) (hb : b ≤ 2) :
    share.choose n k ⦃ r => r.val = (a.choose b : ℕ) ⦄ := by
  unfold share.choose share.choose_loop
  rw [if_neg (by scalar_tac)]
  split_ifs with c
  · exact (spec_ok _).2 (by rw [Nat.choose_eq_zero_of_lt (by scalar_tac)]; rfl)
  have hba : b ≤ a := by scalar_tac
  refine long_loop _ (fun j (o : I64) => o.val = (a.choose j : ℕ)) k b hk _ (by simp) ?_ ?_
  · intro i j it it' o hi hj e ho
    have hc : a.choose j ≤ 64 := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      exacts [by simp, by simpa using ha]
    have hm : a.choose j * (a - j) ≤ 64 * 64 := Nat.mul_le_mul hc (by omega)
    have eq : (a.choose j : ℤ) * (a - j) = ((a.choose j * (a - j) : ℕ) : ℤ) := by push_cast [show j ≤ a by omega]; rfl
    simp only [share.choose_loop.body, e, bind_tc_ok]
    step as ⟨d, hd⟩
    have hd' : d.val = a - j := by rw [hd, hn, hi]
    have hp : o.val * d.val = ((a.choose j * (a - j) : ℕ) : ℤ) := by rw [ho, hd', eq]
    refine spec_bind (mul_long o d hp (abs_cast (by omega))) fun m hm' => ?_
    step as ⟨t, ht⟩
    obtain ⟨u, eu, hu⟩ := IScalar.div_spec (x := m) (y := t) (by omega) (by omega)
    rw [eu, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hu, hm', ht, hi, ← Nat.choose_succ_right_eq, Int.tdiv_eq_ediv_of_nonneg (by positivity)]
    push_cast
    exact Int.mul_ediv_cancel _ (by omega)
  · intro it it' o e
    simp [share.choose_loop.body, e]
/-- The weight of a piece that k of its g holders sign with, for groups of s parties and the weights β of estimates. -/
def weightOf (g s : ℕ) (β : List ℕ) (k : ℕ) : ℕ := ∑ a ∈ range s, β[a]! * (k - 1).choose a * (g - k).choose (s - 1 - a)
theorem choose_small {a b : ℕ} (ha : a ≤ 64) (hb : b ≤ 2) : a.choose b ≤ 2016 := by
  refine (Nat.choose_le_choose b ha).trans ?_
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;> decide
theorem weight_spec (g s k : I64) (beta : Array I64 3#usize) (G S K : ℕ) (β : List ℕ) (hg : g.val = G) (hs : s.val = S) (hk : k.val = K)
    (hβ : ints beta.val = β.map (↑)) (hb : ∀ a < 3, β[a]! < 2 ^ 18) (hG : G ≤ 64) (hS : S ≤ 3) (hK : 1 ≤ K ∧ K ≤ G) :
    share.weight g s beta k ⦃ w => w.val = weightOf G S β K ⦄ := by
  unfold share.weight share.weight_loop
  refine spec_mono (long_loop _ (fun j (w : I64) => w.val = (∑ a ∈ range j, β[a]! * (K - 1).choose a * (G - K).choose (S - 1 - a) : ℕ) ∧
    w.val ≤ j * 2 ^ 41) s S hs _ (by simp) ?_ ?_) fun w h => h.1
  · intro i j it it' w hi hj e ⟨hw, hw'⟩
    have c1 : (IScalar.hcast .Usize i).val = j := by
      rw [IScalar.hcast_val_eq, hi, Int.emod_eq_of_lt (by omega) (by
        have : (2 : ℤ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
        omega)]
      simp
    have bj : (beta.val[j]!).val = (β[j]! : ℕ) := by
      have l3 : β.length = 3 := by simpa using (congrArg List.length hβ).symm
      have := congrArg (·[j]?) hβ
      simp only [ints, List.getElem?_map, List.getElem?_eq_getElem (show j < beta.val.length by simp; omega),
        List.getElem?_eq_getElem (show j < β.length by omega), Option.map_some, Option.some.injEq] at this
      rw [getElem!_pos beta.val j (by simp; omega), getElem!_pos β j (by omega), this]
    have b1 := hb j (by omega)
    have s1 := choose_small (a := K - 1) (b := j) (by omega) (by omega)
    have s2 := choose_small (a := G - K) (b := S - 1 - j) (by omega) (by omega)
    have m1 : β[j]! * (K - 1).choose j ≤ 2 ^ 18 * 2016 := Nat.mul_le_mul b1.le s1
    have m2 : β[j]! * (K - 1).choose j * (G - K).choose (S - 1 - j) ≤ 2 ^ 18 * 2016 * 2016 := Nat.mul_le_mul m1 s2
    simp only [share.weight_loop.body, e, bind_tc_ok, lift]
    step with Refine.Mldsa.read_spec as ⟨b, eb⟩
    rw [c1] at eb
    step as ⟨k1, e1⟩
    refine spec_bind (choose_spec k1 i (K - 1) j (by omega) hi (by omega) (by omega)) fun u hu => ?_
    have p1 : b.val * u.val = ((β[j]! * (K - 1).choose j : ℕ) : ℤ) := by rw [eb, bj, hu]; push_cast; rfl
    refine spec_bind (mul_long b u p1 (abs_cast (by omega))) fun v hv => ?_
    step as ⟨g1, e2⟩
    step as ⟨t1, e3⟩
    step as ⟨t2, e4⟩
    refine spec_bind (choose_spec g1 t2 (G - K) (S - 1 - j) (by omega) (by omega) (by omega) (by omega)) fun y hy => ?_
    have p2 : v.val * y.val = ((β[j]! * (K - 1).choose j * (G - K).choose (S - 1 - j) : ℕ) : ℤ) := by
      rw [hv, hy]; push_cast; rfl
    refine spec_bind (mul_long v y p2 (abs_cast (by omega))) fun z hz => ?_
    step as ⟨w1, e5⟩
    refine ⟨_, rfl, by rw [e5, hw, hz, Finset.sum_range_succ]; push_cast; rfl, by push_cast; omega⟩
  · intro it it' w e
    simp [share.weight_loop.body, e]
end Refine.RimeWider.Share
