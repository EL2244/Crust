import Refine.MoulinMajorityFull.Proof.CheckCalls
import Refine.MoulinMajorityFull.Proof.CheckFlow
open MoulinMajority
open moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts moulin_majority_full.link.received moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Classical
variable {F W K : Type} {L : Received}

def Opens (I : field.Scalar F) (R : F → K → Prop) (L : Received) (side : Side) (k : Usize) (n : ℕ) (z : ℕ → K)
    (ok : Prop) : Prop := check.opened I L side k ⦃ r => Tab R r.1.val n z ∧ (r.2 = true ↔ ok) ⦄
theorem check_eq_ite (t : Test) {b : Bool} {p : Prop} [Decidable p] (h : b = true ↔ p) :
    check t b = ok (if p then .Ok () else .Err (.Failed t)) := by
  unfold check holds; cases b <;> simp_all
@[simp] theorem branch_ok {T : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T End) = ok (.Continue x) := rfl
@[simp] theorem branch_err {T : Type} (e : End) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T End) = ok (.Break (.Err e)) := rfl
@[simp] theorem residual_err (T : Type) (e : End) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame End) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem listed_spec (C : field.Extended F W) (hne : ∀ a b, C.ScalarInst.corecmpPartialEqInst.ne a b ⦃ r => (r = true ↔ a ≠ b) ⦄)
    {R : F → K → Prop} {k : Usize} {n : ℕ} {z : ℕ → K} {p : Prop} (h : Opens C.ScalarInst R L .Dealers k n z p) {S : W → Prop}
    (hread : ∀ s : Slice F, Tab R s.val n z → C.ElementInst.read s 0#usize ⦃ S ⦄) :
    check.listed C L k ⦃ r => if p then ∃ w, r = .Ok w ∧ S w else r = .Err (.Failed .CoinDegree) ⦄ := by
  obtain ⟨⟨v, b⟩, e, hv, hb⟩ := spec_imp_exists h
  dsimp only at hv hb
  have full : ∃ s, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice F) v () = ok s := ⟨_, rfl⟩
  obtain ⟨s, es⟩ := full
  unfold check.listed
  simp only [e, bind_tc_ok, core.hint.black_box, uncurry_apply_pair, check_eq_ite .CoinDegree hb]
  by_cases hp : p
  · simp only [hp, if_true, branch_ok, bind_tc_ok, es]
    refine spec_bind (core.slice.cmp.PartialEqSlice.eq_homo_spec _ s s hne) fun c hc => ?_
    rw [if_pos (hc.2 rfl)]
    step with hread _ hv.deref as ⟨w, hw⟩
    exact ⟨w, rfl, hw⟩
  · simp [hp]
variable {G : Setup} {t : MoulinMajority.Task G} {l : Party G → Vals}
def OpensP (L : Received) (t : MoulinMajority.Task G) (l : Party G → Vals) (side : Side) (ls : List (Party G)) (k : Usize) (a n : ℕ) :
    Prop := Opens field.Fp.Insts.Moulin_majority_fullFieldScalar IsP L side k n (fun g => zeroOf G.point ls t.f fun j => (l j (a + g)).1)
      (Cols G.point ls t.f n fun j g => (l j (a + g)).1)
def OpensQ (L : Received) (t : MoulinMajority.Task G) (l : Party G → Vals) (side : Side) (ls : List (Party G)) (k : Usize) (n : ℕ) :
    Prop := Opens field.Fq.Insts.Moulin_majority_fullFieldScalar IsQ L side k n (fun g => zeroOf G.point ls t.f fun j => (l j g).2)
      (Cols G.point ls t.f n fun j g => (l j g).2)
theorem listed_p (h : OpensP L t l .Dealers t.dealers 0#usize 0 8) : check.listed Moulin_majority_fullFieldExtendedExtFp87 L 0#usize ⦃ r =>
    if Cols G.point t.dealers t.f 8 fun j g => (l j g).1 then
      ∃ w, r = .Ok w ∧ Is4 w (quadAt (fun g => zeroOf G.point t.dealers t.f fun j => (l j g).1) 0)
    else r = .Err (.Failed .CoinDegree) ⦄ := by
  simp only [OpensP, Nat.zero_add] at h
  exact listed_spec Moulin_majority_fullFieldExtendedExtFp87 fpLaws.ne h
    (S := fun w => Is4 w (quadAt (fun g => zeroOf G.point t.dealers t.f fun j => (l j g).1) 0))
    fun s hs => kp_at hs 0#usize (by decide)
theorem first_coins_spec (hD : Apart t.dealers t.f) (hl : ∀ j ∈ t.dealers, l j = cut (8, 16) (l j))
    (h0 : OpensP L t l .Dealers t.dealers 0#usize 0 8) (h1 : OpensQ L t l .Dealers t.dealers 1#usize 16) :
    check.first_coins L ⦃ r => match coinOf t l with
      | some ρ => ∃ a b, r = .Ok (a, b) ∧ Is4 a ρ.1 ∧ Is8 b ρ.2
      | none => r = .Err (.Failed .CoinDegree) ⦄ := by
  unfold check.first_coins
  step with listed_p h0 as ⟨r, hr⟩
  split_ifs at hr with c0
  · obtain ⟨a, rfl, ha⟩ := hr
    simp only [branch_ok, bind_tc_ok]
    step with listed_spec Moulin_majority_fullFieldExtendedExtFq165 fqLaws.ne h1 fun s hs => kq_read hs le_rfl as ⟨r, hr⟩
    split_ifs at hr with c1
    · obtain ⟨b, rfl, hb⟩ := hr
      rw [coin_some hD hl c0 c1]
      simpa using ⟨ha, hb⟩
    · rw [hr, coin_none hl fun c => c1 c.2]; simp
  · rw [hr, coin_none hl fun c => c0 c.1]; simp
theorem coin_spec (hD : Apart t.dealers t.f) (hl : ∀ j ∈ t.dealers, l j = cut (8, 0) (l j))
    (h0 : OpensP L t l .Dealers t.dealers 0#usize 0 8) : check.coin L ⦃ r => match coinOf t l with
      | some ρ => ∃ a, r = .Ok a ∧ Is4 a ρ.1
      | none => r = .Err (.Failed .CoinDegree) ⦄ := by
  refine spec_mono (listed_p h0) fun r hr => ?_
  split_ifs at hr with c0
  · rw [coin_some hD hl c0 fun k hk => absurd hk (Nat.not_lt_zero k)]; exact hr
  · rw [coin_none hl fun c => c0 c.1]; exact hr
theorem last_coin_spec {P : Plan} (hP : Sized P) (p : Usize) (hp : p.val = P.products) (hD : Apart t.dealers t.f)
    (hl : ∀ j ∈ t.dealers, l j = cut (8, 0) (l j)) (h0 : OpensP L t l .Dealers t.dealers 0#usize 0 8) :
    check.last_coin L p ⦃ r => match coinOf t l with
      | some ρ => if ∀ e ∈ Icc 1 P.k2, ρ.1 ≠ (e : E4) then ∃ a, r = .Ok a ∧ Is4 a ρ.1 else r = .Err (.Failed .CoinRange)
      | none => r = .Err (.Failed .CoinDegree) ⦄ := by
  have := hP.bounds
  unfold check.last_coin
  step with coin_spec hD hl h0 as ⟨r, hr⟩
  cases e : coinOf t l with
  | none => rw [e] at hr; simp [show r = _ from hr]
  | some ρ =>
    rw [e] at hr
    obtain ⟨a, rfl, ha⟩ := hr
    simp only [branch_ok, bind_tc_ok]
    step with pieces_spec _ hp hP as ⟨k1, k2, pc, e, h1, h2⟩
    step as ⟨i, hi⟩; simp only [e] at hi; obtain rfl : i = k2 := hi
    step with misses_spec ha as ⟨b, hb⟩
    rw [check_eq_ite _ (p := ∀ e ∈ Icc 1 P.k2, ρ.1 ≠ (e : E4)) (by simp only [hb, h2, decide_eq_true_eq])]
    split_ifs <;> simp [ha]
theorem test_spec (hD : Apart t.dealers t.f) (hl : ∀ j ∈ t.dealers, l j = cut (40, 16) (l j))
    (h2 : OpensP L t l .Dealers t.dealers 2#usize 8 24) (h3 : OpensP L t l .Dealers t.dealers 3#usize 32 8)
    (h0 : OpensP L t l .Old t.partyList 0#usize 0 8) (h1 : OpensQ L t l .Old t.partyList 1#usize 16) :
    check.test L ⦃ r => let z (k : ℕ) := zeroOf G.point t.dealers t.f fun j => (l j (8 + k)).1
      r = if Passes t l then .Ok () else .Err (.Failed (if Cols G.point t.dealers t.f 24 (fun j k => (l j (8 + k)).1) ∧
        quadAt z 0 * quadAt z 8 = quadAt z 16 then .DealtDegree else .Products)) ⦄ := by
  obtain ⟨⟨v, b2⟩, e2, hv, c2⟩ := spec_imp_exists h2
  obtain ⟨⟨_, b3⟩, e3, -, c3⟩ := spec_imp_exists h3
  obtain ⟨⟨_, b0⟩, e0, -, c0⟩ := spec_imp_exists h0
  obtain ⟨⟨_, b1⟩, e1, -, c1⟩ := spec_imp_exists h1
  simp only [Nat.zero_add] at c0 c1 c2 c3 hv
  unfold check.test
  simp only [e0, e1, e2, e3, bind_tc_ok, passes_iff hD hl, ← c0, ← c1, ← c2, ← c3]
  generalize (fun g => zeroOf G.point t.dealers t.f fun j => (l j (8 + g)).1) = z at hv ⊢
  refine spec_bind (Pₘ := fun b => b = true ↔ b2 = true ∧ quadAt z 0 * quadAt z 8 = quadAt z 16) ?_ fun b hb => ?_
  · cases b2
    · simp
    · simp only [if_true]
      step with kp_at hv.deref as ⟨x, hx⟩; step with kp_at hv.deref as ⟨y, hy⟩; step as ⟨w, hw⟩
      step with kp_at hv.deref as ⟨u, hu⟩; step as ⟨c, hc⟩
      simpa using hc ▸ decide_eq_true_iff
  · rw [check_eq_ite _ hb]
    by_cases c : b2 = true ∧ quadAt z 0 * quadAt z 8 = quadAt z 16
    · cases b3 <;> cases b0 <;> cases b1 <;> simp [c, check, holds]
    · simp only [c, if_false, bind_tc_ok, branch_err, residual_err, spec_ok, false_and]
end Refine.MoulinMajorityFull.Check
