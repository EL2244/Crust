import Sylvanite.Proof.Impl.Pw.Session
import Sylvanite.Proof.Impl.Pw.Hashing
import Sylvanite.Gen.Pw.Quota
/-! The quota. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
attribute [-simp] ExceptT.run_bind ExceptT.run_map ExceptT.run_pure ExceptT.run_throw ExceptT.run_lift
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK α β : Type} {I : host.Host η K St SK} (H : HostSpec I)

@[step] theorem times_spec (a b : U64) : quota.times a b ⦃ r => r.val = sat (a.val * b.val) ⦄ := by
  unfold quota.times sat
  step as ⟨o, ho⟩
  rcases o with _ | x <;> simp only [WP.spec_ok] <;> simp [U64.max_eq, U64.rMax] at ho ⊢ <;> omega

private theorem sat_add (a b : U64) : (core.num.U64.saturating_add a b).val = sat (a.val + b.val) := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, sat]
  have : UScalar.max .U64 = 2 ^ 64 - 1 := by scalar_tac
  rw [this, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega), min_comm]
private theorem sat_sub (a b : U64) : (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have := a.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]; omega
private theorem max_spec (a b : U64) :
    (if a > b then Result.ok a else Result.ok b) ⦃ x => x.val = max a.val b.val ⦄ := by
  split <;> simp only [WP.spec_ok] <;> scalar_tac

@[step] theorem bucket_spec (r) (old n now : U64) : quota.bucket r old n now ⦃ a w =>
    a.val = ((rateV r).charge old.val n.val now.val).1 ∧ w.val = ((rateV r).charge old.val n.val now.val).2 ⦄ := by
  unfold quota.bucket
  refine WP.spec_bind (max_spec old now) fun x hx => ?_
  step as ⟨i, hi⟩
  simp only [Std.lift, bind_tc_ok]
  step as ⟨j, hj⟩
  simp [Rate.charge, rateV, sat_add, sat_sub, hx, hi, hj]

theorem charge_spec (r old) (n now : U64) : quota.charge r old n now ⦃ x =>
    resV (fun a : Array U64 2#usize => (a.val[0]!.val, a.val[1]!.val)) x =
      some (charge (ratesV r) (old.val[0]!.val, old.val[1]!.val) n.val now.val) ⦄ := by
  unfold quota.charge charge
  step as ⟨r0, h0⟩
  step as ⟨o0, g0⟩
  step as ⟨a, wa, ha, hwa⟩
  step as ⟨r1, h1⟩
  step as ⟨o1, g1⟩
  step as ⟨b, wb, hb, hwb⟩
  have e0 : (ratesV r).1 = rateV r0 := by simp [ratesV, h0]
  have e1 : (ratesV r).2 = rateV r1 := by simp [ratesV, h1]
  have f0 : old.val[0]! = o0 := by simp [g0]
  have f1 : old.val[1]! = o1 := by simp [g1]
  simp only [e0, e1, f0, f1, ← ha, ← hb, ← hwa, ← hwb]
  refine WP.spec_bind (max_spec wa wb) fun x hx => ?_
  rw [← hx]
  split
  · rename_i h; subst h; simp [Array.make]; rfl
  · have : x.val ≠ 0 := by scalar_tac
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    split <;> simp only [bind_tc_ok] <;> step as ⟨i5, h5⟩ <;>
      simp only [this, if_false, resV_err, errV, Option.map_some] <;> congr 3 <;> scalar_tac

theorem spend_spec {T} {IT : quota.Table T} (S : TableSpec IT) (t : T) (r) (nm : Str) (now n c)
    (hn : Small nm.val) (hS : S.serves (hashV 16 "quota" [sV nm])) : quota.spend IT t r nm now n c ⦃ x t' => ∃ e,
      (∀ h, exec H.ans (spend (ratesV r) (sV nm) now.val (S.full t) n.val c (S.view t)).run h = some (e, h)) ∧
      resV id x = some (e.map fun _ => ()) ∧
      ∀ q, e = .ok q → S.view t' = (if c then q else S.view t) ∧ S.full t' = S.full t ⦄ := by
  unfold quota.spend spend
  step as ⟨s, hs⟩
  step with frame_spec s "quota" (by rw [hs]; decide) (by simp [hs]) as ⟨f, hf⟩
  step as ⟨f1, hf1⟩
  step as ⟨id, h1, h2⟩
  have hs' : S.serves (sV id.deref) := by rw [sV, deref_val]; exact (show bytesV id.val = _ from h1) ▸ hS
  obtain ⟨⟨⟨old, full⟩, t1⟩, hr, g1, g2, g3, g4⟩ := WP.spec_imp_exists (S.read t id.deref hs')
  obtain ⟨x, hx, g5⟩ := WP.spec_imp_exists (charge_spec r old n now)
  simp only [sV, bV, deref_val, List.nil_append] at g1 g2 h1
  simp only [hr, hx, bind_tc_ok, uncurry_apply_pair, exec_run_bind, exec_hash, Option.bind_some, exec_lift]
  erw [← h1, ← g1]
  rcases x with new | er
  · simp only [resV_ok, Option.some.injEq] at g5
    simp only [← g5, branch_ok, bind_tc_ok, ← g2]
    by_cases hk : full = true
    · simp only [hk, not_true, decide_false, bind_tc_ok, check_false, branch_err, residual_err, WP.spec_ok, WP.uncurry'_pair]
      exact ⟨.error (.limited 60), by simp, by simp [errV], by simp⟩
    · obtain rfl := Bool.eq_false_iff.2 hk
      simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.not_false, bind_tc_ok, check_true, branch_ok]
      apply WP.spec_mono (S.write t1 id.deref new c hs')
      rintro ⟨x, t2⟩ ⟨rfl, g6, g7⟩
      refine ⟨.ok _, fun h => by simp only [exec_check]; rfl, rfl, ?_⟩
      rintro _ ⟨⟩
      cases c <;> simp [g6, g7, g3, g4, g2, sV]
  · obtain ⟨e, g6, g7⟩ := resV_err_eq g5
    simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok, WP.uncurry'_pair, g7]
    exact ⟨.error e, fun _ => rfl, by simp [g6], by simp⟩

/-- The allowance of `a`, whose table is `q`. -/
theorem allowance_spec {T} {IT : quota.Table T} (S : TableSpec IT) (a : quota.Allowance T) (ha : Small a.name.val)
    (hS : S.serves (hashV 16 "quota" [bV a.name])) :
    BudgetSpec H (quota.Allowance.Insts.Sylvanite_pwGateBudget IT)
      (fun b q => b = { a with table := b.table } ∧ S.view b.table = q ∧ S.full b.table = S.full a.table)
      fun n => spend (ratesV a.rates) (bV a.name) a.now.val (S.full a.table) n := by
  rintro ⟨t, rates, nm, now⟩ q n c ⟨h1, rfl, h3⟩ - -
  cases h1
  show quota.Allowance.Insts.Sylvanite_pwGateBudget.take IT _ n c ⦃ _ ⦄
  unfold quota.Allowance.Insts.Sylvanite_pwGateBudget.take
  step with spend_spec H S t a.rates a.name.deref a.now n c (by simpa using ha) (by simpa [sV] using hS) as ⟨x, t', e, g1, g2, g3⟩
  exact ⟨e, by simpa [sV, ← h3] using g1, g2, fun q hq => ⟨(g3 q hq).1, (g3 q hq).2.trans h3⟩⟩

end Sylvanite.Impl.Pw
