import Refine.MoulinMajorityFull.Proof.FieldWideBaseElem
import Refine.MoulinMajorityFull.Proof.PackedCheckGatedFitted
import Refine.MoulinMajorityFull.Proof.PackedCheckSmall
open Common Moulin MoulinMajority.Check MoulinMajority.Packed moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset Classical
open Common (Fq)
variable [X : MoulinMajority.Rust.Ext]

def zeroAt {K : Type} [_root_.Field K] [DecidableEq K] (ps : List ℕ) (f n : ℕ) (rv : List K) (g : ℕ) : K :=
  weighL (lagrL ((numL ps : List K).take (f + 1)) 0) ((colL rv n g).take (f + 1))
def gateBlockF (cs : List Moulin.Fp) (d g : ℕ) (x : Moulin.Fp) : Moulin.Fp := ∑ i ∈ range (d + 1), cs.getD ((d + 1) * g + i) 0 * x ^ i
def gateProdF (cs : List Moulin.Fp) (d : ℕ) (x : Moulin.Fp) : MoulinMajority.Check.Kp :=
  eightAt (fun g => gateBlockF cs d g x) 0 * eightAt (fun g => gateBlockF cs d g x) 8
omit X in
theorem gateProd_eq (cs : List U64) (d : ℕ) (x : Moulin.Fp) : gateProd cs d x = gateProdF (cs.map fpOf) d x := by
  have e (g) : gateBlock cs d g x = gateBlockF (cs.map fpOf) d g x := by
    unfold gateBlock gateBlockF
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases cs[(d + 1) * g + i]? <;> simp [fpOf]
  simp only [gateProd, gateProdF, e]

omit X in
theorem atZero_open_ok {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) {F' : shamir.Fit F}
    {ps : List ℕ} {f : ℕ} (hF : FitIs L F' (FitL.atZero ps f)) (hf : f + 1 ≤ ps.length) (hps : ps.length ≤ 256)
    (rows : Slice F) (n : ℕ) (hn : n ≤ 32) (hrl : rows.val.length = n * ps.length) :
    0 < F'.parties.val ∧ F'.parties.val + F'.opens.val ≤ Usize.max ∧ 64 * F'.parties.val ≤ Usize.max ∧
      rows.val.length = rows.val.length / F'.parties.val * F'.parties.val ∧ rows.val.length < 2 ^ 32 ∧
      rows.val.length * F'.weights.val.length ≤ Usize.max := by
  have ub : (2 : ℕ) ^ 32 - 1 ≤ Usize.max := by scalar_tac
  obtain ⟨hs1, ho1, hw1, -, -, -⟩ := hF
  have hs : F'.parties.val = ps.length := by rw [hs1]; simp [FitL.atZero, FitL.new]
  have ho : F'.opens.val = 1 := by rw [ho1]; simp [FitL.atZero, FitL.new]
  have hw : F'.weights.val.length ≤ 257 := by
    have := congrArg List.length hw1; simp only [List.length_map] at this; rw [this]; simp [FitL.atZero, FitL.new, numL]; omega
  have hr : rows.val.length ≤ 32 * 256 := by rw [hrl]; exact Nat.mul_le_mul hn hps
  refine ⟨by rw [hs]; omega, by rw [hs, ho]; omega, by rw [hs]; omega, by rw [hrl, hs, Nat.mul_div_cancel _ (by omega)],
    by omega, le_trans (Nat.mul_le_mul hr hw) (by omega)⟩

omit X in
theorem ite_some_eq {α : Type} {p : Prop} [Decidable p] {a : α} {o : Option α} (h : o = if p then some a else none) :
    (o.isSome ↔ p) ∧ ∀ v, o = some v → v = a := by
  by_cases hp : p
  · rw [if_pos hp] at h; subst h; exact ⟨iff_of_true rfl hp, fun v hv => (Option.some.inj hv).symm⟩
  · rw [if_neg hp] at h; subst h; exact ⟨iff_of_false (by simp) hp, fun v hv => by cases hv⟩

omit X in
theorem test_fails (tst : Test) (htst : tst ≠ .FreeName) (e : Unit → Result (core.result.Result Unit End)) :
    (do
      let r ← _root_.moulin_majority_full.check tst false
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
        | core.ops.control_flow.ControlFlow.Continue a => e a
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
            (core.convert.FromSame End) residual) ⦃ r => ∃ x, x ≠ Test.FreeName ∧ r = .Err (.Failed x) ⦄ := by
  simp [_root_.moulin_majority_full.check, holds, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame, htst]

def GateCode (ps K : List ℕ) (d f k : ℕ) (F : ℕ → MoulinMajority.Check.Kp) (slot : ℕ → Moulin.Fp) (first plain kept keptP : List Moulin.Fp) (keptQ : List Common.Fq) :
    Prop :=
  (∀ g < 16, FitsL (numL ps) (colL first 16 g) d) ∧ (∀ g < 24, FitsL (numL K) (colL kept 24 g) f) ∧
    (∑ s ∈ range k, F s * gateProdF (coefList ps d 16 first) d (slot s)) +
      eightAt (zeroAt K f 24 kept) 0 * eightAt (zeroAt K f 24 kept) 8 = eightAt (zeroAt K f 24 kept) 16 ∧
    (∀ g < 8, FitsL (numL ps) (colL plain 8 g) d) ∧ (∀ g < 8, FitsL (numL K) (colL keptP 8 g) f) ∧
    (∀ g < 16, FitsL (numL K) (colL keptQ 16 g) f)

theorem gate_at_spec (seats keepers : Slice U8) (d f k : Usize) (factors : Slice field.Kp) (rows : packed.check.GateRows)
    (hd : d.val + 1 ≤ seats.val.length) (hf : f.val + 1 ≤ keepers.val.length)
    (hsz : seats.val.length ≤ 256) (hkz : keepers.val.length ≤ 256)
    (hndP : (numL (seats.val.map (·.val)) : List Moulin.Fp).Nodup) (hndK : (numL (keepers.val.map (·.val)) : List Moulin.Fp).Nodup)
    (hndQ : (numL (keepers.val.map (·.val)) : List Common.Fq).Nodup) (hk1 : 1 ≤ k.val) (hk : k.val ≤ 256)
    (h1 : (∀ y ∈ rows.first.val, FpOk y) ∧ rows.first.val.length = 16 * seats.val.length)
    (h2 : (∀ y ∈ rows.plain.val, FpOk y) ∧ rows.plain.val.length = 8 * seats.val.length)
    (h3 : (∀ y ∈ rows.kept.val, FpOk y) ∧ rows.kept.val.length = 24 * keepers.val.length)
    (h4 : (∀ y ∈ rows.kept_p.val, FpOk y) ∧ rows.kept_p.val.length = 8 * keepers.val.length)
    (h5 : (∀ y ∈ rows.kept_q.val, FqOk y) ∧ rows.kept_q.val.length = 16 * keepers.val.length)
    {F : ℕ → MoulinMajority.Check.Kp} (hF : Check.Tab Check.Is4 factors.val k.val F) :
    packed.check.gate_at seats keepers d f k factors rows ⦃ r =>
      if GateCode (seats.val.map (·.val)) (keepers.val.map (·.val)) d.val f.val k.val F (fun s => (slotAt s : Moulin.Fp))
        (rows.first.val.map fpOf) (rows.plain.val.map fpOf) (rows.kept.val.map fpOf) (rows.kept_p.val.map fpOf)
        (rows.kept_q.val.map fqOf) then r = .Ok () else ∃ x, x ≠ Test.FreeName ∧ r = .Err (.Failed x) ⦄ := by
  have hck (tst : Test) (a : Bool) : _root_.moulin_majority_full.check tst a = ok (if a then .Ok () else .Err (.Failed tst)) := by
    cases a <;> simp [_root_.moulin_majority_full.check, holds]
  have ub : (2 : ℕ) ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold packed.check.gate_at
  step with check_slot_points_spec k hk1 hk as ⟨slots, hsl⟩
  have hdsl : (alloc.vec.Vec.deref slots).val = slots.val := by simp [alloc.vec.Vec.deref]
  have hslok : ∀ y ∈ (alloc.vec.Vec.deref slots).val, FpOk y := by
    rw [hdsl]; intro y hy; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy; exact (hsl.2 i hi).1
  have hdf : (alloc.vec.Vec.deref rows.first).val = rows.first.val := by simp [alloc.vec.Vec.deref]
  step with over_slots_fitted_spec seats d hd hsz hndP (alloc.vec.Vec.deref rows.first) (by rw [hdf]; exact h1.1)
    (by rw [hdf]; exact h1.2) factors hF (alloc.vec.Vec.deref slots) hslok (by rw [hdsl]; exact hsl.1) as ⟨first, hfa, hfb⟩
  have hKl : (keepers.val.map (·.val)).length = keepers.val.length := by simp
  step with points_Fit_at_zero_spec fpLaws keepers f hf as ⟨f1, hf1⟩
  have hf1' := hf1
  obtain ⟨hs1, ho1, hw1, -, -, -⟩ := hf1'
  have hdk : (alloc.vec.Vec.deref rows.kept).val = rows.kept.val := by simp [alloc.vec.Vec.deref]
  have hw1l : f1.weights.val.length = 1 + (keepers.val.length - (f.val + 1)) := by
    have := congrArg List.length hw1; simp only [List.length_map] at this; rw [this]; simp [FitL.atZero, FitL.new, numL]; omega
  have hs1v : f1.parties.val = keepers.val.length := by rw [hs1]; simp [FitL.atZero, FitL.new]
  have ho1v : f1.opens.val = 1 := by rw [ho1]; simp [FitL.atZero, FitL.new]
  have hwb : f1.weights.val.length ≤ 257 := by rw [hw1l]; omega
  have hrb : (alloc.vec.Vec.deref rows.kept).val.length ≤ 24 * 256 := by rw [hdk, h3.2]; omega
  step with points_Fit_open_spec fpLaws f1 _ hf1 (alloc.vec.Vec.deref rows.kept) (by rw [hdk]; exact h3.1)
    (by rw [hs1v]; omega) (by rw [hs1v, ho1v]; omega) (by rw [hs1v]; omega)
    (by rw [hdk, h3.2, hs1v, Nat.mul_div_cancel _ (by omega)])
    (by omega) (le_trans (Nat.mul_le_mul hrb hwb) (by omega)) as ⟨kept, hke, hkg⟩
  rw [hdk] at hke
  have hrl' : (rows.kept.val.map fpLaws.val).length = 24 * (keepers.val.map (·.val)).length := by simp [h3.2]
  have hfl : f.val + 1 ≤ (keepers.val.map (·.val)).length := by simpa using hf
  rw [atZero_open (K := ZMod Moulin.P) _ _ hfl hndK hrl'] at hke
  rw [hdf] at hfa hfb
  simp only [hdsl] at hfb
  set A1 := ∀ g < 16, FitsL (numL (seats.val.map (·.val))) (colL (rows.first.val.map fpOf) 16 g) d.val with hA1
  set A2 := ∀ g < 24, FitsL (numL (keepers.val.map (·.val))) (colL (rows.kept.val.map fpLaws.val) 24 g) f.val with hA2
  cases first with
  | none =>
    have hn1 : ¬ A1 := fun h => by simpa using hfa.2 h
    simp only [bind_tc_ok]
    exact spec_mono (test_fails Test.Products (by simp) _) fun r hr => by rw [if_neg (fun hc => hn1 hc.1)]; exact hr
  | some sv =>
    have hy1 : A1 := hfa.1 rfl
    cases kept with
    | none =>
      have hn2 : ¬ ∀ g < 24, FitsL (numL (keepers.val.map (·.val))) (colL (rows.kept.val.map fpLaws.val) 24 g) f.val :=
        fun h => by have := (ite_some_eq hke).1.2 h; simp at this
      simp only [bind_tc_ok]
      exact spec_mono (test_fails Test.Products (by simp) _) fun r hr => by rw [if_neg (fun hc => hn2 hc.2.1)]; exact hr
    | some kv =>
      have hy2 := (ite_some_eq hke).1.1 rfl
      have hkv := (ite_some_eq hke).2 _ rfl
      simp only [fpLaws_val] at hkv
      obtain ⟨cs, hcs, hsv⟩ := hfb sv rfl
      have hkvl : kv.val.length = 24 := by have := congrArg List.length hkv; simpa using this
      have hkvok : ∀ y ∈ kv.val, FpOk y := hkg kv rfl
      have hdkv : (alloc.vec.Vec.deref kv).val = kv.val := by simp [alloc.vec.Vec.deref]
      have hz (j : ℕ) (hj : j < 24) : fpOf (kv.val[j]'(by omega)) =
          zeroAt (keepers.val.map (·.val)) f.val 24 (rows.kept.val.map fpOf) j := by
        have := congrArg (fun l => l.getD j 0) hkv
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show j < kv.val.length by omega),
          List.getElem?_range hj, Option.map_some, Option.getD_some] at this
        rw [this]; rfl
      dsimp only
      step with kp_at_spec (alloc.vec.Vec.deref kv) 0#usize (by rw [hdkv, hkvl]; decide) (by rw [hdkv]; exact hkvok)
        as ⟨f2, hf2a, hf2b⟩
      step with kp_at_spec (alloc.vec.Vec.deref kv) 1#usize (by rw [hdkv, hkvl]; decide) (by rw [hdkv]; exact hkvok)
        as ⟨f3, hf3a, hf3b⟩
      step as ⟨f4', hf4a, hf4b⟩
      step as ⟨f5, hf5a, hf5b⟩
      step with kp_at_spec (alloc.vec.Vec.deref kv) 2#usize (by rw [hdkv, hkvl]; decide) (by rw [hdkv]; exact hkvok)
        as ⟨f6, hf6a, hf6b⟩
      step as ⟨hb, hhb⟩
      set z := zeroAt (keepers.val.map (·.val)) f.val 24 (rows.kept.val.map fpOf) with hzdef
      have hq (x : field.Kp) (i : ℕ) (hi : i < 3) (hx : ∀ c : Fin 8, cell4 x c = (alloc.vec.Vec.deref kv).val[8 * i + c.val]'(by
          rw [hdkv, hkvl]; omega)) : kpOf x = eightAt z (8 * i) := by
        unfold kpOf eightAt; congr 1; funext c
        have e := hx c
        simp only [cell4] at e
        rw [e]
        simp only [hdkv]
        exact hz _ (by omega)
      have h2v := hq f2 0 (by decide) hf2b
      have h3v := hq f3 1 (by decide) hf3b
      have h6v := hq f6 2 (by decide) hf6b
      have hsum : kpOf sv = ∑ s ∈ Finset.range k.val, F s *
          gateProdF (coefList (seats.val.map (·.val)) d.val 16 (rows.first.val.map fpOf)) d.val (slotAt s : Moulin.Fp) := by
        rw [hsv.2]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' := Finset.mem_range.1 hs
        rw [gateProd_eq, hcs, List.getD_eq_getElem _ _ (by rw [hsl.1]; exact hs')]
        rw [(hsl.2 s (by rw [hsl.1]; exact hs')).2]
      have hEQ : hb = true ↔ (∑ s ∈ Finset.range k.val, F s *
          gateProdF (coefList (seats.val.map (·.val)) d.val 16 (rows.first.val.map fpOf)) d.val (slotAt s : Moulin.Fp)) +
          eightAt z 0 * eightAt z 8 = eightAt z 16 := by
        rw [hhb]
        constructor
        · intro e; have := congrArg kpOf e; rw [hf5b, hf4b, hsum, h2v, h3v, h6v] at this; simpa using this
        · intro e; apply wide_kp_inj hf5a hf6a; rw [hf5b, hf4b, hsum, h2v, h3v, h6v]; simpa using e
      have hA2' : ∀ g < 24, FitsL (numL (keepers.val.map (·.val))) (colL (rows.kept.val.map fpOf) 24 g) f.val := hy2
      cases hbv : hb with
      | false =>
        exact spec_mono (test_fails Test.Products (by simp) _) fun r hr => by
          rw [if_neg (fun hc => by have := hEQ.2 hc.2.2.1; rw [hbv] at this; simp at this)]; exact hr
      | true =>
        have hyEQ := hEQ.1 hbv
        refine spec_bind (Pₘ := fun r => r = core.result.Result.Ok ()) (by rw [hck]; exact (spec_ok _).2 (by simp)) ?_
        rintro _ rfl
        refine spec_bind (Pₘ := fun cf => cf = core.ops.control_flow.ControlFlow.Continue ())
          (by simp [core.result.Result.Insts.CoreOpsTry.branch]) ?_
        rintro _ rfl
        dsimp only
        have hdp : (alloc.vec.Vec.deref rows.plain).val = rows.plain.val := by simp [alloc.vec.Vec.deref]
        step with points_Fit_at_zero_spec fpLaws seats d hd as ⟨g1, hg1⟩
        obtain ⟨p1, p2, p3, p4, p5, p6⟩ := atZero_open_ok fpLaws hg1 (by simpa using hd) (by simpa using hsz)
          (alloc.vec.Vec.deref rows.plain) 8 (by decide) (by rw [hdp, h2.2]; simp)
        step with points_Fit_open_spec fpLaws g1 _ hg1 (alloc.vec.Vec.deref rows.plain) (by rw [hdp]; exact h2.1)
          p1 p2 p3 p4 p5 p6 as ⟨o, hoe, hog⟩
        rw [hdp, atZero_open (K := ZMod Moulin.P) (n := 8) _ _ (by simpa using hd) hndP (by simp [h2.2])] at hoe
        have hB1 := (ite_some_eq hoe).1
        rw [Option.isSome_map] at hB1
        have hdkp : (alloc.vec.Vec.deref rows.kept_p).val = rows.kept_p.val := by simp [alloc.vec.Vec.deref]
        step with points_Fit_at_zero_spec fpLaws keepers f hf as ⟨g2, hg2⟩
        obtain ⟨q1, q2, q3, q4, q5, q6⟩ := atZero_open_ok fpLaws hg2 hfl (by simpa using hkz)
          (alloc.vec.Vec.deref rows.kept_p) 8 (by decide) (by rw [hdkp, h4.2]; simp)
        step with points_Fit_open_spec fpLaws g2 _ hg2 (alloc.vec.Vec.deref rows.kept_p) (by rw [hdkp]; exact h4.1)
          q1 q2 q3 q4 q5 q6 as ⟨o1, hoe1, hog1⟩
        rw [hdkp, atZero_open (K := ZMod Moulin.P) (n := 8) _ _ hfl hndK (by simp [h4.2])] at hoe1
        have hB2 := (ite_some_eq hoe1).1
        rw [Option.isSome_map] at hB2
        have hdkq : (alloc.vec.Vec.deref rows.kept_q).val = rows.kept_q.val := by simp [alloc.vec.Vec.deref]
        step with points_Fit_at_zero_spec fqLaws keepers f hf as ⟨g3, hg3⟩
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := atZero_open_ok fqLaws hg3 hfl (by simpa using hkz)
          (alloc.vec.Vec.deref rows.kept_q) 16 (by decide) (by rw [hdkq, h5.2]; simp)
        step with points_Fit_open_spec fqLaws g3 _ hg3 (alloc.vec.Vec.deref rows.kept_q) (by rw [hdkq]; exact h5.1)
          r1 r2 r3 r4 r5 r6 as ⟨o2, hoe2, hog2⟩
        rw [hdkq, atZero_open (K := ZMod q) (n := 16) _ _ hfl hndQ (by simp [h5.2])] at hoe2
        have hB3 := (ite_some_eq hoe2).1
        rw [Option.isSome_map] at hB3
        have hGC : GateCode (seats.val.map (·.val)) (keepers.val.map (·.val)) d.val f.val k.val F
            (fun s => (slotAt s : Moulin.Fp)) (rows.first.val.map fpOf) (rows.plain.val.map fpOf) (rows.kept.val.map fpOf)
            (rows.kept_p.val.map fpOf) (rows.kept_q.val.map fqOf) ↔ (o.isSome = true ∧ o1.isSome = true ∧ o2.isSome = true) := by
          constructor
          · intro hc; exact ⟨hB1.2 hc.2.2.2.1, hB2.2 hc.2.2.2.2.1, hB3.2 hc.2.2.2.2.2⟩
          · rintro ⟨a, b, c⟩; exact ⟨hy1, hA2', hyEQ, hB1.1 a, hB2.1 b, hB3.1 c⟩
        have his {α : Type} (x : Option α) : core.option.Option.is_some x = x.isSome := by cases x <;> rfl
        change (do
            let kept_q1 ← if o.isSome = true then if o1.isSome = true then ok o2.isSome else ok false else ok false
            _root_.moulin_majority_full.check Test.DealtDegree kept_q1) ⦃ r => if GateCode (seats.val.map (·.val)) (keepers.val.map (·.val)) d.val f.val k.val F
              (fun s => (slotAt s : Moulin.Fp)) (rows.first.val.map fpOf) (rows.plain.val.map fpOf) (rows.kept.val.map fpOf)
              (rows.kept_p.val.map fpOf) (rows.kept_q.val.map fqOf) then r = .Ok () else ∃ x, x ≠ Test.FreeName ∧ r = .Err (.Failed x) ⦄
        by_cases hc1 : o.isSome = true
        · rw [if_pos hc1]
          by_cases hc2 : o1.isSome = true
          · rw [if_pos hc2, bind_tc_ok, hck, spec_ok]
            by_cases hc3 : o2.isSome = true
            · rw [if_pos hc3, if_pos (hGC.2 ⟨hc1, hc2, hc3⟩)]
            · rw [if_neg hc3, if_neg (fun hc => hc3 (hGC.1 hc).2.2)]
              exact ⟨Test.DealtDegree, by simp, rfl⟩
          · rw [if_neg hc2, bind_tc_ok, hck, spec_ok]
            rw [if_neg (fun hc => hc2 (hGC.1 hc).2.1)]
            exact ⟨Test.DealtDegree, by simp, rfl⟩
        · rw [if_neg hc1, bind_tc_ok, hck, spec_ok]
          rw [if_neg (fun hc => hc1 (hGC.1 hc).1)]
          exact ⟨Test.DealtDegree, by simp, rfl⟩
end Refine.MoulinMajorityFull.Packed
