import Refine.OutsideTables.Proof.Sums.Leaves
/-! # The sums of an enrolment -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open seed_engine (Abort)

/-- What helper a adds: s₁, the wires and the products. -/
def stepE (p : Profile) (S a : ℕ) (part : ℕ → Bytes) : Option ((ℕ → Fq) × Vals × Vals) := let first := (enrollers p S).take (keepers p)
  both (opt a first ((unpackQ 1280 (part 0)).map fun y => cast y * fun _ => weight pointQ (-1) (setOf first) a))
    (both (opt a first ((readVals (132, 1) (part 1)).map (· * weightAt p first a 0)))
      (opt a (enrollers p S) ((readVals (512, 0) (part 2)).map (· * weightAt p (enrollers p S) a 0))))
def keyed (x : (ℕ → Fq) × Vals × Vals) : Keyed := ⟨x.1, x.2.1, x.2.2⟩
theorem both_opt {A B : Type} [Zero A] [Zero B] (a O) (x : Option A) (y : Option B) : both (opt a O x) (opt a O y) = opt a O (both x y) := by
  unfold opt; split <;> rfl

variable (W : Words64) {p : Profile} (h : Row p)
include W h
omit W in
theorem enrolSums_eq (S : ℕ) (m : List Bytes) (hm : m.length = p.m.val) : enrolSums p S m = orElse .Malformed
    (if ∀ a < p.m.val, m[a]!.length = (enrolLens p S a).sum then
      (total (List.range p.m.val) fun a => stepE p S a (partOf (enrolLens p S a) m[a]!)).map keyed else none) := by
  simp only [enrolSums, stepE, hm, ne_eq, not_true, if_false, total_both, (among_first h _).total, (among_enrollers h _).total]
  congr 1
  split <;> rename_i c
  · simp only [guard, if_pos c, both, keyed, Option.bind_eq_bind, Option.pure_def, Option.map_eq_bind, Function.comp_def, Option.bind_assoc, Option.bind_some]
  · simp only [guard, if_neg c]; rfl
theorem add_products_spec (O : Slice Usize) (a : Usize) (b : Slice U8) (t : Both) {v} (hO : ∀ l ∈ nats O.val, l < p.m.val)
    (hb : b.val.length = ifIn a.val (nats O.val) (valLen (512, 0))) (ht : Has (512, 0) t v) : hand.add_products p (O, a) b t ⦃ r y =>
      Added (Has (512, 0)) v (opt a.val (nats O.val) ((readVals (512, 0) (bytes b.val)).map (· * weightAt p (nats O.val) a.val 0))) r y ⦄ := by
  have z := sizes h
  refine part_cases b hb (by decide) ht fun m _ => spec_bind key_products fun l hl => spec_bind (take_at W (by simp) (by simp) b _ hl) fun r hr => ?_
  rcases Take.cases hr with ⟨rfl, u⟩ | ⟨r, y, rfl, u, hy⟩ <;> simp only [branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  · exact refused _ u
  refine spec_bind (set_spec W h O fun l hl => by have := hO l hl; omega) fun U hU => ?_
  exact spec_bind (weight_at W h U a 0#usize (hO _ m) (by simp; omega) hU hO) fun c hc => spec_bind (add_same ht hy hc) fun z hz =>
    (spec_ok _).2 (.inl ⟨_, by rw [u]; rfl, rfl, hz⟩)
theorem add_wires_spec (O : Slice Usize) (a : Usize) (b : Slice U8) (t : forms.Enrolled) {v : (ℕ → Fq) × Vals} (hO : ∀ l ∈ nats O.val, l < p.m.val)
    (hb : b.val.length = ifIn a.val (nats O.val) (3680 + valLen (132, 1))) (h1 : Holds 1280 t.s1.val v.1) (h2 : Has (132, 1) t.wires v.2) :
    hand.add_wires p (O, a) b t ⦃ r y => Added (fun (x : forms.Enrolled) v => Holds 1280 x.s1.val v.1 ∧ Has (132, 1) x.wires v.2 ∧ x.products = t.products) v
      (opt a.val (nats O.val) (both ((unpackQ 1280 ((bytes b.val).take 3680)).map fun y => cast y * fun _ => weight pointQ (-1) (setOf (nats O.val)) a.val)
        ((readVals (132, 1) ((bytes b.val).drop 3680)).map (· * weightAt p (nats O.val) a.val 0)))) r y ⦄ := by
  have z := sizes h
  refine part_cases (rel := fun (x : forms.Enrolled) (v : (ℕ → Fq) × Vals) => Holds 1280 x.s1.val v.1 ∧ Has (132, 1) x.wires v.2 ∧ x.products = t.products)
    (x := t) b hb (by omega) ⟨h1, h2, rfl⟩ fun m lb => ?_
  step as ⟨s, es, _⟩
  refine spec_bind long_place fun n en => spec_bind (take_residues_spec W s n (by omega)) fun r hr => ?_
  rw [en, show bytes s.val = (bytes b.val).take 3680 by rw [es]; simp [List.slice, bytes_take]] at hr
  rcases Take.cases hr with ⟨rfl, u⟩ | ⟨r, y, rfl, u, hy⟩ <;> simp only [branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  · exact (spec_ok _).2 (.inr ⟨by rw [u]; rfl, rfl⟩)
  obtain ⟨-, ly, lt, -⟩ := Batch.Proof.Codes.unpackQ_some u
  refine spec_bind (set_spec W h O fun l hl => by have := hO l hl; omega) fun U hU => ?_
  refine spec_bind (lagrange_atQ_spec U a 1#usize (by have := hO _ m; omega) (by simp)) fun c hc => spec_bind (lend _) ?_
  rintro ⟨s1, back⟩ ⟨e1, eb⟩
  refine spec_bind (scaled_spec _ c s1 (by rw [deref_val]; exact holds_cast hy ly lt) hc (e1 ▸ h1)) fun s2 h3 => ?_
  step as ⟨s', es', _⟩
  refine spec_bind key_wires fun l hl => spec_bind (take_at W (by simp) (by simp) s' _ hl) fun r hr => ?_
  rw [show bytes s'.val = (bytes b.val).drop 3680 by rw [es']; simp [bytes_drop]] at hr
  rcases Take.cases hr with ⟨rfl, u'⟩ | ⟨r, y', rfl, u', hy'⟩ <;> simp only [branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  · exact (spec_ok _).2 (.inr ⟨by rw [u, u']; rfl, rfl⟩)
  refine spec_bind (set_spec W h O fun l hl => by have := hO l hl; omega) fun U' hU' => ?_
  refine spec_bind (weight_at W h U' a 0#usize (hO _ m) (by simp; omega) hU' hO) fun c hc => spec_bind (add_same h2 hy' hc) fun z hz =>
    (spec_ok _).2 (.inl ⟨_, by rw [u, u']; rfl, rfl, ?_, ?_, rfl⟩)
  · rw [eb, ← hU]
    exact Holds.congr h3 fun i _ => by simp
  · exact hz
theorem enrolled_by_spec (S : ℕ) (A : Slice Usize) (a : Usize) (b : Slice U8) (t : forms.Enrolled) {v} (hA : nats A.val = enrollers p S)
    (ht : HasKey t (keyed v)) : hand.enrolled_by (.Ok ()) p (A, a) b t ⦃ r y => Added (fun x v => HasKey x (keyed v)) v
      (if b.val.length = (enrolLens p S a.val).sum then stepE p S a.val (partOf (enrolLens p S a.val) (bytes b.val)) else none) r y ⦄ := by
  have z := sizes h; have M := umax W
  have lA : A.val.length = 2 * p.h.val + 1 := by simpa [enrollers] using congrArg List.length hA
  simp only [hand.enrolled_by, branch_ok, bind_tc_ok]
  refine spec_bind (keepers_spec W h) fun n en => ?_
  step as ⟨F, eF, _⟩
  have hF : nats F.val = (enrollers p S).take (keepers p) := by rw [eF, ← hA, ← en]; simp [List.slice, nats]
  refine spec_bind (contains_spec F a) fun c1 h1 => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind key_wires fun l hl => spec_bind (bytes_at W (by simp) (by simp) l hl) fun n1 e1 => ?_
  have f1 := flag_val h1; have l1 := f1 ▸ ifIn_le _ _ 1
  have v1 : valLen (132, 1) = 841 := rfl
  have v2 : valLen (512, 0) = 3136 := rfl
  step as ⟨n2, e2⟩
  refine spec_bind (Usize.mul_spec (by have := Nat.mul_le_mul_right n2.val l1; omega)) fun k ek => spec_bind (contains_spec A a) fun c2 h2 => ?_
  refine spec_bind key_products fun l' hl' => spec_bind (bytes_at W (by simp) (by simp) l' hl') fun n3 e3 => ?_
  have f2 := flag_val h2; have l2 := f2 ▸ ifIn_le _ _ 1
  refine spec_bind (Usize.mul_spec (by have := Nat.mul_le_mul_right n3.val l2; omega)) fun k' ek' => ?_
  rw [f1, ifIn_mul, e2, e1] at ek; rw [f2, ifIn_mul, e3] at ek'
  have := ek ▸ ifIn_le _ _ _; have := ek' ▸ ifIn_le _ _ _
  step as ⟨all, ea⟩
  have two : ifIn a.val (nats F.val) 3680 + ifIn a.val (nats F.val) (valLen (132, 1)) = k.val := by rw [ek]; unfold ifIn; split <;> rfl
  have eL : enrolLens p S a.val = [ifIn a.val (nats F.val) 3680, ifIn a.val (nats F.val) (valLen (132, 1)), ifIn a.val (nats A.val) (valLen (512, 0))] := by
    rw [hF, hA]; rfl
  have sum : (enrolLens p S a.val).sum = all.val := by simp only [eL, List.sum_cons, List.sum_nil]; omega
  rw [sum]
  split <;> rename_i c
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 (.inr ⟨rfl, rfl⟩)
  have lb : b.val.length = all.val := by scalar_tac
  rw [if_pos lb]
  step as ⟨s, es, ls⟩
  refine spec_bind (add_wires_spec W h F a s t (v := (v.1, v.2.1)) (hF ▸ (among_first h S).2) (by rw [← ek]; exact ls) ht.1 ht.2.1) ?_
  rintro ⟨r, t'⟩ hr
  have parts : stepE p S a.val (partOf (enrolLens p S a.val) (bytes b.val)) = (both (opt a.val (nats F.val)
      (both ((unpackQ 1280 ((bytes s.val).take 3680)).map fun y => cast y * fun _ => weight pointQ (-1) (setOf (nats F.val)) a.val)
        ((readVals (132, 1) ((bytes s.val).drop 3680)).map (· * weightAt p (nats F.val) a.val 0))))
      (opt a.val (nats A.val) ((readVals (512, 0) ((bytes b.val).drop k.val)).map (· * weightAt p (nats A.val) a.val 0)))).map
        fun x => (x.1.1, x.1.2, x.2) := by
    have p2 : partOf (enrolLens p S a.val) (bytes b.val) 2 = (bytes b.val).drop k.val := by
      simp only [partOf, piece, eL, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, Nat.add_zero, two]
      exact List.take_of_length_le (by simp [← ek']; omega)
    rw [stepE, p2, ← hF, ← hA, ← both_opt]
    by_cases m : a.val ∈ nats F.val
    · have k0 : k.val = 3680 + 841 := by rw [ek, ifIn, if_pos m, v1]
      have p0 : partOf (enrolLens p S a.val) (bytes b.val) 0 = (bytes s.val).take 3680 := by
        simp [partOf, piece, eL, ifIn, m, es, List.slice, bytes_take, k0, List.take_take]
      have p1 : partOf (enrolLens p S a.val) (bytes b.val) 1 = (bytes s.val).drop 3680 := by
        simp [partOf, piece, eL, ifIn, m, es, List.slice, bytes_take, k0, List.drop_take, v1]
      rw [p0, p1]
      simp only [both, Option.map_eq_bind, Function.comp_def, Option.bind_assoc, Option.bind_some]
    · simp only [opt, if_neg m, both, Option.map_eq_bind, Function.comp_def, Option.bind_assoc, Option.bind_some]
  rw [parts]
  rcases hr with ⟨y, u, rfl, g1, g2, g3⟩ | ⟨u, rfl⟩ <;> simp only [uncurry_apply_pair, branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  · step as ⟨s', es', ls'⟩
    refine spec_bind (add_products_spec W h A a s' _ (hA ▸ (among_enrollers h S).2) (by rw [← ek', es']; simp; omega) (g3 ▸ ht.2.2)) ?_
    rw [show bytes s'.val = (bytes b.val).drop k.val by rw [es']; simp [bytes_drop], u]
    rintro ⟨r, t''⟩ (⟨y', u', rfl, g⟩ | ⟨u', rfl⟩)
    · refine (spec_ok _).2 (.inl ⟨_, by rw [u']; rfl, rfl, ?_⟩)
      exact ⟨g1, g2, g⟩
    · exact (spec_ok _).2 (.inr ⟨by rw [u']; rfl, rfl⟩)
  · exact (spec_ok _).2 (.inr ⟨by rw [u]; rfl, rfl⟩)
omit W h in
/-- After k helpers all terms so far have values and are added, or one was refused. -/
def SoFar {S R : Type} [AddCommMonoid R] (rel : S → R → Prop) (f : ℕ → Option R) (k : ℕ) (r : core.result.Result Unit Abort) (x : S) : Prop :=
  (r = .Ok () ∧ (∀ a < k, (f a).isSome) ∧ rel x (∑ a ∈ Finset.range k, (f a).getD 0)) ∨ (r = .Err .Malformed ∧ ∃ a < k, f a = none)
omit W h in
theorem SoFar.next {S R : Type} [AddCommMonoid R] {rel : S → R → Prop} {f : ℕ → Option R} {k r x} (g : ∀ a < k, (f a).isSome)
    (e : Added rel (∑ a ∈ Finset.range k, (f a).getD 0) (f k) r x) : SoFar rel f (k + 1) r x := by
  rcases e with ⟨y, u, rfl, e⟩ | ⟨u, rfl⟩
  · refine .inl ⟨rfl, fun a ha => ?_, by rwa [Finset.sum_range_succ, u]⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with c | rfl
    exacts [g a c, by rw [u]; rfl]
  · exact .inr ⟨rfl, k, by omega, u⟩
omit W h in
theorem owned_get (m : Messages) {a : ℕ} (ha : a < m.val.length) : (owned m.val)[a]! = bytes m.val[a].val := by simp [owned, ha]
theorem enrolled_at (m : Messages) (S : U64) : hand.enrolled p S m ⦃ r => Matches HasKey r (enrolSums p S.val (owned m.val)) ⦄ := by
  unfold hand.enrolled hand.enrolled_loop
  refine spec_bind (enrollers_spec W h S) fun A hA => spec_bind key_wires fun l hl => spec_bind (zeros_has l hl) fun w hw => ?_
  refine spec_bind key_products fun l' hl' => spec_bind (zeros_has l' hl') fun u hu => spec_bind long_place fun n en => ?_
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 n rfl as ⟨v, ev⟩
  have lo : (owned m.val).length = m.val.length := by simp [owned]
  split <;> rename_i c
  · rw [spec_ok, enrolSums, if_pos (by scalar_tac)]; rfl
  have lm : m.val.length = p.m.val := by scalar_tac
  let f (a : ℕ) := if (owned m.val)[a]!.length = (enrolLens p S.val a).sum then stepE p S.val a (partOf (enrolLens p S.val a) (owned m.val)[a]!) else none
  refine spec_bind (index_loop _ (fun k (x : forms.Enrolled × core.result.Result Unit Abort) => SoFar (fun x v => HasKey x (keyed v)) f k x.2 x.1)
    (fun x : forms.Enrolled × core.result.Result Unit Abort => SoFar (fun x v => HasKey x (keyed v)) f p.m.val x.2 x.1) _ _ _ (by simp)
    (.inl ⟨rfl, by simp, by rw [ev, en]; exact zeros_holds _ rfl _, hw, hu⟩) ?_ ?_) ?_
  · rintro a it it' ⟨x, r⟩ ha e hI
    simp only [hand.enrolled_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨b, eb⟩
    rcases hI with ⟨rfl, g, hx⟩ | ⟨rfl, a', ha', g⟩
    · refine spec_bind (enrolled_by_spec W h S.val A.deref a b.deref x (by rwa [deref_val]) hx) fun ⟨r, x'⟩ hr => (spec_ok _).2 ⟨_, rfl, .next g ?_⟩
      rw [show f a.val = _ by simp only [f, owned_get m (lm ▸ ha), bytes_length, ← eb]; rfl]
      rw [deref_val] at hr
      exact hr
    · simp only [hand.enrolled_by, branch_err, bind_tc_ok, Take.passed_on, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, a', by omega, g⟩⟩
  · rintro it it' ⟨x, r⟩ e hI
    simp only [hand.enrolled_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  rw [enrolSums_eq h _ _ (lo.trans lm)]
  rintro ⟨x, r⟩ (⟨rfl, g, hx⟩ | ⟨rfl, a, ha, g⟩) <;> simp only [uncurry_apply_pair, branch_ok, branch_err, bind_tc_ok, Take.passed_on, spec_ok]
  · have len : ∀ a < p.m.val, (owned m.val)[a]!.length = (enrolLens p S.val a).sum := fun a ha => by
      by_contra c; have := g a ha; simp only [f, if_neg c] at this; cases this
    rw [if_pos len, total_range fun a ha => by simpa only [f, if_pos (len a ha)] using g a ha]
    rw [Finset.sum_congr rfl fun a ha => congrArg (·.getD 0) (show f a = _ from if_pos (len a (Finset.mem_range.1 ha)))] at hx
    exact hx
  · refine Take.refuse ?_
    split <;> rename_i len
    · rw [total_none.2 ⟨a, List.mem_range.2 ha, by simpa only [f, if_pos (len a ha)] using g⟩]; rfl
    · rfl

end Refine.OutsideTables.Proof
