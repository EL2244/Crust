import Refine.LargeEngine.Proof.Rows.Values
/-! # The rows of a place -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

theorem step_at {P : Plan} {i : ℕ} (h : i < P.steps.val.length) : stepAt P i = P.steps.val[i] := List.getD_eq_getElem _ _ h
theorem noForm_products : noForm.products.val = [] := rfl
/-- What a form with no star asks of its wires. -/
theorem plain_wires {P : Plan} {f : Form} {ρ : Ring} {count round : ℕ} {e : Prop} (h : FormOk P f ρ count round e) (hs : f.star = none) :
    (∀ y ∈ f.products.val, Within P y.1 ρ count ∧ Within P y.2 ρ count) ∧ ∀ w ∈ f.linear, Within P w ρ count := by
  have all : ∀ w ∈ formWires f, Within P w ρ count := fun w hw => by
    obtain ⟨_, s, _, p⟩ := h.wires w hw
    exact h.plain hs w hw ▸ within_of p
  refine ⟨fun y hy => ⟨all _ ?_, all _ ?_⟩, fun w hw => all _ ?_⟩ <;> simp only [formWires, List.mem_append, List.mem_flatMap]
  · exact .inl (.inl ⟨y, hy, by simp⟩)
  · exact .inl (.inl ⟨y, hy, by simp⟩)
  · exact .inl (.inr (by simpa using hw))

variable {Self L T S G U R : Type} {ty : UScalarTy} {ρ : Ring} (C : check.ring.Check Self L T S G U R (UScalar ty)) {I : Sight ρ L T S G U R}
  [K : CheckLaws C ρ I] {val : List (Chk ρ)} {width : ℕ} {x : check.rows.Rows Self L T S G U R (UScalar ty)} {A : Rowed ρ} {s : Source}
include K
variable {P : Plan} {d : Slice base.Data} {pts : List Vector} (hd : AreData d.val pts) (hs : Stands P pts) (h : IsRows I val width x A s)
  (step : Step) (without : U64) (m : R) (hm : I.room m) (cap : step.count.val < 2 ^ 35)
include hd hs h hm cap

theorem roots_spec (n : Usize) (rho iota : Wire) (hρ : ρ = .Small ∨ ρ = .Wide) (hn : 1 ≤ n.val ∧ n.val ≤ bitsOf ρ)
    (h1 : Within P step.out ρ step.count.val) (h2 : Within P rho ρ step.count.val) (h3 : Within P iota ρ step.count.val)
    (hw : min step.count.val (degreeOf ρ) ≤ width ∧ width ≤ degreeOf ρ) {a b : List (Chk ρ)} {s₁ s₂ : Source}
    (ea : family ρ step.count.val (degreeOf ρ) s = some (a, s₁)) (eb : family ρ step.count.val (degreeOf ρ) s₁ = some (b, s₂)) {p : ℤ}
    (hp : p = 2 ^ (bitsOf ρ - n.val)) {B : Rowed ρ} (hB : B = productRows width (combined p (gridAt pts step.out.val) (-p) (gridAt pts rho.val) 0)
      (combined 1 (gridAt pts step.out.val) 1 (gridAt pts rho.val) 1) a ++ productRows width (combined p (gridAt pts iota.val) 0 (gridAt pts iota.val) 0)
      (combined 2 (gridAt pts step.out.val) 0 (gridAt pts step.out.val) 1) b ++
      linearRows .Out (combined 0 (gridAt pts step.out.val) 0 (gridAt pts step.out.val) p) b) (few : Few (A ++ B)) :
    check.rows.Rows.roots C x step (n, rho, iota) d without m ⦃ x' m' => IsRows I val width x' (A ++ B) s₂ ∧ I.room m' ⦄ := by
  have W := w64 C
  have bits : bitsOf ρ ≤ 64 := by rcases hρ with rfl | rfl <;> simp [bitsOf]
  have good : ∀ u, Good ρ u := fun u => by rcases hρ with rfl | rfl <;> trivial
  have q : ρ ≠ .Q := by rcases hρ with rfl | rfl <;> nofun
  have any : ∀ u : U64, IsScalar ρ u u.val := fun u => scalar_eq K.computes u ▸ scalar_self (good u)
  have pos := coords_pos ρ
  have deg := degree_pos ρ
  subst hB
  rw [← join_assoc, ← join_assoc] at few ⊢
  unfold check.rows.Rows.roots
  step as ⟨σ, hσ⟩
  subst σ
  step as ⟨k, hk⟩
  step as ⟨σ, hσ⟩
  subst σ
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with U64.ShiftLeft_spec 1#u64 i1 (by omega) as ⟨pw, hpw, _⟩
  have lt : 2 ^ i1.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have epw : pw.val = 2 ^ i1.val := by
    rw [hpw, Nat.mod_eq_of_lt] <;> simp only [Nat.shiftLeft_eq] <;> scalar_tac
  have sp : ∀ u : U64, u.val = pw.val * 1 → IsScalar ρ u p := fun u e => by
    have := any u
    rwa [e, epw, mul_one, hi1, hi, Nat.cast_pow, Nat.cast_ofNat, ← hp] at this
  step with held_within C hd hs h1 as ⟨root, r1, r2, r3⟩
  step with held_within C hd hs h2 as ⟨y, y1, y2, y3⟩
  step with held_within C hd hs h3 as ⟨z, z1, z2, z3⟩
  step as ⟨i2⟩
  step as ⟨f, hf⟩
  subst f
  step as ⟨i3, hi3⟩
  step with U64.mul_spec (x := pw) (y := i3) (by scalar_tac) as ⟨i4, hi4⟩
  step as ⟨i5⟩
  step as ⟨f, hf⟩
  subst f
  step as ⟨i6, hi6⟩
  step with U64.mul_spec (x := pw) (y := i6) (by scalar_tac) as ⟨i7, hi7⟩
  have s4 := sp i4 (by simpa [hi3] using hi4)
  have s7 := sp i7 (by simpa [hi6] using hi7)
  have zero := value_zero ρ
  have one := value_of_scalar K.computes (scalar_one ρ)
  step with family_spec C h step.count k (by omega) (by omega) (hk ▸ ea) as ⟨fa, x1, hfa, hx1⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  obtain rfl : i8 = i4 := by simpa using hi8
  obtain rfl : i9 = i8 := by simpa using hi9
  step with Calls.Base.neg_spec C.baseHeldInst.BaseInst i9 p K.computes s4 as ⟨i10, hi10⟩
  step with combine_spec C.baseHeldInst.BaseInst i9 i10 0#u64 _ _ _ root y _ _ s4 hi10 zero r1 y1 (by omega) (by omega) (by omega) as ⟨u, hu⟩
  step with combine_spec C.baseHeldInst.BaseInst 1#u64 1#u64 1#u64 _ _ _ root y _ _ (scalar_one ρ) (scalar_one ρ) one r1 y1 (by omega) (by omega)
    (by omega) as ⟨v, hv⟩
  step with product_spec C fa.deref (by rwa [deref_val]) hx1 u v _ _ hu hv r2 r2 rfl ((family_length ea).trans (by rw [← r3]; rfl))
    (by rw [← r3] at hw; exact hw) few.left.left as ⟨x2, hx2⟩
  step with family_spec C hx2 step.count k (by omega) (by omega) (hk ▸ eb) as ⟨fb, x3, hfb, hx3⟩
  step as ⟨i11, hi11⟩
  obtain rfl : i11 = i7 := by simpa using hi11
  step with combine_spec C.baseHeldInst.BaseInst i11 0#u64 0#u64 _ _ _ z z _ _ s7 (scalar_zero ρ) zero z1 z1 rfl rfl (by omega) as ⟨u, hu⟩
  step with combine_spec C.baseHeldInst.BaseInst 2#u64 0#u64 1#u64 2 _ _ root root _ _ (any 2#u64) (scalar_zero ρ) one r1 r1 rfl rfl (by omega)
    as ⟨v, hv⟩
  step with product_spec C fb.deref (by rwa [deref_val]) hx3 u v _ _ hu hv z2 r2 (r3.trans z3.symm) ((family_length eb).trans (by rw [← z3]; rfl))
    (by rw [← z3] at hw; exact hw) few.left as ⟨x4, hx4⟩
  step as ⟨i12, hi12⟩
  obtain rfl : i12 = i11 := by simpa using hi12
  step with combine_spec C.baseHeldInst.BaseInst 0#u64 0#u64 i12 _ _ _ root root _ _ (scalar_zero ρ) (scalar_zero ρ)
    (value_of_scalar K.computes s7) r1 r1 rfl rfl (by omega) as ⟨u, hu⟩
  exact linear_spec C fb.deref (by rwa [deref_val]) hx4 .Out u _ m trivial hu r2 ((family_length eb).trans (by rw [← r3]; rfl)) hm

theorem lifted_spec (rho : Wire) (formed : Bool) (hρ : ρ = .Bit) {σ : Ring} (hσ : σ = .Small ∨ σ = .Wide)
    (h1 : Within P step.out σ step.count.val) (h2 : Within P rho σ step.count.val)
    (hf : (∀ y ∈ step.form.products.val, Within P y.1 ρ step.count.val ∧ Within P y.2 ρ step.count.val) ∧
      ∀ w ∈ step.form.linear, Within P w ρ step.count.val)
    (hw : (step.form.products.val ≠ [] → min step.count.val (degreeOf ρ) ≤ width) ∧ width ≤ degreeOf ρ) {a : List (Chk ρ)} {s₁ : Source}
    (ea : family ρ step.count.val (degreeOf ρ) s = some (a, s₁)) {B : Rowed ρ} (hB : B = formRows pts width step.form a ++
      linearRows .Out (combined 1 (gridAt pts step.out.val) formed.toNat (gridAt pts rho.val) 0) a) (few : Few (A ++ B)) :
    check.rows.Rows.lifted C x step (rho, formed) d without m ⦃ x' m' => IsRows I val width x' (A ++ B) s₁ ∧ I.room m' ⦄ := by
  have W := w64 C
  have deg := degree_pos ρ
  have eight : coords σ = 8 := by rcases hσ with rfl | rfl <;> rfl
  have la := family_length ea
  have points : ∀ w : Usize, Within P w σ step.count.val → (do let e ← Slice.index_usize d w; check.rows.parity e) ⦃ r =>
      Holds .Bit r (gridAt pts w.val) ∧ (gridAt pts w.val).planes = 8 ∧ (gridAt pts w.val).count = step.count.val ⦄ := fun w hw => by
    step with data_spec hd hs w hw.1 as ⟨e, e1, e2, e3⟩
    rw [hw.2.1] at e1 e2
    exact spec_mono (parity_spec e _ hσ e1 (e2.trans eight)) fun r hr => ⟨hr, e2.trans eight, e3.trans hw.2.2⟩
  subst hB
  rw [← join_assoc] at few ⊢
  unfold check.rows.Rows.lifted
  step as ⟨τ, hτ⟩
  subst τ
  step as ⟨k, hk⟩
  step with family_spec C h step.count k (by omega) (by omega) (hk ▸ ea) as ⟨fa, x1, hfa, hx1⟩
  rw [← bind_assoc]
  refine spec_bind (points step.out h1) fun bit ⟨b1, b2, b3⟩ => ?_
  have both : (if formed then do
        let d1 ← Slice.index_usize d rho
        let p1 ← check.rows.parity d1
        base.Planes.add_scaled base.Bit.Insts.Large_engineBaseBaseU64 bit p1 1#u64
      else ok bit) ⦃ r => Holds .Bit r (combined 1 (gridAt pts step.out.val) formed.toNat (gridAt pts rho.val) 0) ⦄ := by
    cases formed
    · exact (spec_ok _).2 (b1.congr_int rfl rfl fun _ _ _ _ => by simp [combined])
    · rw [if_pos rfl, ← bind_assoc]
      refine spec_bind (points rho h2) fun p ⟨p1, p2, p3⟩ => ?_
      exact spec_mono (Calls.Planes.add_scaled_spec _ bit _ b1 p _ p1 1#u64 1 (scalar_one _) (by omega) (by omega)) fun r hr =>
        hr.congr_int rfl rfl fun _ _ _ _ => by simp [combined]
  refine spec_bind both fun bit1 hb => ?_
  step as ⟨i2⟩
  step as ⟨f, hf'⟩
  subst f
  simp only [Bool.false_eq_true, if_false, bind_tc_ok]
  step with form_spec C hd hs hx1 step.form fa.deref (by rwa [deref_val]) m hm
    (fun y hy => ⟨(hf.1 y hy).1, (hf.1 y hy).2, la, hw.1 (List.ne_nil_of_mem hy), hw.2⟩) (fun w hw => ⟨hf.2 w hw, la⟩) few.left as ⟨x2, m1, hx2, hm1⟩
  step with seen_spec C (.Bit bit1) (combined 1 (gridAt pts step.out.val) formed.toNat (gridAt pts rho.val) 0) (by subst hρ; exact hb) as ⟨p, hp⟩
  exact linear_spec C fa.deref (by rwa [deref_val]) hx2 .Out p _ m1 trivial hp (by subst hρ; exact b2) (la.trans (by rw [← b3]; rfl)) hm1

theorem gate_spec {w : Words} (hk : step.kind = .Gate w) (h0 : step.form.star = none) (h1 : Within P step.out ρ step.count.val)
    (hf : (∀ y ∈ step.form.products.val, Within P y.1 ρ step.count.val ∧ Within P y.2 ρ step.count.val) ∧
      ∀ w ∈ step.form.linear, Within P w ρ step.count.val)
    (hw : (step.form.products.val ≠ [] → min step.count.val (degreeOf ρ) ≤ width) ∧ width ≤ degreeOf ρ) {a : List (Chk ρ)} {s₁ : Source}
    (ea : family ρ step.count.val (degreeOf ρ) s = some (a, s₁)) {B : Rowed ρ} (hB : B = formRows pts width step.form a ++
      linearRows .Out (combined (-1) (gridAt pts step.out.val) 0 (gridAt pts step.out.val) 0) a) (few : Few (A ++ B)) :
    check.rows.Rows.kept C x step d without m ⦃ x' m' => IsRows I val width x' (A ++ B) s₁ ∧ I.room m' ⦄ := by
  have W := w64 C
  have deg := degree_pos ρ
  have pos := coords_pos ρ
  have la := family_length ea
  subst hB
  rw [← join_assoc] at few ⊢
  unfold check.rows.Rows.kept
  step as ⟨τ, hτ⟩
  subst τ
  step with sizes_spec step ρ as ⟨k, wide, hk', hwide⟩
  obtain rfl : wide = false := by simpa [hk] using hwide
  rw [h0, Option.map_none, Option.getD_none] at hk'
  step with family_spec C h step.count k (by omega) (by omega) (hk' ▸ ea) as ⟨fa, x1, hfa, hx1⟩
  step as ⟨i1, hi1⟩
  step with Usize.add_spec (x := step.out) (y := i1) (by scalar_tac) as ⟨i2, hi2⟩
  obtain rfl : i2 = step.out := UScalar.eq_of_val_eq (by simpa [hi1] using hi2)
  step with held_within C hd hs h1 as ⟨y, y1, y2, y3⟩
  step as ⟨i3⟩
  step as ⟨f, hf'⟩
  subst f
  simp only [Bool.false_eq_true, if_false, bind_tc_ok, check.rows.loaded, hk, Option.isNone_none, if_true]
  step with form_spec C hd hs hx1 step.form fa.deref (by rwa [deref_val]) m hm
    (fun y hy => ⟨(hf.1 y hy).1, (hf.1 y hy).2, la, hw.1 (List.ne_nil_of_mem hy), hw.2⟩) (fun w hw => ⟨hf.2 w hw, la⟩) few.left as ⟨x2, m1, hx2, hm1⟩
  step with Calls.Base.minus_spec C.baseHeldInst.BaseInst as ⟨u, hu⟩
  step with combine_spec C.baseHeldInst.BaseInst u 0#u64 0#u64 _ _ _ y y _ _ hu (scalar_zero ρ) (value_zero ρ) y1 y1 rfl rfl (by omega) as ⟨p, hp⟩
  exact linear_spec C fa.deref (by rwa [deref_val]) hx2 .Out p _ m1 trivial hp y2 (la.trans (by rw [← y3]; rfl)) hm1

theorem placed_spec {t : To} {w : Words} (hk : step.kind = .Values t w) {slots chunk : ℕ} (hv : val.length = slots * coords ρ)
    (pos : 1 ≤ slots ∧ slots ≤ 256) (ht : Takes t ρ step.count.val) (h0 : step.out.val < P.nodes.val.length)
    (h1 : ∀ u : Usize, u.val = step.out.val + (if Widens t then 1 else 0) → Within P u ρ (gives t slots ρ step.count.val).2)
    (hc : chunk = (step.form.star.map (·.period.val)).getD (degreeOf ρ)) (hn : 0 < chunk ∧ chunk ≤ degreeOf ρ)
    (hp : ∀ y ∈ step.form.products.val, Within P y.1 ρ step.count.val ∧ Within P y.2 ρ step.count.val ∧ chunk = degreeOf ρ ∧
      min step.count.val (degreeOf ρ) ≤ width ∧ width ≤ degreeOf ρ)
    (hl : ∀ u ∈ step.form.linear, Within P u ρ step.count.val ∧ chunk = degreeOf ρ) (level : t = .Level → step.form.linear.isSome)
    {a : List (Chk ρ)} {s₁ : Source} (ea : family ρ step.count.val chunk s = some (a, s₁)) {g : Grid}
    (hg : g = gridAt pts (step.out.val + if Widens t then 1 else 0)) {k : Option Grid}
    (hk' : k = if t = .Load ∨ t = .Level then step.form.linear.map fun w => gridAt pts w.val else none) {B : Rowed ρ}
    (hB : B = (if k.isSome then {} else formRows pts width step.form a) ++ if t = .Packed ∨ Widens t then seatRows t step.count.val chunk g k a
      else valueRows (val.getD · 0) slots t step.count.val chunk g k a) (few : Few (A ++ B)) :
    check.rows.Rows.kept C x step d without m ⦃ x' m' => IsRows I val width x' (A ++ B) s₁ ∧ I.room m' ⦄ := by
  have W := w64 C
  have la := family_length ea
  have load : check.rows.loaded C.baseHeldInst step d ⦃ o => Loaded ρ step.count.val o k ⦄ := by
    subst hk'
    unfold check.rows.loaded
    cases e : step.form.linear with
    | none => simp [hk, Loaded]
    | some u =>
      have := held_within C hd hs (hl u e).1
      cases t <;> simp only [hk, reduceCtorEq, or_false, or_true, if_true, if_false, spec_ok, Loaded, Option.map_some]
      all_goals step with this as ⟨p, p1, p2, p3⟩; exact ⟨p1, p2, p3⟩
  subst hB
  rw [← join_assoc] at few ⊢
  unfold check.rows.Rows.kept
  step as ⟨τ, hτ⟩
  subst τ
  step with sizes_spec step ρ as ⟨n, wide, hn', hwide⟩
  rw [← hc] at hn'
  subst hn'
  have hw : wide = true ↔ Widens t := by simpa [hk] using hwide
  step with family_spec C h step.count n hn.1 (by omega) ea as ⟨fa, x1, hfa, hx1⟩
  step as ⟨i1, hi1⟩
  have e1 : i1.val = if Widens t then 1 else 0 := by cases wide <;> simp [hi1, ← hw]
  step with Usize.add_spec (x := step.out) (y := i1) (by split at e1 <;> scalar_tac) as ⟨i2, hi2⟩
  step with held_within C hd hs (h1 i2 (e1 ▸ hi2)) as ⟨y, y1, y2, y3⟩
  rw [hi2, e1, ← hg] at y1 y2 y3
  step as ⟨i3⟩
  step as ⟨f, hf'⟩
  subst f
  simp only [Bool.false_eq_true, if_false, bind_tc_ok]
  step with load as ⟨o, ho⟩
  have form : (if o.isNone then check.rows.Rows.form C x1 step.form d fa.deref m else ok (x1, m)) ⦃ x2 m1 =>
      IsRows I val width x2 (A ++ if k.isSome then {} else formRows pts width step.form a) s₁ ∧ I.room m1 ⦄ := by
    rcases o with _ | o <;> rcases k with _ | k <;> simp only [Loaded] at ho
    · exact form_spec C hd hs hx1 step.form fa.deref (by rwa [deref_val]) m hm
        (fun y hy => let ⟨p1, p2, p3, p4⟩ := hp y hy; ⟨p1, p2, p3 ▸ la, p4⟩) (fun u hu => ⟨(hl u hu).1, (hl u hu).2 ▸ la⟩) few.left
    · simpa using ⟨hx1, hm⟩
  refine spec_bind form fun ⟨x2, m1⟩ ⟨hx2, hm1⟩ => ?_
  have seated := fun hw => seated_spec C t y g o k step.count y1 y2 ho hx2 y3 ht hw (by
    subst hk'
    rcases hw with rfl | ⟨p, rfl⟩ | rfl <;> simp [level]) fa.deref (by rwa [deref_val]) n m1 hn la hm1
  simp only [Std.uncurry_apply_pair, hk, Build.toEq, bind_tc_ok, decide_eq_true_eq, hw]
  by_cases p1 : t = .Packed
  · rw [if_pos p1, if_pos (Or.inl p1)]; exact seated (.inl p1)
  by_cases p2 : Widens t
  · rw [if_neg p1, if_pos p2, if_pos (Or.inr p2)]; exact seated (.inr p2)
  · have no : ¬ (t = .Packed ∨ Widens t) := not_or.2 ⟨p1, p2⟩
    rw [if_neg p1, if_neg p2, if_neg no]
    refine values_spec C t y g o k step.count y1 y2 ho y3 ht no (fun e => ?_) hv pos hx2 step rfl fa.deref (by rwa [deref_val]) n m1 hn la hm1
    by_contra ne
    rw [hk', if_neg (not_or.2 ⟨ne, fun e => no (.inr (.inr e))⟩)] at e
    cases e

/-- The rows of place number i. -/
theorem place_spec (hP : Shaped P) {i : ℕ} (hi : i < P.steps.val.length) (e : stepAt P i = step) (hv : val.length = P.terms.slots.val * coords ρ)
    (hw : (0 < productsIn ρ step → min step.count.val (degreeOf ρ) ≤ width) ∧ width ≤ degreeOf ρ) {B : Rowed ρ} {s₁ : Source}
    (eB : placeRows ρ pts (val.getD · 0) P.terms.slots.val width step s = some (B, s₁)) (few : Few (A ++ B)) :
    check.rows.Rows.place C x step d without m ⦃ x' m' => IsRows I val width x' (A ++ B) s₁ ∧ I.room m' ⦄ := by
  have W := w64 C
  have ok := hP.steps i hi
  have deg := degree_pos ρ
  simp only [StepOk, e] at ok
  obtain ⟨-, -, -, -, ok⟩ := ok
  have none : ∀ {B s₁}, (pure {} : Coins (Rowed ρ)) s = some (B, s₁) → IsRows I val width x (A ++ B) s₁ ∧ I.room m := fun e => by
    obtain ⟨rfl, rfl⟩ := pure_some e
    exact ⟨by simpa using h, hm⟩
  have wide : ρ = formRing step → (step.form.products.val ≠ [] → min step.count.val (degreeOf ρ) ≤ width) ∧ width ≤ degreeOf ρ := fun r =>
    ⟨fun p => hw.1 (by have := List.length_pos_iff.2 p; rw [productsIn, if_pos r]; omega), hw.2⟩
  have ring : C.baseHeldInst.BaseInst.RING = .ok ρ := K.ring
  unfold check.rows.Rows.place
  unfold placeRows at eB
  cases hk : step.kind <;> simp only [hk] at ok eB <;> simp only [ring, Calls.Ring.eq_eq, bind_tc_ok, decide_eq_true_eq]
  case Gate w =>
    split at eB <;> simp only [*, if_true, if_false]
    · obtain ⟨a, s₂, ea, eB⟩ := bind_some eB
      obtain ⟨rfl, rfl⟩ := pure_some eB
      subst ρ
      exact gate_spec C hd hs h step without m hm cap hk ok.2.1 (within_of ok.2.2.1) (plain_wires ok.1 ok.2.1)
        (wide (by simp [formRing, IsLift, hk])) ea rfl few
    · exact (spec_ok _).2 (none eB)
  case Lift n rho formed w z iota =>
    obtain ⟨o1, o2, o3, o4, o5, -, -, -, -, o6, -, o7, -⟩ := ok
    have lift : IsLift step := ⟨_, _, _, _, _, _, hk⟩
    split at eB
    · obtain ⟨a, s₂, ea, eB⟩ := bind_some eB
      obtain ⟨b, s₃, eb, eB⟩ := bind_some eB
      obtain ⟨rfl, rfl⟩ := pure_some eB
      subst ρ
      have : step.ring ≠ .Bit := by rcases o1 with e | e <;> simp [e]
      simp only [this, if_true, if_false]
      step with roots_spec C hd hs h step without m hm cap n rho iota o1 ⟨o2, o3⟩ (within_of o6) (within_of o5) (within_of o7)
        ⟨hw.1 (by simp [productsIn, lift]), hw.2⟩ ea eb rfl rfl few as ⟨x1, m1, p1, p2⟩
      exact ⟨p1, p2⟩
    rw [if_neg ‹_›]
    split at eB <;> simp only [*, if_true, if_false, bind_tc_ok, Std.uncurry_apply_pair]
    · obtain ⟨a, s₂, ea, eB⟩ := bind_some eB
      obtain ⟨rfl, rfl⟩ := pure_some eB
      subst ρ
      refine lifted_spec C hd hs h step without m hm cap rho formed rfl o1 (within_of o6) (within_of o5) ?_ (wide (by simp [formRing, lift])) ea rfl few
      split at o4
      · exact plain_wires o4.1 o4.2
      · simp [o4, noForm]
    · exact (spec_ok _).2 (none eB)
  case Values t w =>
    obtain ⟨o1, o2, -, -, o3, o4⟩ := ok
    split at eB <;> simp only [*, if_true, if_false]
    · obtain ⟨a, s₂, ea, eB⟩ := bind_some eB
      obtain ⟨rfl, rfl⟩ := pure_some eB
      subst ρ
      have v := hP.terms
      have wide := wide (by simp [formRing, IsLift, hk])
      have forms : (0 < (step.form.star.map (·.period.val)).getD (degreeOf step.ring) ∧
            (step.form.star.map (·.period.val)).getD (degreeOf step.ring) ≤ degreeOf step.ring) ∧
          (∀ y ∈ step.form.products.val, Within P y.1 step.ring step.count.val ∧ Within P y.2 step.ring step.count.val ∧ step.form.star = .none) ∧
          (∀ u ∈ step.form.linear, Within P u step.ring step.count.val ∧ step.form.star = .none) ∧ (t = .Level → step.form.linear.isSome) := by
        split at o4
        · obtain ⟨p1, p2, u, p3, -, p4⟩ := o4
          simpa [p1, p2, p3, deg] using within_of p4
        · have no : t = .Level → step.form.linear.isSome := fun e => absurd (Or.inr e) ‹¬ (t = .Load ∨ t = .Level)›
          cases es : step.form.star with
          | none =>
            have := plain_wires o4 es
            exact ⟨by simp [deg], fun y hy => ⟨(this.1 y hy).1, (this.1 y hy).2, rfl⟩, fun u hu => ⟨this.2 u hu, rfl⟩, no⟩
          | some star =>
            obtain ⟨p1, p2, p3, p4, -⟩ := o4.star star es
            refine ⟨?_, by simp [p1], by simp [p2], no⟩
            rw [degree_eq p3, Option.map_some, Option.getD_some]
            omega
      refine placed_spec C hd hs h step without m hm cap hk hv ⟨v.slots.1, by have := v.slots; have := v.apart; omega⟩ o1 o2.1 (fun u hu => ?_) rfl
        forms.1 (fun y hy => ?_) (fun u hu => ?_) forms.2.2.2 ea rfl rfl rfl few
      · by_cases wd : Widens t
        · obtain ⟨p1, p2, p3⟩ := o3 wd
          rw [if_pos wd] at hu
          have := hP.nodes _ p1
          simp only [NodeOk, p2] at this
          obtain ⟨-, -, -, -, -, _, -, p4⟩ := this
          exact ⟨hu ▸ p1, hu ▸ p3, by rw [countAt, hu, ← p4.2.2.1, o2.2.2.1]⟩
        · obtain rfl : u = step.out := UScalar.eq_of_val_eq (by simpa [wd] using hu)
          simpa [heldIn, wd] using within_of o2
      · obtain ⟨p1, p2, p3⟩ := forms.2.1 y hy
        exact ⟨p1, p2, by simp [p3], wide.1 (List.ne_nil_of_mem hy), wide.2⟩
      · exact ⟨(forms.2.2.1 u hu).1, by simp [(forms.2.2.1 u hu).2]⟩
    · exact (spec_ok _).2 (none eB)

end Refine.LargeEngine.Sides
