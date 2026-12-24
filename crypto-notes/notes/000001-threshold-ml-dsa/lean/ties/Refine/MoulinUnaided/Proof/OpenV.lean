import Refine.MoulinUnaided.Proof.Mac
import Refine.MoulinUnaided.Proof.Read
import Refine.MoulinUnaided.Proof.Slots
import Refine.MoulinUnaided.Proof.Picked
/-! # src/online.rs: round 2 -/
set_option maxRecDepth 20000
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

namespace Second
theorem eq_ok {α : Type} {x : Result α} {a : α} (h : x ⦃ r => r = a ⦄) : x = ok a := by
  obtain ⟨r, h1, rfl⟩ := spec_imp_exists h; exact h1
theorem len_l : moulin_core.fips.LEN_L = ok 1280#usize := eq_ok (by
  unfold moulin_core.fips.LEN_L moulin_core.fips.L moulin_core.fips.N; step as ⟨r, h⟩; scalar_tac)
theorem len_k : moulin_core.fips.LEN_K = ok 1536#usize := eq_ok (by
  unfold moulin_core.fips.LEN_K moulin_core.fips.K moulin_core.fips.N; step as ⟨r, h⟩; scalar_tac)
theorem gram_at : moulin_core.statistic.GRAM = ok 3072#usize := eq_ok (by
  unfold moulin_core.statistic.GRAM moulin_core.dist.COORDINATES moulin_core.ntt.N; step as ⟨r, h⟩; scalar_tac)
theorem bind_some {α β : Type} {x : Result α} {f : α → Result β} {b : β} (h : (x >>= f) = ok b) : ∃ a, f a = ok b := by
  cases x with
  | ret a => exact ⟨a, by simpa using h⟩
  | div => simp at h
  | vis e k => simp at h
/-- What the two parameter sets hold. -/
theorem params_hold {p k} (h : ParamsAre p k) :
    p.margin.val = 122 ∧ p.key = .Fips204 ∧ (p.scales.val[0]!).val = k.row.g₁ := by
  cases k
  · unfold ParamsAre moulin_core.params.FIPS_SMALL at h
    obtain ⟨_, h⟩ := bind_some h; obtain ⟨_, h⟩ := bind_some h; obtain ⟨_, h⟩ := bind_some h; obtain ⟨_, h⟩ := bind_some h
    obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  · unfold ParamsAre moulin_core.params.FIPS_LARGE at h
    obtain ⟨_, h⟩ := bind_some h; obtain ⟨_, h⟩ := bind_some h; obtain ⟨_, h⟩ := bind_some h; obtain ⟨_, h⟩ := bind_some h
    obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
theorem below_left {ty m a b} {l : List (UScalar ty)} {x : Fin a → ZMod m} {y : Fin b → ZMod m}
    (h : Below m l (Fin.append x y)) : Below m (l.take a) x := by
  unfold Below nats at *
  rw [List.map_take, h, show (fun i => (Fin.append x y i).val) = Fin.append (fun i => (x i).val) fun i => (y i).val from
    funext fun i => by refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp, List.ofFn_fin_append]
  simp
/-- One digit of the rounded commitment. -/
theorem digit (W : Fin 768 → Fp) (v : Vec 6 Fq) (j : Fin (6 * 256)) :
    ((unpack W + phase v) j).val = ((W ⟨j / 2, by omega⟩).val / 2 ^ (21 * (j.val % 2)) +
      (2 ^ 15 * (v j).val + q) / (2 * q) % 2 ^ 14) % 2 ^ 14 := by
  rw [Pi.add_apply, unpack, phase, ← Nat.cast_add, ZMod.val_natCast, Nat.add_mod_mod]
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> simp [h]
/-- The terms of a sum over the Gram values that the loop has met before place k. -/
def part (g : Fin 128 → Fp) (k : ℕ) : Fp := ∑ j : Fin 128, if 3072 + j.val < k then g j else 0
theorem part_in (g : Fin 128 → Fp) {k : ℕ} (h : 3072 ≤ k) (h' : k < 3200) :
    part g (k + 1) = part g k + g ⟨k - 3072, by omega⟩ := by
  have one (a : Fin 128) : g a = ∑ j, if j = a then g j else 0 :=
    ((sum_ite_eq' univ a g).trans (if_pos (mem_univ _))).symm
  rw [part, part, one ⟨k - 3072, by omega⟩, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = ⟨k - 3072, by omega⟩
  · have : j.val = k - 3072 := congrArg Fin.val e
    rw [if_pos (by omega), if_neg (by omega), if_pos e, zero_add]
  · have : j.val ≠ k - 3072 := fun e' => e (Fin.ext e')
    rw [if_neg e, add_zero]; exact if_congr (by omega) rfl rfl
theorem part_out (g : Fin 128 → Fp) {k : ℕ} (h : k < 3072 ∨ 3200 ≤ k) : part g (k + 1) = part g k :=
  sum_congr rfl fun j _ => if_congr (by have := j.2; omega) rfl rfl
theorem coords_el (x : Fp) : coords (el x) 0 = x := by
  have one : (1 : F) = basis 0 := by simp [basis]; rfl
  rw [el, Algebra.algebraMap_eq_smul_one, one, map_smul]
  simp [coords]
theorem group_sub {m : ℕ} (x y : Fin m → Fp) (g : ℕ) : group (x - y) g = group x g - group y g := by
  rw [group, group, group, ← map_sub]
  refine congrArg _ (funext fun a => ?_)
  simp only [Pi.sub_apply]
  split_ifs <;> simp
theorem test_sum_el (ρ : Row) (c : Poly) (d : KeyVec) (x : TestMask → F) :
    ∑ n, el (testFactor ρ c d n) * inSlots x n = ∑ k, el (vCoef ρ c d k) * x k := by
  simpa only [Algebra.smul_def] using test_sum ρ c d x
end Second
open Second
variable [X : Ext]

theorem rounded_w_spec {w : Array U64 768#usize} {W : Fin 768 → Fp} (hw : Below P w.val W) {m rho A} (hm : MatrixIs m rho A)
    {s : Slice U32} {y : Vec 5 Fq} {y' : Vec 6 Fq} (hs : Below q s.val (Fin.append y y')) :
    online.rounded_w w m s ⦃ r => Below (2 ^ 14) r.val (unpack W + phase (A.app y + y')) ⦄ := by
  have hl := hs.length
  unfold online.rounded_w online.rounded_w_loop
  simp only [len_l, len_k, bind_tc_ok]
  step as ⟨s1, e1⟩
  have h1 : Below q s1.val y := by
    have := below_left hs
    simpa [e1, List.slice] using this
  refine spec_bind (times_spec hm h1) fun ay hay => ?_
  refine index_loop _ (fun k (r : alloc.vec.Vec U16) => Upto Word k r.val (unpack W + phase (A.app y + y'))) _ _ _ _
    (by decide) Upto.nil ?_ ?_
  · intro j it it' r hj e hr
    have hj' : j.val < 6 * 256 := hj
    simp only [online.rounded_w_loop.body, e, bind_tc_ok, fp_value, secret_deref, len_l]
    step as ⟨i, hi⟩
    refine spec_bind (hw.upto.array_index (i := i) (by omega)) fun f hf => ?_
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨d, hd⟩
    refine spec_bind (hay.upto.vec_index hj') fun f1 hf1 => ?_
    step as ⟨i5, hi5⟩
    refine spec_bind (hs.upto.slice_index (i := i5) (by omega)) fun f2 hf2 => ?_
    have hf2' : Word f2 (y' ⟨j, hj'⟩) := hf2.congr (Eq.trans (congrArg _ (Fin.ext (by simp; omega))) (Fin.append_right _ _ _))
    refine spec_bind (fq_add hf1 hf2') fun f3 hf3 => ?_
    refine spec_bind (phase_spec hf3) fun i6 hi6 => ?_
    have b1 := hf.lt
    have b2 : d.val ≤ f.val := by rw [hd]; exact Nat.shiftRight_le _ _
    have b3 : i6.val < 2 ^ 14 := by rw [hi6]; exact Nat.mod_lt _ (by norm_num)
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    have := hr.1
    step as ⟨r', hr'⟩
    refine ⟨r', rfl, ?_⟩
    rw [hr']
    refine hr.push hj' ?_
    have a9 : i9.val = i8.val % 2 ^ 14 := by rw [hi9, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 14
    have a7 : i7.val = i6.val := by rw [hi7]; scalar_tac
    have a10 : i10.val = i9.val := by
      have : i9.val < 2 ^ 14 := a9 ▸ Nat.mod_lt _ (by norm_num)
      rw [hi10]; scalar_tac
    rw [Word, digit, a10, a9, hi8, a7, hi6, hd, Nat.shiftRight_eq_div_pow, hi3, hi2, hf]
    simp only [hi, Pi.add_apply]
  · intro it it' r e hr
    simp only [online.rounded_w_loop.body, e, bind_tc_ok]
    exact ⟨r, rfl, hr.below⟩

theorem noise_at : moulin_core.statistic.MASKED_NOISE = ok 3200#usize := eq_ok (by
  unfold moulin_core.statistic.MASKED_NOISE; simp only [gram_at, bind_tc_ok]; step as ⟨r, h⟩; scalar_tac)
/-- The factors for a key that stores Γ' = Γ / g₁². -/
theorem factors_on_spec {p k} (h : ParamsAre p k) {c cc : Array I64 256#usize} {y : Poly} (hc : IntsAre c.val y)
    (small : ∀ i, |y i| ≤ 1) (hcc : IntsAre cc.val (y.mul y.conj)) {s : Slice U64} {d : KeyVec}
    (hd : Below P s.val (Fin.append (slots d.s1) (slots d.s2))) :
    moulin_core.statistic.factors_on .ScaleFree p c cc s ⦃ v => Below P v.val (testFactor k.row y d) ⦄ := by
  obtain ⟨-, -, g1⟩ := params_hold h
  have gs : k.row.g₁ ≤ 6 := by cases k <;> decide
  unfold moulin_core.statistic.factors_on moulin_core.statistic.factors_on_loop moulin_core.statistic.Gram.to_scaled
  refine spec_bind (factors_spec h hc small hcc hd) fun plain hplain => ?_
  simp only [LawfulMonad.bind_assoc, gram_at, noise_at, bind_tc_ok]
  step as ⟨g, hg⟩
  step as ⟨g', hg'⟩
  have e1 : g.val = k.row.g₁ := by rw [hg, ← g1]; simp
  have e2 : g'.val = k.row.g₁ := by rw [hg', ← g1]; simp
  have gg : k.row.g₁ * k.row.g₁ ≤ 36 := Nat.mul_le_mul gs gs
  have : 0 ≤ g.val * g'.val ∧ g.val * g'.val ≤ 36 := by rw [e1, e2]; exact_mod_cast And.intro (Nat.zero_le _) gg
  step as ⟨i, hi⟩
  refine spec_bind (fp_from_i64 i) fun sc hsc => ?_
  replace hsc : Word sc ((k.row.g₁ * k.row.g₁ : ℕ) : Fp) := hsc.congr (by rw [hi, e1, e2]; push_cast; rfl)
  set f := slotFactor k.row y (Fin.append (slots d.s1) (slots d.s2))
  refine range_loop _ 3200 (fun m (o : alloc.vec.Vec U64) => 3072 ≤ m ∧ Upto Word 3201 o.val
      fun n : Fin 3201 => if 3072 ≤ n.val ∧ n.val < m then f n * ((k.row.g₁ * k.row.g₁ : ℕ) : Fp) else f n) _ _ _
    rfl (by decide) ⟨le_rfl, hplain.upto.1, fun j hj => (hplain.upto.2 j hj).congr (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro m it it' o hm e ⟨lo, ho⟩
    have len := ho.1
    have m3 : m.val < 3201 := by omega
    simp only [moulin_core.statistic.factors_on_loop.body, e, bind_tc_ok]
    refine spec_bind (ho.vec_index (i := m) (by omega)) fun x hx => ?_
    refine spec_bind (fp_mul hx hsc) fun z hz => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by omega, by simp [hb, len], fun j hj => ?_⟩
    by_cases c : j.val = m.val
    · obtain rfl : j = ⟨m, m3⟩ := Fin.ext c
      rw [hb, alloc.vec.Vec.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
      exact hz.congr (by rw [if_neg (by simp)]; exact (if_pos ⟨lo, by simp⟩).symm)
    · rw [hb, alloc.vec.Vec.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (Ne.symm c),
        ← getElem!_pos _ _ (by omega)]
      exact (ho.2 j hj).congr (if_congr (by omega) rfl rfl)
  · rintro it o e ⟨-, ho⟩
    simp only [moulin_core.statistic.factors_on_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨o, rfl, ho.below⟩

theorem test_form_spec {c : Setting} {l} (hl : LoadedIs c l) {r : moulin_core.pick.Pick} {w p} (hp : PickIs r c.pk.A w p)
    (small : ∀ k, |p.c k| ≤ 1) : online.test_form l r ⦃ o =>
      Elts o.1.val (fun n => el (testFactor c.k.row p.c c.d n)) ∧ Elt o.2 (el (vConst c.k.row p.c c.d)) ⦄ := by
  obtain ⟨-, key, -⟩ := params_hold hl.params
  unfold online.test_form online.test_form_loop online.gram_form
  simp only [moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq, key, decide_true, bind_tc_ok, if_true]
  refine spec_bind (factors_on_spec hl.params hp.2.2.2.1 small hp.2.2.2.2 (s := l.slots.deref) (d := c.d)
    (by simpa using hl.slots)) fun plain hplain => ?_
  have len := hplain.length
  refine spec_bind (range_loop _ 3201 (fun k (s : alloc.vec.Vec moulin_core.field.F3 × U64) =>
      Upto Elt k s.1.val (fun n => el (testFactor c.k.row p.c c.d n)) ∧
      Word s.2 (part (fun j => vCoef c.k.row p.c c.d (.inr (.inr (.inl j))) * c.d.gamma j) k))
    (fun s => Elts s.1.val (fun n => el (testFactor c.k.row p.c c.d n)) ∧ Word s.2 (vConst c.k.row p.c c.d)) _ _
    (by simpa using len) (by simp) ⟨Upto.nil, fp_zero.congr (by simp [Second.part])⟩ ?_ ?_) ?_
  · rintro k it it' ⟨fa, co⟩ hk e ⟨hfa, hco⟩
    dsimp only at hfa hco
    have hlen := hfa.1
    have big := usize_big
    simp only [online.test_form_loop.body, e, bind_tc_ok, gram_at]
    refine spec_bind (Pₘ := fun x : U64 × core.ops.range.Range Usize => x.2 = it' ∧
      Word x.1 (part (fun j => vCoef c.k.row p.c c.d (.inr (.inr (.inl j))) * c.d.gamma j) (k.val + 1))) ?_ ?_
    · split
      · have : placement.GRAM.val = 128 := by unfold placement.GRAM; rfl
        step as ⟨i2, hi2⟩
        have hi2' : i2.val = 3200 := by rw [hi2, this]
        refine spec_bind (Pₘ := fun x : U64 =>
          Word x (part (fun j => vCoef c.k.row p.c c.d (.inr (.inr (.inl j))) * c.d.gamma j) (k.val + 1))) ?_
          fun x hx => spec.ret ⟨rfl, hx⟩
        split
        · have lo : 3072 ≤ k.val := by scalar_tac
          have hi : k.val < 3200 := by scalar_tac
          have fac : testFactor c.k.row p.c c.d ⟨k, hk⟩ = vCoef c.k.row p.c c.d (.inr (.inr (.inl ⟨k - 3072, by omega⟩))) := by
            rw [← gram_factor]; exact congrArg _ (Fin.ext (by simp only; omega))
          refine spec_bind (hplain.upto.vec_index hk) fun f hf => ?_
          step as ⟨i4, hi4⟩
          refine spec_bind (hl.gram.upto.vec_index (i := i4) (by omega)) fun f5 hf5 => ?_
          refine spec_bind (fp_mul hf hf5) fun f6 hf6 => ?_
          refine spec_mono (fp_add hco hf6) fun co' hco' => hco'.congr ?_
          rw [part_in _ lo hi, fac]; simp only [hi4]
        · exact spec.ret (hco.congr (part_out _ (by scalar_tac)).symm)
      · exact spec.ret ⟨rfl, hco.congr (part_out _ (by scalar_tac)).symm⟩
    · rintro ⟨co', _⟩ ⟨rfl, hco'⟩
      refine spec_bind (hplain.upto.vec_index hk) fun f hf => ?_
      refine spec_bind (f3_of hf) fun f1 hf1 => ?_
      step as ⟨fa', hfa'⟩
      refine ⟨(fa', co'), rfl, ?_, hco'⟩
      rw [hfa']
      exact hfa.push hk hf1
  · rintro it ⟨fa, co⟩ e ⟨hfa, hco⟩
    simp only [online.test_form_loop.body, e, bind_tc_ok]
    refine spec.ret ⟨(fa, co), rfl, hfa.elts, hco.congr (sum_congr rfl fun j _ => if_pos (by have := j.2; omega))⟩
  · rintro ⟨fa, co⟩ ⟨hfa, hco⟩
    refine spec_bind (f3_of hco) fun f hf => ?_
    exact spec.ret ⟨hfa, hf⟩

theorem openV : OpenV := by
  intro H hH c s l mu w W hs hl hw
  obtain ⟨y', hpub, pub⟩ := hs.last.pub
  have big := usize_big
  unfold online.open_v
  simp only [moulin_core.fips.PublicKey.impl.matrix, bind_tc_ok]
  refine spec_bind (rounded_w_spec hw hl.key.1 (s := s.last.public.deref) (by simpa using hpub)) fun r hr => ?_
  rw [← pub] at hr
  refine spec_bind (pick_spec hH hl.key.1 hl.table (params_hold hl.params).1 mu (x := r.deref) (by simpa using hr)) ?_
  rintro o ⟨y, hy, rel⟩
  cases rel with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact spec.ret ⟨none, hy.bind (.pure _), .none⟩
  | @some pk p hp =>
    obtain ⟨St, hSt, test⟩ := hs.test
    obtain ⟨Sd, hSd, digits⟩ := hs.w
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (test_form_spec hl hp (pick_small hy)) ?_
    rintro ⟨fa, co⟩ ⟨hfa, hco⟩
    step as ⟨s2, e2⟩
    refine spec_bind ((combine 1 3201 _ _ St (fun _ => el (vConst c.k.row p.c c.d)) s2 hSt (by simpa [e2, Elts] using hco)).1
      (fun _ n => el (testFactor c.k.row p.c c.d n)) fa (hfa.congr (funext fun i =>
        congrArg (fun n => el (testFactor c.k.row p.c c.d n)) (Fin.ext (Nat.mod_eq_of_lt i.2).symm)))) fun v hv => ?_
    refine spec_bind (opens 1 3201 _ _ _ _ _ hv (by omega)).1 fun s3 h3 => ?_
    simp only [secret_deref, bind_tc_ok]
    refine spec_bind (h3.upto.vec_index (i := 0#usize) (by decide)) fun share hshare => ?_
    step as ⟨s4, e4⟩
    refine spec_bind ((opens 256 3 _ _ _ _ _ hSd (by omega)).2.1 s4 W (by simpa [e4] using hw)) fun δ hδ => ?_
    step as ⟨s5, e5⟩
    refine spec_bind (alloc.slice.Slice.to_vec_spec _ s5 fun _ _ => rfl) fun v2 e6 => ?_
    have e7 : v2.val = δ.val := by rw [← Array.val_to_slice, ← e5, e6]; rfl
    rw [Elt, ← e7] at hδ
    simp only [secret_new, bind_tc_ok]
    refine spec.ret ⟨_, hy.bind (.pure _), .some ⟨⟨hδ.congr (congrArg _ ?_), ⟨St, _, hv, congrArg (·.1) test, ?_⟩, hs.cells,
      ⟨hp, hy⟩, hs.last⟩, hshare.congr ?_⟩⟩
    · refine sum_congr rfl fun g _ => ?_
      rw [(digits g).1, group_sub]; rfl
    · refine Eq.trans ?_ (test_sum_el c.k.row p.c c.d (c.a.rows.1 .test).2)
      exact sum_congr rfl fun n _ => congrArg _ (congrFun (congrArg (·.2.2) test) n)
    · have op (r : Held (Fin 3201)) (a) : r.opening ⟨a, 0⟩ = ∑ k, a k * r.2.1 k := rfl
      refine (ungroup_at _ (r := 0) Nat.one_pos 0 (by decide)).trans ?_
      rw [Fin.zero_eta, op, show (St.held c.first 0).2.1 = inSlots fun k => el (c.a.test k) from congrArg (·.2.1) test]
      dsimp only
      rw [test_sum_el, map_add, Pi.add_apply]
      simp only [← map_mul, ← map_sum, coords_el]
      cases c.first
      · simp
      · simp only [if_true, coords_el]
end Refine.MoulinUnaided
