import Refine.GlazeLasting.Proof.Argue.Tossed.Arg.Solve
/-! # The step that solves the first column of each mask -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (eval_spec dot_spec weights_spec eval_cons getD_range_map Holds.deref deref_mut_spec lagrange)

/-- The value that the verifier sets at point i in the first column of mask k. -/
def fixedAt (S : Sizes) (pairs : List (ℕ × ℕ)) (off : ℕ → F) (laws : List Law) (q : List (List F)) (e sent : List F) (i k : ℕ) : F :=
  let x := e.getD i 0
  whole 26 (List.getD q k []) (-(List.getD laws k (0 : Law)).2.2) x - (laws.getD k 0).spreadOn 26 S.rows pairs (lagrange 26 · x)
    (fun r => sentAt S sent i (1 + r) + ∑ c ∈ range 26, off (26 * r + c) * lagrange S.layer c x) -
    ∑ j ∈ Ico 1 S.wide, sentAt S sent i (S.first k + j) * x ^ (if j + 1 < S.wide then 26 * j else 26 * j - S.down)
theorem Filled.holds {S pairs off laws q e sent v} (f : Fine S) (h : Filled S sent (fixedAt S pairs off laws q e sent) (fun i _ => i < S.points) v) :
    Holds v (solved S pairs off q e laws sent) := by
  have c0 : 0 < S.columns := by have := f.bounds.columns; omega
  refine Holds.of_get (by simp [h.1, solved, List.length_flatMap]) fun a ha => ?_
  have q : a / S.columns < S.points := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h.1]; exact ha)
  have m := Nat.mod_lt a c0
  obtain ⟨g1, g2, g3⟩ := h.2 _ q _ m
  have k := ((sent_facts f).2.2.1 _ m).2.2
  rw [← Nat.div_add_mod' a S.columns]
  refine ⟨g1, ?_⟩
  rw [solved, flatMap_getD_at _ _ S.columns (by simp) _ _ (by simpa using q) m, List.getElem_range, getD_range_map _ _ _ _ m]
  split <;> rename_i e <;> rw [e] at k
  · exact g2 k
  · rw [g3 _ k.1 k.2 q, fixedAt, ← k.2]; rfl

variable {su S pairs} (h : SetupIs su S pairs)
include h
theorem down_spec : su.down ⦃ r => r.val = S.down ⦄ := by
  unfold argument.Setup.down
  have big := usize_big
  obtain ⟨-, -, -, b3, -, -, -, b7, -, b9, b10, -⟩ := h.fine.bounds
  have w := h.p.width
  have p := h.p.points
  step with mask_columns_spec h.fine h.p as ⟨i, hi⟩
  have : i.val * su.p.width.val = 104 := by rw [hi, w, b7]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step with degree_spec h.fine h.p as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  omega
theorem solve_spec (offsets : Slice Fp) (off : ℕ → F) (ho : Holds offsets.val ((List.range (26 * S.rows)).map off)) (sums : Slice argument.Sum)
    (laws : List Law) (hs : SumsAre sums.val laws S pairs) (q : Slice Fps) (Q : List (List F)) (lq : q.val.length = S.mixes)
    (hq : ∀ k (hk : k < q.val.length), ∃ W, Holds q.val[k].val W ∧ ∀ x, eval W x = whole 26 (Q.getD k []) (-(laws.getD k 0).2.2) x)
    (points : Slice Fp) (e : List F) (he : Holds points.val e) (pe : e.length = S.points ∧ e.Nodup ∧ ∀ x ∈ e, 2 ^ 20 ≤ x.val) (v : Slice Fp) (X : List F)
    (hv : Filled S X (fixedAt S pairs off laws Q e X) (fun _ _ => False) v.val) :
    argument.solve su offsets sums q points v ⦃ r => Holds r.val (solved S pairs off Q e laws X) ⦄ := by
  unfold argument.solve argument.solve_loop0
  have big := usize_big
  obtain ⟨-, b1, -, b3, b4, -, -, b7, b8, -, b10, b11, -, -, -⟩ := h.fine.bounds
  obtain ⟨-, -, -, f4, f5⟩ := sent_facts h.fine
  have w := h.p.width
  have rw' := h.p.rows
  have nu := h.shape.nu
  have lp : points.val.length = S.points := he.length.trans pe.1
  have lo : offsets.val.length = 26 * S.rows := by simpa using ho.length
  have ls : sums.val.length = S.mixes := hs.2.length_eq.trans hs.1
  have top : S.points * S.columns ≤ 6 * 110 := Nat.mul_le_mul (by omega) (by omega)
  have nz : ∀ a ∈ e, a ≠ 0 := fun a ha h0 => by have := pe.2.2 a ha; simp [h0] at this
  step with mask_columns_spec h.fine h.p as ⟨i0, h0⟩
  step as ⟨last, hl⟩
  have hl : last.val = 3 := by omega
  step with alloc.slice.Slice.to_vec_spec Fp.Insts.CoreCloneClone points (fun _ _ => rfl) as ⟨inv0, hinv0⟩
  step with deref_mut_spec inv0 as ⟨s, back, hs1, hback⟩
  have hs' : Holds s.val e := by rw [hs1]; subst hinv0; exact he
  step with Glaze.batch_inverse_spec s hs' as ⟨s1, hs2⟩
  rw [Glaze.inverses_of nz] at hs2
  have hinv : Holds (back s1).val (e.map (·⁻¹)) := by rw [hback]; exact hs2
  generalize back s1 = inv at hinv
  have li : inv.val.length = S.points := by simpa [pe.1] using hinv.length
  refine index_loop _ (fun n (x : Slice Fp × glaze_proof.pcs.Shape) => x.2 = su.shape ∧ Filled S X (fixedAt S pairs off laws Q e X) (fun i _ => i < n) x.1.val)
    _ _ _ _ (by simp) ⟨rfl, by simpa using hv⟩ ?_ ?_
  swap
  · rintro it it' ⟨u, _⟩ en ⟨rfl, g⟩
    simp only [argument.solve_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨u, rfl, Filled.holds h.fine (h.p.points ▸ g)⟩
  rintro i it it' ⟨u, _⟩ hi en ⟨rfl, g⟩
  have hi : i.val < S.points := h.p.points ▸ hi
  dsimp only at g
  have a1 : (i.val + 1) * S.columns ≤ S.points * S.columns := Nat.mul_le_mul_right _ hi
  have a2 : (i.val + 1) * S.columns = i.val * S.columns + S.columns := Nat.succ_mul _ _
  simp only [argument.solve_loop0.body, en, bind_tc_ok]
  step as ⟨x, hx⟩
  have cx : Canon x := hx ▸ he.canon (by omega)
  have ex : fp x = e.getD i.val 0 := by rw [hx, he.get]
  have mx : fp x ∈ e := by rw [ex, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have off' : ∀ j < 64, fp x ≠ (j + 1 : ℕ) := fun j hj c => by
    have := pe.2.2 _ mx
    rw [c, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [Glaze.P_eq]; omega)] at this; omega
  step with weights_spec su.row _ x h.row (by omega) cx (fun j hj => off' j (by omega)) as ⟨wd, hwd⟩
  step with weights_spec su.places _ x h.places (by omega) cx (fun j hj => off' j (by omega)) as ⟨nr, hnr⟩
  have lw : wd.val.length = S.layer := by simpa using hwd.length
  set row : ℕ → F := fun r => sentAt S X i.val (1 + r) + ∑ c ∈ range 26, off (26 * r + c) * lagrange S.layer c (fp x) with hrow
  unfold argument.solve_loop0_loop0
  refine spec_bind (index_loop _ (fun n (r : Fps) => Holds r.val ((List.range n).map row))
    (fun y : glaze_proof.pcs.Shape × Fps => y.1 = su.shape ∧ Holds y.2.val ((List.range S.rows).map row)) _ _ _ (by simp) (by simpa using Holds.nil) ?_ ?_) ?_
  · rintro r jt jt' y hr en' g1
    have ly : y.val.length = r.val := by simpa using g1.length
    have lu := g.1
    simp only [argument.solve_loop0_loop0.body, en', bind_tc_ok]
    have : i.val * su.shape.nu.val ≤ Usize.max := by rw [nu]; omega
    step as ⟨i2, h2⟩
    rw [nu] at h2
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨f, hf⟩
    obtain ⟨k1, k2, -⟩ := g.2 _ hi (1 + r.val) (by omega)
    rw [show i.val * S.columns + (1 + r.val) = i4.val by omega, getElem!_pos _ _ (by omega), ← hf] at k1 k2
    have : r.val * su.p.width.val ≤ Usize.max := by rw [w]; omega
    step as ⟨i5, h5⟩
    rw [w] at h5
    step as ⟨s, s1, s2⟩
    step with dot_spec s wd.deref su.p.width _ _ (s1 ▸ ho.drop _) (Holds.deref hwd) (by simp [s1]; omega) (by simp; omega) as ⟨f1, c1, e1⟩
    step as ⟨f2, c2, e2⟩
    step as ⟨y', hy'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy', List.range_succ, List.map_append]
    refine g1.push c2 ?_
    rw [e2, k2 (f4 _ (by omega)), e1, w, hrow]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun c hc => ?_)
    have := mem_range.1 hc
    rw [drop_getD_at, getD_range_map _ _ _ _ (by omega), getD_range_map _ _ _ _ (by omega), h5, mul_comm r.val]
  · rintro jt jt' y en' g1
    simp only [argument.solve_loop0_loop0.body, en', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rw' ▸ g1⟩
  rintro ⟨_, rows⟩ ⟨rfl, hrows⟩
  dsimp only at hrows ⊢
  step as ⟨i15, h15⟩
  step as ⟨st, cst, est⟩
  step as ⟨i16, h16⟩
  step as ⟨f, cf, ef⟩
  step as ⟨f1, hf1⟩
  have c1 : Canon f1 := hf1 ▸ hinv.canon (by omega)
  have e1 : fp f1 = (fp x)⁻¹ := by
    rw [hf1, hinv.get, List.getD_eq_getElem _ _ (by simp [pe.1, hi]), List.getElem_map, ex, List.getD_eq_getElem _ _ (by omega)]
  step with down_spec h as ⟨i17, h17⟩
  step as ⟨i18, h18⟩
  step as ⟨f2, c2, e2⟩
  step as ⟨en2, c3, e3⟩
  rw [h15, usize_cast_u64, w] at est
  have e3 : fp en2 = fp x ^ (26 * 3 - S.down) := by
    rw [e3, ef, e2, est, e1, h16, h18, usize_cast_u64, usize_cast_u64, hl, h17, ← pow_mul, pow_sub₀ _ (nz _ mx) (by omega), inv_pow]
  unfold argument.solve_loop0_loop1
  refine spec_bind (index_loop _ (fun n (y : Slice Fp) => Filled S X (fixedAt S pairs off laws Q e X) (fun a k => a < i.val ∨ a = i.val ∧ k < n) y.val)
    (fun y : Slice Fp => Filled S X (fixedAt S pairs off laws Q e X) (fun a _ => a < i.val + 1) y.val) _ _ _ (by simp) (by simpa using g) ?_ ?_)
    fun y hy => (spec_ok _).2 ⟨_, rfl, rfl, hy⟩
  swap
  · rintro jt jt' y en' g1
    simp only [argument.solve_loop0_loop1.body, en', bind_tc_ok]
    exact (spec_ok _).2 ⟨y, rfl, g1.1, fun a ha c hc => ⟨(g1.2 a ha c hc).1, (g1.2 a ha c hc).2.1, fun k hk ck d =>
      (g1.2 a ha c hc).2.2 k hk ck (by have := h.p.mixes; omega)⟩⟩
  rintro k jt jt' y hk en' g1
  have hk : k.val < S.mixes := h.p.mixes ▸ hk
  have ly := g1.1
  have fk := h.fine.first k.val
  have get : ∀ j < 3, Canon y.val[i.val * S.columns + S.first k.val + (j + 1)]! ∧
      fp y.val[i.val * S.columns + S.first k.val + (j + 1)]! = sentAt S X i.val (S.first k.val + (j + 1)) := fun j hj => by
    obtain ⟨k1, k2, -⟩ := g1.2 _ hi (S.first k.val + (j + 1)) (by omega)
    rw [add_assoc]; exact ⟨k1, k2 ((f5 _ hk).2 j hj)⟩
  simp only [argument.solve_loop0_loop1.body, en', bind_tc_ok]
  step with solved_spec h i k hi.le hk as ⟨a, ha⟩
  step as ⟨i12, h12⟩
  step as ⟨i13, h13⟩
  step as ⟨s, s1, s2⟩
  have hs3 : Holds s.val [sentAt S X i.val (S.first k.val + 1), sentAt S X i.val (S.first k.val + 2)] := by
    have l2 : s.val.length = 2 := by rw [s1, List.slice, List.length_take, List.length_drop]; omega
    refine Holds.of_get l2 fun j hj => ?_
    have hj : j < 2 := l2 ▸ hj
    have : s.val[j]! = y.val[i.val * S.columns + S.first k.val + (j + 1)]! := by
      rw [s1, List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem!_eq_getElem?_getD]
      congr 2; omega
    rw [this]
    exact ⟨(get j (by omega)).1, by rw [(get j (by omega)).2]; interval_cases j <;> rfl⟩
  step with eval_spec s st _ hs3 cst as ⟨g0, d0, q0⟩
  step as ⟨g1', d1, q1⟩
  step as ⟨i14, h14⟩
  step as ⟨g2, hg2⟩
  obtain ⟨d2, q2⟩ := get 2 (by omega)
  rw [show i.val * S.columns + S.first k.val + (2 + 1) = i14.val by omega, getElem!_pos _ _ (by omega), ← hg2] at d2 q2
  step as ⟨g3, d3, q3⟩
  step as ⟨rest, d4, q4⟩
  step as ⟨v2, hv2⟩
  obtain ⟨W, w1, w2⟩ := hq k.val (by omega)
  step with eval_spec v2.deref x _ (Holds.deref (hv2 ▸ w1)) cx as ⟨g4, d5, q5⟩
  step as ⟨sm, hsm⟩
  have t := List.Forall₂.get hs.2 (show k.val < _ by omega) (show k.val < _ by have := hs.1; omega)
  simp only [List.get_eq_getElem, ← hsm] at t
  step with at_point_spec h sm _ t nr.deref rows.deref _ row (Holds.deref hnr) (Holds.deref hrows) as ⟨g5, d6, q6⟩
  step as ⟨g6, d7, q7⟩
  step as ⟨g7, d8, q8⟩
  step as ⟨y', hy'⟩
  have val : fp g7 = fixedAt S pairs off laws Q e X i.val k.val := by
    rw [q8, q7, q6, q5, w2, q4, q3, q2, q1, q0, e3, est, fixedAt, ← ex, b7, List.getD_eq_getElem laws _ (by have := hs.1; omega)]
    simp only [eval_cons, Glaze.Argument.eval_nil, show Ico 1 4 = {1, 2, 3} from rfl]
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.lt_irrefl]
    ring
  refine ⟨y', rfl, by simp [hy', ly], fun b hb c hc => ?_⟩
  obtain ⟨k1, k2, k3⟩ := g1.2 b hb c hc
  rw [hy', Slice.set_val_eq]
  by_cases z : b * S.columns + c = a.val
  · have zz : b = i.val ∧ c = S.first k.val := by
      have := congrArg (· / S.columns) (z.trans ha)
      have lt : S.first k.val < S.columns := by omega
      simp only [mul_comm _ S.columns, Nat.mul_add_div (show 0 < S.columns by omega), Nat.div_eq_of_lt hc, Nat.div_eq_of_lt lt, add_zero] at this
      subst this; exact ⟨rfl, by omega⟩
    obtain ⟨rfl, rfl⟩ := zz
    rw [z, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
    refine ⟨d8, fun m => ((f5 _ hk).1 m).elim, fun j hj ej _ => ?_⟩
    obtain rfl : j = k.val := by have := h.fine.first j; omega
    exact val
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm z), ← List.getElem!_eq_getElem?_getD]
    refine ⟨k1, k2, fun j hj ej d => k3 j hj ej ?_⟩
    rcases d with d | ⟨rfl, d⟩
    · exact .inl d
    · exact .inr ⟨rfl, lt_of_le_of_ne (by omega) fun q => z (by rw [ha, ej, q])⟩

end Refine.GlazeLasting.Argue.Tossed
