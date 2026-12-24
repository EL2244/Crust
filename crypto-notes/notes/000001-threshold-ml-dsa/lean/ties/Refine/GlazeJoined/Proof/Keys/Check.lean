import Refine.GlazeJoined.Proof.Keys.Tests
import Refine.GlazeJoined.Proof.Keys.Shape
/-! # The key check, the test on the length, design and tested -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze (ip_get ip_get! small_iff rounded pairs)
open Glaze.Nonce (wideOf restOf KeyIn)
open Glaze.Play.Steps (shape_spec)
open _root_.Glaze.Game (Starts)
variable {r : rows.Row} {f : rows.Follows}

/-- What the check reads, from the columns of a row. -/
def shown (x : List ℤ) : Glaze.Listed.Row × ℤ × ℤ := let f := follow x[11]! x[12]! x[13]!; let T := x[6]!; let low := x[1]! = 65
  let less (d : ℤ) : ℤ × ℤ := (12 * d ^ 2 - T * 4092 ^ 2 - 16 ^ 2 * (12 * T), 12 * T)
  ({ l := if low then 5 else 7, k := if low then 6 else 8, tau := if low then 49 else 60, spread := if low then 4476 else 5490, b := f.b
     half := (f.room + 2 ^ 72 / 10 ^ 6) / 2, v₁ := (x[8]! ^ 2 - 16 ^ 2 * T, T), v₂ := less x[9]!, v₀ := less x[10]!, scale := rounded (f.scale * f.root) 120
     smooth := if low then 1183 else 941 }, f.inverse * 2 ^ 120 / f.root, Glaze.roundedUp f.root 24)
theorem shown_eq (hf : Follows r f) : shown (columns r) = (Glaze.Listed.rowOf f.check, f.check.inverse_scale.val, f.root.val) := by
  obtain ⟨u, v, w⟩ : ∃ u v, ints r.core.widths.val = [u, v] := List.length_eq_two.1 (by simp)
  obtain ⟨⟨s1, -, -, -, s5, -, -, -, s9, -⟩, c1, c2, c3⟩ := hf.check
  simp only [pairs, variances, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at s9
  obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩, p5, p6⟩ := s9
  simp only [shown, columns, w, List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero, Glaze.Listed.rowOf, Glaze.KeyCheck.rowOf,
    s1, s5, c1, c2, c3, p1, p2, p3, p4, p5, p6, hf.widened.2.2.1]
  cases r.core.format <;> rfl
theorem fine (hr : IsRow r) (hf : Follows r f) : Glaze.Play.Steps.Roomy (Glaze.Listed.rowOf f.check) f.check.inverse_scale.val ∧ 0 ≤ f.root.val ∧ f.root.val ≤ 2 ^ 96 + 2 ^ 90 := by
  have all : ∀ x ∈ allRows, Glaze.Play.Steps.Roomy (shown x.1).1 (shown x.1).2.1 ∧ 0 ≤ (shown x.1).2.2 ∧ (shown x.1).2.2 ≤ 2 ^ 96 + 2 ^ 90 := by decide +kernel
  have := all _ hr.1
  rwa [shown_eq hf] at this
theorem inRange : InRange := fun _ _ hr hf => (fine hr hf).1.1
theorem shared_eq {d d' : glaze.params.Derived} (h : Shared r d) (h' : Shared r d') (e : d.scale.val = d'.scale.val ∧ d.inverse_scale.val = d'.inverse_scale.val ∧
    d.half_b2.val = d'.half_b2.val) : d = d' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h'
  rw [← b1] at a1; rw [← b2] at a2; rw [← b3] at a3; rw [← b4] at a4; rw [← b5] at a5; rw [← b6] at a6; rw [← b7] at a7; rw [← b8] at a8
  rw [← b9] at a9; rw [← b10] at a10
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true, ← IScalar.eq_equiv, ← UScalar.eq_equiv, ← Prod.ext_iff] at *
  cases d; cases d'; simp_all
/-- follows gives the numbers of the check that f holds. -/
theorem follows_eq (hr : IsRow r) (hf : Follows r f) : ∃ x, rows.follows r = ok x ∧ Follows r x ∧ x.check = f.check ∧ x.root = f.root := by
  obtain ⟨x, e, h⟩ := spec_imp_exists (rowsHold.2.1 r hr).1
  exact ⟨x, e, h, shared_eq h.check.1 hf.check.1 ⟨h.check.2.1.trans hf.check.2.1.symm, h.check.2.2.1.trans hf.check.2.2.1.symm,
    h.check.2.2.2.trans hf.check.2.2.2.symm⟩, IScalar.eq_of_val_eq (h.widened.2.2.1.trans hf.widened.2.2.1.symm)⟩

theorem fit_spec [Ext] (hr : IsRow r) (hf : Follows r f) (rest) : glaze.key.fit r.core f.check rest ⦃ y => Glaze.Listed.told y = verdict f.check rest ⦄ := by
  refine spec_mono ((Glaze.Listed.computes f.check rest (inRange r f hr hf)).2.2 r.core) fun y e => e.trans ?_
  split_ifs with c
  · rfl
  · rw [verdict, if_neg fun z => c ⟨by rw [← hf.check.1.1]; exact z.1, hf.check.1.1.symm, z.2.1⟩]
theorem verdict_spec [Ext] (hr : IsRow r) (hp : Plain r.form) (hf : Follows r f) (rest) :
    keys.verdict r f.check rest ⦃ y => Told (fun κ (z : R × R) => ip κ = z.1) y (verdict f.check rest) ⦄ := by
  unfold keys.verdict glaze.key.design
  step with grid_bits_spec hp as ⟨z, z0⟩
  rw [if_neg (by scalar_tac)]
  step with fit_spec hr hf rest as ⟨y, ey⟩
  rw [← ey]
  obtain ⟨κ, g⟩ | e := y
  · obtain ⟨w, ew⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) g
    simp [core.result.Result.Insts.CoreOpsTry.branch, ew, Told, Glaze.Listed.told]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, Told, Glaze.Listed.told,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
/-- What a pass tells of the rest and of kappa. -/
theorem passes (hr : IsRow r) (hf : Follows r f) {rest : glaze.key.Rest} {y} (e : verdict f.check rest = .ok y) :
    rest.x.val.length = polys r.core ∧ (1 ≤ rest.scale.val ∧ rest.scale.val ≤ 2520) ∧ (∀ j < rest.x.val.length, ∀ i < 256, |((rest.x.val[j]!).val[i]!).val| < 2 ^ 21) ∧
      Small 15 y.1 := by
  have h := inRange r f hr hf
  rw [verdict] at e
  split_ifs at e with sz
  obtain ⟨k1, k4, -⟩ := Glaze.Play.Steps.covers (S := (Glaze.Listed.rowOf f.check).scale / 2 ^ 64) (κ := y.1) (g := y.2) h (show 0 < rest.scale.val by omega) e (by simp)
  refine ⟨by rw [polys, ← hf.check.1.1]; exact sz.1, sz.2, fun j hj i hi => not_le.1 fun c => ?_, small_iff.2 fun i hi => ?_⟩
  · refine absurd k4.1 (not_le.2 (Glaze.Listed.long_room h (by omega) sz.2.2 (j := j) (sz.1 ▸ hj) ?_ c))
    rw [Glaze.Nonce.map_ip _ _ hj, ← ip_get _ i hi]; exact Vector.getElem_mem hi
  · by_cases z : i = 0
    · subst z; exact k1.1.trans_lt (by norm_num)
    · exact (k1.2 ⟨i, hi⟩ fun q => z (congrArg Fin.val q)).trans_lt (by norm_num)

theorem sq_flat (x : List R) : Glaze.sq (x.flatMap (·.toList)) = ∑ j ∈ range x.length, Glaze.sq x[j]!.toList := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a ih =>
    rw [List.flatMap_append, Glaze.sq, List.map_append, List.sum_append, ← Glaze.sq, ih, List.length_append, List.length_singleton, sum_range_succ]
    simp only [List.flatMap_singleton, ← Glaze.sq.eq_def]
    congr 1
    · exact sum_congr rfl fun j hj => by rw [List.getElem!_append_left _ _ _ (mem_range.1 hj)]
    · simp
theorem part_read (j l : Usize) : (UScalar.cast_fromBool .Usize (decide (j ≥ l))).val = if j.val < l.val then 0 else 1 := by
  by_cases c : j.val < l.val
  · rw [if_pos c, decide_eq_false (by scalar_tac)]; rfl
  · rw [if_neg c, decide_eq_true (by scalar_tac)]; simp
theorem variance_spec (hr : IsRow r) : rows.rest_variance r ⦃ v => v.val = restVariance r ∧ 0 ≤ v.val ∧ v.val ≤ 2 ^ 12 ⦄ := by
  have all : ∀ x ∈ allRows, 0 ≤ x.2[1]! ∧ x.2[1]! ≤ 2 ^ 12 := by decide +kernel
  unfold rows.rest_variance restVariance
  step with group_read r as ⟨g, eg⟩
  split <;> rename_i c
  · step with read_spec r.groups 1#usize (by simp) as ⟨x, e⟩
    have : x.val = (ints r.groups.val)[1]! := by rw [e, getElem!_pos (ints _) 1 (by simp), getElem!_pos _ _ (by simp)]; simp [ints]
    rw [if_pos (by scalar_tac), this]; exact ⟨rfl, all _ hr.1⟩
  · rw [if_neg (by scalar_tac)]
    generalize r.core.t.val = a, r.core.n.val = b, r.core.signers.val = c
    clear * -
    repeat' split
    all_goals simp_all
theorem widths_le (hr : IsRow r) (p : ℕ) (hp : p < 2) : (r.core.widths.val[p]!).val = (ints r.core.widths.val)[p]! ∧ 0 ≤ (r.core.widths.val[p]!).val ∧
    (r.core.widths.val[p]!).val ≤ 7200 := by
  have all : ∀ x ∈ allRows, 0 ≤ x.1[2]! ∧ x.1[2]! ≤ 7200 ∧ 0 ≤ x.1[3]! ∧ x.1[3]! ≤ 7200 := by decide +kernel
  have := all _ hr.1
  obtain ⟨u, v, w⟩ := List.length_eq_two.1 (show r.core.widths.val.length = 2 by simp)
  simp only [columns, w, ints, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero] at this ⊢
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  all_goals simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, true_and]; omega
theorem thin_spec (hr : IsRow r) (rest : glaze.key.Rest) (hl : rest.x.val.length = polys r.core) (hs : 1 ≤ rest.scale.val ∧ rest.scale.val ≤ 2520)
    (hx : ∀ j < rest.x.val.length, ∀ i < 256, |((rest.x.val[j]!).val[i]!).val| < 2 ^ 21) :
    keys.thin r rest ⦃ b => b = true ↔ Thin r (rest.x.val.map ip) rest.scale.val ⦄ := by
  have hN := N_val
  have pl := polys_le r.core
  unfold keys.thin
  step as ⟨l, el⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℕ → ℤ, ∀ j i, v j i = ((rest.x.val[j]!).val[i]!).val ^ 2 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨side, hside⟩ : ∃ side : ℕ → ℕ → Prop, ∀ p j, side p j ↔ (if j < l.val then 0 else 1) = p := ⟨_, fun _ _ => .rfl⟩
  have v0 (j i) : 0 ≤ v j i := hv j i ▸ sq_nonneg _
  have vb (j) (hj : j < rest.x.val.length) (i) (hi : i < 256) : 0 ≤ v j i ∧ v j i ≤ 2 ^ 42 :=
    ⟨v0 j i, by have := hx j hj i hi; rw [hv, ← sq_abs]; nlinarith [abs_nonneg ((rest.x.val[j]!).val[i]!).val]⟩
  have first : keys.thin_loop0 ⟨0#usize, rest.x.len⟩ rest.x l (Array.repeat 2#usize 0#i64) ⦃ s => ∀ p < 2,
      (s.val[p]!).val = ∑ j ∈ range rest.x.val.length with side p j, ∑ i ∈ range 256, v j i ⦄ := by
    unfold keys.thin_loop0
    refine index_loop _ (fun u (s : Std.Array I64 2#usize) => ∀ p < 2, (s.val[p]!).val = ∑ j ∈ range u with side p j, ∑ i ∈ range 256, v j i ∧
      0 ≤ (s.val[p]!).val ∧ (s.val[p]!).val ≤ u * 2 ^ 50) _ _ _ _ (by simp) (fun p hp => by rw [Mldsa.repeat_get _ _ _ hp]; simp) ?_ ?_
    · intro j it it' s hj e h
      have hj : j.val < rest.x.val.length := by simpa using hj
      simp only [keys.thin_loop0.body, e, bind_tc_ok]
      have inner : keys.thin_loop0_loop0 ⟨0#usize, glaze.ring.N⟩ rest.x l s j ⦃ s' => ∀ p < 2,
          (s'.val[p]!).val = (s.val[p]!).val + (if side p j.val then ∑ i ∈ range 256, v j.val i else 0) ∧ ∑ i ∈ range 256, v j.val i ≤ 256 * 2 ^ 42 ⦄ := by
        unfold keys.thin_loop0_loop0
        refine index_loop _ (fun u (s' : Std.Array I64 2#usize) => ∀ p < 2, (s'.val[p]!).val = (s.val[p]!).val + (if side p j.val then ∑ i ∈ range u, v j.val i else 0) ∧
          ∑ i ∈ range u, v j.val i ≤ u * 2 ^ 42) _ _ _ _ (by simp) (by simp) ?_ ?_
        · intro i it it' s' hi e g
          have hi : i.val < 256 := hN ▸ hi
          simp only [keys.thin_loop0_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index]
          step with Glaze.Comb.vec_read rest.x j hj as ⟨a, ea⟩
          step with read_spec a i hi as ⟨x, ex⟩
          step with Glaze.Comb.vec_read rest.x j hj as ⟨a', ea'⟩
          step with read_spec a' i hi as ⟨x', ex'⟩
          have ev : x.val * x'.val = v j.val i.val := by rw [ex, ex', ea, ea', ← sq, hv]
          have b := vb j hj i hi
          step as ⟨m, em⟩
          generalize hq : UScalar.cast_fromBool .Usize (decide (j ≥ l)) = q
          have eq : side q.val j.val := by rw [hside, ← hq, part_read]
          have q2 : q.val < 2 := by rw [← (hside _ _).1 eq]; split <;> omega
          step with read_spec s' q q2 as ⟨y, ey⟩
          obtain ⟨g1, g2⟩ := g q q2
          have := h q q2
          have n0 : 0 ≤ ∑ i ∈ range i.val, v j.val i := sum_nonneg fun _ _ => v0 _ _
          rw [if_pos eq, ← ey] at g1
          step as ⟨z, ez⟩
          step as ⟨s2, e2⟩
          refine ⟨_, rfl, fun p hp => ⟨?_, by rw [sum_range_succ]; push_cast; omega⟩⟩
          rw [e2, set_get s' q z p q2, sum_range_succ]
          by_cases c : p = q.val
          · rw [if_pos c, c, if_pos eq, ez, g1, em, ev, add_assoc]
          · rw [if_neg c, (g p hp).1, if_neg fun z => c (((hside _ _).1 z).symm.trans ((hside _ _).1 eq)), if_neg fun z => c (((hside _ _).1 z).symm.trans ((hside _ _).1 eq))]
        · intro it it' s' e g
          simp only [keys.thin_loop0_loop0.body, e, bind_tc_ok]
          rw [hN] at g
          exact (spec_ok _).2 ⟨_, rfl, g⟩
      refine spec_bind inner fun s' g => (spec_ok _).2 ⟨_, rfl, fun p hp => ?_⟩
      obtain ⟨g1, g2⟩ := g p hp
      obtain ⟨h1, h2, h3⟩ := h p hp
      have n0 : 0 ≤ ∑ i ∈ range 256, v j.val i := sum_nonneg fun _ _ => v0 _ _
      refine ⟨by rw [g1, h1, sum_filter, sum_filter, sum_range_succ _ j.val], ?_⟩
      rw [g1]; push_cast; split <;> omega
    · intro it it' s e h
      simp only [keys.thin_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun p hp => by simpa using (h p hp).1⟩
  refine spec_bind first fun s es => ?_
  let P := par (setOf r.core.format)
  let under (p : ℕ) : Prop := (s.val[p]!).val < 256 * ([P.l, P.k][p]! : ℕ) * ((ints r.core.widths.val)[p]! * rest.scale.val) ^ 2 * restVariance r / 10 ^ 9 / 2
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ under 0 ∨ under 1) ?_ fun b hb => ?_
  · unfold keys.thin_loop1
    refine index_loop _ (fun u (b : Bool) => b = true ↔ ∃ p < u, under p) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro p it it' b hp e h
      have hp : p.val < 2 := hp
      simp only [keys.thin_loop1.body, e, bind_tc_ok, lift]
      step as ⟨k, ek⟩
      step with read_spec (Array.make 2#usize [l, k]) p hp as ⟨n, en⟩
      have en : n.val = [P.l, P.k][p.val]! ∧ n.val ≤ 8 := by
        have : P.l ≤ 8 ∧ P.k ≤ 8 := by simp only [P]; cases r.core.format <;> decide
        obtain c | c : p.val = 0 ∨ p.val = 1 := by omega
        all_goals rw [en, c]; simp [Array.make, el, ek, P] at this ⊢; omega
      step as ⟨c, ec⟩
      step with read_spec r.core.widths p hp as ⟨w, ew⟩
      obtain ⟨w0, w1, w2⟩ := widths_le hr p hp
      rw [← ew] at w0 w1 w2
      have : 0 ≤ w.val * rest.scale.val ∧ w.val * rest.scale.val ≤ 2 ^ 25 := ⟨by nlinarith, by nlinarith⟩
      step as ⟨x, ex⟩
      rw [← ex] at this
      have : 0 ≤ x.val * x.val ∧ x.val * x.val ≤ 2 ^ 50 := ⟨by nlinarith, by nlinarith⟩
      step as ⟨y, ey⟩
      have c1 : (UScalar.hcast .I128 c).val = 256 * n.val := by rw [UScalar.hcast_val_eq, ec, hN]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega) |>.trans (by push_cast; ring)
      have c2 : (IScalar.cast .I128 y).val = y.val := by scalar_tac
      have : 0 ≤ 256 * n.val * y.val ∧ 256 * n.val * y.val ≤ 2 ^ 61 := by
        have n8 : (n.val : ℤ) ≤ 8 := by exact_mod_cast en.2
        rw [← ey] at this
        exact ⟨mul_nonneg (by positivity) this.1, (mul_le_mul (show 256 * (n.val : ℤ) ≤ 2 ^ 11 by omega) this.2 this.1 (by norm_num)).trans (by norm_num)⟩
      have := Glaze.Nonce.fits128 (x := (UScalar.hcast .I128 c).val * (IScalar.cast .I128 y).val) (by rw [c1, c2, abs_lt]; omega)
      step as ⟨z, ez⟩
      rw [c1, c2] at ez
      step with variance_spec hr as ⟨u, eu, u0, u1⟩
      have c3 : (IScalar.cast .I128 u).val = u.val := by scalar_tac
      have : 0 ≤ z.val * u.val ∧ z.val * u.val ≤ 2 ^ 73 := by
        have z1 : 0 ≤ z.val ∧ z.val ≤ 2 ^ 61 := by rw [ez]; assumption
        exact ⟨mul_nonneg z1.1 u0, (mul_le_mul z1.2 u1 u0 (by norm_num)).trans (by norm_num)⟩
      have := Glaze.Nonce.fits128 (x := z.val * (IScalar.cast .I128 u).val) (by rw [c3, abs_lt]; omega)
      step as ⟨t, et⟩
      rw [c3] at et
      step as ⟨m, em⟩
      step with read_spec s p hp as ⟨o, eo⟩
      step as ⟨g, eg⟩
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at em
      rw [Int.tdiv_eq_ediv_of_nonneg (by rw [em]; exact Int.ediv_nonneg (by omega) (by decide))] at eg
      have c4 : (IScalar.cast .I64 g).val = g.val := by
        rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp at em eg ⊢; omega) (by simp at em eg ⊢; omega)
      refine ⟨_, rfl, ?_⟩
      rw [Bool.or_eq_true, h, decide_eq_true_iff, IScalar.lt_equiv, c4, eg, em, et, ez, ey, ex, eu, eo, Nat.exists_lt_succ_right, w0, en.1, ← sq]; rfl
    · intro it it' b e h
      simp only [keys.thin_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h.trans ⟨fun ⟨p, a, b⟩ => by
        obtain rfl | rfl : p = 0 ∨ p = 1 := by change p < 2 at a; omega
        exacts [.inl b, .inr b], fun z => z.elim (⟨0, by decide, ·⟩) (⟨1, by decide, ·⟩)⟩⟩
  obtain ⟨w, ew⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) s
  have one (j) (hj : j < rest.x.val.length) : Glaze.sq ((rest.x.val.map ip)[j]!).toList = ∑ i ∈ range 256, v j i := by
    rw [Glaze.Nonce.map_ip _ _ hj, Glaze.Nonce.sq_range]; exact sum_congr rfl fun i hi => by rw [ip_get! _ _ (mem_range.1 hi), hv]
  have lp : rest.x.val.length = l.val + P.k := by rw [hl, el]; rfl
  rw [ew, bind_tc_ok, ct.open, spec_ok, hb]
  simp only [Thin, sq_flat, under, es 0 (by omega), es 1 (by omega), List.length_take, List.length_drop, List.length_map, ← el, lp, List.getElem!_cons_zero, List.getElem!_cons_succ]
  rw [show {j ∈ range (l.val + P.k) | side 0 j} = range l.val by ext; simp [hside]; omega,
    show {j ∈ range (l.val + P.k) | side 1 j} = Ico l.val (l.val + P.k) by ext; simp [hside]; omega, sum_Ico_eq_sum_range, min_eq_left (by omega)]
  simp only [P, ← el]
  refine or_congr (iff_of_eq (congrArg₂ (· < ·) ?_ rfl)) (iff_of_eq (congrArg₂ (· < ·) ?_ rfl))
  · exact sum_congr rfl fun j hj => by rw [← one j (by have := mem_range.1 hj; omega), List.getElem!_take_of_lt _ _ _ (mem_range.1 hj)]
  · exact sum_congr rfl fun j hj => by rw [← one _ (by have := mem_range.1 hj; simp only [P] at lp; omega), List.getElem!_drop]

end Refine.GlazeJoined.Held
