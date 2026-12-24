import Refine.StatelessKeygen.Proof.EngineProofBase
/-! # The ends of a proof before they are hidden -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP Halving Finset

theorem Halving.zeros_pow {c : ℕ} (h : c ≤ 14) : (List.range 64).findIdx (2 ^ c).testBit = c := by
  interval_cases c <;> decide
theorem Halving.mask_at {m : List extension.Fq16} {n i : ℕ} {M : ℕ → K} (e : m.map elem = first n M) (hi : i < m.length) {x}
    (ex : x = m[i]) : elem x = M i := by
  have : m.length = n := by simpa using congrArg List.length e
  rw [elem_at hi ex, e, first_get _ (this ▸ hi)]
/-- One level at a verifier. -/
def Halving.level (M : ℕ → K) (P : List K) (r : ℕ → K) (y : K × List K × List K) (n : ℕ) : K × List K × List K :=
  (quad (M (2 * n) + P[2 * n]!) (y.1 - (M (2 * n) + P[2 * n]!)) (M (2 * n + 1) + P[2 * n + 1]!) (r n),
    fold (r n) y.2.1, fold (r n) y.2.2)

theorem bare_ends_loop_spec (c : Usize) (cl : engine.Claims) (mask r : Slice extension.Fq16) (v : alloc.vec.Vec extension.Fq16)
    (s : extension.Fq16) {M ρ : ℕ → K} {X Y : List K} {n : ℕ} (ec : c.val = n) (hn : n ≤ 14) (hp : IsPair cl X Y)
    (hX : X.length = 2 ^ n) (lm : AllLow mask.val) (em : mask.val.map elem = first (2 * n + 4) M) (lr : AllLow r.val)
    (er : r.val.map elem = first (n + 1) ρ) (lv : AllLow v.val) (nv : v.val.length = 2 * n + 2) (ls : Low s.val) :
    engine.bare_ends_loop ⟨0#usize, c⟩ cl mask v r s ⦃ d t =>
      let y := (List.range n).foldl (level M (v.val.map elem) ρ) (elem s, X, Y)
      IsPair d y.2.1 y.2.2 ∧ y.2.1.length = 1 ∧ Low t.val ∧ elem t = y.1 ⦄ := by
  have big := usize_big
  have ml : mask.val.length = 2 * n + 4 := by simpa using congrArg List.length em
  have rl : r.val.length = n + 1 := by simpa using congrArg List.length er
  unfold engine.bare_ends_loop
  refine index_loop _ (fun j (x : engine.Claims × extension.Fq16) =>
    let y := (List.range j).foldl (level M (v.val.map elem) ρ) (elem s, X, Y)
    IsPair x.1 y.2.1 y.2.2 ∧ y.2.1.length = 2 ^ (n - j) ∧ Low x.2.val ∧ elem x.2 = y.1) _ _ _ _ (by simp)
    ⟨hp, by simpa using hX, ls, rfl⟩ ?_ ?_
  · rintro j it it' ⟨d, t⟩ hj e ⟨hd, lX, lt, et⟩
    dsimp only at hd lX lt et
    unfold engine.bare_ends_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨f, ef⟩
    step as ⟨i1, ei1⟩
    step as ⟨f1, ef1⟩
    step with fq_add_spec f f1 (lm.at _ ef) (lv.at _ ef1) as ⟨a0, la0, ea0⟩
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    step as ⟨f2, ef2⟩
    step as ⟨i4, ei4⟩
    step as ⟨i5, ei5⟩
    step as ⟨f3, ef3⟩
    step with fq_add_spec f2 f3 (lm.at _ ef2) (lv.at _ ef3) as ⟨a2, la2, ea2⟩
    step as ⟨f4, lf4, ef4⟩
    step as ⟨f5, ef5⟩
    step with quad_spec a0 f4 a2 f5 la0 lf4 la2 (lr.at _ ef5) as ⟨t1, lt1, et1⟩
    step as ⟨f6, ef6⟩
    step with claims_fold_spec d f6 hd (lr.at _ ef6) as ⟨d1, hd1, _⟩
    rw [mask_at er _ ef6] at hd1
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨hd1, ?_, lt1, ?_⟩
    · simp only [level]
      rw [fold_length, lX, show n - j.val = (n - (j.val + 1)) + 1 by omega, pow_succ]; omega
    · simp only [level]
      rw [et1, ef4, ea0, ea2, et, mask_at er _ ef5, mask_at em _ ef, mask_at em _ ef2, elem_at _ ef1, elem_at _ ef3,
        ei, ei1, ei3, ei2, ei5, ei4]
  · rintro it it' ⟨d, t⟩ e h
    unfold engine.bare_ends_loop.body
    simp only [e, bind_tc_ok]
    rw [ec, Nat.sub_self] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem bare_ends_spec (cl : engine.Claims) (mask r : Slice extension.Fq16) (p : engine.Proof)
    {M ρ : ℕ → K} {X Y : List K} {n : ℕ} (hn : n ≤ 14) (hp : IsPair cl X Y) (ll : Low cl.linear.val)
    (hX : X.length = 2 ^ n) (lm : AllLow mask.val) (em : mask.val.map elem = first (2 * n + 4) M) (lr : AllLow r.val)
    (er : r.val.map elem = first (n + 1) ρ) (gp : GoodProof p) (nv : p.rounds.val.length = 2 * n + 2) :
    engine.bare_ends cl mask p r ⦃ z =>
      let P := p.rounds.val.map elem
      let y := (List.range n).foldl (level M P ρ) (elem p.nu - elem cl.linear, X, Y)
      if ρ n = 1 then z = .Err .Proof else ∃ a, z = .Ok a ∧ AllLow a.val ∧ a.val.map elem =
        [M (2 * n + 2) + ρ n * (y.2.1[0]! - M (2 * n + 2)), M (2 * n + 3) + ρ n * (y.2.2[0]! - M (2 * n + 3)),
          quad (M (2 * n) + P[2 * n]!) y.1 (M (2 * n + 1) + P[2 * n + 1]!) (ρ n)] ⦄ := by
  have big := usize_big
  have ml : mask.val.length = 2 * n + 4 := by simpa using congrArg List.length em
  have rl : r.val.length = n + 1 := by simpa using congrArg List.length er
  have lv : AllLow p.rounds.val := gp.2.2
  unfold engine.bare_ends
  step as ⟨c, ec⟩
  have ec' : c.val = n := by simp [ec, rl]
  step as ⟨f, ef⟩
  step with fq_eq_spec f _ (lr.at _ ef) elem_one.2 as ⟨b, eb⟩
  rw [mask_at er _ ef, ec', elem_one.1] at eb
  split
  · rename_i h
    exact (spec_ok _).2 (by rw [if_pos (eb.1 h)])
  rename_i h
  step with fq_sub_spec p.nu cl.linear gp.1 ll as ⟨s, ls, es⟩
  step with bare_ends_loop_spec c cl mask r p.rounds s ec' hn hp hX lm em lr er lv nv ls as ⟨d, t, hd, lX, lt, et⟩
  rw [es] at hd lX et
  obtain ⟨dx, dy, ex, ey, exy⟩ := hd
  have : d.x.val.length = 1 := by rw [← lX, ← ex]; simp
  have : d.y.val.length = 1 := by rw [← lX, exy, ← ey]; simp
  step as ⟨i1, e1⟩
  step as ⟨f1, ef1⟩
  step as ⟨i2, e2⟩
  step as ⟨f2, ef2⟩
  step with fq_add_spec f1 f2 (lm.at _ ef1) (lv.at _ ef2) as ⟨a0, la0, ea0⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨f3, ef3⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨f4, ef4⟩
  step with fq_add_spec f3 f4 (lm.at _ ef3) (lv.at _ ef4) as ⟨a2, la2, ea2⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨f5, ef5⟩
  step as ⟨f6, ef6⟩
  step as ⟨f7, ef7⟩
  step with line_spec f5 f6 f7 (lm.at _ ef5) (dx.at _ ef6) (lr.at _ ef7) as ⟨f8, lf8, ef8⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  step as ⟨f9, ef9⟩
  step as ⟨f10, ef10⟩
  step as ⟨f11, ef11⟩
  step with line_spec f9 f10 f11 (lm.at _ ef9) (dy.at _ ef10) (lr.at _ ef11) as ⟨g, lg, eg⟩
  step as ⟨f12, ef12⟩
  step with quad_spec a0 t a2 f12 la0 lt la2 (lr.at _ ef12) as ⟨f13, lf13, ef13⟩
  rw [if_neg fun x => h (eb.2 x)]
  refine ⟨_, rfl, by simp [AllLow, lf8, lg, lf13], ?_⟩
  rw [show (Array.make 3#usize [f8, g, f13] : Std.Array extension.Fq16 3#usize).val = [f8, g, f13] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [ef8, eg, ef13, ea0, ea2, et, mask_at em _ ef5, mask_at em _ ef9, mask_at em _ ef1, mask_at em _ ef3, mask_at er _ ef7,
    mask_at er _ ef11, mask_at er _ ef12, elem_at _ ef6, elem_at _ ef10, elem_at _ ef2, elem_at _ ef4, ex, ey,
    e8, e7, e10, e9, e1, e2, e4, e3, e6, e5, ec']

end Refine.StatelessKeygen
