import Refine.NunatakCores.Proof.Layout.Runs.Masks
/-! # The lower part of a slot -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable {p : Profile} {r : Roles} {o : items.Order} {s : ℕ} {c c' : circuit.Builder}

theorem lanes_lt (hp : Row p) (ho : Short p o) (side : ℕ) : lanes p o side s < 2 ^ 24 := by
  have := hp.block_eq
  have a := placesIn_le hp side s
  have b : attempts o * (if side = 0 then 1 else p.stages.val) ≤ 64 * 6 := Nat.mul_le_mul ho.1 (by split <;> omega)
  have := Nat.mul_le_mul b a
  unfold lanes; omega
theorem signers_le (r : Roles) : (listed r.signers.val).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
theorem eq_of_spec {α : Type} {m : Result α} {x} (h : m ⦃ y => y = x ⦄) : m = ok x := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists h; exact e
theorem keeps_le (hp : Row p) : keeps p ≤ 28 := by have := hp.digits; unfold keeps; omega

theorem given0_runs {n : Usize} {l : Slot} {old : Array Usize 2#usize} {signers : alloc.vec.Vec Usize} {a b x y : Usize} {second : alloc.vec.Vec Wire} {out}
    (hs : nats signers.val = listed r.signers.val) (hn : n.val ≤ 3 * signers.val.length) (hold : old.val = [a, b]) (hc : l.counts.val = [x, y])
    (hk : a.val * x.val < 2 ^ 32) (hl : l.carried.val = [Batch.Build.vec [], second])
    (e : (List.range n.val).mapM (fun i => given .Bit (a.val * x.val) 0 (2 ^ signer r (i / 3))) c = ok (out, c')) :
    layout.given_loop0 ⟨0#usize, n⟩ c l old signers ⦃ d y => d = c' ∧ y = { l with carried := .make 2#usize [Batch.Build.vec out, second] } ⦄ := by
  have h32 : signers.val.length ≤ 32 := by have := congrArg List.length hs; have := signers_le r; simp [nats] at *; omega
  unfold layout.given_loop0
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => s = (c, { l with carried := .make 2#usize [Batch.Build.vec pre, second] })) (by simp) ?_ ?_ ?_
  · rw [show Array.make 2#usize [Batch.Build.vec [], second] = l.carried from Std.Array.ext _ _ (by simp [hl])]
  · rintro i it it' _ pre hk c w d hi n rfl e
    obtain ⟨q, e1, rfl⟩ := call_ok e
    have hi' : i.val = pre.length := by simpa using hi
    simp only [List.length_range] at hk
    have h3 : i.val / 3 < (listed r.signers.val).length := by rw [← hs]; simp [nats]; omega
    obtain ⟨j, hj, ho⟩ := nats_at hs h3
    have hj32 : j.val < 32 := ho ▸ listed_lt32 (List.getElem_mem h3)
    rw [List.getElem_range, ← hi', signer, getElem!_pos (listed r.signers.val) _ h3, ← ho] at e1
    have hp : (Batch.Build.vec pre).val = pre := vec_val (by omega)
    simp only [layout.given_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair, two_at hold, two_at hc]
    step as ⟨u, back, hu, hb⟩
    step as ⟨k, hk'⟩
    step as ⟨t, ht⟩
    obtain rfl : k = word (a.val * x.val) := word_eq hk'
    rw [← ht] at hj
    have e0 : word 0 = 0#usize := word_of_val 0#usize
    simp only [vec_at hj, shl_one hj32, bind_tc_ok, ← e0, e1, Std.uncurry_apply_pair]
    obtain rfl : u = Batch.Build.vec pre := by simpa using hu
    step as ⟨u', hu'⟩
    rw [hb, ← vec_eq' hu', hp]
    congr 2
  · rintro it it' _ n rfl
    simp [layout.given_loop0.body, n]

theorem given1_runs {n : Usize} {l : Slot} {old : Array Usize 2#usize} {a b x y : Usize} {first : alloc.vec.Vec Wire} {out}
    (hn : n.val ≤ 28) (hold : old.val = [a, b]) (hc : l.counts.val = [x, y]) (hk : b.val * y.val < 2 ^ 32) (hl : l.carried.val = [first, Batch.Build.vec []])
    (e : times n.val (given .Bit (b.val * y.val) 0 0) c = ok (out, c')) :
    layout.given_loop1 ⟨0#usize, n⟩ c l old ⦃ d y => d = c' ∧ y = { l with carried := .make 2#usize [first, Batch.Build.vec out] } ⦄ := by
  unfold layout.given_loop1
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => s = (c, { l with carried := .make 2#usize [first, Batch.Build.vec pre] })) (by simp) ?_ ?_ ?_
  · rw [show Array.make 2#usize [first, Batch.Build.vec []] = l.carried from Std.Array.ext _ _ (by simp [hl])]
  · rintro i it it' _ pre hk c w d hi n rfl e
    obtain ⟨q, e1, rfl⟩ := call_ok e
    simp only [List.length_range] at hk
    have hp : (Batch.Build.vec pre).val = pre := vec_val (by omega)
    simp only [layout.given_loop1.body, n, bind_tc_ok, Std.uncurry_apply_pair, two_at hold, two_at hc]
    step as ⟨u, back, hu, hb⟩
    step as ⟨k, hk'⟩
    obtain rfl : k = word (b.val * y.val) := word_eq hk'
    have e0 : word 0 = 0#usize := word_of_val 0#usize
    have e0' : word32 0 = 0#u32 := set_of_val 0#u32
    simp only [bind_tc_ok, ← e0, ← e0', e1, Std.uncurry_apply_pair]
    obtain rfl : u = Batch.Build.vec pre := by simpa using hu
    step as ⟨u', hu'⟩
    rw [hb, ← vec_eq' hu', hp]
    congr 2
  · rintro it it' _ n rfl
    simp [layout.given_loop1.body, n]

theorem given2_runs {n : Usize} {lanes : Array Usize 2#usize} {signers : alloc.vec.Vec Usize} {a b : Usize} {v : alloc.vec.Vec Wire} {out}
    (hs : nats signers.val = listed r.signers.val) (hn : n.val ≤ 4 * signers.val.length) (hab : lanes.val = [a, b]) (hv : v.val = [])
    (e : (List.range n.val).mapM (fun i => source (own (signer r (i / 4))) .Bit b.val) c = ok (out, c')) :
    layout.given_loop2 ⟨0#usize, n⟩ c v signers lanes ⦃ d y => d = c' ∧ y.val = out ⦄ := by
  have h32 : signers.val.length ≤ 32 := by have := congrArg List.length hs; have := signers_le r; simp [nats] at *; omega
  unfold layout.given_loop2
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre) (by simp) ⟨_, rfl, hv⟩ ?_ ?_
  · rintro i it it' _ _ hk c w d hi n ⟨v, rfl, rfl⟩ e
    obtain ⟨q, e1, rfl⟩ := call_ok e
    have hi' : i.val = v.val.length := by simpa using hi
    simp only [List.length_range] at hk
    have h3 : i.val / 4 < (listed r.signers.val).length := by rw [← hs]; simp [nats]; omega
    obtain ⟨j, hj, ho⟩ := nats_at hs h3
    rw [List.getElem_range, ← hi', signer, getElem!_pos (listed r.signers.val) _ h3, ← ho] at e1
    simp only [own, word_of_val] at e1
    simp only [layout.given_loop2.body, n, bind_tc_ok, Std.uncurry_apply_pair, two_at hab]
    step as ⟨t, ht⟩
    rw [← ht] at hj
    simp only [vec_at hj, bind_tc_ok, e1, Std.uncurry_apply_pair]
    step*
  · rintro it it' _ n ⟨v, rfl, rfl⟩
    simp [layout.given_loop2.body, n]

theorem given_spec (W : Words64) (hp : Row p) (hr : IsRoles p r) (ho : Short p o) {nonces blocks x} {old : Array Usize 2#usize} {count : Usize}
    (hold : nats old.val = [tally o 0 true, tally o 1 true]) (hc : count.val = attempts o) (e : lower p o r s nonces blocks c = ok (x, c')) :
    layout.given c p r (blank p s nonces blocks) old count ⦃ d y => d = c' ∧ y = x ⦄ := by
  obtain ⟨first, c1, e1, e⟩ := run_bind_ok e
  obtain ⟨second, c2, e2, e3⟩ := run_bind_ok e
  obtain ⟨a, b, hab, ha, hb⟩ := nats_two hold
  have p0 := placesIn_le hp 0 s
  have p1 := placesIn_le hp 1 s
  have w0 : (word (placesIn p 0 s)).val = placesIn p 0 s := word_val (by omega)
  have w1 : (word (placesIn p 1 s)).val = placesIn p 1 s := word_val (by omega)
  have t0 := Nat.mul_le_mul (tally_le hp ho 0 true) p0
  have t1 := Nat.mul_le_mul (tally_le hp ho 1 true) p1
  have hT := signers_len hr
  have hf := hp.f_le
  have hd := hp.digits
  have hs := hp.block_eq
  have hk := keeps_le hp
  have l0 := lanes_lt hp ho (s := s) 0
  have l1 := lanes_lt hp ho (s := s) 1
  have M : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
  have := ho.1
  have hcnt : (blank p s nonces blocks).counts.val = [word (placesIn p 0 s), word (placesIn p 1 s)] := by simp [blank]
  unfold layout.given
  step as ⟨signers, hsig⟩
  have hl : signers.val.length = T p := by rw [← hT, ← hsig]; simp [nats]
  have n0 : (if a > 0#usize then do
      let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Exact
      let i2 ← if b then 3#usize * signers.len else ok 0#usize
      ok (p, i2) else ok (p, 0#usize) : Result _) = ok (p, word (if 0 < tally o 0 true ∧ p.form = .Exact then 3 * T p else 0)) := by
    refine eq_of_spec ?_
    rw [formEq_eq, bind_tc_ok, ← ha]
    by_cases h1 : 0 < a.val <;> by_cases h2 : p.form = .Exact <;> simp only [h1, h2, show a > 0#usize ↔ 0 < a.val from Iff.rfl, and_self,
      and_false, false_and, if_true, if_false, decide_true, decide_false, bind_tc_ok, Bool.false_eq_true, spec_ok] <;> try rfl
    have : 3 * signers.len.val ≤ Usize.max := by unfold T at hl; scalar_tac
    step as ⟨k, hk⟩
    rw [word_eq (hk.trans (by simp [hl] : _ = 3 * T p))]
  have n1 : (if b > 0#usize then do
      let i4 ← 4#usize + p.middle
      let i5 ← p.middle / 2#usize
      let i6 ← i4 + i5
      ok (p, i6) else ok (p, 0#usize) : Result _) = ok (p, word (if 0 < tally o 1 true then keeps p else 0)) := by
    refine eq_of_spec ?_
    rw [← hb]
    by_cases h1 : 0 < b.val <;> simp only [h1, show b > 0#usize ↔ 0 < b.val from Iff.rfl, if_true, if_false, spec_ok] <;> try rfl
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    rw [word_eq (show i6.val = keeps p by unfold keeps; omega)]
  simp only [two_at hab, bind_tc_ok, n0, n1, Std.uncurry_apply_pair]
  have v0 : (word (if 0 < tally o 0 true ∧ p.form = .Exact then 3 * T p else 0)).val = if 0 < tally o 0 true ∧ p.form = .Exact then 3 * T p else 0 :=
    word_val (by unfold T; split <;> omega)
  have v1 : (word (if 0 < tally o 1 true then keeps p else 0)).val = if 0 < tally o 1 true then keeps p else 0 := word_val (by split <;> omega)
  rw [← v0, ← ha, ← w0] at e1
  rw [← v1, ← hb, ← w1] at e2
  rw [← ha] at v0 ⊢
  rw [← hb] at v1 ⊢
  step with given0_runs (second := Batch.Build.vec []) hsig (by rw [v0, hl]; split <;> omega) hab hcnt (by rw [ha, w0]; omega) (by simp [blank]) e1
    as ⟨d1, s1, hd1, hs1⟩
  subst hd1 hs1
  step with given1_runs (first := Batch.Build.vec first) (l := { blank p s nonces blocks with carried := .make 2#usize [Batch.Build.vec first, Batch.Build.vec []] })
    (by rw [v1]; split <;> omega) hab hcnt (by rw [hb, w1]; omega) (by simp) e2 as ⟨d2, s2, hd2, hs2⟩
  subst hd2 hs2
  simp only [two_at hcnt, bind_tc_ok, formEq_eq]
  have m0 : attempts o * placesIn p 0 s = lanes p o 0 s := by simp [lanes]
  have m1 : attempts o * p.stages.val * placesIn p 1 s = lanes p o 1 s := by simp [lanes]
  have m2 : attempts o * p.stages.val ≤ 64 * 6 := Nat.mul_le_mul (by omega) (by omega)
  have o5 : count.val * (word (placesIn p 0 s)).val ≤ Usize.max := by rw [hc, w0, m0]; omega
  step as ⟨i5, h5⟩
  have o6 : count.val * p.stages.val ≤ Usize.max := by rw [hc]; omega
  step as ⟨i6, h6⟩
  have o8 : i6.val * (word (placesIn p 1 s)).val ≤ Usize.max := by rw [h6, hc, w1, m1]; omega
  step as ⟨i8, h8⟩
  replace h5 : i5.val = lanes p o 0 s := by rw [h5, hc, w0, m0]
  replace h8 : i8.val = lanes p o 1 s := by rw [h8, h6, hc, w1, m1]
  dsimp only at e3
  rw [← h5, ← h8] at e3
  by_cases he : p.form = .Exact
  · rw [if_pos he] at e3
    obtain ⟨y, c3, e4, e5⟩ := run_bind_ok e3
    obtain ⟨z, e6, rfl⟩ := map_ok e4
    obtain ⟨rfl, rfl⟩ := pure_ok e5
    simp only [he, decide_true, if_true]
    refine spec_bind (masks_runs W hp hr he (lanes := .make 2#usize [i5, i8]) (by omega) (by omega) (by simp) e6) ?_
    rintro ⟨⟨made, dithers⟩, d3⟩ ⟨u1, u2, u3⟩
    obtain rfl : made = z.1 := u1
    exact .ret ⟨u3, by rw [← vec_eq' (show dithers.val = z.2 from u2)]; rfl⟩
  · rw [if_neg he] at e3
    obtain ⟨y, c3, e4, e5⟩ := run_bind_ok e3
    obtain ⟨z, e6, rfl⟩ := map_ok e4
    obtain ⟨rfl, rfl⟩ := pure_ok e5
    simp only [he, decide_false, Bool.false_eq_true, if_false]
    have : 4 * signers.len.val ≤ Usize.max := by unfold T at hl; scalar_tac
    step as ⟨k, hk⟩
    have hk' : k.val = 4 * T p := hk.trans (by simp [hl])
    rw [← hk'] at e6
    step with given2_runs (a := i5) (lanes := .make 2#usize [i5, i8]) (v := (blank p s nonces blocks).dithers) hsig (by omega) (by simp) (by simp [blank]) e6
      as ⟨d3, v, u1, u2⟩
    exact ⟨u1, by rw [← vec_eq' u2]; rfl⟩

theorem masks_shape (hp : Row p) (hr : IsRoles p r) (he : p.form = .Exact) {a b : ℕ} {x} (e : masks p r a b c = ok (x, c')) :
    x.2.length = 4 * T p ∧ (x.1.joint.isSome ↔ 0 < jointBits p a b) ∧ ∀ y ∈ x.1.pieces.val, Sized' y.1 ∧ Sized' y.2 := by
  obtain ⟨w0, w2⟩ := widths_of hp he
  obtain ⟨all, c1, e1, e⟩ := run_bind_ok e
  have hl := (mapM_length e1).trans (signers_len hr)
  have hf := hp.f_le
  have hm : ∀ y ∈ all, y.2.length = 4 ∧ Sized' y.1.1 ∧ Sized' y.1.2 := fun y hy => by
    obtain ⟨j, -, d, d', f⟩ := mapM_mem e1 y hy
    obtain ⟨x1, d1, f1, f⟩ := run_bind_ok f
    obtain ⟨x2, d2, f2, f'⟩ := run_bind_ok f
    obtain ⟨x3, d3, f3, f''⟩ := run_bind_ok f'
    obtain ⟨rfl, -⟩ := pure_ok f''
    exact ⟨times_length f3, piece_sized w0 f1, piece_sized w2 f2⟩
  have a1 : (all.flatMap (·.2)).length = 4 * T p := by
    rw [List.length_flatMap, List.map_congr_left fun y hy => (hm y hy).1]; simp [hl, Nat.mul_comm]
  have a2 : ∀ y ∈ (Batch.Build.vec (all.map (·.1))).val, Sized' y.1 ∧ Sized' y.2 := by
    rw [vec_val (by simp [hl, T]; omega)]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact (hm z hz).2
  dsimp only at e
  split at e
  · rw [pure_bind] at e
    obtain ⟨rfl, -⟩ := pure_ok e
    exact ⟨a1, by simp; omega, a2⟩
  · split at e
    all_goals
      obtain ⟨y, d1, f1, e2⟩ := run_bind_ok e
      obtain ⟨c3, d2, f2, e3⟩ := run_bind_ok e2
      obtain ⟨sq, d3, f3, e4⟩ := run_bind_ok e3
      rw [pure_bind] at e4
      obtain ⟨rfl, -⟩ := pure_ok e4
      exact ⟨a1, by simp; omega, a2⟩

theorem lower_spec (hp : Row p) (hr : IsRoles p r) {nonces blocks x} (e : lower p o r s nonces blocks c = ok (x, c')) :
    Shape p o s x ∧ x.nonces = nonces := by
  obtain ⟨first, c1, e1, e⟩ := run_bind_ok e
  obtain ⟨second, c2, e2, e3⟩ := run_bind_ok e
  have p0 := placesIn_le hp 0 s
  have p1 := placesIn_le hp 1 s
  have w0 : (word (placesIn p 0 s)).val = placesIn p 0 s := word_val (by omega)
  have w1 : (word (placesIn p 1 s)).val = placesIn p 1 s := word_val (by omega)
  have hf := hp.f_le
  dsimp only at e3
  split at e3
  · obtain ⟨y, c3, e4, e5⟩ := run_bind_ok e3
    obtain ⟨z, e6, rfl⟩ := map_ok e4
    obtain ⟨rfl, -⟩ := pure_ok e5
    obtain ⟨a1, a2, a3⟩ := masks_shape hp hr ‹_› e6
    refine ⟨⟨by simp [nats, w0, w1], by simp, ?_, by simp [*], ?_⟩, rfl⟩
    · show (Batch.Build.vec z.2).val.length = _
      rw [vec_val (by unfold T at a1; omega), a1]
    · rintro m ⟨rfl⟩; exact ⟨a2, a3⟩
  · obtain ⟨y, c3, e4, e5⟩ := run_bind_ok e3
    obtain ⟨z, e6, rfl⟩ := map_ok e4
    obtain ⟨rfl, -⟩ := pure_ok e5
    have a1 : z.length = 4 * T p := by simpa using mapM_length e6
    refine ⟨⟨by simp [nats, w0, w1], by simp, ?_, by simp [*], by simp⟩, rfl⟩
    show (Batch.Build.vec z).val.length = _
    rw [vec_val (by unfold T at a1; omega), a1]

end Refine.NunatakCores.Proof.Lay
