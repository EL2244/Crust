import Refine.PingoHelped.Proof.Record.Places
import Refine.PingoHelped.Statement.Rounds
import Refine.Pingo.Proof.Store.Record
/-! # The public key and the fraction -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (run_bind run_need run_orElse run_done run_take run_pure run_map Reading branch_ok branch_err residual_err)
open Refine.Pingo.Sto

theorem split_loop (j : Usize) (hj : j.val < 6) (hi : Mldsa.Poly) (lo : Std.Array I32 256#usize) (a b : alloc.vec.Vec (Std.Array I64 256#usize))
    (la : a.val.length = 6) (lb : b.val.length = 6) : key.public_loop0_loop0 ⟨0#usize, 256#usize⟩ a b j hi lo ⦃ u w =>
      u.val.length = 6 ∧ w.val.length = 6 ∧ ∀ l, ∀ i < 256,
        (cell u.val l i).val = (if l = j.val then ((hi.val[i]!).val : ℤ) else (cell a.val l i).val) ∧
        (cell w.val l i).val = if l = j.val then (lo.val[i]!).val else (cell b.val l i).val ⦄ := by
  unfold key.public_loop0_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec (Std.Array I64 256#usize) × alloc.vec.Vec (Std.Array I64 256#usize)) => s.1.val.length = 6 ∧
    s.2.val.length = 6 ∧ ∀ l i, (cell s.1.val l i).val = (if l = j.val ∧ i < k then ((hi.val[i]!).val : ℤ) else (cell a.val l i).val) ∧
      (cell s.2.val l i).val = if l = j.val ∧ i < k then (lo.val[i]!).val else (cell b.val l i).val) _ _ _ _ (by simp) ⟨la, lb, by simp⟩ ?_ ?_
  · rintro i it it' ⟨u, w⟩ hi' e ⟨h1, h2, h3⟩
    have hi'' : i.val < 256 := hi'
    dsimp only at h1 h2 h3
    simp only [key.public_loop0_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_mut_slice_index]
    step with aget hi i hi' as ⟨x, ex⟩
    step with umut u j (by omega) as ⟨p, back, ep, eb⟩
    step as ⟨p', ep'⟩
    step with aget lo i hi' as ⟨y, ey⟩
    step with umut w j (by omega) as ⟨q, back', eq, eb'⟩
    step as ⟨q', eq'⟩
    refine ⟨_, rfl, by simpa [eb] using h1, by simpa [eb'] using h2, fun l m => ?_⟩
    dsimp only
    rw [eb, eb', ep', eq', ep, eq, cell_set _ _ _ (by omega) hi'', cell_set _ _ _ (by omega) hi'']
    split
    · rename_i c
      obtain ⟨rfl, rfl⟩ := c
      rw [if_pos ⟨rfl, by omega⟩, if_pos ⟨rfl, by omega⟩, ← ex, ← ey]
      exact ⟨hcast32 x, by scalar_tac⟩
    · rw [(h3 l m).1, (h3 l m).2]
      exact ⟨if_congr (by omega) rfl rfl, if_congr (by omega) rfl rfl⟩
  · rintro it it' ⟨u, w⟩ e ⟨h1, h2, h3⟩
    simp only [key.public_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun l i hi' => ?_⟩
    have : i < (256#usize).val := hi'
    simpa only [this, and_true] using h3 l i

theorem public_spec (rho) (t : Slice Mldsa.Poly) (x : Record) (hr : bytes rho.val = x.rho) (ht : Grid t.val 6 (x.t[·]!)) (hq : ∀ c < 1536, x.t[c]! < Common.q) :
    key.public rho t ⦃ p => p.format = pingo.params.FORMAT ∧ Mldsa.IsMatrix p.a (matrix x.rho) ∧ bytes p.pk.val = x.pk ∧ bytes p.tr.val = Fips204.real.h x.pk 64 ∧
      (p.t0.val.flatMap (ints ·.val) = (List.range 1536).map fun c => (x.high c).2) ∧ p.t0.length = 6 ∧ (∀ v ∈ p.t0.val, ∀ y ∈ v.val, |y.val| ≤ 2 ^ 12) ∧
      bytes p.rho.val = x.rho ∧ (p.t1.val.flatMap (nats ·.val)).map Nat.cast = (List.range 1536).map fun c => (x.high c).1 ⦄ := by
  unfold key.public
  simp only [Refine.Pingo.Dr.K_eq, bind_tc_ok]
  step with grid_spec (inst := core.clone.CloneI64) (fun _ => rfl) 0#i64 6#usize as ⟨a, la, _⟩
  step with grid_spec (inst := core.clone.CloneI64) (fun _ => rfl) 0#i64 6#usize as ⟨b, lb, _⟩
  have loop : key.public_loop0 ⟨0#usize, 6#usize⟩ t a b ⦃ a b => a.val.length = 6 ∧ b.val.length = 6 ∧ ∀ j < 6, ∀ i < 256,
      ((cell a.val j i).val, (cell b.val j i).val) = x.high (256 * j + i) ∧ 0 ≤ (cell a.val j i).val ∧ (cell a.val j i).val < 2 ^ 10 ∧ |(cell b.val j i).val| ≤ 2 ^ 12 ⦄ := by
    unfold key.public_loop0
    refine index_loop _ (fun k (s : alloc.vec.Vec (Std.Array I64 256#usize) × alloc.vec.Vec (Std.Array I64 256#usize)) => s.1.val.length = 6 ∧ s.2.val.length = 6 ∧ ∀ j < k, ∀ i < 256,
      ((cell s.1.val j i).val, (cell s.2.val j i).val) = x.high (256 * j + i) ∧ 0 ≤ (cell s.1.val j i).val ∧ (cell s.1.val j i).val < 2 ^ 10 ∧ |(cell s.2.val j i).val| ≤ 2 ^ 12)
      _ _ _ _ (by simp) ⟨la, lb, nofun⟩ ?_ ?_
    · rintro j it it' ⟨a, b⟩ hj e ⟨h1, h2, h3⟩
      have hj' : j.val < 6 := hj
      dsimp only at h1 h2 h3
      simp only [key.public_loop0.body, e, bind_tc_ok]
      step with sget t j (by rw [ht.1]; exact hj') as ⟨p, ep⟩
      step with Mldsa.power2rounds_spec p (ep ▸ (ht.red hq).2 j.val hj') as ⟨hi, lo, g1, g2, g3, g4⟩
      step with split_loop j hj' hi lo a b h1 h2 as ⟨u, w, l1, l2, hs⟩
      refine ⟨_, rfl, l1, l2, fun l hl i hi' => ?_⟩
      obtain ⟨s1, s2⟩ := hs l i hi'
      dsimp only
      rw [s1, s2]
      split
      · subst l
        have a1 := congrArg (·[i]) g2
        have a2 := congrArg (·[i]) g4
        simp only [Mldsa.ri, Mldsa.si, Mldsa.rq, Vector.getElem_ofFn, Vector.getElem_map] at a1 a2
        have b1 := g1 i hi'
        have : ((Mldsa.si lo)[i]).natAbs ≤ 4096 := (Mldsa.norm1_le ..).1 g3 ⟨i, hi'⟩
        simp only [Mldsa.si, Vector.getElem_ofFn] at this
        rw [Record.high, ← ht.at hj' hi', cell, ← ep]
        exact ⟨Prod.ext a1 a2, by omega, by omega, by rw [abs_le]; omega⟩
      · exact h3 l (by omega) i hi'
    · rintro it it' ⟨a, b⟩ e h
      simp only [key.public_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with loop as ⟨a, b, l1, l2, h⟩
  have F : pingo.params.FORMAT = .MlDsa65 := by simp [pingo.params.FORMAT]
  rw [F]
  have mem {v : alloc.vec.Vec (Std.Array I64 256#usize)} (l : v.val.length = 6) {p} (hp : p ∈ v.val) {y} (hy : y ∈ p.val) : ∃ j < 6, ∃ i < 256, y = cell v.val j i := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact ⟨j, by omega, i, by simpa using hi, by rw [cell, getElem!_pos v.val j, getElem!_pos]⟩
  have small : ∀ p ∈ a.deref.val, ∀ v ∈ Glaze.ip p, 0 ≤ v ∧ v < 2 ^ 10 := fun p hp v hv => by
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
    obtain ⟨j, hj, i', hi', e⟩ := mem l1 (by simpa [deref_val] using hp) (List.getElem_mem (l := p.val) (n := i) (by simpa using hi))
    simp only [Glaze.ip, Vector.getElem_ofFn]
    rw [getElem!_pos _ i (by simpa using hi), e]; exact ⟨(h j hj i' hi').2.1, (h j hj i' hi').2.2.1⟩
  have k6 : (Mldsa.par (Glaze.setOf .MlDsa65)).k ≤ a.deref.length := by simp [deref_val, l1]; decide
  obtain ⟨p, ep, p1, p2, p3, -, p5⟩ := spec_imp_exists (Glaze.publics .MlDsa65 rho a.deref b.deref k6 small)
  have more := Glaze.Steer.publics_more .MlDsa65 rho a.deref b.deref k6 small
  rw [ep, spec_ok] at more ⊢
  obtain ⟨m1, m2, m3⟩ := more
  obtain ⟨g⟩ : Nonempty glaze.session.Group := inferInstance
  have pub := p5 { g with «public» := p, row := { g.row with format := .MlDsa65 }, centre := none } rfl rfl nofun
  rw [deref_val] at p2 p3
  have pk : bytes p.pk.val = x.pk := by
    refine p3.trans ?_
    rw [hr, Record.pk]
    refine congrArg (Fips204.pkEncode Fips204.ml65 x.rho) (congrArg Vector.ofFn (funext fun j => congrArg Vector.ofFn (funext fun i => ?_)))
    exact congrArg Prod.fst (h j j.2 i i.2).1
  refine ⟨p1, hr ▸ pub.matrix, pk, pk ▸ pub.tr, ?_, by simpa [p2] using l2, fun v hv y hy => ?_, m1 ▸ hr, ?_⟩
  · rw [p2]
    have ll (v : Std.Array I64 256#usize) : (ints v.val).length = 256 := by simp [ints]
    refine List.ext_getElem? fun c => ?_
    by_cases hc : c < 1536
    · have := flat_at b.val (ints ·.val) 256 ll (c / 256) (c % 256) (by omega) (by omega)
      rw [show c / 256 * 256 + c % 256 = c by omega] at this
      rw [this, List.getElem?_map, List.getElem?_range hc, ints, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
      have := congrArg Prod.snd (h (c / 256) (by omega) (c % 256) (by omega)).1
      dsimp only [cell] at this
      rw [show 256 * (c / 256) + c % 256 = c by omega, getElem!_pos b.val (c / 256) (by omega), getElem!_pos _ (c % 256) (by simp; omega)] at this
      exact congrArg some this
    · rw [List.getElem?_eq_none (by rw [flat_len _ _ 256 ll, l2]; omega), List.getElem?_eq_none (by simp; omega)]
  · obtain ⟨j, hj, i, hi, rfl⟩ := mem l2 (p2 ▸ hv) hy
    exact (h j hj i hi).2.2.2
  · have ll (v : Mldsa.Poly) : (nats v.val).length = 256 := by simp [nats]
    have m2 : p.t1.val.length = 6 := m2
    refine List.ext_getElem? fun c => ?_
    by_cases hc : c < 1536
    · have := flat_at p.t1.val (nats ·.val) 256 ll (c / 256) (c % 256) (by omega) (by omega)
      rw [show c / 256 * 256 + c % 256 = c by omega] at this
      rw [List.getElem?_map, this, List.getElem?_map, List.getElem?_range hc, nats, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
      have m3 : Mldsa.vi p.t1.val 6 = .ofFn fun r : Fin 6 => Glaze.ip a.deref.val[r.val]! := m3
      have e := congrArg (fun v : Vector Fips204.R 6 => (v[c / 256]'(by omega))[c % 256]'(by omega)) m3
      dsimp only [Mldsa.vi, Mldsa.ri, Glaze.ip] at e
      rw [Vector.getElem_ofFn, Vector.getElem_ofFn, Vector.getElem_ofFn, Vector.getElem_ofFn, deref_val] at e
      have := congrArg Prod.fst (h (c / 256) (by omega) (c % 256) (by omega)).1
      dsimp only [cell] at this
      rw [show 256 * (c / 256) + c % 256 = c by omega, ← e, getElem!_pos p.t1.val (c / 256) (by omega), getElem!_pos _ (c % 256) (by simp; omega)] at this
      exact congrArg some this
    · rw [List.getElem?_eq_none (by rw [List.length_map, flat_len _ _ 256 ll, m2]; omega), List.getElem?_eq_none (by simp; omega)]

theorem fraction_len_spec {p x} (h : IsPlan p x) : key.fraction_len p.row ⦃ n => n.val = x.steps * 10 / 8 ⦄ ∧
    key.fraction_count p.row ⦃ n => n.val = x.steps ⦄ ∧ key.record_len p.row ⦃ n => n.val = x.record ⦄ := by
  have s := h.fields.2.2.2.2
  have a : key.fraction_len p.row ⦃ n => n.val = x.steps * 10 / 8 ⦄ := by
    unfold key.fraction_len Plan.steps; rw [s, fraction_eq]; split <;> exact (spec_ok _).2 rfl
  refine ⟨a, by unfold key.fraction_count Plan.steps; rw [s, size_eq]; split <;> exact (spec_ok _).2 rfl, ?_⟩
  have : x.steps ≤ 2816 := by unfold Plan.steps; split <;> omega
  unfold key.record_len Plan.record Plan.part
  generalize x.steps = z at a this ⊢
  simp only [image_eq, bind_tc_ok]
  step with a as ⟨n, hn⟩
  have big := @usize_big
  have : n.val ≤ 3520 := by omega
  step as ⟨m, hm⟩
  refine spec_mono (Usize.add_spec (x := m) (y := 4416#usize) (by scalar_tac)) fun k hk => ?_
  rw [hk, hm, hn]; exact Nat.add_assoc ..

/-- A packed fraction modulo q. -/
theorem fraction_spec (hw : Words64) {p x} (h : IsPlan p x) (b : Slice U8) : key.fraction p.row b ⦃ r =>
    Res (fun v s => v.length = 11 ∧ AllRed v.val 11 ∧ ∀ c < 2816, (((v.val[c / 256]!).val[c % 256]!).val : Fq) = (s[c]! : ℕ) * (1024 : Fq)⁻¹) r
      (Refine.Pingo.formed (getBits (.replicate x.steps 10) (bytes b.val))) ⦄ := by
  have : x.steps ≤ 2816 := by unfold Plan.steps; split <;> omega
  have G : pingo.ramp.GRID = 10#u32 := by simp [pingo.ramp.GRID]
  unfold key.fraction
  simp only [Refine.Pingo.Dr.L_eq, Refine.Pingo.Dr.K_eq, Refine.Pingo.Dr.eleven, bind_tc_ok, G]
  step with grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 11#usize as ⟨o, lo, zo⟩
  step as ⟨u, eu, _⟩
  have vu : u.val = 1024 := by rw [eu]; simp [U32.size, U32.numBits]
  step with inverse_spec u (by rw [vu]; decide) (by omega) as ⟨w, w1, w2⟩
  step with (fraction_len_spec h).2.1 as ⟨n, en⟩
  step with Refine.Pingo.unpack_spec hw 10#u32 (by decide) b n (by omega) as ⟨r, hr⟩
  rw [en] at hr
  rcases g : getBits (.replicate x.steps 10) (bytes b.val) with _ | s <;> rw [g] at hr <;>
    rcases r with v | e <;> first | exact hr.elim | skip
  · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 hr
  have hv : nats v.val = s := hr
  obtain ⟨-, l, sm⟩ := Refine.Pingo.getBits_some g
  rw [List.length_replicate] at l sm
  have lv : v.val.length = x.steps := by rw [← l, ← hv]; simp [nats]
  have at' (c : ℕ) (hc : c < x.steps) : (v.val[c]!).val = s[c]! ∧ s[c]! < 1024 := ⟨by
    rw [← hv, nats, getElem!_pos v.val c (by omega), getElem!_pos _ c (by simp; omega), List.getElem_map], by
    have := sm c hc; rwa [getElem!_pos (List.replicate x.steps 10) c (by simpa using hc), List.getElem_replicate] at this⟩
  have lp : key.fraction_loop ⟨0#usize, v.len⟩ o w v ⦃ z => z.val.length = 11 ∧ ∀ c < 2816, (cell z.val (c / 256) (c % 256)).val < Common.q ∧
      ((cell z.val (c / 256) (c % 256)).val : Fq) = (s[c]! : ℕ) * (1024 : Fq)⁻¹ ⦄ := by
    unfold key.fraction_loop
    refine index_loop _ (fun k (z : alloc.vec.Vec Mldsa.Poly) => z.val.length = 11 ∧ ∀ c < 2816, (cell z.val (c / 256) (c % 256)).val < Common.q ∧
      ((cell z.val (c / 256) (c % 256)).val : Fq) = if c < k then (s[c]! : ℕ) * (1024 : Fq)⁻¹ else 0) _ _ _ _ (by simp)
      ⟨lo, fun c hc => by rw [zo _ (by omega) _ (by omega)]; exact ⟨by decide, Nat.cast_zero.trans (if_neg (Nat.not_lt_zero c)).symm⟩⟩ ?_ ?_
    · rintro c it it' z hc e ⟨h1, h2⟩
      have hc' : c.val < x.steps := by simpa [lv] using hc
      simp only [key.fraction_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      step with uget v c (by omega) as ⟨y, ey⟩
      have ⟨y1, y2⟩ := at' _ hc'
      rw [← ey] at y1
      step with Mldsa.mul_spec y w ((y1 ▸ y2).trans (by decide)) w1 as ⟨t, t1, t2⟩
      step as ⟨j, ej⟩
      step with umut z j (by omega) as ⟨a, back, ea, eb⟩
      step as ⟨i, ei⟩
      step as ⟨a', ea'⟩
      refine ⟨_, rfl, by rw [eb]; simpa using h1, fun m hm => ?_⟩
      rw [eb, ea', ea, cell_set _ _ _ (by omega) (by omega)]
      by_cases d : m = c.val
      · subst d
        rw [if_pos ⟨ej.symm, ei.symm⟩, if_pos (Nat.lt_succ_self _), t2, w2, vu, y1]; exact ⟨t1, rfl⟩
      · rw [if_neg (by omega)]; exact ⟨(h2 m hm).1, (h2 m hm).2.trans (if_congr (by omega) rfl rfl)⟩
    · rintro it it' z e ⟨h1, h2⟩
      simp only [key.fraction_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, h1, fun c hc => ⟨(h2 c hc).1, (h2 c hc).2.trans ?_⟩⟩
      split
      · rfl
      · rename_i d
        rw [getElem!_neg s c (by simpa [lv, l] using d)]
        rw [show (default : ℕ) = 0 from rfl, Nat.cast_zero, zero_mul]
  simp only [branch_ok, bind_tc_ok]
  step with lp as ⟨z, z1, z2⟩
  refine ⟨z1, ⟨z1.ge, fun j hj i hi => ?_⟩, fun c hc => (z2 c hc).2⟩
  have := (z2 (256 * j + i) (by omega)).1
  rwa [show (256 * j + i) / 256 = j by omega, show (256 * j + i) % 256 = i by omega] at this

end Refine.PingoHelped
