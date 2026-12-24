import Refine.Serac.Proof.Keygen.Turns
/-! # Runs, tags and trees -/
noncomputable section
namespace Refine.Serac.Proof.Scripts.OnKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Script item lists weight Gate.xor Gate.and Gate.flip Gate.keep Gate.add Gate.addFrom)
open Refine.NunatakCores.Proof (bind_ok run_bind run_pure run_map run_bind_ok item_ok vec_val add_runs)
open Refine.NunatakCores.Proof.Lay
open Refine.NunatakCores.Proof.Sim (single_vec)
open seed_engine.program (Plan Program Wire Public Form Family)
open Refine.SeedEngine.Batch (Ring)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open Refine.NunatakCores (word32 Serves)
open Refine.Serac.Keygen
open serac.keygen (program.Turns)
variable {p : profile.Profile} {c c' : Program × ℕ} (W : Words64) (hp : Row p) (hc : c.2 ≤ 900)
theorem fold_of {C α β : Type} {g : α → Script C β} {l : List α} {c d out} (e : l.mapM g c = ok (out, d)) :
    l.foldlM (gather g) [] c = ok (out, d) := by rw [mapM_fold, run_map, e]; simp
theorem runs_length (n : ℕ) : (runs p n).length = N p := by simp [runs]
theorem runs_get {n k : ℕ} (h : k < (runs p n).length) : (runs p n)[k] = (k + 1) * n / N p - k * n / N p := by simp [runs]
theorem tags_runs (n : Usize) (hn : n.val ≤ 25) {out} (e : (List.range n.val).mapM (m := Calls) (fun v => do
      pure (← source (.Known (word v) 0#u32) .F 256, ← source (.Known (word v) 0#u32) .K 24)) c = ok (out, c')) :
    program.Turns.tags (tr p c) n ⦃ r d => r.val = out ∧ d = tr p c' ∧ c'.2 = c.2 ⦄ := by
  unfold program.Turns.tags program.Turns.tags_loop
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ v, s = (tr p d, v) ∧ v.val = pre ∧ d.2 = c.2) (by simp) ⟨_, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk d y d' hi n ⟨v, rfl, rfl, hd⟩ u
    have hi : i.val = v.val.length := by simpa using hi
    simp only [List.length_range] at hk
    simp only [List.getElem_range, ← hi, word_of_val] at u
    replace u := run_bind_ok u
    obtain ⟨a, d1, u1, u⟩ := u
    replace u := run_bind_ok u
    obtain ⟨b, d2, u2, u⟩ := u
    obtain ⟨rfl, rfl⟩ := pure_ok u
    obtain ⟨e1, k1⟩ := source_eq (p := p) nunatak_cores.key.SLOTS (by simp [nunatak_cores.key.SLOTS]) u1
    obtain ⟨e2, k2⟩ := source_eq (p := p) key.WORDS (by simp [key.WORDS]) u2
    have e2 : Program.source d1.1 _ _ _ = _ := e2
    simp only [program.Turns.tags_loop.body, n, bind_tc_ok, unc, e1, e2, tr_with (k2.trans k1)]
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, _, rfl, hv', by omega⟩
  · rintro it it' _ n ⟨v, rfl, rfl, h⟩
    simp [program.Turns.tags_loop.body, n, h]
include W hp hc
theorem trits_runs (ring) (count : Usize) (hn : count.val ≤ 3500) {out} (e : trits p ring count.val c = ok (out, c')) :
    program.Turns.trits (tr p c) ring count ⦃ r d => r.val = out ∧ d = tr p c' ∧ c'.2 ≤ c.2 + 50 ∧ out.length = N p ⦄ := by
  have z := hp.fields
  have nn : N p = p.cores.n.val := rfl
  obtain ⟨kept, c1, e1, e2⟩ := run_bind_ok e
  have lk : kept.length = N p := by rw [mapM_length e1, runs_length]
  unfold program.Turns.trits
  have : program.Turns.trits_loop0 ⟨0#usize, (tr p c).n⟩ (tr p c) ring count (alloc.vec.Vec.new _) ⦃ z =>
      z.1 = tr p c1 ∧ z.2.val = kept ∧ c1.2 = c.2 + kept.length ⦄ := by
    unfold program.Turns.trits_loop0
    refine sim_mapM stepsSize _ _ _ _ _ e1 (fun pre d s => ∃ v, s = (tr p d, v) ∧ v.val = pre ∧ d.2 = c.2 + pre.length) (by simp [runs_length, tr])
      ⟨_, rfl, rfl, rfl⟩ ?_ ?_
    · rintro i it it' _ _ hk d y d' hi n ⟨v, rfl, rfl, hd⟩ u
      have hi : i.val = v.val.length := by simpa using hi
      rw [runs_get, ← hi] at u
      rw [runs_length] at hk
      replace u := run_bind_ok u
      obtain ⟨a, d1, u1, u⟩ := u
      replace u := run_bind_ok u
      obtain ⟨b, d2, u2, u⟩ := u
      obtain ⟨rfl, rfl⟩ := pure_ok u
      simp only [program.Turns.trits_loop0.body, n, bind_tc_ok, unc, seed_engine.roots.SPARES]
      step as ⟨all, ha⟩
      step with run_spec W hp all i (by omega) (by omega) as ⟨k, hk'⟩
      obtain ⟨g1, k1⟩ := source_eq (p := p) k (by rw [hk', ha]) u1
      obtain ⟨g2, k2⟩ := keep_eq W hp (c := d1) (by omega) 0#usize rfl u2
      simp only [g1, product_eq', tr_with k1, g2, bind_tc_ok, unc]
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, _, rfl, hv', by simp; omega⟩
    · rintro it it' _ n ⟨v, rfl, rfl, h⟩
      simp only [program.Turns.trits_loop0.body, n, bind_tc_ok, unc, spec_ok]
      exact ⟨_, rfl, rfl, rfl, h⟩
  refine spec_bind this ?_
  rintro ⟨_, kv⟩ ⟨rfl, rfl, h1⟩
  dsimp only at e2 lk h1
  simp only [unc]
  unfold program.Turns.trits_loop1
  refine sim_mapM stepsSize _ _ _ _ _ e2 (fun pre d s => ∃ v, s = (tr p d, v) ∧ v.val = pre ∧ d.2 = c1.2 + pre.length) (by simp [lk, tr])
    ⟨_, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk d y d' hi n ⟨v, rfl, rfl, hd⟩ u
    have hi : i.val = v.val.length := by simpa using hi
    obtain ⟨⟨a, b⟩, ef⟩ : ∃ z, kv.val[v.val.length] = z := ⟨_, rfl⟩
    have g := (vec_at (v := kv) (i := i) (x := (a, b)) (by rw [hi, List.getElem?_eq_getElem hk, ef])).1
    rw [ef] at u
    replace u := run_bind_ok u
    obtain ⟨o, d1, u1, u⟩ := u
    obtain ⟨rfl, rfl⟩ := pure_ok u
    obtain ⟨g2, k2⟩ := open_eq W hp (c := d) (by omega) 0#usize rfl u1
    simp only [program.Turns.trits_loop1.body, n, bind_tc_ok, unc, g, product_eq', g2]
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, _, rfl, hv', by simp; omega⟩
  · rintro it it' _ n ⟨v, rfl, rfl, h⟩
    have := mapM_length e2
    simp only [program.Turns.trits_loop1.body, n, bind_tc_ok, unc, spec_ok]
    exact ⟨_, rfl, rfl, rfl, by omega, by omega⟩
theorem runs_runs (ring) (count ready : Usize) {n r} (hn : count.val = n) (hr : ready.val = r) (h : n ≤ 3500) {out}
    (e : (runs p n).mapM (shows p ring · r) c = ok (out, c')) :
    program.Turns.runs (tr p c) ring count ready ⦃ x d => x.val = out ∧ d = tr p c' ∧ c'.2 ≤ c.2 + 25 ∧ out.length = N p ⦄ := by
  have z := hp.fields
  have nn : N p = p.cores.n.val := rfl
  unfold program.Turns.runs program.Turns.runs_loop
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ v, s = (tr p d, v) ∧ v.val = pre ∧ d.2 = c.2 + pre.length) (by simp [runs_length, tr])
    ⟨_, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk d y d' hi nx ⟨v, rfl, rfl, hd⟩ u
    have hi : i.val = v.val.length := by simpa using hi
    rw [runs_get, ← hi] at u
    rw [runs_length] at hk
    simp only [program.Turns.runs_loop.body, nx, bind_tc_ok, unc]
    step with run_spec W hp count i (by omega) (by omega) as ⟨k, hk'⟩
    obtain ⟨g, k1⟩ := shows_eq W hp (c := d) (by omega) k ready (by rw [hk', hn]) hr u
    simp only [g, bind_tc_ok, unc]
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, _, rfl, hv', by simp; omega⟩
  · rintro it it' _ nx ⟨v, rfl, rfl, h⟩
    have := mapM_length e
    rw [runs_length] at this
    simp only [program.Turns.runs_loop.body, nx, bind_tc_ok, unc, spec_ok]
    exact ⟨_, rfl, rfl, rfl, by omega, this⟩
theorem sigmas_runs (tags : Slice (Wire × Wire)) (ht : tags.val.length ≤ 25) {factor d σ}
    (e1 : (if tags.val = [] then pure none else some <$> given .F 256 2 : Calls _) c = ok (factor, d))
    (e2 : factor.toList.mapM (fun x => tags.val.mapM fun v => keep p (product v.1 x) 14) d = ok (σ, c')) :
    program.Turns.sigmas (tr p c) tags ⦃ x t => x.1 = factor ∧ x.2.val = σ.flatten ∧ t = tr p c' ∧ c'.2 ≤ c.2 + 25 ∧
      σ.flatten.length = tags.val.length ⦄ := by
  unfold program.Turns.sigmas
  step as ⟨b, hb⟩
  split
  · have h : tags.val = [] := by simp_all
    rw [if_pos h] at e1
    obtain ⟨rfl, rfl⟩ := pure_ok e1
    obtain ⟨rfl, rfl⟩ := pure_ok (show (pure [] : Calls _) _ = _ from e2)
    simp [h]
  have h : tags.val ≠ [] := by simp_all
  rw [if_neg h] at e1
  replace e1 := map_ok e1
  obtain ⟨x, e1, rfl⟩ := e1
  replace e2 := mapM_cons_ok e2
  obtain ⟨out, d', _, e2, e3, rfl⟩ := e2
  obtain ⟨rfl, rfl⟩ := pure_ok (show (pure [] : Calls _) _ = _ from e3)
  obtain ⟨g, k⟩ := given_eq (p := p) nunatak_cores.key.SLOTS keygen.program.after.CUBES (by simp [nunatak_cores.key.SLOTS])
    (by simp [keygen.program.after.CUBES]) e1
  simp only [g, bind_tc_ok, unc, tr_with k]
  have : program.Turns.sigmas_loop ⟨0#usize, tags.len⟩ (tr p d) tags (alloc.vec.Vec.new _) x ⦃ z =>
      z.1 = tr p d' ∧ z.2.val = out ∧ d'.2 = d.2 + out.length ⦄ := by
    unfold program.Turns.sigmas_loop
    refine sim_mapM stepsSize _ _ _ _ _ e2 (fun pre a s => ∃ v, s = (tr p a, v) ∧ v.val = pre ∧ a.2 = d.2 + pre.length) (by simp)
      ⟨_, rfl, rfl, rfl⟩ ?_ ?_
    · rintro i it it' _ _ hk a y a' hi n ⟨v, rfl, rfl, ha⟩ u
      have hi : i.val = v.val.length := by simpa using hi
      obtain ⟨⟨t1, t2⟩, ef⟩ : ∃ z, tags.val[v.val.length] = z := ⟨_, rfl⟩
      have g := slice_at (v := tags) (i := i) (x := (t1, t2)) (by rw [hi, List.getElem?_eq_getElem hk, ef])
      rw [ef] at u
      obtain ⟨g2, k2⟩ := keep_eq W hp (c := a) (by omega) 14#usize rfl u
      simp only [program.Turns.sigmas_loop.body, n, bind_tc_ok, unc, g, product_eq', test_eq, g2]
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, _, rfl, hv', by simp; omega⟩
    · rintro it it' _ n ⟨v, rfl, rfl, h⟩
      simp only [program.Turns.sigmas_loop.body, n, bind_tc_ok, unc, spec_ok]
      exact ⟨_, rfl, rfl, rfl, h⟩
  refine spec_bind this ?_
  rintro ⟨_, v⟩ ⟨rfl, rfl, h1⟩
  have := mapM_length e2
  dsimp only at h1 this
  exact .ret ⟨rfl, by simp, rfl, by omega, by simpa using this⟩
/-- The width after k levels. -/
def widthAt (n k : ℕ) : ℕ := (n + 2 ^ k - 1) / 2 ^ k
omit W hp hc in
theorem widths_facts : ∀ n ∈ [9, 49], (widths n).length ≤ 6 ∧ widthAt n 0 = n ∧ widthAt n (widths n).length ≤ 1 ∧ ∀ k < (widths n).length,
    (widths n)[k]? = some (widthAt n k) ∧ 1 < widthAt n k ∧ widthAt n k ≤ 49 ∧ widthAt n (k + 1) = (widthAt n k + 1) / 2 := by decide +kernel
theorem tree_eq (count bits first : Usize) {n b s} (hn : count.val = n) (hb : bits.val = b) (hs : first.val = s) (h : n ≤ 12 ∧ b ∈ [9, 49] ∧ s ≤ 7) {x}
    (e : tree p n b s c = ok (x, c')) : keygen.compare.Tree.new (tr p c) count bits first = ok (x, tr p c') ∧ c'.2 ≤ c.2 + 6 ∧
      x.from.val = s ∧ x.levels.val.length = (widths b).length := by
  replace e := run_bind_ok e
  obtain ⟨levels, d, e1, e⟩ := e
  obtain ⟨rfl, rfl⟩ := pure_ok e
  obtain ⟨f1, f2, f3, f4⟩ := widths_facts b h.2.1
  have mx := NunatakCores.Proof.Sim.max_eq W
  have ll : levels.length = (widths b).length := by simpa using mapM_length e1
  have e' := fold_of e1
  have : keygen.compare.Tree.new_loop (tr p c) count first (alloc.vec.Vec.new _) bits ⦃ z => z.1 = tr p d ∧ z.2.val = levels ∧ d.2 ≤ c.2 + 6 ⦄ := by
    unfold keygen.compare.Tree.new_loop
    refine loop.spec_decr_nat (fun z => z.2.2.val)
      (fun z : program.Turns × alloc.vec.Vec (Array Wire 3#usize × Wire) × Usize => ∃ a, z.1 = tr p a ∧ a.2 = c.2 + z.2.1.val.length ∧ z.2.1.val.length ≤ (widths b).length ∧
      z.2.2.val = widthAt b z.2.1.val.length ∧ ((widths b).zipIdx.drop z.2.1.val.length).foldlM (m := Calls) _ z.2.1.val a = ok (levels, d)) _ _ _ ?_
      ⟨c, rfl, rfl, by simp, by simpa [f2] using hb, e'⟩
    rintro ⟨_, v, w⟩ ⟨a, rfl, ha, hv, hw, u⟩
    dsimp only at ha hv hw u
    simp only [keygen.compare.Tree.new_loop.body]
    rcases Nat.lt_or_ge v.val.length (widths b).length with lt | ge
    · obtain ⟨g1, g2, g3, g4⟩ := f4 _ lt
      rw [if_pos (by scalar_tac)]
      rw [List.drop_eq_getElem_cons (by simpa), List.foldlM_cons, List.getElem_zipIdx, Nat.zero_add, (List.getElem?_eq_some_iff.1 g1).2, ← hw] at u
      replace u := run_bind_ok u
      obtain ⟨_, a5, u0, u⟩ := u
      replace u0 := run_bind_ok u0
      obtain ⟨y, _, u0, u5⟩ := u0
      obtain ⟨rfl, rfl⟩ := pure_ok u5
      replace u0 := run_bind_ok u0
      obtain ⟨l, a1, u1, u0⟩ := u0
      replace u0 := run_bind_ok u0
      obtain ⟨r, a2, u2, u0⟩ := u0
      replace u0 := run_bind_ok u0
      obtain ⟨t, a3, u3, u0⟩ := u0
      replace u0 := run_bind_ok u0
      obtain ⟨k, a4, u4, u0⟩ := u0
      obtain ⟨rfl, rfl⟩ := pure_ok u0
      step as ⟨i, hi⟩
      step as ⟨i1, h1⟩
      have : i.val * i1.val ≤ 24 * 49 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨lanes, hl⟩
      step as ⟨ready, hr⟩
      have el : lanes.val = 2 * n * (w.val / 2) := by rw [hl, hi, h1, hn]
      have er : ready.val = s + v.val.length := by rw [hr, hs]; rfl
      obtain ⟨q1, k1⟩ := givenP_eq (p := p) lanes ready el er u1
      obtain ⟨q2, k2⟩ := givenP_eq (p := p) lanes ready el er u2
      obtain ⟨q3, k3⟩ := givenP_eq (p := p) lanes ready el er u3
      obtain ⟨q4, k4⟩ := keep_eq W hp (c := a3) (by omega) 0#usize rfl u4
      simp only [q1, q2, q3, q4, product_eq', bind_tc_ok, unc]
      step as ⟨v', hv'⟩
      step as ⟨w', hw'⟩
      have lv : v'.val.length = v.val.length + 1 := by simp [hv']
      exact ⟨⟨_, rfl, by omega, by omega, by rw [lv, g4, ← hw, hw']; omega, by rw [lv, hv']; exact u⟩, by omega⟩
    · obtain e : v.val.length = (widths b).length := by omega
      rw [e] at hw
      rw [if_neg (by scalar_tac)]
      rw [e, List.drop_of_length_le (by simp)] at u
      obtain ⟨g, rfl⟩ := pure_ok u
      exact .ret ⟨rfl, by simpa using g, by omega⟩
  obtain ⟨⟨_, v⟩, g, rfl, rfl, k⟩ := spec_imp_exists this
  refine ⟨?_, k, word_val (by omega), by rw [vec_val (by omega), ll]⟩
  simp only [keygen.compare.Tree.new, g, bind_tc_ok, unc, vec_eq' (v := v) rfl, ← word_eq hs]

end Refine.Serac.Proof.Scripts.OnKeys
