import Refine.NunatakCores.Proof.Layout.Runs.Index
/-! # Kept vectors of all attempts -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
open Refine.SeedEngine.Batch.Build (vec)
variable {p : Profile} {o : items.Order} {c c' : circuit.Builder}

/-- A run of lanes in words. -/
def inWords (x : Wire × ℕ × ℕ) : Wire × Usize × Usize := (x.1, word x.2.1, word x.2.2)
/-- The part of one item. -/
def partOf (l : Slot) (side i n : ℕ) : Origin → Build (Wire × ℕ × ℕ)
  | .New x => do pure (← item ((if side = 0 then l.nonces else l.blocks).elim [] (·.kept.val)) i, x.val * n, n)
  | .Carried x _ => do pure (← item (lists l.carried.val)[side]! i, x.val * n, n)
theorem partOf_same {l side i n} (x c b d) (h : partOf l side i n x c = ok (b, d)) : d = c := by
  cases x <;> obtain ⟨w, e, h1, h2⟩ := run_bind_ok h <;> obtain ⟨-, rfl⟩ := pure_ok h2 <;> exact (item_ok h1).2
def Small : Origin → Prop
  | .New y => y.val ≤ 2 ^ 16
  | .Carried y _ => y.val ≤ 2 ^ 16

theorem parts_runs {«from» : Slice (alloc.vec.Vec Origin)} {l : Slot} {side i places k top : Usize} {a : alloc.vec.Vec Origin}
    {v : alloc.vec.Vec (Wire × Usize × Usize)} {out} (hside : side.val < 2) (hk : «from».val[k.val]? = some a) (ha : ∀ x ∈ a.val, Small x)
    (hp : places.val ≤ 1536) (ht : top.val ≤ a.val.length ∧ side.val ≤ top.val) (hv : v.val.length + top.val < 2 ^ 16)
    (e : ((a.val.take top.val).drop side.val).mapM (partOf l side.val i.val places.val) c = ok (out, c')) :
    layout.of_attempts_loop0_loop0 ⟨side, top⟩ «from» l.carried side i (if side.val = 0 then l.nonces else l.blocks) places v k
      ⦃ n w => n = (if side.val = 0 then l.nonces else l.blocks) ∧ w.val = v.val ++ out.map inWords ⦄ := by
  unfold layout.of_attempts_loop0_loop0
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre _ s => ∃ w, s = (if side.val = 0 then l.nonces else l.blocks, w) ∧
    w.val = v.val ++ pre.map inWords) (by simp; omega) ⟨_, rfl, by simp⟩ ?_ ?_
  · rintro j it it' _ pre hj c y d hi n ⟨w, rfl, hw⟩ e
    simp only [List.length_drop, List.length_take] at hj
    have hj' : j.val < a.val.length := by omega
    have hx : ((a.val.take top.val).drop side.val)[pre.length]'(by simpa using hj) = a.val[j.val] := by simp [hi]
    have hl : w.val.length = v.val.length + pre.length := by simp [hw]
    have hs := ha _ (List.getElem_mem hj')
    rw [hx] at e
    simp only [layout.of_attempts_loop0_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair, slice_at hk,
      vec_at (List.getElem?_eq_getElem hj')]
    generalize a.val[j.val] = x at hs e
    cases x with
    | New x =>
      obtain ⟨u, d1, h1, h2⟩ := run_bind_ok e
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      have h3 := (item_ok h1).1
      have := Nat.mul_le_mul (show x.val ≤ 2 ^ 16 from hs) hp
      generalize (if side.val = 0 then l.nonces else l.blocks) = new at h3 ⊢
      cases new with
      | none => simp at h3
      | some new =>
        simp only [vec_at (show new.kept.val[i.val]? = some u from h3), bind_tc_ok]
        step as ⟨t, ht⟩
        step as ⟨w', hw'⟩
        simp [hw', hw, inWords, word_eq ht]
    | Carried x z =>
      obtain ⟨u, d1, h1, h2⟩ := run_bind_ok e
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      have h3 := (item_ok h1).1
      have := Nat.mul_le_mul (show x.val ≤ 2 ^ 16 from hs) hp
      have h2 : side.val < l.carried.val.length := by simpa using hside
      rw [lists, getElem!_pos _ _ (by simpa using h2), List.getElem_map] at h3
      simp only [array_at (List.getElem?_eq_getElem h2), vec_at h3, bind_tc_ok]
      step as ⟨t, ht⟩
      step as ⟨w', hw'⟩
      simp [hw', hw, inWords, word_eq ht]
  · rintro it it' _ n ⟨w, rfl, hw⟩
    simp [layout.of_attempts_loop0_loop0.body, n, hw]

theorem mapM_flatMap {C α β γ : Type} (f : β → Script C γ) (g : α → List β) (l : List α) :
    (l.flatMap g).mapM f = List.flatten <$> l.mapM fun a => (g a).mapM f := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem of_parts_runs {all₀} (hN : Numbered all₀) {«from» : Slice (alloc.vec.Vec Origin)} (hf : lists «from».val = all₀) {l : Slot}
    {side i : Usize} {a b : ℕ} (hc : nats l.counts.val = [a, b]) (hab : a ≤ 1536 ∧ b ≤ 1536) (hside : side.val < 2) {w}
    (e : ofParts all₀ l side.val i.val c = ok (w, c')) : layout.of_attempts c «from» l side i ⦃ y d => y = w ∧ d = c' ⦄ := by
  obtain ⟨parts, c1, e1, e2⟩ := run_bind_ok e
  obtain ⟨q, e3, rfl⟩ := call_ok e2
  obtain ⟨n1, n2⟩ := hN
  obtain ⟨places, hpl, hv⟩ := nats_at hc (show side.val < [a, b].length from hside)
  have hv' : (nats l.counts.val)[side.val]! = places.val := by rw [hc, getElem!_pos [a, b] _ (show side.val < [a, b].length from hside), hv]
  have hle : places.val ≤ 1536 := by
    rw [hv]; rcases (by omega : side.val = 0 ∨ side.val = 1) with h | h <;> simp [h, hab]
  rw [hv'] at e1
  replace e1 : (all₀.flatMap fun a => if side.val = 0 then a.take 1 else a.drop 1).mapM (partOf l side.val i.val places.val) c =
      ok (parts, c1) := by
    rw [← e1]; congr
  obtain rfl := (mapM_same partOf_same e1).1
  rw [mapM_flatMap] at e1
  obtain ⟨all, e4, rfl⟩ := map_ok e1
  have hl : «from».val.length = all₀.length := by rw [← hf]; simp [lists]
  unfold layout.of_attempts
  have hn : (if side = 0#usize then ok l.nonces else ok l.blocks : Result _) = ok (if side.val = 0 then l.nonces else l.blocks) := by
    split_ifs <;> first | rfl | scalar_tac
  simp only [hn, bind_tc_ok, array_at hpl]
  have l0 : layout.of_attempts_loop0 ⟨0#usize, «from».len⟩ «from» l.carried side i (if side.val = 0 then l.nonces else l.blocks) places
      (alloc.vec.Vec.new _) ⦃ v => v.val = all.flatten.map inWords ⦄ := by
    unfold layout.of_attempts_loop0
    refine sim_mapM stepsSize _ _ _ _ _ e4 (fun pre _ s => ∃ w, s = (if side.val = 0 then l.nonces else l.blocks, w) ∧
      w.val = pre.flatten.map inWords ∧ w.val.length ≤ 7 * pre.length) (by simp [hl]) ⟨_, rfl, by simp⟩ ?_ ?_
    · rintro k it it' _ pre hk c y d hi n ⟨v, rfl, hv, hv'⟩ e
      have hi' : k.val = pre.length := by simpa using hi
      have hk' : k.val < «from».val.length := by omega
      have ha : «from».val[k.val].val = all₀[pre.length] := by simp [← hf, lists, hi']
      obtain ⟨a0, a1, a2⟩ := n2 _ (List.getElem_mem hk)
      rw [← ha] at e a0 a1 a2
      have hy := mapM_length e
      simp only [layout.of_attempts_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair, slice_at (List.getElem?_eq_getElem hk')]
      have a3 : ∀ x ∈ «from».val[k.val].val, Small x := fun x hx => by have := a2 x hx; cases x <;> exact this.le
      by_cases h0 : side.val = 0
      · rw [if_pos (by scalar_tac), bind_tc_ok]
        rw [if_pos h0] at e hy
        step with parts_runs (top := 1#usize) (v := v) hside (List.getElem?_eq_getElem hk') a3 hle (by simp; omega) (by simp; omega)
          (by simpa [h0] using e) as ⟨n', w', hn', hw'⟩
        simp at hy
        simp [hn', hw', hv]; simp [hv] at hv'; omega
      · rw [if_neg (by scalar_tac), bind_tc_ok]
        rw [if_neg h0] at e hy
        have h1 : side.val = 1 := by omega
        step with parts_runs (top := «from».val[k.val].len) (v := v) hside (List.getElem?_eq_getElem hk') a3 hle (by simp; omega) (by simp; omega)
          (by simpa [h1] using e) as ⟨n', w', hn', hw'⟩
        simp at hy
        simp [hn', hw', hv]; simp [hv] at hv'; omega
    · rintro it it' _ n ⟨v, rfl, hv, -⟩
      simp [layout.of_attempts_loop0.body, n, hv]
  step with l0 as ⟨v, hv⟩
  rw [← slice_eq' hv, show Program.concat _ (vec (all.flatten.map inWords)).slice = _ from e3]
  simp
theorem numbered (hp : Row p) (ho : Short p o) : Numbered (origins o) := by
  have hs := hp.block_eq
  obtain ⟨n1, n2⟩ := origins_small hp ho
  have := ho.1
  refine ⟨by omega, fun a ha => ?_⟩
  obtain ⟨a1, a2⟩ := n2 a ha
  refine ⟨by omega, by omega, fun x hx => ?_⟩
  have := a2 x hx
  cases x <;> exact lt_of_le_of_lt this (by norm_num)
theorem of_attempts_runs (hp : Row p) (ho : Short p o) {«from» : Slice (alloc.vec.Vec Origin)} (hf : lists «from».val = origins o) {l : Slot}
    {side i : Usize} {a b : ℕ} (hc : nats l.counts.val = [a, b]) (hab : a ≤ 1536 ∧ b ≤ 1536) (hside : side.val < 2) {w}
    (e : ofAttempts o l side.val i.val c = ok (w, c')) : layout.of_attempts c «from» l side i ⦃ y d => y = w ∧ d = c' ⦄ :=
  of_parts_runs (numbered hp ho) hf hc hab hside e

end Refine.NunatakCores.Proof.Lay
