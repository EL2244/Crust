import Refine.NunatakCores.Proof.Layout.Runs.Order
import Refine.NunatakCores.Proof.Layout.Runs.Fresh
import Refine.NunatakCores.Proof.Layout.Runs.Slot
/-! # The loops of Layout::new -/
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
variable {p : Profile} {o : items.Order} {r : Roles} {c c' : circuit.Builder}

theorem lengths_loop (hp : Row p) (o : items.Order) : layout.Layout.new_loop0 ⟨0#usize, o.attempts.len⟩ p o.attempts true
    ⦃ q b => q = p ∧ (b = true ↔ ∀ a ∈ o.attempts.val, a.val.length = 1 + p.stages.val) ⦄ := by
  unfold layout.Layout.new_loop0
  have := hp.block_eq
  refine index_loop _ (fun k (b : Bool) => b = true ↔ ∀ a ∈ o.attempts.val.take k, a.val.length = 1 + p.stages.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b hi e h
    have hi' : i.val < o.attempts.val.length := by simpa using hi
    simp only [layout.Layout.new_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.forall_mem_append, ← h, List.forall_mem_singleton, ← hx]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr_right fun _ => by scalar_tac
  · intro it it' b e h
    simp only [layout.Layout.new_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, by simpa using h⟩

theorem blank_loop (W : Words64) (hp : Row p) : layout.Layout.new_loop1 ⟨0#usize, p.slots⟩ p.form p.n p.f p.stages p.nonce_digits p.block_digits
    p.middle p.cell_bits p.masks p.slots p.approvers p.sealed (alloc.vec.Vec.new _) ⦃ v => v.val = (List.range p.slots.val).map (blank p · none none) ⦄ := by
  unfold layout.Layout.new_loop1
  have := hp.slots_le; have := hp.f_le
  refine index_loop _ (fun k (v : alloc.vec.Vec Slot) => v.val = (List.range k).map (blank p · none none)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e h
    simp only [layout.Layout.new_loop1.body, e, bind_tc_ok]
    step with slot_runs W hp i hi as ⟨l, hl⟩
    have : v.val.length = i.val := by simp [h]
    step as ⟨v', hv⟩
    exact ⟨_, rfl, by simp [hv, h, hl, List.range_succ]⟩
  · intro it it' b e h
    simpa [layout.Layout.new_loop1.body, e] using h

/-- A list whose first items are done. -/
def partly {α : Type} (n k : ℕ) (done rest : ℕ → α) : List α := (List.range n).map fun s => if s < k then done s else rest s
theorem partly_zero {α : Type} (n) (a b : ℕ → α) : partly n 0 a b = (List.range n).map b := by simp [partly]
theorem partly_all {α : Type} (n) (a b : ℕ → α) : partly n n a b = (List.range n).map a :=
  List.map_congr_left fun _ hs => if_pos (List.mem_range.1 hs)
theorem partly_get {α : Type} {n k} (a b : ℕ → α) (h : k < (partly n k a b).length) : (partly n k a b)[k] = b k := by simp [partly]
theorem partly_set {α : Type} {n k} {a a' b : ℕ → α} (h : ∀ s < k, a' s = a s) : (partly n k a b).set k (a' k) = partly n (k + 1) a' b := by
  apply List.ext_getElem (by simp [partly])
  intro i _ _
  simp only [partly, List.getElem_set, List.getElem_map, List.getElem_range]
  split_ifs <;> first | rfl | omega | simp_all
theorem get_snoc {α : Type} [Inhabited α] (l : List α) (y : α) : (l ++ [y])[l.length]! = y ∧ ∀ s < l.length, (l ++ [y])[s]! = l[s]! :=
  ⟨by simp, fun s hs => by simp [List.getElem?_append_left hs]⟩

theorem turn_ok' {s : ℕ} {c d u} {i : Usize} (hi : i.val = s) (e : turn s c = ok (u, d)) :
    ∃ q, Program.turn_to c.program i = ok q ∧ d = { c with program := q } := by
  obtain rfl := word_eq hi; exact act_ok e
/-- One turn of the script that makes new items. -/
def making (p : Profile) (o : items.Order) (r : Roles) (side s : ℕ) : Build (Option Fresh) :=
  if 0 < tally o side false then do turn s; some <$> fresh p r (tally o side false) side s else pure none
theorem making_none {side out} (h : ¬ 0 < tally o side false) (e : (List.range p.slots.val).mapM (making p o r side) c = ok (out, c')) :
    c' = c ∧ ∀ s : ℕ, out[s]! = none := by
  have h1 := mapM_same (fun a c b d e => by rw [making, if_neg h] at e; exact (pure_ok e).2.symm) e
  refine ⟨h1.1, fun s => ?_⟩
  by_cases hs : s < out.length
  · have := h1.2 s (mapM_length e ▸ hs) hs
    rw [making, if_neg h] at this
    rw [getElem!_pos out s hs, ← (pure_ok this).1]
  · rw [getElem!_neg out s hs]; rfl
theorem making_g {out} (e : (List.range p.slots.val).mapM (making p o r 0) c = ok (out, c')) (s : ℕ) : ∀ x ∈ out[s]!, x.g.val.length = 3 := by
  intro x hx
  by_cases hs : s < out.length
  · rw [getElem!_pos out s hs] at hx
    obtain ⟨a, -, _, _, e⟩ := mapM_mem e _ (List.getElem_mem hs)
    unfold making at e
    split at e
    · obtain ⟨_, _, -, e⟩ := run_bind_ok e
      obtain ⟨y, e, h⟩ := map_ok e
      rw [h] at hx; cases hx; exact fresh_g e
    · rw [← (pure_ok e).1] at hx; cases hx
  · rw [getElem!_neg out s hs] at hx; cases hx

variable (W : Words64) (hp : Row p) (hr : IsRoles p r) (ho : Short p o)
include W hp hr ho
theorem nonces_loop {out} {new : Array Usize 2#usize} (hn : nats new.val = [tally o 0 false, tally o 1 false]) {n : Usize}
    (h : n.val = if 0 < tally o 0 false then p.slots.val else 0) {v : alloc.vec.Vec Slot}
    (hv : v.val = (List.range p.slots.val).map (blank p · none none)) (e : (List.range p.slots.val).mapM (making p o r 0) c = ok (out, c')) :
    layout.Layout.new_loop2 ⟨0#usize, n⟩ p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits p.masks p.slots p.approvers p.sealed
      r new v c ⦃ w d => w.val = (List.range p.slots.val).map (fun s => blank p s out[s]! none) ∧ d = c' ⦄ := by
  unfold layout.Layout.new_loop2
  obtain ⟨x, y, ex, hx, -⟩ := Counts.get (E := entries (carries o)) hn
  have := tally_le hp ho 0 false
  split at h
  · rename_i pos
    refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ w, s = (w, d) ∧
      w.val = partly p.slots.val pre.length (fun s => blank p s pre[s]! none) (blank p · none none)) (by simp [h]) ⟨_, rfl, by rw [hv]; simp [partly]⟩ ?_ ?_
    · rintro i it it' _ pre hk c z d hi nx ⟨w, rfl, hw⟩ e
      simp only [List.length_range] at hk
      simp only [making, if_pos pos, List.getElem_range] at e
      obtain ⟨_, _, e1, e⟩ := run_bind_ok e
      obtain ⟨f, e2, rfl⟩ := map_ok e
      have hi' : i.val = pre.length := by simpa using hi
      obtain ⟨q, f1, rfl⟩ := turn_ok' hi' e1
      simp only [layout.Layout.new_loop2.body, nx, (two_get ex).1, bind_tc_ok, Std.uncurry_apply_pair, f1]
      step with fresh_runs W (count := x) (s := i) (nonce := true) hp hr rfl (by omega) (by rw [hx]; exact this.trans_lt (by norm_num))
        (by rw [hx, hi']; exact e2) as ⟨f', d', hf, hd⟩
      have : w.val.length = p.slots.val := by simp [hw, partly]
      step as ⟨l, back, hl, hb⟩
      refine ⟨_, by rw [hd], _, rfl, ?_⟩
      simp only [hb, hl, alloc.vec.Vec.set_val_eq, hi', hw, partly_get, hf, List.length_append, List.length_singleton]
      rw [← partly_set (a := fun s => blank p s pre[s]! none) fun s hs => by rw [(get_snoc pre _).2 s hs], (get_snoc pre _).1]
      rfl
    · rintro it it' _ nx ⟨w, rfl, hw⟩
      rw [mapM_length e, List.length_range, partly_all] at hw
      simp [layout.Layout.new_loop2.body, nx, hw]
  · obtain ⟨rfl, h'⟩ := making_none ‹_› e
    refine index_loop _ (fun _ s => s = (v, c')) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by omega) ?_
    rintro it it' _ nx rfl
    simp [layout.Layout.new_loop2.body, nx, hv, h']
theorem blocks_loop {out} {nonces : List (Option Fresh)} {new : Array Usize 2#usize} (hn : nats new.val = [tally o 0 false, tally o 1 false])
    {n : Usize} (h : n.val = if 0 < tally o 1 false then p.slots.val else 0) {v : alloc.vec.Vec Slot}
    (hv : v.val = (List.range p.slots.val).map fun s => blank p s nonces[s]! none)
    (e : (List.range p.slots.val).mapM (making p o r 1) c = ok (out, c')) :
    layout.Layout.new_loop3 ⟨0#usize, n⟩ p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits p.masks p.slots p.approvers p.sealed
      r new v c ⦃ w d => w.val = (List.range p.slots.val).map (fun s => blank p s nonces[s]! out[s]!) ∧ d = c' ⦄ := by
  unfold layout.Layout.new_loop3
  obtain ⟨y, x, ex, -, hx⟩ := Counts.get (E := entries (carries o)) hn
  have := tally_le hp ho 1 false
  split at h
  · rename_i pos
    refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ w, s = (w, d) ∧ w.val = partly p.slots.val pre.length
      (fun s => blank p s nonces[s]! pre[s]!) (fun s => blank p s nonces[s]! none)) (by simp [h]) ⟨_, rfl, by rw [hv]; simp [partly]⟩ ?_ ?_
    · rintro i it it' _ pre hk c z d hi nx ⟨w, rfl, hw⟩ e
      simp only [List.length_range] at hk
      simp only [making, if_pos pos, List.getElem_range] at e
      obtain ⟨_, _, e1, e⟩ := run_bind_ok e
      obtain ⟨f, e2, rfl⟩ := map_ok e
      have hi' : i.val = pre.length := by simpa using hi
      obtain ⟨q, f1, rfl⟩ := turn_ok' hi' e1
      simp only [layout.Layout.new_loop3.body, nx, (two_get ex).2, bind_tc_ok, Std.uncurry_apply_pair, f1]
      step with fresh_runs W (count := x) (s := i) (nonce := false) hp hr rfl (by omega) (by rw [hx]; exact this.trans_lt (by norm_num))
        (by rw [hx, hi']; exact e2) as ⟨f', d', hf, hd⟩
      have : w.val.length = p.slots.val := by simp [hw, partly]
      step as ⟨l, back, hl, hb⟩
      refine ⟨_, by rw [hd], _, rfl, ?_⟩
      simp only [hb, hl, alloc.vec.Vec.set_val_eq, hi', hw, partly_get, hf, List.length_append, List.length_singleton]
      rw [← partly_set (a := fun s => blank p s nonces[s]! pre[s]!) fun s hs => by rw [(get_snoc pre _).2 s hs], (get_snoc pre _).1]
      rfl
    · rintro it it' _ nx ⟨w, rfl, hw⟩
      rw [mapM_length e, List.length_range, partly_all] at hw
      simp [layout.Layout.new_loop3.body, nx, hw]
  · obtain ⟨rfl, h'⟩ := making_none ‹_› e
    refine index_loop _ (fun _ s => s = (v, c')) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by omega) ?_
    rintro it it' _ nx rfl
    simp [layout.Layout.new_loop3.body, nx, hv, h']

end Refine.NunatakCores.Proof.Lay
