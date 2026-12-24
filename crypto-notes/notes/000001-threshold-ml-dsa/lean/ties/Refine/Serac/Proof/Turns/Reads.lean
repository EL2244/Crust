import Refine.Serac.Proof.Turns.Monad
import Refine.SeedEngine.Proof.Run.Tells
/-! # What the reading steps give, and the calls of the run that read -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (Ring node shown step lanesOf)
open Refine.SeedEngine.Batch.Build (vec)
open Turn
variable {r r' : run.Run} {x : store.Data × ℕ} {w : Wire} {u : Public}

theorem reads_point (w) : Reads (point w) := reads_look _
theorem reads_value (w) : Reads (value w) := reads_look _
theorem reads_told (u) : Reads (told u) := reads_look _
theorem reads_replied (p) : Reads (replied p) := reads_look _
theorem reads_plan : Reads plan := reads_look _
theorem reads_done : Reads done := reads_look _
theorem reads_wides (each x) : Reads (wides each x) := by
  unfold wides; split
  · exact (reads_need _).then fun _ => reads_pure _
  · exact reads_look _
theorem reads_words (each x) : Reads (bitWords each x) := by
  unfold bitWords; split
  · exact (reads_need _).then fun _ => reads_pure _
  · exact reads_look _
theorem reads_ring (m n x) : Reads (ring m n x) := (reads_wides _ _).map _
theorem reads_numbers (x) : Reads (numbers x) := (reads_wides _ _).map _
theorem reads_primes (x) : Reads (primes x) := (reads_wides _ _).then fun _ => (reads_need _).then fun _ => reads_pure _
theorem reads_planes (m x) : Reads (planes m x) := (reads_words _ _).map _
theorem reads_clear (x) : Reads (clear x) := (reads_words _ _).map _
theorem reads_residues (x) : Reads (residues x) := by
  unfold residues; split
  · exact (reads_need _).then fun _ => reads_pure _
  · exact reads_look _
theorem reads_overK (x) : Reads (overK x) := by
  unfold overK; split
  · exact (reads_need _).then fun _ => reads_pure _
  · exact reads_look _
theorem reads_overF (x) : Reads (overF x) := by
  unfold overF; split
  · exact (reads_need _).then fun _ => reads_pure _
  · exact reads_look _

/-! ## The vectors -/
theorem point_some (h : point w r = some (.ok x, r')) : r.store.points.val[w.val]? = some x.1 ∧ w.val < r.plan.nodes.val.length ∧
    (node r.plan w.val).count.val = x.2 := by
  have := look_some h
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at this
  obtain ⟨a, h1, n, h2, rfl⟩ := this
  obtain ⟨h3, rfl⟩ := List.getElem?_eq_some_iff.1 h2
  exact ⟨h1, h3, by simp [node, h3]⟩
theorem value_some (h : value w r = some (.ok x, r')) : r.store.values.val[w.val]? = some x.1 ∧ w.val < r.plan.nodes.val.length ∧
    (node r.plan w.val).count.val = x.2 := by
  have := look_some h
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at this
  obtain ⟨a, h1, n, h2, rfl⟩ := this
  obtain ⟨h3, rfl⟩ := List.getElem?_eq_some_iff.1 h2
  exact ⟨h1, h3, by simp [node, h3]⟩
theorem told_some (h : told u r = some (.ok x, r')) : r.store.publics.val[u.val]? = some x.1 ∧ u.val < r.plan.publics.val.length ∧
    (shown r.plan u.val).count.val = x.2 := by
  have := look_some h
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at this
  obtain ⟨a, h1, n, h2, rfl⟩ := this
  obtain ⟨h3, rfl⟩ := List.getElem?_eq_some_iff.1 h2
  exact ⟨h1, h3, by simp [shown, h3]⟩
theorem halts {α : Type} {z} (h : (look fun _ => none : Turn α) r = some z) : False := by cases h
theorem wides_some {each l} (h : wides each x r = some (.ok l, r')) :
    ∃ v, x.1 = .Wide v ∧ v.val = l ∧ l.length = each * x.2 ∧ 0 < x.2 ∧ x.2 < 2 ^ 32 := by
  obtain ⟨d, n⟩ := x
  cases d <;> first | exact (halts h).elim | skip
  obtain ⟨p, h⟩ := need_bind h; cases pure_some h; exact ⟨_, rfl, rfl, p⟩
theorem words_some {each l} (h : bitWords each x r = some (.ok l, r')) :
    ∃ v, x.1 = .Words v ∧ v.val = l ∧ l.length = each * ((x.2 + 63) / 64) ∧ x.2 < 2 ^ 32 := by
  obtain ⟨d, n⟩ := x
  cases d <;> first | exact (halts h).elim | skip
  obtain ⟨p, h⟩ := need_bind h; cases pure_some h; exact ⟨_, rfl, rfl, p⟩
theorem map_value {α β : Type} {g : α → β} {y : Turn α} {b} (h : (g <$> y) r = some (.ok b, r')) : ∃ a, y r = some (.ok a, r') ∧ b = g a := by
  rw [turn_map] at h
  obtain ⟨a, s, h1, h2⟩ := bind_value h
  cases pure_some h2; exact ⟨a, h1, rfl⟩
theorem ring_some {m n y} (h : ring m n x r = some (.ok y, r')) :
    ∃ v, x.1 = .Wide v ∧ v.val.length = m * x.2 ∧ 0 < x.2 ∧ x.2 < 2 ^ 32 ∧ y = pointsG m n x.2 v.val := by
  obtain ⟨l, k, rfl⟩ := map_value h
  obtain ⟨v, a, rfl, b⟩ := wides_some k
  exact ⟨v, a, b.1, b.2.1, b.2.2, rfl⟩
theorem numbers_some {y} (h : numbers x r = some (.ok y, r')) : ∃ v, x.1 = .Wide v ∧ v.val.length = x.2 ∧ 0 < x.2 ∧ x.2 < 2 ^ 32 ∧ y = nats v.val := by
  obtain ⟨l, k, rfl⟩ := map_value h
  obtain ⟨v, a, rfl, b⟩ := wides_some k
  exact ⟨v, a, by simpa using b.1, b.2.1, b.2.2, rfl⟩
theorem primes_some {y} (h : primes x r = some (.ok y, r')) :
    ∃ v, x.1 = .Wide v ∧ v.val.length = x.2 ∧ 0 < x.2 ∧ x.2 < 2 ^ 32 ∧ RedP v.val ∧ y = v.val.map resP := by
  obtain ⟨l, h, k⟩ := (reads_wides _ _).bind h
  obtain ⟨v, a, rfl, b⟩ := wides_some h
  obtain ⟨p, k⟩ := need_bind k
  cases pure_some k
  exact ⟨v, a, by simpa using b.1, b.2.1, b.2.2, p, rfl⟩
theorem planes_some {m y} (h : planes m x r = some (.ok y, r')) :
    ∃ v, x.1 = .Words v ∧ v.val.length = m * ((x.2 + 63) / 64) ∧ x.2 < 2 ^ 32 ∧ y = lanesOf m m x.2 v.val := by
  obtain ⟨l, k, rfl⟩ := map_value h
  obtain ⟨v, a, rfl, b⟩ := words_some k
  exact ⟨v, a, b.1, b.2, rfl⟩
theorem clear_some {y} (h : clear x r = some (.ok y, r')) :
    ∃ v, x.1 = .Words v ∧ v.val.length = (x.2 + 63) / 64 ∧ x.2 < 2 ^ 32 ∧ y = (List.range x.2).map (bit v.val) := by
  obtain ⟨l, k, rfl⟩ := map_value h
  obtain ⟨v, a, rfl, b⟩ := words_some k
  exact ⟨v, a, by simpa using b.1, b.2, rfl⟩
theorem residues_some {y} (h : residues x r = some (.ok y, r')) :
    ∃ v, x.1 = .Residues v ∧ v.val.length = x.2 ∧ x.2 < 2 ^ 32 ∧ Red v.val ∧ y = v.val.map res := by
  obtain ⟨d, n⟩ := x
  cases d <;> first | exact (halts h).elim | skip
  obtain ⟨p, h⟩ := need_bind h; cases pure_some h; exact ⟨_, rfl, p.1, p.2.1, p.2.2, rfl⟩
theorem overK_some {y} (h : overK x r = some (.ok y, r')) : ∃ v, x.1 = .K v ∧ v.val.length = x.2 ∧ x.2 < 2 ^ 32 ∧ y = elsK v.val := by
  obtain ⟨d, n⟩ := x
  cases d <;> first | exact (halts h).elim | skip
  obtain ⟨p, h⟩ := need_bind h; cases pure_some h; exact ⟨_, rfl, p.1, p.2, rfl⟩
theorem overF_some {y} (h : overF x r = some (.ok y, r')) :
    ∃ v, x.1 = .F v ∧ v.val.length = x.2 ∧ x.2 < 2 ^ 32 ∧ RedF v.val ∧ y = elsF v.val := by
  obtain ⟨d, n⟩ := x
  cases d <;> first | exact (halts h).elim | skip
  obtain ⟨p, h⟩ := need_bind h; cases pure_some h; exact ⟨_, rfl, p.1, p.2.1, p.2.2, rfl⟩

/-! ## The calls -/
theorem cell_eq {T : Type} {v : alloc.vec.Vec T} {i : Usize} {d} (h : v.val[i.val]? = some d) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok d := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨y, e, hy⟩ := spec_imp_exists (show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ y => y = v.val[i.val] ⦄ by step*)
  rw [e, hy]
theorem count_eq (h : point w r = some (.ok x, r')) : ∃ c, Plan.count r.plan w = ok c ∧ c.val = x.2 := by
  obtain ⟨-, a, b⟩ := point_some h
  refine ⟨(node r.plan w.val).count, ?_, b⟩
  unfold Plan.count
  rw [cell_eq (d := node r.plan w.val) (by simp [node, a]), bind_tc_ok]
section
variable (h : point w r = some (.ok x, r'))
include h
theorem bits_eq {v} (e : x.1 = .Words v) : run.Run.bits r w = ok v.deref := by
  simp only [run.Run.bits, seed_engine.store.Store.point, cell_eq (point_some h).1, e, bind_tc_ok, store.Data.words]
theorem residues_eq {v} (e : x.1 = .Residues v) : run.Run.residues r w = ok v.deref := by
  simp only [run.Run.residues, seed_engine.store.Store.point, cell_eq (point_some h).1, e, bind_tc_ok, store.Data.residues]
theorem k_eq {v} (e : x.1 = .K v) : run.Run.k r w = ok v.deref := by
  simp only [run.Run.k, seed_engine.store.Store.point, cell_eq (point_some h).1, e, bind_tc_ok, store.Data.k]
theorem f_eq {v} (e : x.1 = .F v) : run.Run.f r w = ok v.deref := by
  simp only [run.Run.f, seed_engine.store.Store.point, cell_eq (point_some h).1, e, bind_tc_ok, store.Data.f]
end
section
variable (h : value w r = some (.ok x, r'))
include h
theorem known_bits_eq {v} (e : x.1 = .Words v) : run.Run.known_bits r w = ok v.deref := by
  simp only [run.Run.known_bits, seed_engine.store.Store.value, cell_eq (value_some h).1, e, bind_tc_ok, store.Data.words]
theorem known_residues_eq {v} (e : x.1 = .Residues v) : run.Run.known_residues r w = ok v.deref := by
  simp only [run.Run.known_residues, seed_engine.store.Store.value, cell_eq (value_some h).1, e, bind_tc_ok, store.Data.residues]
theorem known_residues_none (e : ¬ ∃ v, x.1 = .Residues v) : ∃ s, run.Run.known_residues r w = ok s ∧ s.val = [] := by
  simp only [run.Run.known_residues, seed_engine.store.Store.value, cell_eq (value_some h).1, bind_tc_ok, store.Data.residues]
  cases hx : x.1 <;> first | exact (e ⟨_, hx⟩).elim | exact ⟨_, rfl, rfl⟩
theorem known_k_eq {v} (e : x.1 = .K v) : run.Run.known_k r w = ok v.deref := by
  simp only [run.Run.known_k, seed_engine.store.Store.value, cell_eq (value_some h).1, e, bind_tc_ok, store.Data.k]
theorem known_f_eq {v} (e : x.1 = .F v) : run.Run.known_f r w = ok v.deref := by
  simp only [run.Run.known_f, seed_engine.store.Store.value, cell_eq (value_some h).1, e, bind_tc_ok, store.Data.f]
end
section
variable (h : told u r = some (.ok x, r'))
include h
theorem public_bits_eq {v} (e : x.1 = .Words v) : run.Run.public_bits r u = ok v.deref := by
  simp only [run.Run.public_bits, seed_engine.store.Store.public, cell_eq (told_some h).1, e, bind_tc_ok, store.Data.words]
theorem public_residues_eq {v} (e : x.1 = .Residues v) : run.Run.public_residues r u = ok v.deref := by
  simp only [run.Run.public_residues, seed_engine.store.Store.public, cell_eq (told_some h).1, e, bind_tc_ok, store.Data.residues]
end
theorem replied_some {p : Place} (h : replied p r = some (.ok x, r')) : r.store.handed.val[p.val]? = some x.1 ∧ run.Run.gets r p = ok true := by
  have := look_some h
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at this
  obtain ⟨s, h1, h2⟩ := this
  split at h2
  swap; · cases h2
  rename_i g
  obtain ⟨a, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
  cases h4
  refine ⟨h3, ?_⟩
  obtain ⟨b, e, hb⟩ := spec_imp_exists (Batch.Proof.Tells.looseEq s.kind r.me)
  simp [run.Run.gets, cell_eq h1, e, hb.2 g.1, g.2]
theorem private_k_eq {p : Place} (h : replied p r = some (.ok x, r')) {v} (e : x.1 = .K v) : run.Run.private_k r p ⦃ s => s.val = v.val ⦄ := by
  unfold run.Run.private_k
  simp only [cell_eq (replied_some h).1, e, (replied_some h).2, bind_tc_ok, store.Data.k]
  exact spec_mono (Batch.Proof.Tells.all_or_none v.deref true) fun l hl => by simpa [alloc.vec.Vec.deref] using hl
theorem private_f_eq {p : Place} (h : replied p r = some (.ok x, r')) {v} (e : x.1 = .F v) : run.Run.private_f r p ⦃ s => s.val = v.val ⦄ := by
  unfold run.Run.private_f
  simp only [cell_eq (replied_some h).1, e, (replied_some h).2, bind_tc_ok, store.Data.f]
  exact spec_mono (Batch.Proof.Tells.all_or_none v.deref true) fun l hl => by simpa [alloc.vec.Vec.deref] using hl
theorem waits_spec (r : run.Run) : run.Run.waits_for_verdict r ⦃ b => (b = true ↔ r.stage = .Verdict) ⦄ := by
  simp [run.Run.waits_for_verdict, Batch.Proof.stageEq_eq]

end Refine.Serac.Proof
