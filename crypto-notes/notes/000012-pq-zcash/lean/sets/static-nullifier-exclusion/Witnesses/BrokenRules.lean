import Witnesses.PrunedChain
/-! Three changes to what the pruned validator holds for a shard. After each, a transaction of the witness chain is accepted a second
time, with no bad event. -/
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace Link.Witness
open TowerField Leaf ClearedLeafRows
/-- After a chain with no bad event, a validator that holds f x in place of each shard's state x files a value twice. -/
def Refiles (f : Shd → Shd) : Prop := ∃ s q l B t E, QReach C 5 s q l B ∧ ¬ B ∧ Passes C 5 s (fun a => f (q a)) t E ∧
  ¬ QEsc C 5 s.filed t (s.c t.h) E 0 t.cells ∧ ¬ (capply C s (.tx t)).filed.Nodup
theorem unchanged_safe : ¬ Refiles id := fun ⟨_, _, _, _, _, _, r, nb, p, n, d⟩ =>
  (p.step r).elim fun _ r => (no_double_filing (env_ok 48 0) (by omega) r).elim (·.elim nb n) d
/-- transaction 0 again, under anchor h, with the empty root as evidence -/
theorem replay {f ctx F x h rt} (a : At ctx F x) (m : key 0 ∈ F) (c2 : h % 8 = 0 ∧ ctx.length ≤ h + 64 ∧ h + 11 ≤ ctx.length ∧ h < 1000)
    (hc : ctx.getD h (Z, 0) = (rt, 0)) (kp : (zl, 0, h) ∈ (f x).kept)
    (w : key 0 ∉ (f x).win.map (·.1) ∧ key 1 ∉ (f x).win.map (·.1)) : Refiles f := by
  obtain ⟨s, q, l, B, r, nb, rfl, rfl, rfl, -⟩ := a
  have nf : key 0 ≠ key 1 ∧ (key 0 ≠ Z ∧ shd 5 (key 0) = s0) ∧ key 1 ≠ Z ∧ shd 5 (key 1) = s0 := by decide +kernel
  have c : s.c (sp 0 h rt).tx.h = (rt, 0) := hc
  obtain ⟨a, b, u, v, z⟩ := cells_q (C := C) (c := 5) (t := (sp 0 h rt).tx) (q := fun _ => f (q s0)) (fun _ => kp) _ _ ((sp_ok (i := 0) (rt := rt) (by omega) c2.2.2.2).cells 0 rfl)
  refine ⟨s, q, l, B, (sp 0 h rt).tx, fun _ => ceZ C, r, nb, ⟨⟨nofun, c2.1, c2.2.1, c2.2.2.1, ?_, ?_⟩,
    List.nodup_cons.2 ⟨fun m => nf.1 (List.mem_singleton.1 m), List.nodup_singleton _⟩,
    List.forall_mem_cons.2 ⟨⟨nf.2.1.1, ?_⟩, List.forall_mem_singleton.2 ⟨nf.2.2.1, ?_⟩⟩⟩, ?_,
    fun d => (List.nodup_append.1 d).2.2 _ m _ (.head _) rfl⟩
  · rw [c]; exact ⟨of_decide_eq_true rfl, by show h < _; omega, of_decide_eq_true rfl, of_decide_eq_true rfl⟩
  · rw [c]; exact ⟨a, b, by rw [show shd 5 (sp 0 h rt).cell.nf0 = s0 from nf.2.1.2]; exact u,
      by rw [show shd 5 (sp 0 h rt).cell.nf1 = s0 from nf.2.2.2]; exact v, z⟩
  · rw [show shd 5 (sp 0 h rt).cell.nf0 = s0 from nf.2.1.2]; exact w.1
  · rw [show shd 5 (sp 0 h rt).cell.nf1 = s0 from nf.2.2.2]; exact w.2
  · rintro (⟨_, ⟨⟩, -⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | z | z | ⟨⟨⟩⟩) <;> exact no_coll_empty _ z

/-- No window. -/
theorem window_needed : Refiles fun x => { x with win := [] } :=
  replay (h := 0) (filled 1 (by omega)) (by decide +kernel) (by simp) rfl (.tail _ (.head _)) ⟨nofun, nofun⟩
/-- The window is cut at the pointer, and not at the least pointer of a held root. The replay is in the block after the item. -/
theorem cut_needed : Refiles fun x => { x with base := x.F, win := x.win.drop (x.F - x.base) } :=
  replay (h := 192) (rt := R1) (at_close (by simp) 1 _ _ (by simp) inserted) (by decide +kernel) (by simp) (by simp)
    (List.mem_filter.2 ⟨.tail _ (.head _), rfl⟩) (by decide +kernel)
/-- An older root of the shard, here the empty one, is accepted under the anchor 208. -/
theorem held_root_needed : Refiles fun x => { x with kept := (zl, 0, 208) :: x.kept } :=
  replay (h := 208) (rt := R1) pruned (by decide +kernel) (by simp [ctx]) (by simp [ctx]) (.head _) (by decide +kernel)
end Link.Witness
#print axioms Link.Witness.unchanged_safe
#print axioms Link.Witness.window_needed
#print axioms Link.Witness.cut_needed
#print axioms Link.Witness.held_root_needed
