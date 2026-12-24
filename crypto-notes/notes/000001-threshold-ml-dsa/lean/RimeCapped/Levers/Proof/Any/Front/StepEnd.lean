import RimeCapped.Levers.Proof.Any.Front.Rules
/-! # Any T of N: the test of the forgery -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {T : Table D}

/-- Two messages with one μ are equal, if no values of H collide. -/
theorem Digests.inj (hc : Clean T) {pk msg msg' mu} (h : Digests T pk msg mu) (h' : Digests T pk msg' mu) : msg = msg' := by
  obtain ⟨o, p, e1, e2, e3⟩ := h
  obtain ⟨o', p', e1', e2', e3'⟩ := h'
  obtain rfl : o = o' := Option.some.inj (e1.symm.trans e1')
  have := hc (.inl _) (.inl _) p p' mu e2 e2' (congrArg some e3.symm) (congrArg some e3'.symm)
  exact List.append_cancel_left (Sum.inl.inj this)
/-- The calls of the test, with their results. -/
def checks (D : Draws G) (k : PK) (o : Forgery) : Code D ((Bytes × Vec 6 (ZMod 16) × Challenge) × Prop) := do
  let r ← recompute (Code.hash D) k o.1 o.2
  pure (r, ← verify (Code.hash D) k o.1 o.2)
theorem forged_eq (k : PK) (o : Forgery) (new : Bytes → Bytes → Prop) : forged (Code.hash D) k o new =
    (fun r => r.2 ∧ new r.1.1 (r.1.1 ++ w1Encode r.1.2.1)) <$> checks D k o := by
  simp only [forged, checks, map_bind, map_pure]
theorem open_checks {t : St G} {ω : Hidden G.ρ} (k : PK) (o : Forgery) : Open t ω (checks D k o) 7 :=
  ⟨.bind_le (.recompute (fun y => (open_hash (t := t) (ω := ω) y).1) _ _ _)
      (fun _ => .bind (.verify (fun y => (open_hash (t := t) (ω := ω) y).1) _ _ _) fun _ => .pure _ 0) le_rfl,
    .bind_le (.recompute (fun y => (open_hash y).2) _ _ _) (fun _ => .bind (.verify (fun y => (open_hash y).2) _ _ _) fun _ => .pure _ 0) le_rfl⟩
theorem mem_checks {k : PK} {o : Forgery} {r} (h : r ∈ (run (checks D k o) T).support) : Digests r.2 k o.1 r.1.1.1 := by
  obtain ⟨u, hu, h⟩ := mem_run_bind.1 h
  obtain ⟨v, hv, h⟩ := mem_run_bind.1 h
  obtain ⟨m, hm, hu⟩ := mem_run_bind.1 hu
  obtain ⟨c, hc, hu⟩ := mem_run_bind.1 hu
  rw [mem_run_pure.1 h]
  have e := mem_run_pure.1 hu
  have g := (run_grows _ _ c hc).trans (e ▸ run_grows _ _ v hv)
  rw [e]
  exact (mem_digest hm).grows g

theorem end_at (w : Win) : EndAt D a w := by
  intro o t ω T T' b Q N hQ hN h
  rw [judge, judge']
  show mean (run (t.key.elim _ _) T) _ ≤ _
  rcases hk : t.key with _ | v
  · simp [run_pure]
  simp only [Option.elim, forged_eq, run_map, mean_map]
  refine lockstep h (open_checks (.of a v) o) hQ hN _ _ (fun _ => ind_le_one _) (fun _ _ _ _ => by simp only [mean_const]) ?_
  rintro r r' ⟨e, hT, hr, -⟩
  rw [← e]
  refine ind_mono (And.imp_right fun c => ⟨hT.toBase.sound, ?_⟩)
  unfold Fresh at c
  split_ifs at c ⊢
  · intro hm
    obtain ⟨msg, hmsg, v', hv', hd⟩ := hT.aimed _ hm
    obtain rfl : v = v' := Option.some.inj (hk.symm.trans hv')
    exact c ((mem_checks hr).inj hT.clean hd ▸ hmsg)
  · exact c
end RimeCapped.Levers.Any.Middle
