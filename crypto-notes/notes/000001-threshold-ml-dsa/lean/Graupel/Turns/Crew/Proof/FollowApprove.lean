import Graupel.Turns.Crew.Proof.FollowOracles
/-! # Graupel by turns: refusals and approvals keep the relation -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Finset Function Common Common.Threshold Common.Hop
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {g : (c : Cells) → c.Ans} {table : Table} {handle : Digest}
  {c w : Config (scheme F Z)} {u u' : Late} {γ γ' : Ghost E} {d : Low F Z} {side : Side E}

theorem firstOf_grown {l l' : List (Bytes × Bytes)} {μ m x y} (h : (μ, m) ∈ l) (p : l <+: l') : firstOf l' μ x = firstOf l μ y := by
  obtain ⟨t, rfl⟩ := p
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun e : Bytes × Bytes => decide (e.1 = μ))).2 ⟨_, h, by simp⟩)
  simp only [firstOf, List.find?_append, e, Option.some_or, Option.map_some, Option.getD_some]
theorem Stands.grown {c' : Config (scheme F Z)} {i r x y} (h : Stands F Z C table handle c u γ i r x y)
    (seen : ∀ e ∈ γ.opened, (e.μ, e.msg) ∈ γ.seen) (grow : Grows u γ u' γ') (log : c.log.events ⊆ c'.log.events) :
    Stands F Z C table handle c' u' γ' i r x y := by
  rcases x with cmd | x
  · exact h.imp_right fun ⟨e, he, a, b, k, o⟩ => ⟨e, grow.opened he, a, b, by rw [k, firstOf_grown (seen e he) grow.seen], o⟩
  · exact ⟨h.1, fun o v a b => let ⟨⟨v', m⟩, e, he, p, q, op⟩ := h.2.1 o v a b
      ⟨⟨v', log m⟩, e, grow.opened he, p, q, fun k n => grow.sent (op k n)⟩, fun o v a b => (h.2.2 o v a b).imp fun _ m => log m⟩
theorem corrupt_step {S : Scheme types Oracle Oracle.Ans} (w : Log S) (i r x y n j) : (w.add (.step i r x y n)).Corrupt j ↔ w.Corrupt j :=
  ⟨fun m => (List.mem_cons.1 m).elim nofun id, List.mem_cons_of_mem _⟩
/-- A step by turns that Graupel's game does not see, and that adds no record. -/
theorem Logs.unseen (h : Logs F Z C table handle c u γ d) (seen : ∀ e ∈ γ.opened, (e.μ, e.msg) ∈ γ.seen) (grow : Grows u γ u' γ')
    (same : γ'.opened = γ.opened) (i r x y) (new : ∀ z, .approval z ∈ u'.sent → .approval z ∈ u.sent ∨ ∃ D msg v,
      x = .inl (.sign ⟨holding Z table.pk, z.signers, msg, .approval z.rid D⟩) ∧ y.1 = .approvals v ∧ z.lo = min i z.receiver ∧
      z.hi = max i z.receiver ∧ i ≠ z.receiver ∧ (z.μ, msg) ∈ γ'.seen) :
    Logs F Z C table handle (after F Z c i r x y) u' γ' d where
  pub := h.pub
  corrupt := ⟨fun j => (corrupt_step ..).trans (h.corrupt.1 j), h.corrupt.2⟩
  quiet := fun _ _ _ _ _ m => (List.mem_cons.1 m).elim (fun e => by cases e; rfl) (h.quiet _ _ _ _ _)
  started := fun j r t s => let ⟨t', o, n, m⟩ := h.started j r t s; ⟨t', o, n, List.mem_cons_of_mem _ m⟩
  blocks := h.blocks.trans (blocks_add ..)
  attempts := h.attempts.trans (attempts_add _ _)
  events := fun j r x y n m => (h.events j r x y n m).imp_right fun s => s.grown seen grow (List.subset_cons_self ..)
  records := fun e he => let ⟨cmd, m, k, a, b, q⟩ := h.records e (same ▸ he); ⟨cmd, m, k, a, List.mem_cons_of_mem _ b, q⟩
  unique := same ▸ h.unique
  approvals := fun z m => (new z m).elim (fun m => let ⟨j, run, D, msg, v, a, lo, hi, ne, s⟩ := h.approvals z m
      ⟨j, run, D, msg, v, List.mem_cons_of_mem _ a, lo, hi, ne, grow.seen.subset s⟩)
    fun ⟨D, msg, v, ex, ey, q⟩ => ⟨i, r, D, msg, v, List.mem_cons.2 (.inl (by cases ex; rw [← ey]; rfl)), q⟩
theorem grows_same : Grows u γ u γ := ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.prefix_refl _⟩
/-- A step that changes no party's state. -/
theorem Rel.unseen (h : Rel F Z C g table handle c u γ d w side) (i r x y) {sent seen}
    (sound : Sound F Z C handle c.state { u with sent := sent } { γ with seen := seen })
    (logs : Logs F Z C table handle (after F Z c i r x (y, c.state i)) { u with sent := sent } { γ with seen := seen } d)
    (mu : ∀ y ∈ seen, y.1 = muOf g table.pk y.2) :
    Rel F Z C g table handle (after F Z c i r x (y, c.state i)) { u with sent := sent } { γ with seen := seen } d
      (after F Z w i r x (y, w.state i)) { side with sent := sent, seen := seen } := by
  have a : (after F Z c i r x (y, c.state i)).state = c.state := update_eq_self ..
  have b : (after F Z w i r x (y, w.state i)).state = w.state := update_eq_self ..
  refine ⟨congrArg (Log.add · _) h.log, logs, ?_, ?_, ?_, ?_, ?_, ⟨h.same.1, rfl, h.same.2.2.1, rfl⟩, h.hashed, ?_, h.flipped, mu⟩ <;>
    simp only [a, b]
  exacts [sound, h.sizes, h.lowered, h.copies, h.views, h.below]
theorem Rel.refusing (h : Rel F Z C g table handle c u γ d w side) (i r x) : Rel F Z C g table handle
    (after F Z c i r x (.other .refused, c.state i)) u γ d (after F Z w i r x (.other .refused, w.state i)) side := by
  have := h.unseen i r x (.other .refused) (sent := u.sent) (seen := γ.seen) h.sound
    (h.logs.unseen (fun e he => (h.sound.records e he).2.2.2.2.2.2.2.1) grows_same rfl _ _ _ _ fun _ => .inl) h.seen
  rwa [← h.same.2.1, ← h.same.2.2.2, show ({ u with sent := side.sent } : Late) = u by rw [h.same.2.1],
    show ({ γ with seen := side.seen } : Ghost E) = γ by rw [h.same.2.2.2]] at this
/-- A step is simulated if each input that the party takes is. -/
theorem sim_of {i r x} (h : ∀ c u γ d l w side y (X : Option (Output × List (Note types)) × _ → ℝ≥0∞)
      (X' : Option (Output × List (Note types)) × _ → ℝ≥0∞), Rel F Z C g table handle c u γ d w side → Allowed F Z c.log i r x →
      i ∉ C → input Z (c.state i : State E).secrets x = some y → (∀ r s' t', Tied F Z C g table handle s' t' → X (r, s') ≤ X' (r, t')) →
      (∀ y, X y ≤ 1) → (∀ r (t' : Right F Z), ¬ Apart F.toPrimitives t'.1.2.hashed → 1 ≤ X' (r, t')) →
      avg (fixed g (Ghost.act F Z C call lowCell r y (c.state i) (u, γ))) (fun a => X (some (a.1.1, []), after F Z c i r x a.1, a.2)) ≤
        under C g (act C r y (w.state i) side) (d, l) fun a s => X' (some (a.1.1, []), (after F Z w i r x a.1, a.2), s)) :
    Sim F Z C g table handle (.step i r x) := fun ⟨c, u, γ⟩ ⟨⟨w, side⟩, d, l⟩ X X' rel le one bad => by
  have rel : Rel F Z C g table handle c u γ d w side := rel
  rw [right_eq, leftHost]
  erw [hosting_step, hosting_step]
  rw [rel.log]
  split_ifs with ok
  swap
  · refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (under_pure ..).symm)
    exact le _ (c, u, γ) ((w, side), d, l) rel
  have hi : i ∉ C := fun m => ok.1 ((rel.logs.corrupt.1 i).2 m)
  have same : input Z (w.state i : State E).secrets x = input Z (c.state i : State E).secrets x :=
    input_same Z (by rw [rel.copy g hi]; rfl) (by rw [rel.copy g hi]; rfl) x
  erw [under_map, fixed_map, avg_map, same]
  cases e : input Z (c.state i : State E).secrets x with
  | none =>
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (under_pure ..).symm)
    exact le _ (_, u, γ) ((_, side), d, l) (rel.refusing i r x)
  | some y => exact h c u γ d l w side y X X' rel ok hi e le one bad
theorem under_digest (pk msg) (s : Under F Z) (X) : under C g (digest (fun y => ask (.H y)) pk msg) s X = X (muOf g pk msg) s :=
  under_calm C g (p := digest (fun y => ask (.H y)) pk msg) (fun _ _ => trivial) (only_digest (fun _ => calm_ask _) ..) ..
theorem input_approval {p x S rid D msg} (h : input Z p x = some (.approval S rid D msg)) :
    x = .inl (.sign ⟨holding Z p.table.pk, S, msg, .approval rid D⟩) := by
  unfold input at h
  split at h <;> first | (split_ifs at h with e; cases h; rw [e]) | (split_ifs at h; cases h) | cases h
theorem approvings : Approvings := fun keeps _ _ E F Z C g table handle i r x kind =>
    sim_of fun c u γ d l w side y X X' h ok hi e le _ _ => by
  obtain ⟨S, rid, D, msg, rfl⟩ := kind _ y e
  have kept := eval_leaves ((keeps E F Z C _ _ call lowCell handle c.state u γ h.sound).2 i hi r (.approval S rid D msg) nofun) g
  simp only [Ghost.act, Late.approval, act, Common.via_self, h.copy g hi] at kept ⊢
  by_cases test : Z.Approves (c.state i : State E).secrets.id S D
  swap
  · rw [if_neg test, if_neg (show ¬ Z.Approves (bareSecrets C _).id S D from test), under_pure]
    exact (avg_pure ..).trans_le (le _ (_, u, γ) ((_, side), d, l) (h.refusing i r x))
  obtain ⟨id, hd⟩ := h.sound.secrets i hi
  rw [if_pos test] at kept
  rw [if_pos test, if_pos (show Z.Approves (bareSecrets C _).id S D from test), under_bind, under_digest, under_bind,
    show (fun j => approvalValue (bareSecrets C (c.state i : State E).secrets) rid S _ j j) =
      fun j => approvalValue (c.state i : State E).secrets rid S _ j j from rfl,
    under_valued g _ (valued_among _ fun _ => valued_approval ..), under_pure, fixed_eval g, avg_pure]
  swap
  · exact noDraw_map _ (noDraw_bind (p := digest ..) (fun _ _ => trivial) fun _ => noDraw_bind
      (noDraw_via (valued_among _ fun _ => valued_approval ..).2 (noDraw_answers _)) fun _ => trivial)
  simp only [eval_map, eval_bind, eval_pure, Option.elim_some] at kept ⊢
  have mu : eval g (digest (fun y => oraCell (.H y)) (c.state i : State E).secrets.table.pk msg) = muOf g table.pk msg := by
    rw [(h.sizes i hi).1]; rfl
  rw [mu] at kept ⊢
  rw [show (bareSecrets C (c.state i : State E).secrets).table = table from (h.sizes i hi).1, h.same.2.1, h.same.2.2.2]
  refine le _ (_, _, _) ((_, _), d, l) (h.unseen i r x _ (by have := kept.1; erw [update_eq_self] at this; exact this) (h.logs.unseen (fun e he => (h.sound.records e he).2.2.2.2.2.2.2.1)
    kept.2.1 rfl _ _ _ _ fun z m => ?_) fun y m => ?_)
  · refine (List.mem_append.1 m).symm.imp_right fun m => ?_
    obtain ⟨j, hj, ez⟩ := List.mem_map.1 m
    cases ez
    exact ⟨D, msg, _, by rw [input_approval e, (h.sizes i hi).1], rfl, by rw [id], by rw [id],
      fun v => test.2.2.2.1 (by rw [id, v]; exact (mem_sdiff.1 (mem_toList.1 hj)).1), by simp⟩
  · exact (List.mem_append.1 m).elim (h.seen y) fun m => by rw [List.mem_singleton.1 m]
end Graupel.Turns.Crew.Follow
