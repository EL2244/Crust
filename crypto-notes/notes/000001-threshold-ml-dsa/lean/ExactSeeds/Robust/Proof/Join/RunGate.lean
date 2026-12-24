import ExactSeeds.Robust.Proof.Join.RunSight
/-! # The gate that a view reads, on both sides -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open Shares (Rg Place Wire)
open Engine (Sight Seen Mem auditing)
open Robust.Proof (spot stepAt hintOf step_tail refuses_spot)
open Robust.Proof.Setup (after_task after_names after_key next_view)
open Robust.Proof.Setup.Congr (Gated gated_check gate_cases step_next arm_gate audit_start)

variable {X : Robust.Proof.Setup} {φ : ℕ → ℕ} {u u' : X.G.Sight} {m : X.G.Mem noRule} {r : Request X.Γ} {l : List X.G.Lay} {a : ℕ} {c : Rg}
  {w : Place X.Γ.σ c}

theorem lay_run (g : X.Grown u) (q : u.task = .run r l) (a : ℕ) :
    (u.seen a).lay = l.getD a (Classical.arbitrary _) ∧ (u.seen a).slot = r.slot a := by
  obtain ⟨u₀, ⟨m, r', l', -, -, i⟩ | ⟨z, zs, g, rfl, -⟩, p⟩ := g
  · rw [after_task p, i] at q
    cases q
    rw [(after_names p a).2.2.2.2.1, (after_names p a).2.2.2.2.2, i]
    exact ⟨rfl, rfl⟩
  · rw [after_task p] at q
    cases q
/-- One position of gates serves both sides. -/
theorem gate_of {s s' : X.G.Seen} {n : ℕ} {e v} (p : spot (r.step e v) = some (a, n)) (k : r.gates[n]? = some s.gate)
    (k' : (onRun φ r).gates[n]? = some s'.gate) : GateOf φ r a s s' := by
  obtain ⟨_, _, _, _, _, _, -, o, -, -, -, -, t⟩ := step_tail p
  simp only [onRun, List.getElem?_map, k, Option.map_some, Option.some.injEq] at k'
  exact ⟨n, o, by rw [List.getD_eq_getElem?_getD, k]; rfl, t, k'.symm⟩
/-- An attempt that closes at the count or at Band holds the gate of the step on which it closed. -/
theorem shut_gate {e y} (g : X.Grown u) (t : X.Takes u e y) {z : X.Shut} (q : X.Shuts u e y z) (o : z.1.Left c w) (d : Gated c w) :
    ∃ n, spot (stepAt (hintOf X.H X.pk) z.1.req z.1.view.dropLast) = some (z.1.a, n) ∧ z.1.req.gates[n]? = some z.2.2.gate := by
  obtain ⟨r, a, i, -, en, f, rfl⟩ := q
  have p : X.After u (X.next u e y) := .single ⟨e, y, t, rfl⟩
  have same : ((X.next u e y).seen a).gate = (u.seen a).gate := by
    refine (gate_cases (u := u) (e := e) (y := y) (a := a)).resolve_right fun ⟨n, _, _, _, j⟩ => ?_
    rw [Robust.Proof.Sched.step_run ((after_key p).1.trans i)] at j
    refine refuses_spot (u := (X.next u e y).view) (g := n) f ?_ (by rw [j]; rfl)
    rw [next_view, Sight.replies, if_pos en, ← List.append_assoc]
    exact List.prefix_append ..
  simp only [List.dropLast_concat, same, ← g.step i]
  unfold Request.Refuses at f
  rw [step_next g t i] at f
  split at f
  · rename_i j
    simp only [Refusal.Left, List.getLast?_concat, j] at o
    split_ifs at o
    · match c, w, o, d with
      | .two, _, _, d | .short, _, _, d => exact d.elim
      | .long, _, o, _ => exact o.elim
    · rcases gated_check o d with j | j <;> cases j
  · rename_i j _
    obtain rfl := f.1
    exact ⟨_, by rw [j]; rfl, g.gate i (.inl j)⟩
  · rename_i j _
    obtain rfl := f.1
    exact ⟨_, by rw [j]; rfl, g.gate i (.inr (.inl ⟨_, j⟩))⟩
  · exact f.elim
/-- So does its audit. -/
theorem audit_at {ys y} (g : X.Grown u) (q : u.task = .audit ys) (p : ys[a]? = some y) (o : y.Left c w) (d : Gated c w) :
    ∃ n, spot (stepAt (hintOf X.H X.pk) y.req y.view.dropLast) = some (y.a, n) ∧ y.req.gates[n]? = some (u.seen a).gate := by
  obtain ⟨z₀, zs, g, rfl, s, f⟩ := audit_start g q
  rw [List.getElem?_map] at p
  obtain ⟨z', p', rfl⟩ := Option.map_eq_some_iff.1 p
  obtain ⟨u₀, u', e, y, i, s', t, b⟩ := f z' (List.mem_of_getElem? p')
  have j : (u.seen a).gate = z'.2.2.gate := by
    have : ((auditing X.t z₀ zs g).seen a).gate = ((z₀ :: zs).getD a z₀).2.2.gate :=
      (arm_gate X.t _ g a).resolve_right fun ⟨_, _, _, i, _⟩ => by cases i
    rw [Robust.Proof.Setup.Congr.audit_gate s rfl, this, List.getD_eq_getElem?_getD, p', Option.getD_some]
  exact j ▸ shut_gate ⟨u₀, .inl i, s'⟩ t b o d

variable (h : Like φ u u') (g : X.Grown u) (g' : X.Grown u')
include h g g'
theorem step_gate (q : u.task = .run r l) {n : ℕ} (p : u.step X.t = .low a n ∨ (∃ D, u.step X.t = .band a n D) ∨
    u.step X.t = .commit .second a n ∨ u.step X.t = .commit .third a n) : GateOf φ r a (u.seen a) (u'.seen a) := by
  have i : u.key = .inl r := by simp only [Sight.key, q]
  have i' : u'.key = .inl (onRun φ r) := by simp only [Sight.key, h.task, q, onTask]
  refine gate_of (e := u.hints X.t) (v := u.view) ?_ (g.gate i p) (g'.gate i' (by rwa [h.step]))
  rw [← Robust.Proof.Sched.step_run i]
  rcases p with p | ⟨_, p⟩ | p | p <;> rw [p] <;> rfl
theorem holds_gate (q : u.task = .run r l) (p : u.Holds X.t a (.plain c w)) (d : Gated c w) : GateOf φ r a (u.seen a) (u'.seen a) :=
  match c, w, p, d with
  | .two, _, _, d | .short, _, _, d | .long, .release _, _, d => d.elim
  | .long, .low _, ⟨_, p⟩, _ => step_gate h g g' q (.inl p)
  | .long, .band _, ⟨_, D, p, _⟩, _ => step_gate h g g' q (.inr (.inl ⟨D, p⟩))
theorem check_gate (q : u.task = .run r l) {x} (p : u.check X.t = some x) : ∃ k a, x = u.test k a ∧ u'.check X.t = some (u'.test k a) ∧
    a < r.attempts.length ∧ (k = .second ∨ k = .third → GateOf φ r a (u.seen a) (u'.seen a)) := by
  have count : u.count = r.attempts.length := by simp only [Sight.count, Sight.key, q, Sum.elim_inl]
  rcases Robust.Proof.Sched.check_iff.1 p with ⟨k, a, n, s, rfl⟩ | ⟨s, f, o, rfl⟩
  · refine ⟨k, a, rfl, Robust.Proof.Sched.check_iff.2 (.inl ⟨k, a, n, h.step _ ▸ s, rfl⟩),
      count ▸ Robust.Proof.Setup.Congr.spot_lt g (g := n) (by rw [s]; rfl), ?_⟩
    rintro (rfl | rfl)
    exacts [step_gate h g g' q (.inr (.inr (.inl s))), step_gate h g g' q (.inr (.inr (.inr s)))]
  · exact ⟨.early, 0, rfl, Robust.Proof.Sched.check_iff.2 (.inr ⟨h.step _ ▸ s, h.full ▸ f, h.mode ▸ o, rfl⟩),
      count ▸ Robust.Proof.Setup.Congr.one_lt o, by simp⟩
theorem audit_gate {ys y} (q : u.task = .audit ys) (p : ys[a]? = some y) (o : y.Left c w) (d : Gated c w) :
    GateOf φ y.req y.a (u.seen a) (u'.seen a) := by
  obtain ⟨n, s, k⟩ := audit_at g q p o d
  obtain ⟨n', s', k'⟩ := audit_at (y := onRefusal φ y) g' (by rw [h.task, q]; rfl) (by rw [List.getElem?_map, p]; rfl)
    ((left_onRefusal y).symm ▸ o) d
  have e : stepAt (hintOf X.H X.pk) (onRun φ y.req) y.view.dropLast = stepAt (hintOf X.H X.pk) y.req y.view.dropLast := by
    unfold stepAt hintOf
    simp only [step_onRun, chalOf_onRun]
  obtain rfl : n = n' := (Prod.mk.inj (Option.some.inj (s.symm.trans ((congrArg spot e).symm.trans s')))).2
  exact gate_of s k k'
end ExactSeeds.Robust.Join.Proof.Runs
