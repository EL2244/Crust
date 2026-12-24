import Gyre.Keyed.Quantum.Proof.ShiftClaims
/-! # The moves that the parties' driver answers itself, in the two runs -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
variable {p : Setup} {π : Primitives} {α β : Type}
variable {δ : Shift p} {z₀ : Seeds p.N π} {T : Table p π} {u : Party p → Party p → Key} {ν : ℕ → Digest} {inlaid : Prop} {m m' : Mem p π}
  {P : Book p.N π → Log p π → Prop} {Q : β → β → Prop}

attribute [local irreducible] column Sim step
theorem Sim.plain_bind {c : Code p π α} (hc : PlainC c) {f' f : α → Code p π β}
    (h : ∀ a P, Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (f' a) (f a) fun r' r _ _ => Q r' r) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (c >>= f') (c >>= f) fun r' r _ _ => Q r' r :=
  (sim_plain δ z₀ T u ν inlaid m m' hc).bind fun _ a _ _ e => by subst e; exact h _ _
theorem Sim.plain_map {c : Code p π α} (hc : PlainC c) {f' f : α → β} (h : ∀ a, Q (f' a) (f a)) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (f' <$> c) (f <$> c) fun r' r _ _ => Q r' r :=
  (sim_plain δ z₀ T u ν inlaid m m' hc).map fun _ a _ _ e => e ▸ h a
theorem sim_start (enc : Use × Digest → Bytes) (mat Γ H E) (keys : Public p.N π) (s : State p π) {D : Sent p π → Prop} (i job c) (hc : s.record = some c) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (drive enc mat Γ H E keys (.start i job) (δ.state s))
      (drive enc mat Γ H E keys (.start i job) s) fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ D r'.1) := by
  have hr : (δ.state s).record = some c := hc
  simp only [drive, hr, hc]
  refine Sim.plain_bind (.each fun _ => .signed ..) fun ok _ => ?_
  have dk : (δ.state s).disk = s.disk := rfl
  have len : (δ.state s).procs.length = s.procs.length := List.length_map _
  simp only [len, State.stored, dk]
  split
  swap; · exact Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩
  refine Sim.ite (fun _ => Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩) fun _ => ?_
  refine Sim.plain_bind (by unfold naming; split; exacts [(PlainC.hash _).map _, (PlainC.hash _).bind fun _ => (PlainC.hash _).map _]) fun _ _ => ?_
  refine Sim.plain_bind (.closedC _) fun _ _ => ?_
  rw [len]
  refine Sim.plain_bind (.ask (x := .nonce s.procs.length i _ _) trivial) fun _ _ => ?_
  refine Sim.plain_bind (.signOn ..) fun _ _ => Sim.pure fun _ _ _ => ⟨?_, .inl rfl⟩
  simp only [Shift.state, List.map_append, List.map_singleton]; rfl
/-- The moves that go on to the step of a process. -/
def Move.Steps : Move p π → Prop
  | .link .. | .certify .. | .endorse .. | .start .. | .status _ | .approve .. | .deal .. | .record _ => False | _ => True
theorem driven_steps (enc : Use × Digest → Bytes) (mat Γ H E) (keys : Public p.N π) {mv : Move p π} (h : Move.Steps mv) (s : State p π) :
    drive enc mat Γ H E keys mv s = s.record.elim (pure ({}, s)) fun c => (s.procs[mv.proc]?).elim (pure ({}, s)) fun x =>
      x.batch.elim (pure ({}, s)) fun b => step enc mat Γ H E c mv.proc x b mv s := by
  unfold drive
  generalize s.record = r, s.procs[mv.proc]? = y
  cases mv <;> first | exact h.elim | (cases r <;> cases y <;> rfl)
theorem driven_record (enc : Use × Digest → Bytes) (mat Γ H E) (keys : Public p.N π) (c' c) (s : State p π) (h : s.record = some c) :
    drive enc mat Γ H E keys (.record c') s = (s.procs[0]?).elim (pure ({}, s)) fun x =>
      x.batch.elim (pure ({}, s)) fun b => step enc mat Γ H E c 0 x b (.record c') s := by
  unfold drive
  rw [h]; simp only [Move.proc]
  cases s.procs[0]? <;> rfl
theorem driven_status (enc : Use × Digest → Bytes) (mat Γ H E) (keys : Public p.N π) (n) (s : State p π) :
    drive enc mat Γ H E keys (.status n) s = (s.procs[n]?).elim (pure ({}, s)) fun x => pure ({
      seen := x.seen.map fun V => (V.rest, V.V), halted := x.halted
      names := (s.disk.filter (·.party = x.party)).map fun k => (k.name, k.rho, k.t) }, s) := by
  unfold drive
  generalize s.record = r; simp only [Move.proc]
  cases r <;> cases s.procs[n]? <;> rfl
theorem driven_approve (enc : Use × Digest → Bytes) (mat Γ H E) (keys : Public p.N π) (n t) (s : State p π) :
    drive enc mat Γ H E keys (.approve n t) s = (s.procs[n]?).elim (pure ({}, s)) fun x => if x.job matches .keygen then pure ({}, s) else
      (fun d => ({}, { s with procs := s.procs.set n { x with approved := some d }, approved := (x.party, (x.key.1, x.key.2.1), t) :: s.approved })) <$>
        hash (.message t) := by
  unfold drive
  simp only [Move.proc]
  rcases s.procs[n]? with _ | x
  · cases s.record <;> rfl
  · simp only [Option.elim_some]; cases x.job <;> rfl
theorem driven_idle (enc : Use × Digest → Bytes) (mat Γ H E) (keys : Public p.N π) (s : State p π) :
    (∀ i job, s.record = none → drive enc mat Γ H E keys (.start i job) s = pure ({}, s)) ∧
    (∀ n M a o, s.record = none ∨ s.procs[n]? = none → drive enc mat Γ H E keys (.deal n M a o) s = pure ({}, s)) ∧
    ∀ c, s.record = none → drive enc mat Γ H E keys (.record c) s = if ∀ i ∉ p.C, (c.keys i).1 = (keys i).1 then
      (fun _ => ({}, { s with record := some c })) <$> each p.N fun i => use (.enrol i (c.keys i).1 (c.keys i).2) else pure ({}, s) := by
  refine ⟨fun i job h => ?_, fun n M a o h => ?_, fun c h => ?_⟩ <;> unfold drive
  · rw [h]
  · rcases h with h | h
    · rw [h]
    · rw [show s.procs[(Move.deal n M a o : Move p π).proc]? = none from h]
      generalize s.record = r; cases r <;> rfl
  · rw [h]
theorem sim_drive (enc : Use × Digest → Bytes) (mat Γ H E) (keys : Public p.N π) (mv : Move p π) (s : State p π) {D : Sent p π → Prop}
    (hd : ∀ n M a o, mv = .deal n M a o → s.record = none ∨ s.procs[n]? = none)
    (hs : ∀ c x b, s.record = some c → s.procs[mv.proc]? = some x → x.batch = some b →
      Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (step enc mat Γ H E c mv.proc (δ.proc x) b mv (δ.state s))
        (step enc mat Γ H E c mv.proc x b mv s) fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ D r'.1)) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (drive enc mat Γ H E keys mv (δ.state s)) (drive enc mat Γ H E keys mv s)
      fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ D r'.1) := by
  have stay {P} {o : Sent p π} {t : State p π} : Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (pure (o, δ.state t)) (pure (o, t))
    fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ D r'.1) := Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩
  have onto : ∀ c, s.record = some c →
      Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P
        (((δ.state s).procs[mv.proc]?).elim (pure ({}, δ.state s)) fun x => x.batch.elim (pure ({}, δ.state s)) fun b =>
          step enc mat Γ H E c mv.proc x b mv (δ.state s))
        ((s.procs[mv.proc]?).elim (pure ({}, s)) fun x => x.batch.elim (pure ({}, s)) fun b => step enc mat Γ H E c mv.proc x b mv s)
        fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ D r'.1) := fun c hc => by
    rw [Shift.state_get]
    rcases hx : s.procs[mv.proc]? with _ | x
    · exact stay
    simp only [Option.map_some, Option.elim_some, Shift.proc_batch]
    rcases hb : x.batch with _ | b
    exacts [stay, hs c x b hc hx hb]
  have hr : (δ.state s).record = s.record := rfl
  by_cases st : Move.Steps mv
  · rw [driven_steps enc mat Γ H E keys st, driven_steps enc mat Γ H E keys st, hr]
    rcases hc : s.record with _ | c
    exacts [stay, onto c hc]
  cases mv
  case link => exact Sim.ite (fun _ => Sim.plain_map (.signOn ..) fun _ => ⟨rfl, .inl rfl⟩) fun _ => stay
  case certify i d => exact Sim.plain_map (.use (x := .sign i (enc (.certificate, d))) trivial) fun _ => ⟨rfl, .inl rfl⟩
  case endorse i name t =>
    show Sim _ _ _ _ _ _ _ _ _ ((s.stored i name).elim _ _) ((s.stored i name).elim _ _) _
    cases s.stored i name
    exacts [stay, Sim.plain_bind (.hash _) fun _ _ => Sim.plain_bind (.signOn ..) fun _ _ => Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩]
  case record c' =>
    rcases hc : s.record with _ | c
    · rw [(driven_idle enc mat Γ H E keys s).2.2 c' hc, (driven_idle enc mat Γ H E keys (δ.state s)).2.2 c' (hr.trans hc)]
      exact Sim.ite (fun _ => Sim.plain_map (.each fun i => .use (x := .enrol i (c'.keys i).1 (c'.keys i).2) trivial) fun _ => ⟨rfl, .inl rfl⟩) fun _ => stay
    · rw [driven_record enc mat Γ H E keys c' c s hc, driven_record enc mat Γ H E keys c' c _ (hr.trans hc)]; exact onto c hc
  case start i job =>
    rcases hc : s.record with _ | c
    · rw [(driven_idle enc mat Γ H E keys s).1 _ _ hc, (driven_idle enc mat Γ H E keys (δ.state s)).1 _ _ (hr.trans hc)]; exact stay
    · exact sim_start enc mat Γ H E keys s i job c hc
  case status n =>
    rw [driven_status, driven_status, Shift.state_get]
    rcases s.procs[n]? with _ | x
    · exact stay
    · simp only [Option.map_some, Option.elim_some, Shift.proc_seen, Shift.proc_halted, Shift.proc_party]; exact stay
  case approve n t =>
    rw [driven_approve, driven_approve, Shift.state_get]
    rcases s.procs[n]? with _ | x
    · exact stay
    simp only [Option.map_some, Option.elim_some, Shift.proc_job, Shift.proc_party, Shift.proc_key]
    refine Sim.ite (fun _ => stay) fun _ => Sim.plain_map (.hash _) fun d => ⟨?_, .inl rfl⟩
    simp only [Shift.state, List.map_set]
    congr 2
    unfold Shift.proc; split <;> simp_all
  case deal n M a o =>
    have h := hd _ _ _ _ rfl
    rw [(driven_idle enc mat Γ H E keys s).2.1 n M a o h, (driven_idle enc mat Γ H E keys (δ.state s)).2.1 n M a o (h.imp id fun h => by rw [Shift.state_get, h]; rfl)]
    exact stay
  all_goals exact (st trivial).elim
theorem driveSim_of (hs : StepSim) : DriveSim := fun p π δ z₀ T u ω enc mat Γ H E m l₀ mv he S L hd =>
  sim_drive enc mat Γ H E z₀.public mv m.state hd fun c x b hc hx hb => hs p π δ z₀ T u ω enc mat Γ H E m l₀ mv c x b he S L hc hx hb
end Gyre.Keyed.Typed.Lifted
