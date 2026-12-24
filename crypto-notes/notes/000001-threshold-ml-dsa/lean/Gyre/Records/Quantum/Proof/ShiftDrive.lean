import Gyre.Records.Quantum.Proof.ShiftParts
/-! # The moves that the parties' driver answers itself, in the two runs -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}
variable {δ : Shift p π} {z₀ : Seeds p.N π} {T : Table p π} {u : LinkKeys π} {f : π.kem.CT → ℕ → Prop} {ν : ℕ → Digest} {inlaid : Prop}
  {m : Mem p π} {P : Book p.N π → Log p π → Prop} (enc : Use × Digest → Bytes)

attribute [local irreducible] column step
theorem PlainC.named (c : Record p π) : PlainC (named c) := (PlainC.hash _).bind fun _ => (PlainC.hash _).map _
theorem PlainC.sound (v : Digest) (c : Record p π) (links : Sigs p π) : PlainC (sound enc v c links) :=
  (PlainC.each fun _ => .ite (.signed ..) (.pure _)).map _
theorem PlainC.enlist (σ : Drawn p π) (disk : List (Held p π)) (i : Party p) (job : Job) (c : Record p π) (links : Sigs p π) :
    PlainC (enlist enc σ disk i job c links) := by
  have held (name next) : PlainC ((find disk i name).elim (Pure.pure none) fun k => do
      let d ← Typed.hash (.key k.rho k.t)
      let task ← Typed.hash (.task job k.committee (some d) next)
      Pure.pure (some (⟨job, task, k.record, k.purpose, k.committee, c, (k.rho, k.t, d), k.root, k.fit⟩ : Duty p π)) : Code p π _) :=
    .elim _ (.pure _) fun _ => (PlainC.hash _).bind fun _ => (PlainC.hash _).bind fun _ => .pure _
  unfold Typed.enlist
  cases job with
  | keygen =>
    exact (PlainC.named c).bind fun _ => (PlainC.sound ..).bind fun _ => .ite (((PlainC.hash _).map _).bind fun _ => .pure _) (.pure _)
  | sign name => exact (held ..).bind fun _ => .pure _
  | reshare name => exact (PlainC.named c).bind fun _ => (PlainC.sound ..).bind fun _ => .ite ((held ..).bind fun _ => .pure _) (.pure _)
theorem PlainC.welcome (σ : Drawn p π) (disk : List (Held p π)) (j : Party p) (who : Record p π) (key : Rho × Vec 6 Fq) (c : Record p π)
    (links : Sigs p π) (sid V : Digest) (gifts : Gifts p π) (n : Unread) : PlainC (welcome enc σ disk j who key c links sid V gifts n) := by
  unfold Typed.welcome
  refine (PlainC.named who).bind fun _ => (PlainC.named c).bind fun _ => ?_
  dsimp only
  split
  · exact (PlainC.sound ..).bind fun _ => .ite (.pure _) ((PlainC.hash _).bind fun _ => (PlainC.hash _).bind fun _ =>
      (PlainC.each fun _ => .elim _ (.pure _) fun _ => (PlainC.hash _).bind fun _ => (PlainC.signed ..).bind fun _ => .pure _).bind fun _ =>
        (PlainC.hash _).bind fun _ => .pure _)
  · exact .pure _
/-- A newcomer's slot holds its key in the record. -/
theorem welcome_slot (σ : Drawn p π) (disk : List (Held p π)) (j : Party p) (who : Record p π) (key : Rho × Vec 6 Fq) (c : Record p π)
    (links : Sigs p π) (sid V : Digest) (gifts : Gifts p π) (n : Unread) :
    Leaves (fun r => ∀ a ∈ r, ∃ e ∈ σ[a.slot.val]?, e.2.2.2 = c.keys j) (welcome enc σ disk j who key c links sid V gifts n) := by
  unfold Typed.welcome
  refine Gyre.Engine.leaves_bind_all _ fun _ => Gyre.Engine.leaves_bind_all _ fun _ => ?_
  dsimp only
  split
  · rename_i b hb
    have hb := List.find?_some hb
    simp only [decide_eq_true_eq] at hb
    obtain ⟨e, he, -, -, hk⟩ := hb
    refine Gyre.Engine.leaves_bind_all _ fun _ => ?_
    split
    · exact nofun
    · exact Gyre.Engine.leaves_bind_all _ fun _ => Gyre.Engine.leaves_bind_all _ fun _ => Gyre.Engine.leaves_bind_all _ fun _ =>
        Gyre.Engine.leaves_bind_all _ fun _ a ha => Option.some.inj ha ▸ ⟨e, he, hk⟩
  · exact nofun
theorem W.of_leaves {z : Seeds p.N π} {c : Code p π α} {R : α → Prop} (h : Leaves R c) (b l) : W T z ν inlaid m c b l fun a _ _ => R a := by
  unfold W walk
  generalize (b, l) = s
  induction c generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact Gyre.Engine.leaves_bind_all _ fun r => ih r.1 (h r.1) r.2

attribute [local irreducible] enlist welcome pick Sheet.seated
variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) [Inhabited π.kem.EK] (keys : Public p.N π)
theorem sim_start (s : State p π) {D : Sent p π → Prop} (i job c links) :
    SimS δ z₀ T u f ν inlaid m P (drive enc mat Γ H E keys (.start i job c links) (δ.state s))
      (drive enc mat Γ H E keys (.start i job c links) s) fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ D r.1) := by
  have len : (δ.state s).procs.length = s.procs.length := List.length_map _
  have dk : (δ.state s).disk = s.disk := rfl
  have sd : (δ.state s).seeds = s.seeds := rfl
  simp only [drive, len, dk, sd, State.stored]
  refine eqB (plainE (PlainC.enlist enc _ _ _ _ _ _)) ?_
  rintro (_ | ⟨d, b⟩)
  · exact Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩
  dsimp only
  refine Sim.ite (fun _ => Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩) fun _ => ?_
  refine eqB (plainE (.closedC _)) fun e => ?_
  rw [len]
  refine eqB (plainE (.ask (x := .nonce s.procs.length i d.task e.1) trivial)) fun _ => ?_
  refine eqB (plainE (.signOn ..)) fun _ => Sim.pure fun _ _ _ => ⟨?_, .inl rfl⟩
  simp only [Shift.state, List.map_append, List.map_singleton]; rfl
theorem sim_receive (hA : Apart z₀) (hin : ¬ inlaid) (s : State p π) (hs : ∀ b : Slot π, ∀ e ∈ s.seeds[b.val]?, (z₀.kem b).1 = e.2.2.2)
    {D : Sent p π → Prop} (j who key c links sid V gifts n)
    (hf : ∀ ct l, f ct l ↔ ∃ b, (z₀.kem b).1 = (Sheet.seated keys c).keys j ∧ Reaches z₀ b ct) :
    SimS δ z₀ T u f ν inlaid m P (drive enc mat Γ H E keys (.receive j who key c links sid V gifts n) (δ.state s))
      (drive enc mat Γ H E keys (.receive j who key c links sid V gifts n) s) fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ D r.1) := by
  have dk : (δ.state s).disk = s.disk := rfl
  have sd : (δ.state s).seeds = s.seeds := rfl
  simp only [drive, dk, sd]
  refine Sim.bind_plain (PlainC.welcome enc _ _ _ _ _ _ _ _ _ _ _) (fun b l _ => W.of_leaves (welcome_slot enc _ _ _ _ _ _ _ _ _ _ _) b l) ?_
  rintro (_ | a) _ _ q
  · exact Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩
  obtain ⟨e, he, hk⟩ := q a rfl
  have hf' (ct l) : f ct l ↔ Reaches z₀ a.slot ct := (hf ct l).trans
    ⟨fun ⟨b, hb, h⟩ => hA.1 (hb.trans ((hs _ e he).trans hk).symm) ▸ h, fun h => ⟨_, (hs _ e he).trans hk, h⟩⟩
  refine eqB (acrossE fun i => ?_) fun got => ?_
  · cases a.gifts i with
    | none => exact Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
    | some g =>
      refine relB (sim_decaps hA a.slot g.2.1) fun K' K q => ?_
      exact eqB (askR (x' := .give K' g.2.1 sid V _ _) (x := .give K g.2.1 sid V _ _) (R := fun a' a => a' = a ∧ True) trivial trivial
        ⟨rd_move_give hin q (hf' ..), trivial⟩) fun _ => Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
  split
  · exact eqM (plainE ((PlainC.signOn ..).map _)) fun _ _ _ => ⟨rfl, .inl rfl⟩
  · exact Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩
/-- The moves that go on to the step of a process. -/
def Move.Steps : Move p π → Prop
  | .draw .. | .certify .. | .endorse .. | .start .. | .receive .. | .status _ | .approve .. | .deal .. => False | _ => True
theorem driven_steps {mv : Move p π} (h : Move.Steps mv) (s : State p π) :
    drive enc mat Γ H E keys mv s = (s.procs[mv.proc]?).elim (pure ({}, s)) fun x =>
      x.batch.elim (pure ({}, s)) fun b => step enc mat Γ H E mv.proc x b mv s := by
  unfold drive
  generalize s.procs[mv.proc]? = y
  cases mv <;> first | exact h.elim | (cases y <;> rfl)
theorem driven_status (n) (s : State p π) :
    drive enc mat Γ H E keys (.status n) s = (s.procs[n]?).elim (pure ({}, s)) fun x => pure ({
      seen := x.seen.map fun V => (V.rest, V.V), halted := x.halted
      names := (s.disk.filter (·.1.party = x.party)).map fun k => (k.1.name, k.1.rho, k.1.t) }, s) := by
  unfold drive
  simp only [Move.proc]
  cases s.procs[n]? <;> rfl
theorem driven_approve (n t) (s : State p π) :
    drive enc mat Γ H E keys (.approve n t) s = (s.procs[n]?).elim (pure ({}, s)) fun x => if x.duty.job matches .sign .. then
      (fun d => ({}, { s with
        procs := s.procs.set n { x with approved := some d }
        approved := (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), t) :: s.approved })) <$> hash (.message t) else pure ({}, s) := by
  unfold drive
  simp only [Move.proc]
  rcases s.procs[n]? with _ | x
  · rfl
  · simp only [Option.elim_some]; cases x.duty.job <;> rfl
theorem driven_idle (s : State p π) (n M a o) (h : s.procs[n]? = none) : drive enc mat Γ H E keys (.deal n M a o) s = pure ({}, s) := by
  unfold drive
  rw [show s.procs[(Move.deal n M a o : Move p π).proc]? = none from h]
theorem sim_drive (mv : Move p π) (s : State p π) {D : Sent p π → Prop} (hd : ∀ n M a o, mv = .deal n M a o → s.procs[n]? = none)
    (hr : ∀ j who key c links sid V gifts n, mv = .receive j who key c links sid V gifts n →
      SimS δ z₀ T u f ν inlaid m P (drive enc mat Γ H E keys mv (δ.state s)) (drive enc mat Γ H E keys mv s)
        fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ D r.1))
    (hs : ∀ x b, s.procs[mv.proc]? = some x → x.batch = some b →
      SimS δ z₀ T u f ν inlaid m P (step enc mat Γ H E mv.proc (δ.proc x) b mv (δ.state s))
        (step enc mat Γ H E mv.proc x b mv s) fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ D r.1)) :
    SimS δ z₀ T u f ν inlaid m P (drive enc mat Γ H E keys mv (δ.state s)) (drive enc mat Γ H E keys mv s)
      fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ D r.1) := by
  have stay {P} {o : Sent p π} {t : State p π} : SimS δ z₀ T u f ν inlaid m P (pure (o, δ.state t)) (pure (o, t))
    fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ D r.1) := Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩
  by_cases st : Move.Steps mv
  · rw [driven_steps enc mat Γ H E keys st, driven_steps enc mat Γ H E keys st, Shift.state_get]
    rcases hx : s.procs[mv.proc]? with _ | x
    · exact stay
    simp only [Option.map_some, Option.elim_some, Shift.proc_batch]
    rcases hb : x.batch with _ | b
    exacts [stay, hs x b hx hb]
  cases mv
  case draw i label origin old f' T' ids =>
    simp only [drive]
    refine eqB (plainE ((PlainC.elim _ (.pure _) fun _ => .hash _).bind fun _ => .hash _)) fun v => ?_
    by_cases h : (i ∉ p.C ∧ i ∈ (seats keys f' T' ids).members) ∧ (∀ x ∈ s.seeds, ¬ (x.1 = i ∧ x.2.1 = v)) ∧ s.seeds.length < π.slots
    · rw [dif_pos h, dif_pos (by exact h)]
      exact eqB (plainE (.use (x := .key _) trivial)) fun _ => eqB (plainE (.signOn ..)) fun _ => Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩
    · rw [dif_neg h, dif_neg (by exact h)]; exact stay
  case certify i d => exact eqM (plainE (.use (x := .sign i (enc (.certificate, d))) trivial)) fun _ _ _ => ⟨rfl, .inl rfl⟩
  case endorse i d key t =>
    simp only [drive]
    exact Sim.ite (fun _ => stay) fun _ =>
      eqB (plainE (.hash _)) fun _ => eqB (plainE (.signOn ..)) fun _ => Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩
  case start i job c links => exact sim_start enc mat Γ H E keys s i job c links
  case receive => exact hr _ _ _ _ _ _ _ _ _ rfl
  case status n =>
    rw [driven_status, driven_status, Shift.state_get]
    rcases s.procs[n]? with _ | x
    · exact stay
    · simp only [Option.map_some, Option.elim_some, Shift.proc_seen, Shift.proc_halted, Shift.proc_party]; exact stay
  case approve n t =>
    rw [driven_approve, driven_approve, Shift.state_get]
    rcases s.procs[n]? with _ | x
    · exact stay
    simp only [Option.map_some, Option.elim_some, Shift.proc_duty, Shift.proc_party]
    refine Sim.ite (fun _ => eqM (plainE (.hash _)) fun d _ _ => ⟨?_, .inl rfl⟩) fun _ => stay
    simp only [Shift.state, List.map_set]
    congr 2
    unfold Shift.proc; split <;> simp_all [Proc.num]
  case deal n M a o =>
    have h := hd _ _ _ _ rfl
    rw [driven_idle enc mat Γ H E keys s n M a o h, driven_idle enc mat Γ H E keys (δ.state s) n M a o (by rw [Shift.state_get, h]; rfl)]
    exact stay
  all_goals exact (st trivial).elim
theorem driveSim_of (hs : StepSim) : DriveSim := fun p π _ δ z₀ T u ω enc mat Γ H E m m₁ m₁' l₀ mv hF hA S L h₁ h₁' hd b l hb => by
  have hin : ¬ ((1 : Stage) = 3) := by decide
  rw [walk_dealt _ _ _ hin h₁, walk_dealt _ _ _ hin (m := δ.mem m) h₁']
  refine sim_drive (f := linkedAt z₀ m.state mv) enc mat Γ H E z₀.public mv m.state hd ?_
    (fun x b hx hb => hs p π δ z₀ T u ω enc mat Γ H E m l₀ mv x b hF hA S L hx hb) b l hb
  rintro j who key c links sid V gifts n rfl
  refine sim_receive enc mat Γ H E z₀.public hA hin m.state (fun b e he => ?_) j who key c links sid V gifts n fun _ _ => Iff.rfl
  obtain ⟨_, h⟩ := (S.seeds b e he).key
  exact h
end Gyre.Records.Typed.Lifted
