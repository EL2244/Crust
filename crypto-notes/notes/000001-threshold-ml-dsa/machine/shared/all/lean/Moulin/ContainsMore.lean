import Moulin.ContainsKit
import Moulin.TTest
import Model.QM.Bridge
/-! Controls: what the games with a clock and with quantum queries add to the static game. A calm end needs no premise on sessions, only second
processes act, ticks only move the time, and a call in superposition reads the oracle of the game and keeps the amplitudes. No theorem uses them. -/
namespace Threshold.Moulin.Contains
open Skel Skel.Q Skel.Dist Orc Classical LazyTools
open E2E (Y)
variable {Q σ : Type} {W : Num → Com} (m : Machine Q σ) (C : Clock) {w : World σ} {t : Time}

/-- **At a calm end the verifier decides**, and without the clock a broken session ends the game. World and time are free here, and no play is shown that is calm and has a broken session. -/
theorem calm_wins (v) (o : Forgery) (f : w.flag = false) (c : Calm W C t) (b : w.Born m o.1.nat) (s : ¬ w.Signed W o.1.nat o.2.1.nat) :
    wonT m W C v o (w, t) = (v o.1.nat o.2.1.nat o.2.2.nat).map (· != some false) ∧ (w.NoGood W → won m W w v o = .ret false) :=
  ⟨by rw [wonT, if_neg (by simp [f]), if_pos ⟨.inl c, b, s⟩], fun n => by rw [won, if_neg (by simp [f]), if_neg fun z => z.1 n]⟩
/-- **Only second processes act.** A start on new coins makes a first process, a call of a first or an expired process leaves the time as it is,
and a clone keeps the time of its start and does not act until it is called. -/
theorem first_idle :
    (∀ p e d a b inp (seed : Octets), (∀ P ∈ w.procs, P.who = p →
        P.task.coins ≠ Octets.nat (seed ++ (List.range 8).map fun i => Fin.ofNat 256 (t.now / C.per / 256 ^ i))) →
      Rets (fun r => r.2.2.acts = t.acts ∧ ∀ x ∈ r.2.2.procs, x ∈ t.procs ∨ x = (t.now, false)) (stepT m W C (w, t) (.base (.start p e d a b inp seed)))) ∧
    (∀ h x e inp msg, t.procs[h]? = some x → x.2 = false ∨ x.1 + C.life ≤ t.now →
      Rets (fun r => r.2.2 = t) (stepT m W C (w, t) (.base (.call h e inp msg)))) ∧
    ∀ h kg x, t.procs[h]? = some x →
      Rets (fun r => r.2.2.acts = t.acts ∧ ∀ y ∈ r.2.2.procs, y ∈ t.procs ∨ y = (x.1, true)) (stepT m W C (w, t) (.base (.copy h kg))) := by
  refine ⟨fun p e d a b inp seed n => ?_, fun h x e inp msg a b => ?_, fun h kg x a => ?_⟩ <;> simp only [stepT]
  · rw [List.any_eq_false.2 fun P z y => (of_decide_eq_true y).elim (n P z)]
    exact rets_map _ fun r => by split; exact ⟨rfl, fun _ => .inl⟩; exact ⟨rfl, fun _ z => by simpa using z⟩
  · rw [a]
    cases w.procs[h]? with
    | none => exact rfl
    | some P =>
      dsimp only
      split
      · exact rfl
      · next l => exact rets_map _ fun r => by rw [b.resolve_right l]; rfl
  · refine rets_map _ fun r => ?_
    rw [List.getD_eq_getElem?_getD, a]
    split; exact ⟨rfl, fun _ => .inl⟩; exact ⟨rfl, fun _ z => by simpa using z⟩
/-- **A command adds at most one act**, of the party of its process at the present time; commands other than Start, Call and Copy leave the time as it is. -/
theorem acts_few :
    (∀ p e d a b inp seed, Rets (fun r => r.2.2.acts ⊆ (p, t.now) :: t.acts) (stepT m W C (w, t) (.base (.start p e d a b inp seed)))) ∧
    (∀ h P e inp msg, w.procs[h]? = some P → Rets (fun r => r.2.2.acts ⊆ (P.who, t.now) :: t.acts) (stepT m W C (w, t) (.base (.call h e inp msg)))) ∧
    ∀ c, (match c with | .start .. | .call .. | .copy .. => False | _ => True) → Rets (fun r => r.2.2 = t) (stepT m W C (w, t) (.base c)) := by
  have s : ∀ x, t.acts ⊆ x :: t.acts := fun x => List.subset_cons_self ..
  refine ⟨fun p e d a b inp seed => ?_, fun h P e inp msg a => ?_, fun c k => ?_⟩
  · simp only [stepT]
    refine rets_map _ fun r => ?_
    dsimp only
    split
    · exact s _
    · dsimp only; split; exact List.Subset.refl _; exact s _
  · simp only [stepT, a]
    cases t.procs[h]? with
    | none => exact s _
    | some x =>
      dsimp only
      split
      · exact s _
      · refine rets_map _ fun r => ?_
        dsimp only; split; exact List.Subset.refl _; exact s _
  · cases c <;> first | exact k.elim | exact rets_map _ fun _ => rfl
/-- **A tick moves the time and nothing else**, at each time below 2^64. -/
theorem tick_moves (d : Nat) (h : t.now + d < 2 ^ 64) : stepT m W C (w, t) (.tick d) = .ret (.seen [], w, { t with now := t.now + d }) := by
  simp only [stepT, if_pos h]
/-- A play in which no second process has acted is calm. -/
theorem calm_start (hW : ∀ d, (W d).Fit) (h : t.acts = []) : Calm W C t := fun d u => by
  have a : ((List.range (W d).N).filter fun i => i ∈ (W d).bad ∨ ∃ v, u ≤ v ∧ v < u + max C.per C.life ∧ ((d, i), v) ∈ t.acts).length ≤ (W d).bad.length :=
    List.Nodup.length_le_of_subset (List.nodup_range.filter _) fun i z => by simpa [h] using (List.mem_filter.1 z).2
  have := hW d
  unfold Com.Fit at this
  omega

variable (R : Reg XQ Y)
theorem sum_at (o : R.B) (c : Rat) : lsum R.uB (fun b => if b = o then c else 0) = c :=
  (lsum_congr fun _ _ => by simp only [eq_comm]).trans (lsum_ite_eq R.nodup (R.all o) fun _ => c)
/-- The measurement in the basis. -/
noncomputable def basis : Ins R R.B where
  l := R.uB
  M o b c := if c = o then (if b = o then 1 else 0) else 0
  le v := by
    have a : ∀ o b, R.app (fun b c => if c = o then (if b = o then 1 else 0) else 0) v b = if b = o then v o else 0 := fun o b => by
      unfold Reg.app
      rw [lsum_congr (g := fun c => if c = o then (if b = o then v o else 0) else 0) fun c _ => by split <;> (try split) <;> simp [*],
        sum_at]
    refine Rat.le_trans (b := lsum R.uB fun o => v o * v o) (lsum_le fun o _ => ?_) Rat.le_refl
    unfold Reg.nrm
    rw [lsum_congr (g := fun b => if b = o then v o * v o else 0) fun b _ => by rw [a]; split <;> simp, sum_at]
theorem basis_law (x : R.B) (g : R.B → Rat) : ((basis R).law fun b => if b = x then 1 else 0).E g = g x := by
  have n : ∀ (y : R.B) (c : Rat), R.nrm (fun b => if b = y then c else 0) = c * c := fun y c => by
    unfold Reg.nrm
    rw [lsum_congr (g := fun b => if b = y then c * c else 0) fun b _ => by by_cases z : b = y <;> simp [z], sum_at]
  have a : ∀ o, R.app ((basis R).M o) (fun b => if b = x then 1 else 0) = fun b => if b = o then (if o = x then 1 else 0) else 0 := fun o => funext fun b => by
    unfold Reg.app basis
    rw [lsum_congr (g := fun c => if c = o then (if b = o then (if o = x then 1 else 0) else 0) else 0) fun c _ => by
      dsimp only; split <;> (try split) <;> simp [*], sum_at]
  unfold E Ins.law
  simp only [lsum_map, a, n]
  rw [lsum_congr (g := fun o => if o = x then g x else 0) fun o _ => by by_cases z : o = x <;> simp [z] <;> grind]
  exact sum_at R x _
/-- With or without one call on the first basis state, the play measures its register. -/
noncomputable def peek (call : Bool) : QP R (Cmd XQ) Ans R.B := if call then .qry [] (.meas (basis R) .ret) else .meas (basis R) .ret
/-- **A quantum call is allowed, costs one query and no move, and reads the oracle O of the game.** -/
theorem peek_reads (m : Machine XQ σ) (O : XQ → Y) (g : R.B → Rat) :
    (Plain (peek R true) ∧ (peek R true).Budget Cmd.isXof 1 1 ∧ (peek R true).Budget Cmd.isCall 0 0) ∧
    (under O (((peek R true).den asXof).via (step m W) w)).E (fun r => g r.1) = g (R.act (O (R.pt R.b0)) R.b0) ∧
    (under O (((peek R false).den asXof).via (step m W) w)).E (fun r => g r.1) = g R.b0 := by
  have r : Gives O (readAll R.y0 R.pts) (Br.rd R.y0 O R.pts) := by
    induction R.pts with
    | nil => exact rfl
    | cons x l ih => exact ih.map _
  have v : R.orc (over [] (Br.rd R.y0 O R.pts)) R.v0 = fun b => if b = R.act (O (R.pt R.b0)) R.b0 then 1 else 0 := funext fun b => by
    have e : over [] (Br.rd R.y0 O R.pts) (R.pt b) = O (R.pt b) := Br.rd_mem _ _ (List.mem_map.2 ⟨b, R.all b, rfl⟩)
    simp only [Reg.orc, Reg.v0, e]
    refine ite_congr (propext ⟨fun z => ?_, fun z => ?_⟩) (fun _ => rfl) fun _ => rfl
    · rw [← z, R.pt_act, R.act_act]
    · rw [z, R.pt_act, R.act_act]
  refine ⟨⟨⟨rfl, fun _ => trivial⟩, ⟨Nat.le_refl _, fun _ => trivial⟩, Nat.le_refl _, fun _ => trivial⟩, ?_, ?_⟩ <;>
    rw [QP.den, pvia_bind, lift_step, Orc.map_bind', under_bind, gives_under r] <;>
    simp only [peek, if_true, Bool.false_eq_true, if_false, QP.born, Prog.via, under_coin, under_ret]
  · rw [v, basis_law]
  · exact basis_law R R.b0 g
/-- One bit, which the call flips unless the first byte of the answer at p is 0. -/
def oneBit (p : XQ) : Reg XQ Y where
  B := Bool
  uB := [false, true]
  nodup := by decide
  all b := by cases b <;> simp
  b0 := false
  y0 _ := 0
  pt _ := p
  act y b := if y 0 = 0 then b else !b
  act_act y b := by split <;> simp
  pt_act _ _ := rfl
/-- The rotation with cosine 3/5, and its inverse. -/
def turn (p : XQ) (back : Bool) : Ins (oneBit p) Unit where
  l := [()]
  M _ (b c : Bool) := if b = c then 3 / 5 else if b = back then -4 / 5 else 4 / 5
  le v := by
    cases back <;> simp [lsum, Reg.nrm, Reg.app, oneBit] <;> grind
/-- Rotate, call the oracle, rotate back and measure. -/
noncomputable def wave (p : XQ) : QP (oneBit p) (Cmd XQ) Ans Bool :=
  .meas (turn p true) fun _ => .qry [] (.meas (turn p false) fun _ => .meas (basis (oneBit p)) .ret)
/-- **A call in superposition keeps the amplitudes and their signs.** The bit ends at 0 with chance 1 or 576/625; with a measurement at the call it would be 337/625 or 288/625. -/
theorem wave_keeps (m : Machine XQ σ) (O : XQ → Y) (p : XQ) : Plain (wave p) ∧
    (under O (((wave p).den asXof).via (step m W) w)).E (fun r => ind (!r.1)) = if O p 0 = 0 then 1 else 576 / 625 := by
  have r : Gives O (readAll (oneBit p).y0 (oneBit p).pts) (Br.rd (oneBit p).y0 O (oneBit p).pts) := by
    induction (oneBit p).pts with
    | nil => exact rfl
    | cons x l ih => exact ih.map _
  have e : over [] (Br.rd (oneBit p).y0 O (oneBit p).pts) p = O p := Br.rd_mem _ _ (List.mem_map.2 ⟨false, (oneBit p).all false, rfl⟩)
  refine ⟨fun _ => ⟨rfl, fun _ _ => trivial⟩, ?_⟩
  rw [QP.den, pvia_bind, lift_step, Orc.map_bind', under_bind, gives_under r]
  simp only [wave, QP.born, Prog.via, under_coin, under_ret]
  generalize over [] (Br.rd (oneBit p).y0 O (oneBit p).pts) = h at e
  simp only [E, Ins.law, turn, basis, lsum, Reg.nrm, Reg.app, Reg.orc, Reg.v0, oneBit, e, List.map]
  split <;> simp [ind] <;> grind
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.calm_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.calm_wins
/-- info: 'Threshold.Moulin.Contains.first_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.first_idle
/-- info: 'Threshold.Moulin.Contains.peek_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.peek_reads
/-- info: 'Threshold.Moulin.Contains.acts_few' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.acts_few
/-- info: 'Threshold.Moulin.Contains.tick_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.tick_moves
/-- info: 'Threshold.Moulin.Contains.calm_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.calm_start
/-- info: 'Threshold.Moulin.Contains.wave_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.wave_keeps
/-- info: 'Threshold.Moulin.calm_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.calm_apart
/-- info: 'Threshold.Moulin.not_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.not_calm
