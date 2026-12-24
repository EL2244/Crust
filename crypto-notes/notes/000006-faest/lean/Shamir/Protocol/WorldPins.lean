import Shamir.Spec.WorldPins
import Shamir.Protocol.Pins
/-! The statements of Shamir/Spec/WorldPins.lean. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Prog hiding pure bind
open List (finRange range)
namespace WorldPins
open Games Lock Broken Pins
variable {n : Nat} {α : Type}

theorem listen_status (c : Fin n) (k heard) (q : Fin n → List Msg) :
    ((listen c k heard).run q).status = if k ≤ (q c).length then .output (heard ++ (q c).take k) else .waiting := by
  induction k generalizing heard q with
  | zero => simp [listen, Proc.run]
  | succ k ih =>
    simp only [listen, Proc.run]
    cases e : q c with
    | nil => rw [ite_eq_right, ite_eq_right (by simp)]; simp [e]
    | cons m l =>
      rw [ite_eq_left]
      · simp [ih, e]
      · simp only [List.all_eq_true]
        intro x _
        by_cases hx : x = c <;> simp [hx, e]

theorem fold_corrupt (corrupt : Members n) (code : Fin n → Bits → Input → Proc n α) {i c} (hi : corrupt i = false) (hc : corrupt c = true)
    (h : List (Action n)) (N : Net n α) (z : N.proc c = none) :
    let M := h.foldl (fun (N : Net n α) a => N.act corrupt code a) N
    M.arrived c i = N.arrived c i ++ queue h c i ∧ M.proc i = (N.proc i).or ((joined h i).map fun x => code i x.1 x.2) := by
  induction h generalizing N with
  | nil => simp [queue, joined]
  | cons a h ih =>
    have ne : ∀ j, corrupt j = false → c ≠ j := fun j hj e => by simp [← e, hc] at hj
    simp only [List.foldl]
    cases a with
    | join j ident input =>
      have := ih (N.act corrupt code (.join j ident input)) (by simp only [Net.act]; rw [ite_eq_right fun x => ne j x.2 x.1]; exact z)
      refine ⟨this.1, this.2.trans ?_⟩
      by_cases e : j = i
      · subst e; cases p : N.proc j <;> simp [Net.act, joined, hi, p]
      · simp [Net.act, joined, e, Ne.symm e]
    | send d j m =>
      have := ih (N.act corrupt code (.send d j m)) (by simp only [Net.act]; split <;> exact z)
      refine ⟨this.1.trans ?_, this.2.trans ?_⟩
      · by_cases e : d = c ∧ j = i
        · obtain ⟨rfl, rfl⟩ := e; simp [Net.act, hc, Net.push, queue]
        · have e' : ¬ (c = d ∧ i = j) := fun x => e ⟨x.1.symm, x.2.symm⟩
          simp only [Net.act, queue, List.filterMap_cons, ite_eq_right e]
          split
          · simp only [Net.push, ite_eq_right e']
          · rfl
      · simp only [Net.act]; split <;> rfl
    | deliver d j =>
      have p : (N.act corrupt code (.deliver d j)).proc = N.proc := by
        simp only [Net.act]; cases ((N.trace d).sent j)[(N.arrived d j).length]? <;> rfl
      have := ih (N.act corrupt code (.deliver d j)) (by rw [p, z])
      refine ⟨this.1.trans ?_, this.2.trans (by rw [p]; rfl)⟩
      simp only [Net.act, queue, List.filterMap_cons]
      by_cases e : d = c
      · subst e; simp [Net.trace, z]
      · cases ((N.trace d).sent j)[(N.arrived d j).length]? with
        | none => rfl
        | some m => simp [Net.push, Ne.symm e]

theorem freely : CorruptMembersSendFreely := fun n corrupt i c k h hi hc => by
  have := fold_corrupt corrupt (fun _ _ _ => listen c k []) hi hc h {} rfl
  simp only [viewAfter, Net.view, Net.trace, this.2]
  cases joined h i with
  | none => simp
  | some x => simp [listen_status, this.1]

theorem speak_sent (j : Fin n) (l) (q : Fin n → List Msg) : ((speak j l).run q).sent j = l := by
  induction l generalizing q with
  | nil => rfl
  | cons m l ih =>
    cases l with
    | nil => simp only [speak, Proc.run, ite_true]; split <;> rfl
    | cons m' l =>
      rw [speak, Proc.run, ite_eq_left (by simp)]
      simp [ih]

theorem rush : CorruptMembersRush := fun n corrupt i c l hi hc => by
  simp [viewAfter, Net.act, Net.view, Net.trace, hi, hc, speak_sent]

theorem fold_deliver (corrupt : Members n) (code : Fin n → Bits → Input → Proc n (List Msg)) {i j l} (r s) (N : Net n (List Msg))
    (p : N.proc i = some (speak j l)) (a : N.arrived i j = l.take s) :
    let M := (List.replicate r (Action.deliver i j)).foldl (fun (N : Net n (List Msg)) a => N.act corrupt code a) N
    M.arrived i j = l.take (s + r) ∧ M.proc = N.proc := by
  induction r generalizing N s with
  | zero => exact ⟨a, rfl⟩
  | succ r ih =>
    have q : (N.act corrupt code (.deliver i j)).proc = N.proc := by
      simp only [Net.act]; cases ((N.trace i).sent j)[(N.arrived i j).length]? <;> rfl
    have := ih (s + 1) (N.act corrupt code (.deliver i j)) (by rw [q, p]) (by
      simp only [Net.act, Net.trace, p, Option.elim, speak_sent, a, List.length_take, List.take_add_one]
      by_cases x : s < l.length
      · simp [Nat.min_eq_left (Nat.le_of_lt x), x, Net.push, a]
      · simp [Nat.min_eq_right (Nat.le_of_not_lt x), Nat.le_of_not_lt x, a])
    simp only [List.replicate_succ, List.foldl]
    exact ⟨this.1.trans (by congr 1; omega), this.2.trans q⟩

theorem scheduled : DeliveryIsScheduled := fun n corrupt i j l k r hi hj ne => by
  let code : Fin n → Bits → Input → Proc n (List Msg) := fun a _ _ => if a = i then speak j l else listen i k []
  have := fold_deliver corrupt code (i := i) (j := j) (l := l) r 0
    ((({} : Net n _).act corrupt code (.join i [] fun _ => [])).act corrupt code (.join j [] fun _ => []))
    (by simp [Net.act, hi, ne, code]) rfl
  simp only [viewAfter, List.foldl, Net.view, Net.trace]
  have pj : ((({} : Net n _).act corrupt code (.join i [] fun _ => [])).act corrupt code (.join j [] fun _ => [])).proc j =
      some (listen i k []) := by simp [Net.act, hj, ne.symm, code]
  rw [this.2, pj, Option.elim, listen_status]
  simp only [code] at this
  simp only [this.1, List.length_take, Nat.zero_add, Nat.le_min, List.nil_append]
  split
  · next x => rw [List.take_take, Nat.min_eq_left x.1]
  · rfl

theorem held : HiddenMeansNotHeld := fun n corrupt s => by
  simp only [hidden, List.all_eq_true, List.mem_finRange, true_imp_iff]
  exact forall_congr' fun i => by cases corrupt i <;> simp

theorem seeds : SeedsMayDiffer := by unfold SeedsMayDiffer; decide +kernel

theorem fromBox : OutputsComeFromTheBox := fun n corrupt R P coins S h i o e => by
  simp only [ideal] at e
  split at e
  · next r _ b => exact ⟨r, b, by cases e; rfl⟩
  all_goals cases e

theorem stops : StopsAreBlind := fun n corrupt R P coins coins' S h x e => by
  refine ⟨by simp only [ideal, e, hide_withInputs], fun i => ?_⟩
  simp only [ideal, e, hide_withInputs]
  revert e
  generalize boxOutput corrupt R P coins' S _ = u, boxOutput corrupt R P coins S h = v
  intro e
  generalize View.status (α := Unit) _ i = s
  cases u <;> cases v <;> cases s <;> first | rfl | cases e

def halted (v : View 3 Output) : Bool := v.status 0 matches .stopped

theorem sulk_loses : StopLeakLoses := fun Φ few sim ε nc re => by
  let acts (b : Bool) := oneActs fun _ => [b]
  have h := (re.close one (.unif 1 fun i => script (fun v => halted v == (i = 1)) (acts (i = 1)) (.deliver 2 0)) few).1
  have right (σ b) : halted (one.real sulk Φ.ids σ ([] ++ acts b ++ [.deliver 2 0])) = b := by cases b <;> rfl
  rw [no_collision nc, real_eq, Frame.idealProb, Broken.ideal_eq] at h
  simp only [val, val_script, right] at h
  rw [avg_congr (g := fun _ => 1) fun σ => ?_, avg_const,
    avg_congr (g := fun _ => 1 / 2) fun σ => (avg_congr (g := fun _ => 1 / 2) fun c => ?_).trans (avg_const _), avg_const] at h
  · grind
  · have e : ([] ++ acts false ++ [Action.deliver 2 0]).map Action.hide = ([] ++ acts true ++ [Action.deliver 2 0]).map Action.hide := rfl
    have b := box_hide (corrupt := one.corrupt) (R := Φ.roles) (P := secretProgram) (coins := c) (S := sim one (cut Φ.ids Φ.length σ))
      (fun _ => rfl) e
    rw [avg_two]
    simp only [show decide ((0 : Fin 2) = 1) = false from rfl, decide_true, ideal, e, b]
    generalize halted _ = x
    cases x <;> simp [ind] <;> decide +kernel
  · exact (avg_congr fun i => ind_true (by simp)).trans (avg_const _)

theorem fair : FairRunsExist := fun n ident input N => by
  refine ⟨_, (finRange n).map fun i => .join i ident (input i),
    List.replicate N ((finRange n).flatMap fun i => (finRange n).map (.deliver i)), rfl, fun i => ?_, by simp, fun g m i j _ => ?_⟩
  · have : ∀ l : List (Fin n), i ∈ l → joined (l.map fun i => .join i ident (input i)) i = some (ident, input i) := fun l m => by
      induction l with
      | nil => cases m
      | cons a l ih =>
        by_cases e : a = i
        · simp [joined, e]
        · have := ih ((List.mem_cons.1 m).resolve_left (Ne.symm e))
          simpa [joined, e] using this
    exact this _ (List.mem_finRange i)
  · rw [(List.mem_replicate.1 m).2]; simp

theorem weight : ExampleRarelyStops := fun via parts b h => by
  rw [San.and_branch h]
  revert via parts
  decide +kernel

end WorldPins

theorem corruptMembersSendFreely : CorruptMembersSendFreely := WorldPins.freely
theorem corruptMembersRush : CorruptMembersRush := WorldPins.rush
theorem deliveryIsScheduled : DeliveryIsScheduled := WorldPins.scheduled
theorem hiddenMeansNotHeld : HiddenMeansNotHeld := WorldPins.held
theorem seedsMayDiffer : SeedsMayDiffer := WorldPins.seeds
theorem outputsComeFromTheBox : OutputsComeFromTheBox := WorldPins.fromBox
theorem stopsAreBlind : StopsAreBlind := WorldPins.stops
theorem stopLeakLoses : StopLeakLoses := WorldPins.sulk_loses
theorem fairRunsExist : FairRunsExist := WorldPins.fair
theorem exampleRarelyStops : ExampleRarelyStops := WorldPins.weight

end Faest.Shamir
