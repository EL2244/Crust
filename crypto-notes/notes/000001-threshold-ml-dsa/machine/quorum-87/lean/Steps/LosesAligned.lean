import Steps.LosesFree
import Adaptive.LosesAligned
import Steps.SideStmt
/-! Controls: where a program answers in the place of the binaries, the statements on last calls bound its games on strings of the stated sizes.
No theorem uses them. -/
namespace Threshold.Moulin.Toy
open Skel Skel.Dist Lang Processor Control Classical
open E2E (Y tab encRespPt partPt)

variable {ι α : Type} {B : ι → Binary Entry} {code code' : Entry → Lang.Proc} {x : ι × Caller Entry} {W : Num → Com}
/-- The play A, with all calls on the binary and under the calling program x. -/
def lastOn (x : ι × Caller Entry) (A : Prog (Cmd XQ) Ans (List α)) : Prog (CmdOn ι) Ans (List (α × ι × Caller Entry)) := (A.map (·.map (·, x))).mapQ (·, x)
theorem via_out {Q A τ β : Type} (st : τ → Q → Orc (A × τ)) (f : α → β) : ∀ (T : Prog Q A α) (s : τ), (T.map f).via st s = (T.via st s).map fun r => (f r.1, r.2)
  | .ret _, _ => rfl
  | .ask q k, s => (congrArg (st s q).bind (funext fun r => via_out st f (k r.1) r.2)).trans (Orc.bind_map' ..).symm
  | .coin d k, s => congrArg (Prog.coin d) (funext fun b => via_out st f (k b) s)
theorem map_none : ∀ T : Orc (List α), T.map ([] ++ ·) = T
  | .ret _ => rfl
  | .ask q k => congrArg (Prog.ask q) (funext fun a => map_none (k a))
  | .coin d k => congrArg (Prog.coin d) (funext fun a => map_none (k a))
theorem answers_tag (m : Machine XQ Store) (w : World Store) : ∀ l, Free.answersBy (fun _ => m) w (l.map (·, x)) = answers m w l
  | [] => rfl
  | y :: l => by
    simp only [List.map_cons, Free.answersBy, answers_tag m w l, answers]
    split
    · rw [bind_assoc']; rfl
    · exact map_none _
theorem tries_tag (m : Machine XQ Store) (w : World Store) (e pts) : ∀ l, Free.triesBy (fun _ => m) w e pts (l.map (·, x)) = tries m w e pts l
  | [] => rfl
  | y :: l => by
    simp only [List.map_cons, Free.triesBy, tries_tag m w e pts l, tries]
    split
    · simp only [bind_assoc']; rfl
    · exact map_none _
theorem call_fits (hx : x.2.Ok (B x.1) code) {h e} {a b : Octets} (k : a.length ≤ 2 ^ 31 ∧ b.length ≤ 2 ^ 31) : off B code (.call h e a b, x) = 0 :=
  fit_zero hx (by simpa using k)

/-- Each output of the play has S. -/
def Outs {Q A : Type} (S : α → Prop) : Prog Q A α → Prop
  | .ret a => S a
  | .ask _ k => ∀ a, Outs S (k a)
  | .coin _ k => ∀ b, Outs S (k b)
theorem outs_then {Q A τ : Type} {S : α → Prop} (st : τ → Q → Orc (A × τ)) {f f' : α × τ → Orc Bool} (h : ∀ r, S r.1 → f r = f' r) :
    ∀ {T : Prog Q A α}, Outs S T → ∀ s, (T.via st s).bind f = (T.via st s).bind f'
  | .ret a, o, s => h (a, s) o
  | .ask q k, o, s => by simp only [Prog.via, bind_assoc', fun a => outs_then st h (o a)]
  | .coin d k, o, s => congrArg (Prog.coin d) (funext fun b => outs_then st h (o b) s)
theorem map_iff {T : Orc α} {c : Prop} (z : c) {p p' : α → Prop} {i : ∀ l, Decidable (True ∧ p l)} {i' : ∀ l, Decidable (c ∧ p' l)} (h : ∀ l, p l ↔ p' l) :
    (T.map fun l => @decide (True ∧ p l) (i l)) = T.map fun l => @decide (c ∧ p' l) (i' l) :=
  congrArg (Prog.map · T) (funext fun l => decide_eq_decide.2 ⟨fun y => ⟨z, (h l).1 y.2⟩, fun y => ⟨trivial, (h l).2 y.2⟩⟩)
/-- The budgets, no call outside the premise on callers, and last calls on strings u, v of at most 2^31 bytes. -/
def Kept (B : ι → Binary Entry) (code : Entry → Lang.Proc) (x : ι × Caller Entry) (u v : α → Octets) (A : Prog (Cmd XQ) Ans (List α)) (q n k r g : Nat) : Prop :=
  Outs (∀ y ∈ ·, (u y).length ≤ 2 ^ 31 ∧ (v y).length ≤ 2 ^ 31) A ∧ A.Budget (fun c => off B code (c, x)) 0 ∧ A.Budget Cmd.isXof q ∧ A.Budget Cmd.isCall n ∧
    A.Budget Cmd.isMake k ∧ A.Budget Cmd.isKeyRun r ∧ A.Budget Cmd.isKeygen g
theorem outs_rally {S : List α → Prop} {M : Meet} {L pts} {f : List Y → Nat × Nat → α} (h : ∀ ys, S ((slots 0 L).map (f ys))) : Outs S (rally M W L pts f) := by
  have a : ∀ (l : List Bytes) (g : List Y → List α), (∀ ys, S (g ys)) → Outs S (peer (fun ys => .ret (g ys)) l) := fun l => by
    induction l with
    | nil => exact fun _ z => z _
    | cons u l ih => exact fun g z => fun | .y y => ih (fun ys => g (y :: ys)) (fun _ => z _) | .seen _ => fun b => nomatch b
  have b : ∀ (k : Prog (Cmd XQ) Ans (List α)), Outs S k → ∀ l n, Outs S (gather M k n l) := fun k z l => by
    induction l with
    | nil => exact fun _ => z
    | cons i l ih => exact fun _ _ _ _ => ih _
  have c : ∀ (k : Prog (Cmd XQ) Ans (List α)), Outs S k → ∀ l, Outs S (keys M.d k l) := fun k z l => by
    induction l with
    | nil => exact z
    | cons i l ih => exact fun _ _ => ih
  exact c _ (b _ (a _ _ h) ..) _
/-- **The plays of the controls are kept**, with their queries to the oracles. -/
theorem rally_kept (hx : x.2.Ok (B x.1) code) {M : Meet} (hM : M.a < 2 ^ 31 ∧ M.task.length ≤ 2 ^ 31 ∧ M.ns.length ≤ 2 ^ 31) {L pts} {f : List Y → Nat × Nat → α}
    {u v : α → Octets} (hf : ∀ ys y, (u (f ys y)).length ≤ 2 ^ 31 ∧ (v (f ys y)).length ≤ 2 ^ 31) : let N := (W M.d).N
    Kept B code x u v (rally M W L pts f) pts.length (2 * N + 3 * L.length) N L.length L.length := by
  have z := fun l => fit_zero hx (l := l)
  refine ⟨outs_rally fun ys => List.forall_mem_map.2 fun y _ => hf ys y, (keys_budget (a := 0) (b := 0) (fun _ => z [] nofun) (fun _ _ => rfl)
    (gather_budget (x := 0) (y := 0) (z := 0) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) (peer_budget (x := 0) (fun _ => rfl) pts _) L 0) _).mono (by omega), rally_budget⟩ <;>
    (simp only [off, Nat.div_eq_of_lt hM.1, Nat.add_zero, Nat.zero_div]; exact z _ (by simp; omega))
/-- Their last strings are short. -/
theorem lasts_short (M : Meet) (ys : List Y) (i : Nat) {j : Nat} (hj : j ≤ 2) (inp : Octets) (a b z) : (octets (M.pair a b i)).length ≤ 2 ^ 31 ∧
    (octets (shut z (flatY ys) i)).length ≤ 2 ^ 31 ∧ (octets (M.part W inp j a (flatY ys) i)).length ≤ 2 ^ 31 := by
  have h : (holders M.task.nat).length ≤ 256 := Nat.le_trans (List.length_take_le ..) (by
    rw [List.getD_eq_getElem?_getD, Octets.nat, List.getElem?_map]
    cases M.task[66]? with
    | none => decide
    | some v => exact Nat.le_of_lt v.isLt)
  have w : wholes inp.nat ≤ 6 := List.length_filter_le ..
  simp only [octets, List.length_map, Meet.pair, shut, Meet.part, List.length_append, List.length_replicate, List.length_zipWith, length_encP, text_length, lenP,
    List.length_cons, List.length_nil]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> omega

section
variable (hx : x.2.Ok (B x.1) code) (hW : ∀ d, (W d).Fit) {γ : Rat} (hγ : Spread γ) {q n k r g : Nat} (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59)
include hx hW hγ hq hn
/-- **The statements on last calls bound the static games** of the program code' that answers in the place of the binaries. -/
theorem alignedFree_static {red} (h : Free.Aligned B code (fun _ => codeMachine code') red) {A} (b : Kept B code x (·.2.1) (·.2.2) A q n k r g) :
    astrayWith (fun _ _ => True) code' W A ≤ 21 / 20 * (advKem k r (red W (lastOn x A) n k r g) + delta γ (q + 2 ^ 33 * (n + 129)) (n + 128) (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W (lastOn x A) n k r g) (2 ^ 9 * n) := by
  obtain ⟨o, b0, b1, b2, b3, b4, b5⟩ := b
  refine (h W (lastOn x A) q n k r g γ hW hγ hq hn (budget_tag (budget_out _ b0)) (budget_tag (budget_out _ b1)) (budget_tag (budget_out _ b2))
    (budget_tag (budget_out _ b3)) (budget_tag (budget_out _ b4)) (budget_tag (budget_out _ b5))).imp_left (Rat.le_trans ?_)
  rw [astrayWith, outs_then _ (f' := fun s => (answers (codeMachine code') s.2 (s.1.take 128)).map fun l =>
    decide ((∀ y ∈ s.1, y.2.1.length ≤ 2 ^ 31 ∧ y.2.2.length ≤ 2 ^ 31) ∧ astray W s.2 (s.1.take 128) l)) (fun r z => by exact map_iff z fun _ => .rfl) o]
  simp only [Processor.wins, lastOn, via_tag, via_out, Orc.map_bind', ← List.map_take, answers_tag, List.map_map, Function.comp_def, List.map_id', List.forall_mem_map]
  exact end_mono _ _ fun a l y => let z := @of_decide_eq_true _ (_) y
    @decide_eq_true _ (_) ⟨fun u m => call_fits hx (z.1 u (List.mem_of_mem_take m)), z.2⟩
theorem lockedFree_static {red} (h : Free.Locked B code (fun _ => codeMachine code') red) {A} (b : Kept B code x (·.2.1) (·.2.2.1) A q n k r g) :
    lockedWith (fun _ _ => True) code' W A ≤ 21 / 20 * (advKem k r (red W (lastOn x A) n k r g) + delta γ (q + 2 ^ 33 * (n + 129)) (n + 128) (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W (lastOn x A) n k r g) (2 ^ 9 * n) := by
  obtain ⟨o, b0, b1, b2, b3, b4, b5⟩ := b
  refine (h W (lastOn x A) q n k r g γ hW hγ hq hn (budget_tag (budget_out _ b0)) (budget_tag (budget_out _ b1)) (budget_tag (budget_out _ b2))
    (budget_tag (budget_out _ b3)) (budget_tag (budget_out _ b4)) (budget_tag (budget_out _ b5))).imp_left (Rat.le_trans ?_)
  rw [lockedWith, triedWith, outs_then _ (f' := fun s => (tries (codeMachine code') s.2 .free (fun g x => tab 85 (encRespPt g x)) (s.1.take 128)).map fun l =>
    decide ((∀ y ∈ s.1, y.2.1.length ≤ 2 ^ 31 ∧ y.2.2.1.length ≤ 2 ^ 31) ∧ unlocked (W, s.2, ()) l)) (fun r z => by exact map_iff z fun _ => .rfl) o]
  simp only [Processor.wins, lastOn, via_tag, via_out, Orc.map_bind', ← List.map_take, tries_tag, List.forall_mem_map]
  exact end_mono _ _ fun a l y => let z := @of_decide_eq_true _ (_) y
    @decide_eq_true _ (_) ⟨fun u m => call_fits hx (z.1 u (List.mem_of_mem_take m)), z.2⟩
theorem partedFree_static {red} (h : Free.Parted B code (fun _ => codeMachine code') red) {A} (b : Kept B code x (·.2.1) (·.2.2.1) A q n k r g) :
    partedWith (fun _ _ => True) code' W A ≤ 21 / 20 * (advKem k r (red W (lastOn x A) n k r g) + delta γ (q + 2 ^ 33 * (n + 129)) (n + 128) (k * r) +
      ((q + 2 ^ 33 * (n + 129) : Nat) : Rat) ^ 2 / 2 ^ 512) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W (lastOn x A) n k r g) (2 ^ 9 * n) := by
  obtain ⟨o, b0, b1, b2, b3, b4, b5⟩ := b
  refine (h W (lastOn x A) q n k r g γ hW hγ hq hn (budget_tag (budget_out _ b0)) (budget_tag (budget_out _ b1)) (budget_tag (budget_out _ b2))
    (budget_tag (budget_out _ b3)) (budget_tag (budget_out _ b4)) (budget_tag (budget_out _ b5))).imp_left (Rat.le_trans ?_)
  rw [partedWith, triedWith, outs_then _ (f' := fun s => (tries (codeMachine code') s.2 .phase (fun j x => [partPt j x 0, partPt j x 1]) (s.1.take 128)).map fun l =>
    decide ((∀ y ∈ s.1, y.2.1.length ≤ 2 ^ 31 ∧ y.2.2.1.length ≤ 2 ^ 31) ∧ unparted (W, s.2, ()) ((s.1.take 128).map (·.1)) l)) (fun r z => by exact map_iff z fun _ => .rfl) o]
  simp only [Processor.wins, lastOn, via_tag, via_out, Orc.map_bind', ← List.map_take, tries_tag, List.map_map, Function.comp_def, List.forall_mem_map]
  exact end_mono _ _ fun a l y => let z := @of_decide_eq_true _ (_) y
    @decide_eq_true _ (_) ⟨fun u m => call_fits hx (z.1 u (List.mem_of_mem_take m)), z.2⟩
end
variable {z : Size} {ν : Nat} {γ : Rat}
theorem Static.out {β : Type} {A : Prog (Cmd XQ) Ans α} (s : Static W A z ν γ) (f : α → β) : Static W (A.map f) z ν γ :=
  let ⟨a, b, c, d, e1, e2, e3, e4, e5, e6⟩ := s
  ⟨a, b, c, d, budget_out _ e1, budget_out _ e2, budget_out _ e3, budget_out _ e4, budget_out _ e5, budget_out _ e6⟩
theorem extant_tag {β : Type} (w : World Store) (l : List (Nat × β)) : extant w (·.1.1) (l.map (·, x)) = (extant w (·.1) l).map (·, x) := List.filter_map
/-- **So do the statements under adaptive corruption.** -/
theorem alignedFreeA_static (hx : x.2.Ok (B x.1) code) {red} (h : Free.AlignedA B code (fun _ => codeMachine code') red) {A} (s : Static W A z ν γ)
    (b : Kept B code x (·.2.1) (·.2.2) A z.q z.n z.k z.r z.g) : Below (astrayWith (fun _ _ => True) code' W A) (checks z ν) (red W (raised (lastOn x A)) z) z 128 γ := by
  have k := h W _ z ν γ ((s.out (·.map (·, x))).withinOn (budget_out _ b.2.1))
  rw [chance, raised_case (Even.on fun _ => even0 _) _ (fin' := fun r => (Free.answersBy (fun _ => codeMachine code') r.2.1 (extant r.2.1 (·.1.1) (r.1.take 128))).map fun l =>
    decide ((∀ y ∈ extant r.2.1 (·.1.1) (r.1.take 128), off B code (.call y.1.1 .phase y.1.2.1 y.1.2.2, y.2) = 0) ∧ astray W r.2.1 ((extant r.2.1 (·.1.1) (r.1.take 128)).map (·.1)) l))
    (fun a s o => by dsimp only; rw [stand_owned o]; exact congrArg (Prog.map · _) (funext fun l => decide_eq_decide.2 .rfl)) _ _ _ owned_start, via_tag, via_unit, Orc.map_bind'] at k
  refine ⟨Rat.le_trans ?_ k.1, k.2⟩
  rw [astrayWith, outs_then _ (f' := fun s => (answers (codeMachine code') s.2 (s.1.take 128)).map fun l =>
    decide ((∀ y ∈ s.1, (y.2.1).length ≤ 2 ^ 31 ∧ (y.2.2).length ≤ 2 ^ 31) ∧ astray W s.2 (s.1.take 128) l)) (fun r z => by exact map_iff z fun _ => .rfl) b.1]
  simp only [via_out, Orc.map_bind', ← List.map_take, extant_tag, answers_tag, answers_extant, List.map_map, Function.comp_def, List.map_id', List.forall_mem_map]
  exact end_mono _ _ fun a l y => let z := @of_decide_eq_true _ (_) y
    @decide_eq_true _ (_) ⟨fun u m => call_fits hx (z.1 u (List.mem_of_mem_take (List.mem_filter.1 m).1)), z.2.imp_right (Or.imp_right fun x => ⟨x.1, extant_nodup x.2.1, x.2.2⟩)⟩
theorem lockedFreeA_static (hx : x.2.Ok (B x.1) code) {red} (h : Free.LockedA B code (fun _ => codeMachine code') red) {A} (s : Static W A z ν γ)
    (b : Kept B code x (·.2.1) (·.2.2.1) A z.q z.n z.k z.r z.g) : Below (lockedWith (fun _ _ => True) code' W A) (checks z ν) (red W (raised (lastOn x A)) z) z 128 γ := by
  have k := h W _ z ν γ ((s.out (·.map (·, x))).withinOn (budget_out _ b.2.1))
  rw [chance, raised_case (Even.on fun _ => even0 _) _ (fin' := fun r => (Free.triesBy (fun _ => codeMachine code') r.2.1 .free (fun g x => tab 85 (encRespPt g x)) (extant r.2.1 (·.1.1) (r.1.take 128))).map fun l =>
    decide ((∀ y ∈ extant r.2.1 (·.1.1) (r.1.take 128), off B code (.call y.1.1 .free y.1.2.1 y.1.2.2.1, y.2) = 0) ∧ unlocked (W, r.2) l))
    (fun a s o => by dsimp only; rw [stand_owned o]; exact congrArg (Prog.map · _) (funext fun l => decide_eq_decide.2 .rfl)) _ _ _ owned_start, via_tag, via_unit, Orc.map_bind'] at k
  refine ⟨Rat.le_trans ?_ k.1, k.2⟩
  rw [lockedWith, triedWith, outs_then _ (f' := fun s => (tries (codeMachine code') s.2 .free (fun g x => tab 85 (encRespPt g x)) (s.1.take 128)).map fun l =>
    decide ((∀ y ∈ s.1, (y.2.1).length ≤ 2 ^ 31 ∧ (y.2.2.1).length ≤ 2 ^ 31) ∧ unlocked (W, s.2, ()) l)) (fun r z => by exact map_iff z fun _ => .rfl) b.1]
  simp only [via_out, Orc.map_bind', ← List.map_take, extant_tag, tries_tag, tries_extant, List.map_map, Function.comp_def, List.map_id', List.forall_mem_map]
  exact end_mono _ _ fun a l y => let z := @of_decide_eq_true _ (_) y
    @decide_eq_true _ (_) ⟨fun u m => call_fits hx (z.1 u (List.mem_of_mem_take (List.mem_filter.1 m).1)), z.2⟩
theorem partedFreeA_static (hx : x.2.Ok (B x.1) code) {red} (h : Free.PartedA B code (fun _ => codeMachine code') red) {A} (s : Static W A z ν γ)
    (b : Kept B code x (·.2.1) (·.2.2.1) A z.q z.n z.k z.r z.g) : Below (partedWith (fun _ _ => True) code' W A) (checks z ν + (z.all 128 : Rat) ^ 2 / 2 ^ 512) (red W (raised (lastOn x A)) z) z 128 γ := by
  have k := h W _ z ν γ ((s.out (·.map (·, x))).withinOn (budget_out _ b.2.1))
  rw [chance, raised_case (Even.on fun _ => even0 _) _ (fin' := fun r => (Free.triesBy (fun _ => codeMachine code') r.2.1 .phase (fun j x => [partPt j x 0, partPt j x 1]) (extant r.2.1 (·.1.1) (r.1.take 128))).map fun l =>
    decide ((∀ y ∈ extant r.2.1 (·.1.1) (r.1.take 128), off B code (.call y.1.1 .phase y.1.2.1 y.1.2.2.1, y.2) = 0) ∧ unparted (W, r.2) ((extant r.2.1 (·.1.1) (r.1.take 128)).map (·.1.1)) l))
    (fun a s o => by dsimp only; rw [stand_owned o]; exact congrArg (Prog.map · _) (funext fun l => decide_eq_decide.2 .rfl)) _ _ _ owned_start, via_tag, via_unit, Orc.map_bind'] at k
  refine ⟨Rat.le_trans ?_ k.1, k.2⟩
  rw [partedWith, triedWith, outs_then _ (f' := fun s => (tries (codeMachine code') s.2 .phase (fun j x => [partPt j x 0, partPt j x 1]) (s.1.take 128)).map fun l =>
    decide ((∀ y ∈ s.1, (y.2.1).length ≤ 2 ^ 31 ∧ (y.2.2.1).length ≤ 2 ^ 31) ∧ unparted (W, s.2, ()) ((s.1.take 128).map (·.1)) l)) (fun r z => by exact map_iff z fun _ => .rfl) b.1]
  simp only [via_out, Orc.map_bind', ← List.map_take, extant_tag, tries_tag, tries_extant, List.map_map, Function.comp_def, List.map_id', List.forall_mem_map]
  exact end_mono _ _ fun a l y => let z := @of_decide_eq_true _ (_) y
    @decide_eq_true _ (_) ⟨fun u m => call_fits hx (z.1 u (List.mem_of_mem_take (List.mem_filter.1 m).1)), z.2.imp_right (Or.imp_right fun x => ⟨x.1, extant_nodup x.2.1, x.2.2⟩)⟩
end Threshold.Moulin.Toy

/-- info: 'Threshold.Moulin.Toy.alignedFree_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.alignedFree_static
/-- info: 'Threshold.Moulin.Toy.lockedFree_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.lockedFree_static
/-- info: 'Threshold.Moulin.Toy.partedFree_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.partedFree_static
/-- info: 'Threshold.Moulin.Toy.rally_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.rally_kept
/-- info: 'Threshold.Moulin.Toy.lasts_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.lasts_short
/-- info: 'Threshold.Moulin.Toy.alignedFreeA_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.alignedFreeA_static
/-- info: 'Threshold.Moulin.Toy.lockedFreeA_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.lockedFreeA_static
/-- info: 'Threshold.Moulin.Toy.partedFreeA_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.partedFreeA_static
