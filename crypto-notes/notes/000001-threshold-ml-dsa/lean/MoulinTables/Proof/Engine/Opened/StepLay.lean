import MoulinTables.Statement.Engine.Opened
import MoulinTables.Proof.Engine.Opened.StepRuns
import MoulinTables.Proof.Engine.Runs.Local

/-! # The layer as one host, and the calls that change no memory -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Opened.Step
open Finset Function Classical Common Common.Prog SeedEngine SeedEngine.Setting SeedEngine.Specified
open Setup.Setting (Serves Gate Look Draw)
open MoulinTables.Run.Local (isFix join_calls reply_calls verdict_calls fails_calls)
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α τ : Type}

variable (S P) in
abbrev Low := Notes S P × ((z : Own Y P) → Option z.Ans)
/-- The binder with the private oracles. -/
def low (X : G.Profile) : (c : Ask S P ⊕ Own Y P) → Low S P → Prog (Late G) Late.Ans (Two Ask.Ans Own.Ans c × Low S P)
  | .inl a, n => (fun r => (r.1, r.2, n.2)) <$> binder X a n.1
  | .inr z, n => (fun r => (r.1, n.1, r.2)) <$> keeps (Z := Late G) (V := Late.Ans) Own.law (.inr z) n.2
variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (F : P.Dg → S.short.Fn) (g : S.long.Streams)
variable (S) in
abbrev Full := (Gate G P × Clerk S Z) × Low S P
/-- The whole layer. -/
def lay (c : Outer S P B) (s : Full S Z) : Prog (Late G) Late.Ans (c.Ans RB × Full S Z) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (counter T X I M opens Z F g c s.1).serve (low X) s.2
theorem host_keeps (c : Outer S P B) (s : State S Z) (t) : (host T X I M opens Z F g c s).serve (keeps Own.law) t =
    (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> lay T X I M opens Z F g c (s.1, s.2, t) := by
  rw [host, serve_map, serve_serve_pair, lay, Functor.map_map, Functor.map_map]
  congr 2; funext c u
  rcases c with a | z
  · simp only [keeps_left, Functor.map_map, low]
  · simp only [serve_map, serve_call, Functor.map_map, low]
theorem opened_eq (A : Caller S P B RB α) : opened T X I M opens Z A =
    sample (first S Z) >>= fun u => Prod.fst <$> A.serve (lay T X I M opens Z u.1 u.2.1) (u.2.2.1, u.2.2.2, fun _ => none) := by
  refine congrArg _ (funext fun u => ?_)
  rw [aside, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  have := serve_abs (h := fun c (v : State S Z × _) => (fun r => (r.1.1, r.1.2, r.2)) <$> (host T X I M opens Z u.1 u.2.1 c v.1).serve (keeps Own.law) v.2)
    (h' := lay T X I M opens Z u.1 u.2.1) (fun v => (v.1.1, v.1.2, v.2)) (fun c v => by
      simp only [host_keeps, Functor.map_map]; exact id_map _) A (u.2.2, fun _ => none)
  rw [← this, Functor.map_map]

/-! ## The binder's own code makes no call -/
section Silent
variable {Q : Type} {R : Q → Type} {o : Q → Bool} (n : Notes S P)
theorem fetch_calls {L : Type} {V : L → Type} (ν : (l : L) → PMF (V l)) (l t) : (Keyed.fetch ν l t : Prog Q R _).Calls o 0 := by
  unfold Keyed.fetch; split
  exacts [trivial, (Calls.sample _ _).map]
theorem cell_calls (c) : (n.cell c : Prog Q R _).Calls o 0 := (fetch_calls ..).map
theorem leaf_calls (y) : (n.leaf y : Prog Q R _).Calls o 0 := (fetch_calls ..).map
theorem lay_calls (c v) : (n.lay c v : Prog Q R _).Calls o 0 := by
  unfold Notes.lay; split
  exacts [Calls.ite (fun _ _ => trivial) trivial, trivial]
theorem stream_calls (c) : (n.stream c : Prog Q R _).Calls o 0 := by
  refine zero_bind (cell_calls ..) fun r => zero_serve (o := fun _ => false) ?_ (Calls.none _ 0) _
  rintro (_ | _ | _ | _ | _ | _ | _) n - <;> first | trivial | exact leaf_calls ..
theorem gather_calls (p rid t l) : (Notes.gather p rid t l n : Prog Q R _).Calls o 0 := by
  induction l generalizing n with
  | nil => trivial
  | cons U l ih => exact zero_bind (lay_calls ..) fun _ => zero_bind (stream_calls ..) fun _ => (ih _).map
theorem cell_salted (c) : Leaves (fun r => r.2.salted = n.salted) (n.cell c : Prog Q R _) := leaves_map _ fun _ => rfl
theorem leaf_salted (y) : Leaves (fun r => r.2.salted = n.salted) (n.leaf y : Prog Q R _) := leaves_map _ fun _ => rfl
theorem lay_salted (c v) : Leaves (fun r => r.salted = n.salted) (n.lay c v : Prog Q R _) := by
  unfold Notes.lay; split
  · split
    exacts [fun _ _ => rfl, rfl]
  · rfl
theorem stream_salted (c) : Leaves (fun r => r.2.salted = n.salted) (n.stream c : Prog Q R _) := by
  refine leaves_bind (cell_salted n c) fun r e => leaves_keeps (I := fun m : Notes S P => m.salted = n.salted) ?_ _ e
  rintro (_ | _ | _ | _ | _ | _ | _) m i <;> first | exact i | exact leaves_map _ fun _ => i
theorem gather_salted (p rid t l) : Leaves (fun r => r.2.salted = n.salted) (Notes.gather p rid t l n : Prog Q R _) := by
  induction l generalizing n with
  | nil => rfl
  | cons U l ih => exact leaves_bind (lay_salted ..) fun m e => leaves_bind (stream_salted m _) fun r e' => leaves_map' (ih r.2) fun _ a => a.trans (e'.trans e)
end Silent

/-! ## Loud calls -/
def loudB : G.Both → Bool | .inl (.give ..) => false | .inl _ | .inr (.fix _) => true | .inr _ => false
def loudA : Ask S P ⊕ Own Y P → Bool | .inl (.func c) => loudB c | .inl (.admit ..) => true | _ => false
def loudC : G.Call → Bool | .join .. | .reply .. | .verdict .. | .aside .. => false | _ => true
theorem raw_quiet (z : Y.Raw) : (raw z : Code S P _).Calls loudA 0 := by
  rcases z with _ | _ | _ | _ | _ | _ | _ <;> exact Calls.call_zero rfl 0
theorem code_quiet (x : Y.Code α) : (x.via raw : Code S P _).Calls loudA 0 := zero_via (o := fun _ => false) (fun z _ => raw_quiet z) (Calls.none _ 0)
/-- A call for time makes no call with a mark that names, keys, seeds and pages do not carry. -/
theorem clock_quiet {o : Ask S P ⊕ Own Y P → Bool} (code : ∀ {β : Type} (x : Y.Code β), (x.via raw : Code S P _).Calls o 0) (keys : o (.inl .keys) = false)
    (seed : ∀ c, o (.inl (.seed c)) = false) (t i u) (k : Option S.short.Named) :
    (clocked S t i u (k.elim (pure (Classical.arbitrary _)) (timed g · u)) : Code S P _).Calls o 0 := by
  unfold clocked; split
  · refine Calls.ite (Calls.map ?_) trivial
    cases k
    · trivial
    · cases u
      case seed => exact Calls.ite trivial (zero_bind (Calls.call_zero keys 0) fun _ => zero_bind (Calls.call_zero (seed _) 0) fun _ => code _)
      all_goals trivial
  · trivial
theorem acts_quiet {x : G.Acts α} (h : x.Calls isFix 0) : (acts x).Calls loudB 0 :=
  zero_via (fun z e => Calls.call_zero (by cases z <;> first | rfl | cases e) 0) h
theorem front_quiet (c : G.Call) (s : G.Sim) (h : loudC c = false) : (front X M c s).Calls loudB 0 := by
  cases c <;> simp only [loudC, reduceCtorEq] at h
  · exact zero_bind (Calls.call_zero rfl 0) fun _ => acts_quiet (join_calls ..)
  · exact zero_bind (Calls.call_zero rfl 0) fun _ => acts_quiet (reply_calls ..)
  · refine acts_quiet ?_
    simp only [Setting.simulator]; split
    exacts [Calls.ite trivial (fails_calls ..).map, trivial]
  · exact acts_quiet (verdict_calls ..)
theorem intake_quiet (c : G.Call) (d : G.Desk) (h : loudC c = false) : (intake X I c d).Calls loudC 0 ∧ Leaves (fun r => r.2.count = d.count) (intake X I c d) := by
  have sent (i n a) : (d.sent i n a).count = d.count := by cases a <;> rfl
  cases c <;> simp only [loudC, reduceCtorEq] at h
  · exact ⟨(Calls.call_zero rfl 0).map, leaves_map _ fun _ => sent ..⟩
  · refine ⟨zero_bind ?_ fun _ => (Calls.call_zero rfl 0).map, leaves_seq _ fun _ => leaves_map _ fun _ => sent ..⟩
    generalize Option.elim _ _ _ = l
    induction l with
    | nil => trivial
    | cons y l ih => exact zero_bind (Calls.call_zero rfl 0) fun _ => ih
  · exact ⟨(Calls.call_zero rfl 0).map, leaves_map _ fun _ => rfl⟩
  · exact ⟨(Calls.call_zero rfl 0).map, leaves_map _ fun _ => rfl⟩
/-- The way from the calls of the simulator to those of the clerk. -/
def down : (c : G.Both) → Code S P (Both.Ans G c) | .inr (.hash z) => (Y.expand z).via raw | c => ask (.func c)
theorem inner_eq (c : G.Call) (s : G.Desk × G.Sim) : (inner X I M c s : Code S P _) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c s.1).serve (front X M) s.2).via down := by
  rw [inner]; congr 2
theorem down_quiet (c : G.Both) (h : loudB c = false) : (down c : Code S P _).Calls loudA 0 := by
  have a : (ask (.func c) : Code S P _).Calls loudA 0 := Calls.call_zero (o := loudA) (x := .inl (.func c)) h 0
  rcases c with c | c
  · exact a
  · cases c <;> first | exact code_quiet _ | exact a
theorem inner_quiet (c : G.Call) (s : G.Desk × G.Sim) (h : loudC c = false) :
    (inner X I M c s : Code S P _).Calls loudA 0 ∧ Leaves (fun r => r.2.1.count = s.1.count) (inner X I M c s : Code S P _) := by
  rw [inner_eq]
  exact ⟨(zero_via down_quiet (zero_serve (front_quiet X M) (intake_quiet X I c s.1 h).1 _)).map,
    leaves_map' (leaves_via (leaves_served (intake_quiet X I c s.1 h).2 _ _) _) fun _ e => e⟩

end MoulinTables.Opened.Step
