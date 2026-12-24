import RobustTables.Proof.Joined.Game.Below
import RobustTables.Proof.Both.Below
import RobustTables.Proof.Sworn.Blind
import RobustTables.Witness.Run.Prepare

/-! # Joined accounts beside the run: scripts under fixed oracles, streams and keys -/
noncomputable section
namespace RobustTables.Witness.Knitted.Bench
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open RobustTools (Checks Accounting)
open RobustTables.Knitting (Fns Hid Records Under more keysIn mid recordOf first boardOf inside_eq)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type}

variable (J C) in
/-- The state of the game below, the records of runs, and the record of accounts. -/
abbrev State := J.Inside C × Records J × J.Oath C
variable (J C) in
/-- The first state. -/
def State.first : State J C := (Knitting.first J C, fun _ _ => none, {})
section Defs
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C) (t : J.Streams C)
/-- The steps of accounts on the streams `t`, as in the game. -/
abbrev steps := Groups.real (G := J.accounting C) (Q := J.Oracle C ⊕ J.Y.Γ.Call p.N) (R := Two Oracle.Val (Scheme.Call.Reply J.Y.Γ p.N))
  (fun r d e => lift (extra (.inl (.step r d e)))) t.1 t.2
/-- The service for signatures of the game, beside fixed oracles. -/
def desk : (x : J.Oracle C ⊕ J.Y.Γ.Call p.N) → Keys J.Y × Unit → PMF (Two Oracle.Val (Scheme.Call.Reply J.Y.Γ p.N) x × Keys J.Y × Unit) :=
  (J.Y.Γ.beside p.N False (Env.fixed g)).answer
/-- A run of the game from the state `s` and the keys `b`, under fixed oracles and streams. -/
def run (A : J.Player C α) (s : State J C) (b : Keys J.Y) : PMF ((α × State J C) × Keys J.Y × Unit) :=
  lawWith (desk g) ((A.serve (host U w.1 w.2 Q key) s).via (steps t)) (b, ())
/-- The host of honest code. -/
def bench (x : (J.Oracle C ⊕ J.Y.Γ.Call p.N) ⊕ Groups.Act (J.accounting C)) (u : Keys J.Y × Unit) := lawWith (desk g) (steps t x) u
/-- Each end of the program meets `P`. -/
def Ends (P : α → State J C → Keys J.Y → Prop) (A : J.Player C α) (s : State J C) (b : Keys J.Y) : Prop :=
  ∀ y ∈ (run U w Q key g t A s b).support, P y.1.1 y.1.2 y.2.1
/-- The signer gives signatures that pass the test. -/
def Signs (b : Keys J.Y) (j : p.Party) : Prop := ∀ m, ∀ s ∈ (J.Y.Γ.sign (b.key j).2 m).support, ∃ σ, s = some σ ∧ J.Y.Γ.checks (b.key j).1 m σ
/-- No coin of a level meets a node. -/
def Far (S : J.Statement) : Prop := ∀ c, (S c).blocks = [] ∨ ∀ r d e, ¬ SeedEngine.Meets (J.Y.node c) ((more g (.step r d e)).2 c).2
/-- The prover has sent a message with a signature, and the holder has sent values. -/
def Served (r : Option ((J.accounting C).Talk × Option J.Y.Γ.Sig) × Option ((c : Ring) → J.Y.carrier c)) : Prop := (∃ m σ, r.1 = some (m, some σ)) ∧ r.2 ≠ none
/-- A deed, and a move of the game below. -/
def call' (x : J.Deed C) : J.Player C x.Reply := call (R := Two (fun _ => Out) Deed.Reply) (.inr x)
def play' (x : X.Move ⊕ J.R.Turn C) : J.Player C (Option (Course.Calls.Reply (.inr x))) := call' (.move x)
/-- The functions that the code of the game below reads. -/
def routes : Under J C
  | .inl (.inl (.inl (.inr (.pads l)))) => fun e => more g (.pad l e (keysIn g e))
  | .inl (.inl (.inr (.inl (.known l)))) => fun e => more g (.pad l e (keysIn g e))
  | z => mid g z
/-- The same, with the hidden streams, in the form for scripts on the run. -/
def fixedOf : Run.Fixed J.R C :=
  ⟨⟨fun z => routes g (.inl (.inl (.inl (.inl z)))), fun z => routes g (.inl (.inl (.inl (.inr z)))), fun z => routes g (.inl (.inl (.inr z))),
    fun z => routes g (.inl (.inr z))⟩, (routes g).links, w.1, w.2⟩
/-- The state of the game below, in both forms. -/
abbrev into (v : Run.World J.R C) : J.Inside C := (v.1, v.2, ())
abbrev outOf (s : J.Inside C) : Run.World J.R C := (s.1, s.2.1)
variable (J) in
/-- The form in which a move is passed on: named points of residues are residues, and the layout fixes the slot of an attempt. -/
def settled : X.Move → X.Move | .name y m n => Ledger.trimmed (.name y (placed J y m) n) | x => x
/-- A reply as a script on the run sees it, without the value that the making of a nonce shows. -/
def seen : (x : X.Move ⊕ J.R.Turn C) → Course.Calls.Reply (.inr x) → Course.Calls.Reply (.inr x)
  | .inl (.late (.call (.nonce ..) _)), r => (r.1.map fun _ => 0, r.2)
  | _, r => r
/-- A script on the run, as a script of this game. It ends if a move is refused as gone. -/
def lifted : J.R.Player C α → J.Player C (Option α)
  | .ret a => .ret (some a)
  | .draw l k => .draw l fun b => lifted (k b)
  | .ask (.inl z) k => .ask (.inl z) fun r => lifted (k r)
  | .ask (.inr x) k => .ask (.inr (.move x)) fun r : Option (Course.Calls.Reply (.inr x)) => r.elim (.ret none) fun r => lifted (k (seen x r))
/-- The steps of a run that leave the records. -/
def Quiet : J.R.Turn C → Prop | .start .. | .reply .. | .root .. => False | _ => True
/-- A call that passes as it is and leaves the records. -/
def Mild : J.R.Calls C → Prop | .inl _ => True | .inr (.inl x) => ¬ Ledger.Gone x ∧ Ledger.trimmed x = x | .inr (.inr x) => Quiet x
/-- All calls of the script are of this kind. -/
def Plain : J.R.Player C α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Plain (k b)
  | .ask z k => Mild z ∧ ∀ r, Plain (k r)
/-- Runs `f j` for the listed parties in order, and notes the results. -/
def gather (f : p.Party → J.Player C β) : List p.Party → (p.Party → β) → J.Player C (p.Party → β)
  | [], m => pure m
  | j :: L, m => do gather f L (update m j (← f j))

/-! ## Oracles, signatures and accounts -/
theorem desk_left (z : J.Oracle C) (b : Keys J.Y) : desk g (.inl z) (b, ()) = .pure (g z, b, ()) := PMF.pure_map (fun r : Oracle.Val z × Unit => (r.1, b, r.2)) _
theorem desk_right (x : J.Y.Γ.Call p.N) (b : Keys J.Y) : desk g (.inr x) (b, ()) =
    (lawWith (After.byFun g) (Scheme.serve False x b) ()).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem desk_lift (x : J.Code C α) (b : Keys J.Y) : lawWith (desk g) (lift x) (b, ()) = (fixed g x).map (·, b, ()) := by
  induction x with
  | ret a => exact (PMF.pure_map (·, b, ()) a).symm
  | draw l k ih => simp only [lift, Prog.via, lawWith, fixed, PMF.map_bind] at ih ⊢; exact congrArg l.bind (funext ih)
  | ask z k ih =>
    show lawWith _ (call (R := Two Oracle.Val _) (.inl z) >>= fun r => lift (k r)) _ = _
    rw [lawWith_call_seq, desk_left, PMF.pure_bind]
    exact ih _
theorem bench_lift (x : Prog (J.Oracle C ⊕ J.Y.Γ.Call p.N) (Two Oracle.Val (Scheme.Call.Reply J.Y.Γ p.N)) α) (u) :
    lawWith (bench g t) (lift x) u = lawWith (desk g) x u := by
  rw [lift, lawWith_via]
  exact congrArg (lawWith · x u) (funext₂ fun z u => (lawWith_call (bench g t) (.inl z) u).trans (lawWith_call ..))
theorem bench_port (x : J.Code C α) (b : Keys J.Y) : lawWith (bench g t) (port x) (b, ()) = (fixed g x).map (·, b, ()) := by
  rw [port, bench_lift, desk_lift]
theorem port_seq {x : J.Code C α} {v} (h : fixed g x = .pure v) (f : α → J.Over C (J.Oracle C) Oracle.Val β) (b : Keys J.Y) :
    lawWith (bench g t) (port x >>= f) (b, ()) = lawWith (bench g t) (f v) (b, ()) := by
  rw [lawWith_seq, bench_port, h, PMF.pure_map, PMF.pure_bind]
theorem bench_keys (b : Keys J.Y) : lawWith (bench g t) (service .keys) (b, ()) = .pure (fun j => (b.key j).1, b, ()) := by
  rw [service, bench_lift, own, lawWith_call, desk_right]; exact PMF.pure_map _ _
theorem bench_check (j m σ) (b : Keys J.Y) : lawWith (bench g t) (service (.check j m σ)) (b, ()) =
    .pure (J.Y.Γ.checks (b.key j).1 m σ ∧ ¬ (False ∧ b.Forged j m σ), b, ()) := by
  rw [service, bench_lift, own, lawWith_call, desk_right]; exact PMF.pure_map _ _
theorem bench_sign (j m) (b : Keys J.Y) : lawWith (bench g t) (service (.sign j m)) (b, ()) =
    (J.Y.Γ.sign (b.key j).2 m).map fun s => (s, { b with signed := (j, m) :: b.signed }, ()) := by
  rw [service, bench_lift, own, lawWith_call, desk_right]
  simp only [Scheme.serve, Scheme.serveBy, lawWith_map, lawWith_sample, PMF.map_comp]; rfl

/-! ## The game below -/
theorem fixed_keyed (l : Label p) : fixed g (keyed l) = .pure fun e => more g (.pad l e (keysIn g e)) := by
  rw [keyed, Pairs.fixed_seq (a := keysIn g) rfl]
  refine (Sworn.Blinding.fixed_fold g (f := fun e => extra (.inl (.pad l e (keysIn g e)))) (fun _ => rfl) _ _).trans (congrArg PMF.pure (funext fun e => ?_))
  exact if_pos (by simp)
theorem fixed_routed (c : J.R.Below C (Course.Oracle X) Course.Oracle.Val α) : fixed g (routed c) = fixed (routes g) c := by
  refine fixed_via g _ _ (fun z => ?_) c
  rcases z with (((z | z | l | z | z) | (z | z | z | l) | z) | z) | z
  case inl.inl.inl.inr.pads => exact fixed_keyed g l
  case inl.inl.inr.inl.known => exact fixed_keyed g l
  all_goals rfl
theorem routes_links : (routes g).links = (mid g).links := rfl
theorem fixedOf_all : (fixedOf w g).all = routes g := funext fun z => by rcases z with (((z | z) | z) | z) | z <;> rfl
theorem fixedOf_low : (fixedOf w g).G.all = (routes g).low := funext fun z => by rcases z with ((z | z) | z) | z <;> rfl
/-- One call of the game below, in the form for scripts on the run. -/
theorem fixed_below (x : J.R.Calls C) (s : J.Inside C) : fixed (routes g) (Both.below (J := J.toJoint) U w Q key x s) =
    (Run.answer {} U Q key (fixedOf w g) x (outOf s)).map fun r => (r.1, into r.2) := by
  have a := lawWith_abs (h' := (fixedOf w g).tools) (h := fun z s => fixed (routes g) (Both.tools (J := J.toJoint) w z s)) Prod.fst
    (fun x s => by rw [← fixedOf_all w]; cases x; exacts [PMF.pure_map _ _, rfl]) (Course.host U Q key x s.1) s.2
  rw [Both.below_eq, fixed_map, MoulinTables.Wire.Witness.Controls.fixed_serve, Run.answer, under, Run.hostBy_all, ← a, PMF.map_comp, PMF.map_comp]
  rfl
/-- A move in this game, and in the game that hides the value of the run. -/
theorem bridge (a : Under J C) {x : X.Move} (hx : Ledger.trimmed x = x) {s : J.Inside C} {r}
    (hr : r ∈ (fixed a (Knitting.below U w Q key (.inr (.inl (settled J x))) s)).support) :
    ∃ r₀ : x.Reply, HEq r.1 r₀ ∧ (seen (J := J) (C := C) (.inl x) r₀, r.2) ∈ (fixed a (Both.below (J := J.toJoint) U w Q key (.inr (.inl x)) s)).support := by
  rw [Knitting.below_move, PMF.mem_support_map_iff] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  suffices ∃ r₀ : x.Reply, HEq v.1 r₀ ∧ (seen (J := J) (C := C) (.inl x) r₀, v.2) ∈ (fixed a.low (Course.moved J.R (Firm.move C U.1 Q key) x s.1.1)).support by
    obtain ⟨r₀, e, m⟩ := this
    refine ⟨r₀, e, ?_⟩
    rw [Both.below_move, PMF.mem_support_map_iff]
    exact ⟨_, m, rfl⟩
  cases x with
  | name y m n =>
    have e : settled J (.name y m n) = .name y (placed J y m) n := by
      have := (Move.name.inj hx).2.1
      rcases y with _ | _ | _ | _ <;> simp only [settled, placed, Ledger.trimmed] <;> congr 1
      rename_i i
      exact congrArg (fun m : Named X.R => { m with slot := J.R.slotOf i }) this
    refine ⟨(), .rfl, ?_⟩
    have k : ∀ z : X.Move, ∀ u : z.Reply × X.State, z = .name y (placed J y m) n →
        u ∈ (fixed a.low (Course.shownMoved J.R (Firm.move C U.1 Q key) z s.1.1)).support →
        ((), u.2) ∈ (fixed a.low (Course.moved J.R (Firm.move C U.1 Q key) (.name y m n) s.1.1)).support := by
      rintro _ u rfl hu
      rcases y with _ | _ | _ | _ <;> exact hu
    exact k _ v e hv
  | late x =>
    cases x with
    | call x n =>
      cases x with
      | nonce i k => exact ⟨v.1, .rfl, Pairs.mem_map.2 ⟨v, hv, rfl⟩⟩
      | _ => exact ⟨v.1, .rfl, hv⟩
    | _ => exact ⟨v.1, .rfl, hv⟩
  | _ => exact ⟨v.1, .rfl, hv⟩
theorem below_turn_eq (x : J.R.Turn C) (s : J.Inside C) : Knitting.below U w Q key (.inr (.inr x)) s = Both.below (J := J.toJoint) U w Q key (.inr (.inr x)) s := by
  obtain ⟨⟨s, T, br⟩, u⟩ := s
  rw [Knitting.below_eq, Both.below_eq]
  simp only [Knitting.plainHost, Course.host]
  congr 2
  funext z v
  cases z <;> rfl
theorem fixed_recorded (s : J.Inside C) (K : Records J) (x : J.R.Turn C) (r : x.Reply) :
    fixed g (Knit.recorded (truePorts w.1 w.2 key s) (boardOf s K) x r) = .pure (recordOf (routes g).links K x r) := by
  cases x <;> first | rfl | (cases r <;> first | rfl | (simp only [Knit.recorded, recordOf, boardOf]; cases K _ _ <;> rfl))
end Defs

/-! ## Ends -/
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {P : β → State J C → Keys J.Y → Prop}
  {s : J.Inside C} {K : Records J} {O : J.Oath C} {b : Keys J.Y} {u : State J C}
theorem run_eq (A : J.Player C α) (u) : run U w Q key g t A u b = lawWith (bench g t) (A.serve (host U w.1 w.2 Q key) u) (b, ()) := lawWith_via ..
theorem ends_pure {a : β} (h : P a u b) : Ends U w Q key g t P (pure a) u b := fun y hy => by
  rw [run_eq] at hy; rw [mem_lawWith_pure.1 hy]; exact h
theorem ends_seq {A : J.Player C α} {f : α → J.Player C β} (h : Ends U w Q key g t (fun a u b => Ends U w Q key g t P (f a) u b) A u b) :
    Ends U w Q key g t P (A >>= f) u b := fun y hy => by
  rw [run_eq, serve_seq] at hy
  obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
  exact h z ((run_eq A u).symm ▸ hz) y ((run_eq (f z.1.1) z.1.2).symm ▸ hy)
theorem Ends.mono {P' : β → State J C → Keys J.Y → Prop} {A : J.Player C β} (h : Ends U w Q key g t P A u b) (i : ∀ a u b, P a u b → P' a u b) :
    Ends U w Q key g t P' A u b := fun y hy => i _ _ _ (h y hy)
theorem Ends.and {P' : β → State J C → Keys J.Y → Prop} {A : J.Player C β} (h : Ends U w Q key g t P A u b) (h' : Ends U w Q key g t P' A u b) :
    Ends U w Q key g t (fun a u b => P a u b ∧ P' a u b) A u b := fun y hy => ⟨h y hy, h' y hy⟩
theorem ends_then {T : α → State J C → Keys J.Y → Prop} {A : J.Player C α} {f : α → J.Player C β} (h : Ends U w Q key g t T A u b)
    (nx : ∀ a u b, T a u b → Ends U w Q key g t P (f a) u b) : Ends U w Q key g t P (A >>= f) u b := ends_seq (h.mono nx)
theorem ends_map {A : J.Player C α} {f : α → β} (h : Ends U w Q key g t (fun a => P (f a)) A u b) : Ends U w Q key g t P (f <$> A) u b :=
  ends_then h fun _ _ _ => ends_pure
theorem ends_ask (x : Bytes ⊕ J.Deed C) {P : Two (fun _ => Out) Deed.Reply x → State J C → Keys J.Y → Prop}
    (h : ∀ y ∈ (lawWith (bench g t) (host U w.1 w.2 Q key x u) (b, ())).support, P y.1.1 y.1.2 y.2.1) : Ends U w Q key g t P (call x) u b := fun y hy => by
  rw [run_eq, serve_call] at hy; exact h y hy
theorem ends_call (x : J.Deed C) {P : x.Reply → State J C → Keys J.Y → Prop}
    (h : ∀ y ∈ (lawWith (bench g t) (host U w.1 w.2 Q key (.inr x) u) (b, ())).support, P y.1.1 y.1.2 y.2.1) : Ends U w Q key g t P (call' x) u b :=
  ends_ask (.inr x) h
/-- A loop over parties, with an invariant on the set of those that are done and on the results. -/
theorem ends_gather {f : p.Party → J.Player C β} {Inv : Finset p.Party → (p.Party → β) → State J C → Keys J.Y → Prop} {L : List p.Party} (nd : L.Nodup)
    (step : ∀ D m u b, ∀ j ∈ L, j ∉ D → Inv D m u b → Ends U w Q key g t (fun x u' b' => Inv (insert j D) (update m j x) u' b') (f j) u b)
    {D m} (new : ∀ j ∈ L, j ∉ D) (h : Inv D m u b) : Ends U w Q key g t (Inv (D ∪ L.toFinset)) (gather f L m) u b := by
  induction L generalizing D m u b with
  | nil => exact ends_pure (by simpa using h)
  | cons j L ih =>
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    refine ends_then (step D m u b j List.mem_cons_self (new j List.mem_cons_self) h) fun x s' b' h' => ?_
    have e : D ∪ (j :: L).toFinset = insert j D ∪ L.toFinset := by ext; simp [or_assoc, or_left_comm]
    refine e ▸ ih nd (fun D m s b l hl => step D m s b l (List.mem_cons_of_mem _ hl)) (fun l hl c => ?_) h'
    exact (mem_insert.1 c).elim (fun e => hj (e ▸ hl)) (new l (List.mem_cons_of_mem _ hl))
/-- The same over a set of parties, from the empty set. -/
theorem ends_all {f : p.Party → J.Player C β} {Inv : Finset p.Party → (p.Party → β) → State J C → Keys J.Y → Prop} {S : Finset p.Party}
    (step : ∀ D m u b, ∀ j ∈ S, j ∉ D → Inv D m u b → Ends U w Q key g t (fun x u' b' => Inv (insert j D) (update m j x) u' b') (f j) u b) {m} (h : Inv ∅ m u b) :
    Ends U w Q key g t (Inv S) (gather f S.toList m) u b := by
  simpa using ends_gather S.nodup_toList (fun D m s b j hj => step D m s b j (mem_toList.1 hj)) (D := ∅) (by simp) h

end RobustTables.Witness.Knitted.Bench
