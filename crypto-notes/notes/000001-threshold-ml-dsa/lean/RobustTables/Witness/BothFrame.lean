import RobustTables.Proof.Both.Below
import RobustTables.Proof.Sworn.Blind
import RobustTables.Witness.Run.Prepare

/-! # Accounts beside the run: scripts under fixed oracles, streams and keys -/
noncomputable section
namespace RobustTables.Witness.Joined
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Checks Accounting)
open RobustTables.Both (Fns Hid Records Under more keysIn mid recordOf first boardOf inside_eq)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type}

variable (J C) in
/-- The state of the game below, the records of runs, and the record of accounts. -/
abbrev State := J.Inside C × Records J × J.Oath C
variable (J C) in
/-- The first state. -/
def State.first : State J C := (Both.first J C, fun _ _ => none, {})
section Defs
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C) (t : J.Streams C)
/-- The steps of accounts on the streams `t`, as in the game. -/
abbrev steps := Accounting.real (G := J.accounting C) (Q := J.Oracle C ⊕ J.Y.Γ.Call p.N) (R := Two Oracle.Val (Scheme.Call.Reply J.Y.Γ p.N))
  (fun r d e => lift (extra (.inl (.step r d e)))) t.1 t.2
/-- The service for signatures of the game, beside fixed oracles. -/
def desk : (x : J.Oracle C ⊕ J.Y.Γ.Call p.N) → Keys J.Y × Unit → PMF (Two Oracle.Val (Scheme.Call.Reply J.Y.Γ p.N) x × Keys J.Y × Unit) :=
  (J.Y.Γ.beside p.N False (Env.fixed g)).answer
/-- A run of the game from the state `s` and the keys `b`, under fixed oracles and streams. -/
def run (A : J.Player C α) (s : State J C) (b : Keys J.Y) : PMF ((α × State J C) × Keys J.Y × Unit) :=
  lawWith (desk g) ((A.serve (host U w.1 w.2 Q key) s).via (steps t)) (b, ())
/-- The host of honest code. -/
def bench (x : (J.Oracle C ⊕ J.Y.Γ.Call p.N) ⊕ (J.accounting C).Act) (u : Keys J.Y × Unit) := lawWith (desk g) (steps t x) u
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
/-- A script on the run, as a script of this game. It ends if a move is refused as gone. -/
def lifted : J.R.Player C α → J.Player C (Option α)
  | .ret a => .ret (some a)
  | .draw l k => .draw l fun b => lifted (k b)
  | .ask (.inl z) k => .ask (.inl z) fun r => lifted (k r)
  | .ask (.inr x) k => .ask (.inr (.move x)) fun r : Option (Course.Calls.Reply (.inr x)) => r.elim (.ret none) fun r => lifted (k r)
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
theorem fixed_below (x : J.R.Calls C) (s : J.Inside C) : fixed (routes g) (Both.below U w Q key x s) =
    (Run.answer {} U Q key (fixedOf w g) x (outOf s)).map fun r => (r.1, into r.2) := by
  have a := lawWith_abs (h' := (fixedOf w g).tools) (h := fun z s => fixed (routes g) (Both.tools w z s)) Prod.fst
    (fun x s => by rw [← fixedOf_all w]; cases x; exacts [PMF.pure_map _ _, rfl]) (Course.host U Q key x s.1) s.2
  rw [Both.below_eq, fixed_map, MoulinTables.Wire.Witness.Controls.fixed_serve, Run.answer, under, Run.hostBy_all, ← a, PMF.map_comp, PMF.map_comp]
  rfl
theorem fixed_recorded (s : J.Inside C) (K : Records J) (x : J.R.Turn C) (r : x.Reply) :
    fixed g (Joint.recorded (truePorts w.1 w.2 key s) (boardOf s K) x r) = .pure (recordOf (routes g).links K x r) := by
  cases x <;> first | rfl | (cases r <;> first | rfl | (simp only [Joint.recorded, recordOf, boardOf]; cases K _ _ <;> rfl))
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

/-! ## Moves -/
/-- A move that stays, on its trimmed form. -/
theorem mem_move {x : X.Move} (hx : ¬ Ledger.Gone x) {y} (hy : y ∈ (lawWith (bench g t) (host U w.1 w.2 Q key (.inr (.move (.inl x))) (s, K, O)) (b, ())).support) :
    ∃ r ∈ (fixed (routes g) (Both.below U w Q key (.inr (.inl (Ledger.trimmed x))) s)).support, HEq y.1.1 (some r.1) ∧ y.1.2 = (r.2, K, O) ∧ y.2 = (b, ()) := by
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
  rw [bench_port, PMF.mem_support_map_iff] at hv
  obtain ⟨r, hr, rfl⟩ := hv
  cases x
  all_goals
    simp only [Joint.moving, if_neg hx, fixed_map, PMF.mem_support_map_iff, inside_eq, fixed_routed] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    exact ⟨r, hr, .rfl, rfl, rfl⟩
/-- A move that is gone is refused. -/
theorem mem_gone {x : X.Move} (hx : Ledger.Gone x) {y} (hy : y ∈ (lawWith (bench g t) (host U w.1 w.2 Q key (.inr (.move (.inl x))) (s, K, O)) (b, ())).support) :
    y = ((none, s, K, O), b, ()) := by
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
  rw [bench_port, PMF.mem_support_map_iff] at hv
  obtain ⟨r, hr, rfl⟩ := hv
  cases x <;> first | exact hx.elim | (simp only [Joint.moving, if_pos hx, fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr])
/-- A step of a run, with the records after it. -/
theorem mem_turn {x : J.R.Turn C} {y} (hy : y ∈ (lawWith (bench g t) (host U w.1 w.2 Q key (.inr (.move (.inr x))) (s, K, O)) (b, ())).support) :
    ∃ r ∈ (fixed (routes g) (Both.below U w Q key (.inr (.inr x)) s)).support, y = ((some r.1, r.2, recordOf (routes g).links K x r.1, O), b, ()) := by
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
  rw [bench_port, PMF.mem_support_map_iff] at hv
  obtain ⟨r, hr, rfl⟩ := hv
  rw [Joint.moving, fixed_bind, PMF.mem_support_bind_iff, inside_eq, fixed_routed] at hr
  obtain ⟨r, hr, e⟩ := hr
  rw [fixed_bind, ← boardOf, fixed_recorded, PMF.pure_bind, fixed_pure, PMF.mem_support_pure_iff] at e
  exact ⟨r, hr, by rw [e]⟩
/-- A property of the game below and the records that all its moves keep holds at each end of each program. -/
theorem ends_inv {Inv : J.Inside C → Records J → Prop}
    (move : ∀ x s K, ¬ Ledger.Gone x → Inv s K → ∀ r ∈ (fixed (routes g) (Both.below U w Q key (.inr (.inl (Ledger.trimmed x))) s)).support, Inv r.2 K)
    (turn : ∀ x s K, Inv s K → ∀ r ∈ (fixed (routes g) (Both.below U w Q key (.inr (.inr x)) s)).support, Inv r.2 (recordOf (routes g).links K x r.1))
    (A : J.Player C α) (h : Inv u.1 u.2.1) : Ends U w Q key g t (fun _ u _ => Inv u.1 u.2.1) A u b := fun y hy => by
  rw [run_eq] at hy
  refine lawWith_serve_inv (Inv := fun (u : State J C) _ => Inv u.1 u.2.1) (fun x u k h r hr => ?_) A h y hy
  obtain ⟨s, K, O⟩ := u
  rcases x with z | x
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact h
  cases x with
  | move x =>
    rcases x with x | x
    · by_cases hx : Ledger.Gone x
      · rw [mem_gone (b := k.1) hx hr]; exact h
      · obtain ⟨v, hv, -, e, -⟩ := mem_move (b := k.1) hx hr
        rw [e]; exact move x s K hx h v hv
    · obtain ⟨v, hv, rfl⟩ := mem_turn (b := k.1) hr
      exact turn x s K h v hv
  | _ => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact h
theorem of_below {x : J.R.Calls C} {T : x.Reply → Run.World J.R C → Prop} (h : Run.Ends {} U Q key (fixedOf w g) T (call (R := Course.Calls.Reply) x) (outOf s))
    {r} (hr : r ∈ (fixed (routes g) (Both.below U w Q key x s)).support) : ∃ v, r.2 = into v ∧ T r.1 v := by
  rw [fixed_below, PMF.mem_support_map_iff] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  exact ⟨v.2, rfl, h v ((lawWith_call (Run.answer {} U Q key (fixedOf w g)) x _).symm ▸ hv)⟩
/-- A move of the holders, by the rules for scripts on the run. -/
theorem on_move {x : X.Move} {P : Option x.Reply → State J C → Keys J.Y → Prop} (hx : ¬ Ledger.Gone x ∧ Ledger.trimmed x = x)
    (h : Run.Ends {} U Q key (fixedOf w g) (fun r v => P (some r) (into v, K, O) b) (Run.mv x) (outOf s)) : Ends U w Q key g t P (play' (.inl x)) (s, K, O) b :=
  ends_call (.move (.inl x)) fun y hy => by
    have := mem_move hx.1 hy
    rw [hx.2] at this
    obtain ⟨r, hr, e, e', e''⟩ := this
    obtain ⟨v, k, h⟩ := of_below h hr
    rw [eq_of_heq e, e', e'', k]; exact h
/-- A step of a run, by the same rules. -/
theorem on_turn {x : J.R.Turn C} {P : Option x.Reply → State J C → Keys J.Y → Prop}
    (h : Run.Ends {} U Q key (fixedOf w g) (fun r v => P (some r) (into v, recordOf (fixedOf w g).g K x r, O) b) (Run.turn x) (outOf s)) :
    Ends U w Q key g t P (play' (.inr x)) (s, K, O) b := ends_call (.move (.inr x)) fun y hy => by
  obtain ⟨r, hr, rfl⟩ := mem_turn hy
  obtain ⟨v, k, h⟩ := of_below h hr
  rw [k]; exact h
theorem on_ask {z : J.More C} {P : z.Val → State J C → Keys J.Y → Prop} (h : P (more g z) u b) : Ends U w Q key g t P (call' (.ask z)) u b :=
  ends_call (.ask z) fun y hy => by
    obtain ⟨v₀, hv₀, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨v', hv, rfl⟩ := mem_lawWith_map.1 hv₀
    rw [bench_port, show fixed g ((truePorts w.1 w.2 key u.1).extra (.inl z)) = .pure (more g z) from rfl, PMF.pure_map, PMF.mem_support_pure_iff] at hv
    rw [hv]; exact h
theorem on_keys {P : (p.Party → J.Y.Γ.PK) → State J C → Keys J.Y → Prop} (h : P (fun j => (b.key j).1) u b) : Ends U w Q key g t P (call' .keys) u b :=
  ends_call .keys fun y hy => by
    obtain ⟨v₀, hv₀, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨v', hv, rfl⟩ := mem_lawWith_map.1 hv₀
    rw [bench_keys, PMF.mem_support_pure_iff] at hv
    rw [hv]; exact h
theorem on_fix {side known} {P : Unit → State J C → Keys J.Y → Prop} (h : P () (s, K, { O with fixed := some (O.fixed.getD (side, known)) }) b) :
    Ends U w Q key g t P (call' (.fix side known)) (s, K, O) b := ends_call (.fix side known) fun y hy => by
  rw [mem_lawWith_pure.1 hy]; exact h

/-! ## Scripts on the run -/
theorem recordOf_quiet {x : J.R.Turn C} (hx : Quiet x) (c r) : recordOf c K x r = K := by cases x <;> first | rfl | exact hx.elim
/-- **The ends of a plain script are the ends of its lift,** with records, accounts and keys as they were. -/
theorem ends_lifted {A : J.R.Player C α} (hA : Plain A) {P : Option α → State J C → Keys J.Y → Prop}
    (h : Run.Ends {} U Q key (fixedOf w g) (fun a v => P (some a) (into v, K, O) b) A (outOf s)) : Ends U w Q key g t P (lifted A) (s, K, O) b := by
  induction A generalizing s with
  | ret a => exact ends_pure (h (a, outOf s) (mem_lawWith_pure.2 rfl))
  | draw l k ih =>
    intro y hy
    rw [run_eq] at hy
    obtain ⟨c, hc, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    exact ih c (hA c) (fun z hz => h z ((PMF.mem_support_bind_iff ..).2 ⟨c, hc, hz⟩)) y ((run_eq (lifted (k c)) _).symm ▸ hy)
  | ask z k ih =>
    have h' : Run.Ends {} U Q key (fixedOf w g) (fun r v => Ends U w Q key g t P (lifted (k r)) (into v, K, O) b) (call (R := Course.Calls.Reply) z) (outOf s) :=
      Run.ends_call fun y hy => ih y.1 (s := into y.2) (hA.2 _) fun z hz => h z ((PMF.mem_support_bind_iff ..).2 ⟨y, hy, hz⟩)
    rcases z with z | x | x
    · refine ends_seq (A := call (R := Two (fun _ => Out) Deed.Reply) (.inl z)) (f := fun r => lifted (k r)) (ends_ask (J := J) (.inl z) fun y hy => ?_)
      obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
      rw [bench_port, fixed_call, PMF.pure_map, PMF.mem_support_pure_iff] at hv
      obtain ⟨v, e, h⟩ := of_below h' (r := (g (.inl (.inl (.inl (.inl (.inl z))))), s)) ((PMF.mem_support_pure_iff ..).2 rfl)
      rw [hv, show s = into v from e]; exact h
    · exact ends_seq (A := play' (.inl x)) (on_move hA.1 h')
    · exact ends_seq (A := play' (.inr x)) (on_turn (by simp only [recordOf_quiet hA.1]; exact h'))
theorem Plain.bind {A : J.R.Player C α} {f : α → J.R.Player C β} (h : Plain A) (h' : ∀ a, Plain (f a)) : Plain (A >>= f) := by
  induction A with
  | ret a => exact h' a
  | draw l k ih => exact fun c => ih c (h c)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem plain_call {z : J.R.Calls C} (h : Mild z) : Plain (call (R := Course.Calls.Reply) z) := ⟨h, fun _ => trivial⟩
theorem plain_gather {f : p.Party → J.R.Player C β} (h : ∀ j, Plain (f j)) (L m) : Plain (Run.gather f L m) := by
  induction L generalizing m with
  | nil => trivial
  | cons j L ih => exact (h j).bind fun _ => ih _
theorem plain_mv {x : X.Move} (h : ¬ Ledger.Gone x) (e : Ledger.trimmed x = x) : Plain (Run.mv (Y := J.R) (C := C) x) := plain_call (z := .inr (.inl x)) ⟨h, e⟩
theorem plain_turn {x : J.R.Turn C} (h : Quiet x) : Plain (Run.turn x) := plain_call (z := .inr (.inr x)) h
theorem plain_name (y : Option Item) : Plain (Run.mv (Y := J.R) (C := C) (.name y {} 0)) := plain_mv id (by simp only [Ledger.trimmed]; congr 2 <;> funext <;> simp)
/-- The script up to the start of a run is plain. -/
theorem plain_prepare (n : Name) : Plain (Run.prepare (Y := J.R) (C := C) n) := by
  have stock (L : List Item) : Plain (Run.stock (Y := J.R) (C := C) L) := by
    induction L with
    | nil => trivial
    | cons y L ih => exact (plain_mv (x := .late (.call (Run.making y) _)) id rfl).bind fun _ => (plain_name _).bind fun _ => ih
  exact (plain_mv (x := .late (.call .key _)) id rfl).bind fun _ => (plain_name _).bind fun _ => (stock _).bind fun _ =>
    (plain_gather (fun j => (plain_mv (x := .lock j n) id rfl).bind fun _ => plain_mv (x := .ready j n) id rfl) _ _).bind fun _ =>
      (plain_turn (x := .fix _) trivial).bind fun _ => plain_turn (x := .offer ..) trivial

end RobustTables.Witness.Joined
