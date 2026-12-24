import Graupel.Flat.Tamper.Seeds.Statement
import Graupel.Flat.Witness.Carry
import Graupel.Flat.Witness.Means
import Graupel.Proof.Tamper.Late
/-! # Flat Graupel with a tied seed: a step reads no seed, and the goals pass between the two schemes -/
noncomputable section
namespace Graupel.Flat.Tamper.Seeds
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (mm mb bm)
open Graupel.Turns.Crew (Only only_call)
open Graupel.Flat.Witness (Conf ownStep answerWith carry carryLog carryConf carry_step carry_corrupt carry_started carry_allows
  only_step only_pad only_pure)
variable {E : Evaluator} (blind : Blind E) (s : Key)

/-! ## One step -/
def seat (p : Secrets) (y : Output × State E) : Output × State E := (y.1, { y.2 with secrets := p })
include blind in
theorem own_seed (p : Secrets) : Acts.own (E := E) { p with table := seeded s p.table } = Acts.own p := by
  obtain ⟨-, va, re, sw⟩ := (blind s).1 p.id p.table.toTable
  have noise (x : Place E) : noisy E (Secrets.origin { p with table := seeded s p.table } x) = noisy E (p.origin x) := by
    funext m v u i
    exact congrArg (fun c : ℕ → ℕ → ℕ → ZQ → ℤ => roundGrid _ (c _ _ _ _) _) ((blind s).2 (p.origin x))
  have prod (b k) : E.products (seeded s p.table) b k p.id = E.products p.table b k p.id := by
    funext c r v n
    unfold Evaluator.products
    rw [show (seeded s p.table).toTable = IdealKeygen.seeded s p.table.toTable from rfl, va, re, sw]
  unfold Acts.own
  dsimp only
  simp only [noise, prod]
  rw [show (seeded s p.table).toTable = IdealKeygen.seeded s p.table.toTable from rfl, va]
  rfl
include blind in
theorem step_seed (X : Acts (Flat.Call.Ans (E := E)) E) (p : Secrets) (run batch r x) :
    step X ⟨{ p with table := seeded s p.table }, run, batch⟩ r x =
      seat { p with table := seeded s p.table } <$> step X ⟨p, run, batch⟩ r x := by
  have bind {α : Type} {f : Output × State E → Output × State E} {q : Code E α} {g g' : α → Code E (Output × State E)}
      (h : ∀ a, g' a = f <$> g a) : q >>= g' = f <$> (q >>= g) := (congrArg _ (funext h)).trans (mb ..).symm
  have map {α : Type} {f : Output × State E → Output × State E} {q : Code E α} {g g' : α → Output × State E}
      (h : ∀ a, g' a = f (g a)) : g' <$> q = f <$> g <$> q := (congrArg (· <$> q) (funext h)).trans (mm ..).symm
  have cond {f : Output × State E → Output × State E} {c : Prop} {_ : Decidable c} {a b a' b' : Code E (Output × State E)}
      (h : a' = f <$> a) (h' : b' = f <$> b) : ite c a' b' = f <$> ite c a b := by split_ifs <;> assumption
  obtain ⟨ev, va, re, sw⟩ := (blind s).1 p.id p.table.toTable
  have prod (b k) : E.products (seeded s p.table) b k p.id = E.products p.table b k p.id := by
    funext c r v n
    unfold Evaluator.products
    rw [show (seeded s p.table).toTable = IdealKeygen.seeded s p.table.toTable from rfl, va, re, sw]
  have e₁ : X.tell { p with table := seeded s p.table } = X.tell p := by
    unfold Acts.tell; dsimp only
    rw [show (seeded s p.table).toTable = IdealKeygen.seeded s p.table.toTable from rfl, va]
  have e₂ : X.close { p with table := seeded s p.table } = X.close p := by
    unfold Acts.close; dsimp only
    simp only [prod]
    rw [show (seeded s p.table).toTable = IdealKeygen.seeded s p.table.toTable from rfl, va]
    rfl
  unfold step
  dsimp only
  rw [e₁, e₂, show (seeded s p.table).toTable = IdealKeygen.seeded s p.table.toTable from rfl, ev]
  split
  all_goals repeat' first | refine cond ?_ ?_ | refine bind fun _ => ?_ | exact map fun _ => rfl | split | rfl
/-- The call reads no expanded value and hashes no table or sharing. -/
def Plain : Flat.Call E → Prop
  | .oracle (.inl (.inr _)) | .hash (.table _) | .hash (.sharing ..) => False
  | _ => True
theorem plain_step (u : State E) (r x) : Only Plain (ownStep u r x) := by
  let X : Acts (Flat.Call.Ans (E := E)) E := { Acts.own u.secrets with
    hash := fun | .sharing .. | .table _ => pure 0 | y => call (Flat.Call.hash y) }
  have pads (S m c) : Only Plain (pad (E := E) u.secrets S m c) := only_pad _ fun _ => trivial
  have one {y : Flat.Call E} (h : Plain y) : Only Plain (call y : Code E _) := only_call h
  rw [show ownStep u r x = step X u r x from rfl]
  refine only_step (X := X) (fun _ => one (by trivial)) (fun _ => one (by trivial))
    (fun y => by cases y <;> first | exact one (by trivial) | exact trivial)
    (fun _ _ _ => (one (by trivial)).bind fun _ => (one (by trivial)).map) (fun _ _ _ _ => trivial) (fun _ _ _ _ => (one (by trivial)).map)
    (fun _ _ _ => (one (by trivial)).bind fun _ => (pads ..).map) (fun _ _ _ _ _ => (one (by trivial)).bind fun _ => (pads ..).map)
    (fun _ _ _ _ _ => (one (by trivial)).bind fun _ => (pads ..).map) (fun _ _ _ _ => ?_) u r
  dsimp only [X, Acts.own]
  unfold matrices
  with_reducible
    refine Only.bind (Only.bind (Turns.Crew.only_each fun _ => ?_) fun _ => Only.bind ?_ fun _ => only_pure _) fun _ =>
      Only.bind ?_ fun _ => Only.bind ?_ fun _ => (pads ..).bind fun _ => (pads ..).bind fun _ => only_pure _
  all_goals exact one (by trivial)

/-! ## Two tables of the oracles -/
variable (t : Key) (g : (z : Oracle) → z.Ans)
/-- The table with the values at s and at t exchanged. -/
def turned : (z : Oracle) → z.Ans
  | .inl (.inr (.halvesSk y)) => g (.inl (.inr (.halvesSk (Equiv.swap s t y))))
  | .inl (.inr (.halvesOk y)) => g (.inl (.inr (.halvesOk (Equiv.swap s t y))))
  | .inl (.inr (.zMatrix y)) => g (.inl (.inr (.zMatrix (Equiv.swap s t y))))
  | z => g z
theorem fixed_turn {α : Type} (p : Prog Oracle Oracle.Ans α) : fixed g (p.via (turn s t call)) = fixed (turned s t g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => rcases z with (z | _ | _ | _ | _ | _) | z <;> exact ih _
theorem lazy_turn {α : Type} (p : Prog Oracle Oracle.Ans α) :
    lazy Oracle.dist (p.via (turn s t call)) (fun _ => none) = lazy Oracle.dist p fun _ => none := by
  let e : Oracle → Oracle := fun
    | .inl (.inr (.halvesSk y)) => .inl (.inr (.halvesSk (Equiv.swap s t y)))
    | .inl (.inr (.halvesOk y)) => .inl (.inr (.halvesOk (Equiv.swap s t y)))
    | .inl (.inr (.zMatrix y)) => .inl (.inr (.zMatrix (Equiv.swap s t y)))
    | z => z
  let m : (z : Oracle) → (e z).Ans → z.Ans := fun z => by rcases z with (z | _ | _ | _ | _ | _) | z <;> exact id
  have inv (z) : e (e z) = z := by rcases z with (z | _ | _ | _ | _ | _) | z <;> simp [e]
  refine Eq.trans (congrArg (lazy _ · _) ?_) (Hop.Moment.tables.1 _ _ _ _ Oracle.Ans Oracle.dist Oracle.dist e m p
    (LeftInverse.injective inv) fun z => by rcases z with (z | _ | _ | _ | _ | _) | z <;> exact PMF.map_id _)
  refine congrArg (p.via ·) (funext fun z => ?_)
  rcases z with (z | _ | _ | _ | _ | _) | z <;> rfl

/-! ## From the game for the other hash to the tied game -/
variable (f : Key → Key) (F : Primitives E) {T N : ℕ}
abbrev again (t : Table) : Table := seeded (f t.ρ) t
def liftState (u : State E) : State E := { u with secrets.table := again f u.secrets.table }
def liftKeys (κ : Keys) : Keys := { κ with table := IdealKeygen.seeded (f κ.table.ρ) κ.table }
def liftLog (w : Log (scheme (rehashed f F) T N)) : Log (scheme F T N) := { carryLog F w with pub := again f w.pub }
def lift (c : Conf (rehashed f F) T N) : Conf F T N := ⟨liftLog f F c.log, fun i => liftState f (c.state i), liftKeys f c.shared⟩
include blind in
theorem moved_lift (u : State E) (r x) : ((ownStep (liftState f u) r x).via (primitives F u.secrets.keys)).via (turn s t call) =
    (fun y => (y.1, liftState f y.2)) <$> (ownStep u r x).via (primitives (rehashed f F) u.secrets.keys) := by
  obtain ⟨p, run, batch⟩ := u
  have same := step_seed blind p.table.seed (Acts.own p) p run batch r x
  show Prog.via _ (Prog.via _ (step (Acts.own { p with table := seeded (f p.table.ρ) p.table })
    ⟨{ p with table := seeded (f p.table.ρ) p.table }, run, batch⟩ r x)) = _ <$> Prog.via _ (step (Acts.own p) ⟨p, run, batch⟩ r x)
  rw [Common.via_via, own_seed blind, step_seed blind, Common.via_map]
  refine Eq.trans ?_ (congrArg (fun q => _ <$> Prog.via _ q) same).symm
  rw [Common.via_map, mm, (plain_step ⟨p, run, batch⟩ r x).via_eq (f' := primitives (rehashed f F) p.keys) (by
    rintro (((z | z) | z) | y | _) h
    exacts [rfl, h.elim, rfl, by cases y <;> first | rfl | exact h.elim, rfl])]
  rfl
variable {f F}
theorem lift_step {w : Log (scheme (rehashed f F) T N)} {i r x o n} :
    .step i r x o n ∈ (liftLog f F w).events ↔ .step i r x o n ∈ w.events := carry_step
theorem lift_corrupt {w : Log (scheme (rehashed f F) T N)} {i} : (liftLog f F w).Corrupt i ↔ w.Corrupt i := carry_corrupt
theorem lift_started {w : Log (scheme (rehashed f F) T N)} {i r c} : (liftLog f F w).Started i r c ↔ w.Started i r c := carry_started
theorem lift_noted {w : Log (scheme (rehashed f F) T N)} {i r n} : (liftLog f F w).Noted i r n ↔ w.Noted i r n :=
  exists₃_congr fun _ _ _ => and_congr_left' carry_step
include blind in
theorem answer_lift (i r x) (c : Conf (rehashed f F) T N) :
    fixed (turned s t g) ((model F T N).answer (.step i r x) (lift f F c)) =
      (fixed g ((model (rehashed f F) T N).answer (.step i r x) c)).map fun y => (y.1, lift f F y.2) := by
  rw [← Witness.answer_real, ← Witness.answer_real, ← fixed_turn, ← Hop.fixed_map]
  refine congrArg (fixed g) ?_
  simp only [answerWith]
  rw [apply_ite (Functor.map _), apply_ite (Prog.via _)]
  refine if_congr (and_congr lift_corrupt.not (and_congr (carry_allows (G := F) (w := c.log))
    (imp_congr_right fun _ => forall_congr' fun _ => lift_started.not))) ?_ rfl
  have up (y : State E) : update (lift f F c).state i (liftState f y) = fun j => liftState f (update c.state i y j) :=
    funext fun j => (apply_update (fun _ => liftState f) c.state i y j).symm
  rw [Common.via_map, mm]
  show _ <$> Prog.via _ ((input (State.secrets (c.state i)) x).elim _ _) = _
  cases input (State.secrets (c.state i)) x with
  | none => exact congrArg (fun u => (pure (_, (⟨_, u, _⟩ : Conf F T N)) : Prog Oracle Oracle.Ans _)) (up _)
  | some y =>
    refine (congrArg (_ <$> ·) (moved_lift blind s t f F (c.state i) r y)).trans ((mm ..).trans ?_)
    exact congrArg (· <$> _) (funext fun y => congrArg (fun u => (_, (⟨_, u, _⟩ : Conf F T N))) (up y.2))

/-! ## The goals -/
section
variable {w : Log (scheme (rehashed f F) T N)}
theorem lift_honest {h c} : (model F T N).Honest (liftLog f F w) h c ↔ (model (rehashed f F) T N).Honest w h c := by
  simp only [Model.Honest, Log.Party, lift_corrupt, lift_noted]; rfl
theorem lift_enough {h P} : (model F T N).Enough (liftLog f F w) h P ↔ (model (rehashed f F) T N).Enough w h P := by
  simp only [Model.Enough, lift_honest]
theorem lift_agreed {b h n} : (model F T N).Agreed (liftLog f F w) b h n ↔ (model (rehashed f F) T N).Agreed w b h n := by
  simp only [Model.Agreed, Log.Party, lift_enough, lift_started]; rfl
theorem lift_released {y c r} : (liftLog f F w).Released y c r ↔ w.Released y c r := by
  simp only [Log.Released, Log.Party, lift_started, lift_noted]; rfl
theorem lift_line {b k k'} : (model F T N).Line (liftLog f F w) b k k' ↔ (model (rehashed f F) T N).Line w b k k' := by
  have party {c h n} : (liftLog f F w).Party c (fun i => ∃ run aux, (liftLog f F w).Started i run (.reshare h n aux) ∧
      (liftLog f F w).Noted i run (.key h.key)) ↔ w.Party c fun i => ∃ run aux, w.Started i run (.reshare h n aux) ∧
      w.Noted i run (.key h.key) := by simp only [Log.Party, lift_started, lift_noted]; rfl
  exact ⟨fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih (lift_agreed.1 a) m (party.1 v),
    fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih (lift_agreed.2 a) m (party.2 v)⟩
theorem lift_protects {b k} : (model F T N).Protects (liftLog f F w) b k ↔ (model (rehashed f F) T N).Protects w b k := by
  have reach {k'} : (model F T N).Reach (liftLog f F w) b k k' ↔ (model (rehashed f F) T N).Reach w b k k' :=
    ⟨fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih (lift_agreed.1 a),
      fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih (lift_agreed.2 a)⟩
  simp only [Model.Protects, Log.Born, Model.Fit, Log.Party, reach, lift_honest, lift_started, lift_noted]; rfl
theorem lift_new {did a} : (model F T N).New (liftLog f F w) did true 4 a ↔ (model (rehashed f F) T N).New w did true 4 a := by
  refine forall_congr' fun h => imp_congr lift_line (not_congr ?_)
  show (∃ r : Request types, _ ∧ _ ∧ _ ∧ _) ↔ ∃ r : Request types, _ ∧ _ ∧ _ ∧ _
  simp only [lift_enough, lift_honest, Log.Answered, lift_released, Bool.false_eq_true, false_imp_iff]
end
theorem valid_lift (a) (w : Log (scheme (rehashed f F) T N)) : fixed (turned s t g) ((model F T N).valid (liftLog f F w) 4 a) =
    fixed g ((model (rehashed f F) T N).valid w 4 a) := by
  rw [← fixed_turn]
  refine congrArg (fixed g) ((Hop.via_bind ..).trans ?_)
  refine (congrArg (· >>= _) (via_accepts' ..)).trans (bind_congr fun v => ?_)
  exact congrArg (fun p => (pure (v ∧ p) : Prog Oracle Oracle.Ans Prop)) (propext lift_protects)
theorem goal_lift (a) (c : Conf (rehashed f F) T N) : fixed (turned s t g) (goal F T N a (lift f F c)) =
    fixed g (goal (rehashed f F) T N a c) := by
  refine (Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) (valid_lift s t g a c.log)).trans (Eq.trans ?_ (Hop.fixed_bind ..).symm))
  refine congrArg _ (funext fun v => congrArg (fun p => PMF.pure (v ∧ p)) (propext (forall_congr' fun y => imp_congr ?_ ?_)))
  · unfold Mark.Holds; rfl
  rw [show (lift f F c).log.Released y = c.log.Released y from funext₂ fun _ _ => propext lift_released]
  exact lift_new
theorem padded_lift (a) (c : Conf (rehashed f F) T N) : fixed (turned s t g) (unpadded F T N a (lift f F c)) =
    fixed g (unpadded (rehashed f F) T N a c) := by
  refine (Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) (valid_lift s t g a c.log)).trans (Eq.trans ?_ (Hop.fixed_bind ..).symm))
  refine congrArg _ (funext fun v => congrArg (fun p => PMF.pure (v ∧ p)) (propext (forall₂_congr fun l r => ?_)))
  refine Iff.trans (iff_of_eq (congrArg (fun d => (model F T N).New _ d true 4 a) (funext₂ fun _ _ => propext ?_))) lift_new
  exact exists_congr fun _ => and_congr_right' (and_congr_right' lift_released)
end Graupel.Flat.Tamper.Seeds
