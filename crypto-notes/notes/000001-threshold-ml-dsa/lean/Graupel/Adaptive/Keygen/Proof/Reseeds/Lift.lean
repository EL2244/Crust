import Graupel.Adaptive.Keygen.Proof.Plan
import Graupel.Keygen.Whole.Proof.IdealRun.Plant
import Graupel.Proof.IdealKeygen.Seeds
/-! # After the ideal key generation, under adaptive corruption: signing does not read the seed of the table -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Seeding
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.IdealKeygen (seeded)
open Graupel.IdealKeygen.Seeding (step_seed step_secrets plain_step liftState liftKeys)
open Graupel.Keygen.Whole.Bridge (alone put answer_step)
open Graupel.Tamper (mm)
open Graupel.Release (Entry)

/-! ## A host above another, on two fixed tables -/
theorem serve_lift {Z Q α σ β : Type} {V : Z → Type} {R : Q → Type} {g g' : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {ex : (x : Q) → β → Prog Q R (R x × β)} {lift : σ → σ} {Inv : σ → β → Prop} {last : α → σ → Prog Z V Prop}
    (step : ∀ x u b, Inv u b → ∃ (x' : Q) (f : R x' → R x × β), ex x b = f <$> call x' ∧
      Common.fixed g' (h x (lift u)) = (Common.fixed g (h x' u)).map (fun r => ((f r.1).1, lift r.2)) ∧
      ∀ r ∈ (Common.fixed g (h x' u)).support, Inv r.2 (f r.1).2)
    (ends : ∀ a u, Common.fixed g' (last a (lift u)) = Common.fixed g (last a u)) (p : Prog Q R α) : ∀ u b, Inv u b →
    Common.fixed g' (p.serve h (lift u) >>= fun r => last r.1 r.2) = Common.fixed g ((Prod.fst <$> p.serve ex b).serve h u >>= fun r => last r.1 r.2) := by
  induction p with
  | ret a => exact fun u _ _ => ends a u
  | draw q k ih => exact fun u b tr => congrArg q.bind (funext fun c => ih c u b tr)
  | ask x k ih =>
    intro u b tr
    obtain ⟨x', f, e, law, keep⟩ := step x u b tr
    have r₁ : ((Prog.ask x k).serve h (lift u) >>= fun r => last r.1 r.2) =
        h x (lift u) >>= fun r => (k r.1).serve h r.2 >>= fun r => last r.1 r.2 := Law.bind_assoc ..
    have r₂ : ((Prod.fst <$> (Prog.ask x k).serve ex b).serve h u >>= fun r => last r.1 r.2) =
        h x' u >>= fun r => (Prod.fst <$> (k (f r.1).1).serve ex (f r.1).2).serve h r.2 >>= fun r => last r.1 r.2 := by
      show ((Prod.fst <$> (ex x b >>= _)).serve h u >>= _) = _
      rw [e]; exact Law.bind_assoc ..
    rw [r₁, r₂, fixed_bind, fixed_bind, law, PMF.bind_map]
    refine PMF.ext fun v => ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun r => ?_
    by_cases m : r ∈ (Common.fixed g (h x' u)).support
    · exact congrArg (fun q : PMF Prop => _ * q v) (ih _ _ _ (keep r m))
    · rw [(PMF.apply_eq_zero_iff ..).2 m, zero_mul, zero_mul]

/-! ## Two tables of the oracles -/
variable (s t : Key) (g : (z : Query) → z.Ans)
/-- The table with the halves at s and at t exchanged. -/
def turned : (z : Query) → z.Ans
  | .inl (.halvesSk y) => g (.inl (.halvesSk (Equiv.swap s t y))) | .inl (.halvesOk y) => g (.inl (.halvesOk (Equiv.swap s t y))) | z => g z
def turn : (z : Query) → Prog Query Query.Ans z.Ans
  | .inl (.halvesSk y) => call (R := Query.Ans) (.inl (.halvesSk (Equiv.swap s t y)))
  | .inl (.halvesOk y) => call (R := Query.Ans) (.inl (.halvesOk (Equiv.swap s t y))) | z => call z
theorem fixed_turn {α : Type} (p : Prog Query Query.Ans α) : Common.fixed g (p.via (turn s t)) = Common.fixed (turned s t g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => rcases z with z | z; (cases z <;> exact ih _); exact ih _
theorem lazy_turn {α : Type} (p : Prog Query Query.Ans α) :
    lazy Query.law (p.via (turn s t)) (fun _ => none) = lazy Query.law p fun _ => none := by
  let e : Query → Query := fun
    | .inl (.halvesSk y) => .inl (.halvesSk (Equiv.swap s t y)) | .inl (.halvesOk y) => .inl (.halvesOk (Equiv.swap s t y)) | z => z
  let m : (z : Query) → (e z).Ans → z.Ans := fun z => by rcases z with z | z; (cases z <;> exact id); exact id
  have inv (z) : e (e z) = z := by rcases z with z | z; (cases z <;> simp [e]); rfl
  refine Eq.trans (congrArg (lazy _ · _) ?_) (lazy_renamed (e := e) (m := m) (LeftInverse.injective inv)
    (fun z => by rcases z with z | z; (cases z <;> exact PMF.map_id _); exact PMF.map_id _) p _ _ fun _ => rfl)
  unfold renamed
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => rcases z with z | z; (cases z <;> exact congrArg _ (funext fun v => ih v)); exact congrArg _ (funext fun v => ih v)

/-! ## States with the other seed -/
variable {E : Evaluator} (blind : IdealKeygen.Blind E) {F : Primitives E} {T N : ℕ}
def liftPair (h : Option Digest) (u : State E × List (State E)) : State E × List (State E) := (liftState s h u.1, u.2.map (reseat s))
def liftConfig (h : Option Digest) (c : Config (scheme F T N)) : Config (scheme F T N) :=
  ⟨{ c.log with pub := seeded s c.log.pub }, fun i => liftPair s h (c.state i), c.shared⟩
variable (F) in
/-- The code of one step of a party, on the oracles. -/
def own (u : State E × List (State E)) (r : ℕ) (x : Command types ⊕ Input) :
    Prog Query Query.Ans ((Output × List (Note types)) × State E × List (State E)) :=
  (input u.1.secrets x).elim (pure ((.refused, []), u)) fun x =>
    (fun y => ((y.1, notes y.1), y.2, u.1 :: u.2)) <$> (step u.1 r x).via (answers F u.1.secrets.keys)
include blind in
theorem own_lift (u : State E × List (State E)) (r x) : (own F (liftPair s none u) r x).via (turn s t) =
    (fun y => (y.1, liftPair s none y.2)) <$> own F u r x := by
  obtain ⟨⟨p, run, batch⟩, l⟩ := u
  show Prog.via _ ((input p x).elim _ fun x => _ <$> Prog.via (answers F p.keys) (step ⟨{ p with table := seeded s p.table }, run, batch⟩ r x)) =
    _ <$> (input p x).elim _ _
  cases input p x
  · rfl
  simp only [Option.elim]
  rw [Common.via_map, via_via, step_seed blind, Common.via_map, step_secrets p, Common.via_map, Common.via_map, mm, mm, mm, mm,
    (plain_step _ _ _).via_eq (f' := answers F p.keys) (by
      rintro ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _) h <;> first | rfl | cases h)]
  rfl
theorem alone_eq (i r x) (w : Log (scheme F T N)) (u z) : alone (model F T N) i r x w u z =
    if ¬ w.Corrupt i ∧ (model F T N).allows w i r x ∧ (x.isLeft → ∀ t, ¬ w.Started i r t) then
      sample (PMF.pure ()) >>= fun _ => (fun y => some (y, z)) <$> own F u r x else pure none := by
  refine if_congr Iff.rfl (bind_congr fun _ => ?_) rfl
  have link {β : Type} (p : Prog Query Query.Ans β) (bad) :
      (onOracles p).serve ((scheme F T N).link bad i) z = (·, z) <$> p := by
    rw [onOracles, Proof.Text.serve_via, Proof.Text.serve_kept (r := call) fun _ => rfl, via_self]
  exact (congrArg (some <$> ·) (link (own F u r x) _)).trans (mm ..)
include blind in
theorem step_lift (i r x) (c : Config (scheme F T N)) :
    Common.fixed (turned s t g) ((model F T N).answer (.step i r x) (liftConfig s none c)) =
      (Common.fixed g ((model F T N).answer (.step i r x) c)).map fun r => (r.1, liftConfig s none r.2) := by
  rw [← fixed_turn, ← fixed_map]
  refine congrArg (Common.fixed g) ?_
  rw [answer_step, answer_step]
  erw [alone_eq, alone_eq]
  by_cases ok : ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i r x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i r t)
  swap; · rw [if_neg ok, if_neg (by exact ok)]; rfl
  rw [if_pos ok, if_pos (by exact ok)]
  refine congrArg (Prog.draw _) (funext fun _ => ?_)
  refine (Common.via_map ..).trans ((congrArg (_ <$> ·) ((Common.via_map ..).trans
    (congrArg (_ <$> ·) (own_lift s t blind (c.state i) r x)))).trans ?_)
  refine (mm ..).trans ((mm ..).trans (Eq.trans ?_ ((mm ..).trans (mm ..)).symm))
  refine congrArg (· <$> _) (funext fun y => congrArg (fun u => (_, (⟨_, u, _⟩ : Config (scheme F T N)))) (funext fun j => ?_))
  exact (@apply_update _ (fun a b => propDecidable (a = b)) _ _ (fun _ => liftPair s none) c.state i y.2 j).symm
theorem corrupt_lift (i h) (c : Config (scheme F T N)) : (model F T N).answer (.corrupt i) (liftConfig s h c) =
    (fun r => (r.1.map (liftPair s h), liftConfig s h r.2)) <$> (model F T N).answer (.corrupt i) c := by
  by_cases ok : (model F T N).corruptible c.log i ∧ ¬ c.log.Corrupt i
  · rw [Model.answer, Model.answer, if_pos ok, if_pos (by exact ok)]; rfl
  · rw [Model.answer, Model.answer, if_neg ok, if_neg (by exact ok)]; rfl
include blind in
theorem entries_lift (κ c x r) : After.entries F T N Tamper.Release.Answered (liftKeys s κ) (liftConfig s none c) x r =
    After.entries F T N Tamper.Release.Answered κ c x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  unfold After.entries
  show (match State.run (c.state i : State E × List (State E)).1 run with | .told _ _ view live => _ | _ => _) = _
  dsimp only
  cases State.run (c.state i : State E × List (State E)).1 run <;> try rfl
  obtain ⟨-, rest⟩ := blind s (c.state i : State E × List (State E)).1.secrets.table
  obtain ⟨va, re, sw⟩ := rest (c.state i : State E × List (State E)).1.secrets.id
  refine List.filterMap_congr fun a _ => congrArg _ (funext fun k => congrArg _ (funext fun l => if_congr Iff.rfl ?_ rfl))
  unfold Graupel.Release.padInputs Evaluator.lockInput
  simp only [liftConfig, liftPair, liftState, va, re, sw]; rfl
theorem goal_lift (k : Count) (h l f) (c : Config (scheme F T N)) :
    Common.fixed (turned s t g) ((model F T N).forged 4 (k.new T N F l) f (liftConfig s h c)) =
      Common.fixed g ((model F T N).forged 4 (k.new T N F l) f c) := by
  rw [← fixed_turn]
  refine congrArg (Common.fixed g) ?_
  have reach (b k k') : (model F T N).Reach (liftConfig s h c).log b k k' ↔ (model F T N).Reach c.log b k k' :=
    ⟨fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a,
      fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a⟩
  have line (b k k') : (model F T N).Line (liftConfig s h c).log b k k' ↔ (model F T N).Line c.log b k k' :=
    ⟨fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih a m v,
      fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih a m v⟩
  have new : k.new T N F l (liftConfig s h c).log f = k.new T N F l c.log f := by
    cases k <;> simp only [Count.new, Unsigned, Model.New, line] <;> rfl
  simp only [Model.forged, Model.valid, Model.Protects, reach, new, Common.via_bind]
  refine congrArg (· >>= _) (congrArg (· >>= _) (via_accepts' ..))
end Graupel.Adaptive.Keygen.Seeding
