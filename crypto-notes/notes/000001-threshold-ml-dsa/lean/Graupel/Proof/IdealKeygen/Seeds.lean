import Common.OracleGames.Proof.Relabel
import Common.Threshold.Proof.AverageFrom
import Graupel.Proof.Delivery.SomeOnly
import Graupel.Proof.IdealKeygen.Answered
import Graupel.Statement.IdealKeygen.Seeds
open Common.Hop
/-! # Graupel after the ideal key generation: the seed of the table may depend on ρ -/
noncomputable section
namespace Graupel.IdealKeygen.Seeding
open Classical Finset Function Common Common.Threshold Graupel.Out
open Graupel.Tamper (Change Short mm mb bm)
open Graupel.Tamper.Release (Opens Test entries)
open Graupel.Release (Entry)
open Graupel.Luck.Some (Only only_call only_each only_forEach only_mapM only_openAll)
open Graupel.Proof.Text (map_twice then_map map_then serve_kept)
variable {E : Evaluator} (blind : Blind E) (s : Key)
attribute [local irreducible] Short

/-! ## A step reads neither the seed nor the oracles for the halves -/
include blind in
theorem step_seed (p : Secrets) (run batch r x) : step (E := E) ⟨{ p with table := seeded s p.table }, run, batch⟩ r x =
    seat { p with table := seeded s p.table } <$> step ⟨p, run, batch⟩ r x := by
  have bind {α : Type} {f : Output × State E → Output × State E} {q : Code E α} {g g' : α → Code E (Output × State E)}
      (h : ∀ a, g' a = f <$> g a) : q >>= g' = f <$> (q >>= g) := (congrArg _ (funext h)).trans (then_map ..).symm
  have map {α : Type} {f : Output × State E → Output × State E} {q : Code E α} {g g' : α → Output × State E}
      (h : ∀ a, g' a = f (g a)) : g' <$> q = f <$> g <$> q := (congrArg (· <$> q) (funext h)).trans (map_twice ..).symm
  have cond {f : Output × State E → Output × State E} {c : Prop} {_ : Decidable c} {a b a' b' : Code E (Output × State E)}
      (h : a' = f <$> a) (h' : b' = f <$> b) : ite c a' b' = f <$> ite c a b := by split_ifs <;> assumption
  obtain ⟨ev, rest⟩ := blind s p.table
  obtain ⟨va, re, sw⟩ := rest p.id
  have e₀ : coins (E := E) { p with table := seeded s p.table } = coins p := rfl
  have e₁ : commitW (E := E) { p with table := seeded s p.table } = commitW p := by
    unfold commitW
    rw [e₀, show pad (E := E) { p with table := seeded s p.table } = pad p from rfl,
      show phaseShare { p with table := seeded s p.table } = phaseShare p from rfl]; rfl
  have e₂ : gated (E := E) { p with table := seeded s p.table } = gated p := rfl
  have e₃ : shareValue (E := E) { p with table := seeded s p.table } = shareValue p := by
    unfold shareValue; dsimp only; rw [va]; rfl
  have e₄ : shareResponse (E := E) { p with table := seeded s p.table } = shareResponse p := by
    unfold shareResponse Evaluator.lockInput; dsimp only; rw [va, re, sw]; rfl
  unfold step
  dsimp only
  rw [e₀, e₁, e₂, e₃, e₄, ev]
  split
  all_goals repeat' first | refine cond ?_ ?_ | refine bind fun _ => ?_ | exact map fun _ => rfl | split | rfl
theorem step_secrets (p : Secrets) (run batch r x) : step (E := E) ⟨p, run, batch⟩ r x = seat p <$> step ⟨p, run, batch⟩ r x := step_keys p.keys p ..
/-- The call is none for the halves c1. -/
def Plain : Graupel.Call E → Prop | .oracle (.halvesSk _) | .oracle (.halvesOk _) => False | _ => True
theorem plain_step (u : State E) (r x) : Only Plain (step u r x) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Code E α} (h : Only Plain a) (h' : Only Plain b) : Only Plain (ite c a b) := by
    split_ifs <;> assumption
  unfold step commitW gated shareValue shareResponse pickChallenge digest pad coins shake oracle Graupel.hash
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine Only.map ?_
    | with_reducible refine only_forEach fun _ _ => ?_
    | with_reducible refine only_each fun _ => ?_
    | with_reducible refine only_mapM (fun _ => ?_) _
    | with_reducible refine only_openAll (fun _ _ => ?_) ..
    | exact only_call trivial
    | split
    | exact trivial
    | exact fun _ => trivial
variable (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem step_form (i r x) (g : Config (scheme F T N)) : (model F T N).answer (.step i r x) g = if Allowed F T N g i r x then
    sample (PMF.pure ()) >>= fun _ => (fun y => (some (y.1, notes y.1), ⟨g.log.add (.step i r x y.1 (notes y.1)), update g.state i y.2, g.shared⟩)) <$>
      (Out.moved (g.state i) r x).via (primitives F (State.secrets (g.state i)).keys) else pure (none, g) := by
  refine if_congr Iff.rfl (bind_congr fun _ => ?_) rfl
  have link {β : Type} (p : Prog Oracle Oracle.Ans β) (bad) :
      (onOracles p).serve ((scheme F T N).link bad i) g.shared = (·, g.shared) <$> p := by
    rw [onOracles, Proof.Text.serve_via, serve_kept (r := call) fun _ => rfl, via_self]
  show ((onOracles _).serve _ _ >>= _) = _
  erw [link, map_then]
  rw [show (fun a b : types.Id => propDecidable (a = b)) = instDecidableEqFin 128 from Subsingleton.elim ..]
  unfold Out.moved
  cases input (g.state i : State E).secrets x
  · rfl
  · simp only [Option.elim]
    erw [map_then]; rfl

/-! ## Two tables of the oracles -/
variable (t : Key) (g : (z : Oracle) → z.Ans)
/-- The table with the halves at s and at t exchanged. -/
def turned : (z : Oracle) → z.Ans
  | .halvesSk y => g (.halvesSk (Equiv.swap s t y)) | .halvesOk y => g (.halvesOk (Equiv.swap s t y)) | z => g z
def turn : (z : Oracle) → Prog Oracle Oracle.Ans z.Ans
  | .halvesSk y => call (Oracle.halvesSk (Equiv.swap s t y)) | .halvesOk y => call (Oracle.halvesOk (Equiv.swap s t y)) | z => call z
theorem fixed_turn {α : Type} (p : Prog Oracle Oracle.Ans α) : fixed g (p.via (turn s t)) = fixed (turned s t g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => cases z <;> exact ih _
theorem lazy_turn {α : Type} (p : Prog Oracle Oracle.Ans α) : lazy Oracle.dist (p.via (turn s t)) (fun _ => none) = lazy Oracle.dist p fun _ => none := by
  let e : Oracle → Oracle := fun | .halvesSk y => .halvesSk (Equiv.swap s t y) | .halvesOk y => .halvesOk (Equiv.swap s t y) | z => z
  let m : (z : Oracle) → (e z).Ans → z.Ans := fun z => by cases z <;> exact id
  have inv (z) : e (e z) = z := by cases z <;> simp [e]
  refine Eq.trans (congrArg (lazy _ · _) ?_) (lazy_renamed (e := e) (m := m) (LeftInverse.injective inv)
    (fun z => by cases z <;> exact PMF.map_id _) p _ _ fun _ => rfl)
  unfold renamed
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => cases z <;> exact congrArg _ (funext fun v => ih v)
variable {F T N}
def liftState (h : Option Digest) (u : State E) : State E :=
  { u with secrets := { u.secrets with table := seeded s u.secrets.table, handle := h.getD u.secrets.handle } }
def liftConfig (h : Option Digest) (c : Config (scheme F T N)) : Config (scheme F T N) :=
  ⟨{ c.log with pub := seeded s c.log.pub }, fun i => liftState s h (c.state i), c.shared⟩
include blind in
theorem moved_lift (u : State E) (r x) : ((Out.moved (liftState s none u) r x).via (primitives F u.secrets.keys)).via (turn s t) =
    (fun y => (y.1, liftState s none y.2)) <$> (Out.moved u r x).via (primitives F u.secrets.keys) := by
  obtain ⟨p, run, batch⟩ := u
  show Prog.via _ (Prog.via _ ((input p x).elim _ (step ⟨{ p with table := seeded s p.table }, run, batch⟩ r))) =
    _ <$> Prog.via _ ((input p x).elim _ _)
  cases input p x
  · rfl
  simp only [Option.elim]
  rw [via_via, step_seed blind, Common.via_map, step_secrets p, Common.via_map, Common.via_map, mm, mm,
    (plain_step _ _ _).via_eq (f' := primitives F p.keys) (by
      rintro ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _) h <;> first | rfl | cases h)]
  rfl
include blind in
theorem answer_lift (x : Move (scheme F T N)) (hx : ¬ x.isOracle) (c : Config (scheme F T N)) :
    fixed (turned s t g) ((model F T N).answer x (liftConfig s none c)) =
      (fixed g ((model F T N).answer x c)).map fun r => (r.1, liftConfig s none r.2) := by
  rw [← fixed_turn, ← fixed_map]
  refine congrArg (fixed g) ?_
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact (hx rfl).elim
  · rw [step_form, step_form]
    by_cases ok : Allowed F T N c i r x
    swap; · rw [if_neg ok, if_neg (show ¬ Allowed F T N (liftConfig s none c) i r x from ok)]; rfl
    rw [if_pos ok, if_pos (show Allowed F T N (liftConfig s none c) i r x from ok)]
    refine congrArg (Prog.draw _) (funext fun _ => ?_)
    have up (y : State E) : update (liftConfig s none c).state i (liftState s none y) = fun j => liftState s none (update c.state i y j) :=
      funext fun j => (apply_update (fun _ => liftState s none) c.state i y j).symm
    refine (Common.via_map ..).trans ((congrArg (_ <$> ·) (moved_lift blind s t (c.state i) r x)).trans ((mm ..).trans (Eq.trans ?_ (mm ..).symm)))
    exact congrArg (· <$> _) (funext fun y => congrArg (fun u => (_, (⟨_, u, _⟩ : Config (scheme F T N)))) (up y.2))
  · simp only [Model.answer, model, false_and, if_false]; rfl
  · exact x.elim
abbrev Now (F : Primitives E) (T N : ℕ) := Bool × (Bool × Keys × Config (scheme F T N)) × List Entry
def liftKeys (κ : Keys) : Keys := { κ with table := seeded s κ.table }
/-- The state of the game with the other seed. Before the change, the handle is h. -/
def lift (h : Digest) (u : Now F T N) : Now F T N :=
  (u.1, (u.2.1.1, liftKeys s u.2.1.2.1, liftConfig s (if u.2.1.1 then none else some h) u.2.1.2.2), u.2.2)
/-- Before the change, the parties rest on the table that the adversary knows. -/
def Tracks (w : Table) (u : Now F T N) (b : Bodies) : Prop := (u.2.1.1 → u.1) ∧ (¬ u.2.1.1 → ∀ i, let p := State.secrets (u.2.1.2.2.state i)
  (∀ b', fill b' p.table = fill b' w) ∧ (u.1 → p.table = fill b w))
variable {test : Test E} (fit : ∀ s κ p, test { κ with table := seeded s κ.table } { p with table := seeded s p.table } = test κ p)
include blind fit in
theorem entries_lift (κ c x r) : entries F T N test (liftKeys s κ) (liftConfig s none c) x r = entries F T N test κ c x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  unfold entries
  show (match State.run (c.state i) run with | .told _ _ view live => _ | _ => _) = _
  dsimp only
  cases State.run (c.state i) run <;> try rfl
  obtain ⟨-, rest⟩ := blind s (State.secrets (c.state i)).table
  obtain ⟨va, re, sw⟩ := rest (State.secrets (c.state i)).id
  refine List.filterMap_congr fun a _ => congrArg _ (funext fun k => congrArg _ (funext fun l => if_congr (iff_of_eq ?_) ?_ rfl))
  · exact congrFun (congrFun (congrFun (fit s κ _) a) k) l
  · unfold Graupel.Release.padInputs Evaluator.lockInput
    simp only [liftConfig, liftState, va, re, sw]; rfl
theorem goal_lift (h l f) (c : Config (scheme F T N)) : fixed (turned s t g) (Graupel.Release.goal F T N l f (liftConfig s h c)) =
    fixed g (Graupel.Release.goal F T N l f c) := by
  rw [← fixed_turn]
  refine congrArg (fixed g) ?_
  have reach (b k k') : (model F T N).Reach (liftConfig s h c).log b k k' ↔ (model F T N).Reach c.log b k k' :=
    ⟨fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a,
      fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a⟩
  have line (b k k') : (model F T N).Line (liftConfig s h c).log b k k' ↔ (model F T N).Line c.log b k k' :=
    ⟨fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih a m v,
      fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih a m v⟩
  simp only [Graupel.Release.goal, Model.forged, Model.valid, Model.Protects, Model.New, reach, line, Common.via_bind]
  refine congrArg (· >>= _) (congrArg (· >>= _) (via_accepts' ..))
variable (w : Table) (h : Digest)
include blind fit in
theorem rest_lift (p) : ∀ u b, Tracks w u b → fixed (turned s w.seed g) (rest F T N C test p (lift s h u)) =
    fixed g (rest F T N C test (Prod.fst <$> p.serve (exchange F T N s w) b) u) := by
  induction p with
  | ret a =>
    intro u b _
    refine (fixed_map ..).trans (Eq.trans ?_ (fixed_map ..).symm)
    rw [show Graupel.Release.goal F T N (lift s h u).2.2 a (lift s h u).2.1.2.2 = Graupel.Release.goal F T N u.2.2 a (liftConfig s _ u.2.1.2.2) from rfl, goal_lift]
    congr 1
    funext v
    exact congrArg (fun z => u.2.1.1 ∧ z ∧ v) (by unfold Short; rfl)
  | draw q k ih => exact fun u b tr => congrArg q.bind (funext fun c => ih c u b tr)
  | ask x k ih =>
    rintro ⟨b₀, ⟨b₁, κ, c⟩, l⟩ b tr
    have next {x' : Call F T N} {f : Reply F T N x' → Reply F T N x × Bodies} (e : exchange F T N s w x b = f <$> call (R := Reply F T N) x')
        (step : fixed (turned s w.seed g) (answer F T N C test x (lift s h (b₀, (b₁, κ, c), l))) =
          (fixed g (answer F T N C test x' (b₀, (b₁, κ, c), l))).map fun r => ((f r.1).1, lift s h r.2))
        (keep : ∀ r ∈ (fixed g (answer F T N C test x' (b₀, (b₁, κ, c), l))).support, Tracks w r.2 (f r.1).2) :
        fixed (turned s w.seed g) (rest F T N C test (.ask x k) (lift s h (b₀, (b₁, κ, c), l))) =
          fixed g (rest F T N C test (Prod.fst <$> (Prog.ask x k).serve (exchange F T N s w) b) (b₀, (b₁, κ, c), l)) := by
      have r₁ : rest F T N C test (.ask x k) (lift s h (b₀, (b₁, κ, c), l)) = answer F T N C test x (lift s h (b₀, (b₁, κ, c), l)) >>= fun r =>
        rest F T N C test (k r.1) r.2 := Law.bind_assoc ..
      have r₂ : rest F T N C test (Prod.fst <$> (Prog.ask x k).serve (exchange F T N s w) b) (b₀, (b₁, κ, c), l) =
          answer F T N C test x' (b₀, (b₁, κ, c), l) >>= fun r =>
            rest F T N C test (Prod.fst <$> (k (f r.1).1).serve (exchange F T N s w) (f r.1).2) r.2 := by
        show rest F T N C test (Prod.fst <$> (exchange F T N s w x b >>= _)) _ = _
        rw [e]; exact Law.bind_assoc ..
      rw [r₁, r₂, fixed_bind, fixed_bind, step, PMF.bind_map]
      refine PMF.ext fun v => ?_
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun r => ?_
      by_cases m : r ∈ (fixed g (answer F T N C test x' (b₀, (b₁, κ, c), l))).support
      · exact congrArg (fun q : PMF Prop => _ * q v) (ih _ _ _ (keep r m))
      · rw [(PMF.apply_eq_zero_iff ..).2 m, zero_mul, zero_mul]
    have ora (z z' : Oracle) (f : z'.Ans → z.Ans) (e : f (g z') = turned s w.seed g z) :
        fixed (turned s w.seed g) (answer F T N C test (.inl (.inl (.oracle z))) (lift s h (b₀, (b₁, κ, c), l))) =
          (fixed g (answer F T N C test (.inl (.inl (.oracle z'))) (b₀, (b₁, κ, c), l))).map (fun r => (f r.1, lift s h r.2)) ∧
        ∀ r ∈ (fixed g (answer F T N C test (.inl (.inl (.oracle z'))) (b₀, (b₁, κ, c), l))).support, Tracks w r.2 b := by
      have one (g z u) : fixed g (answer F T N C test (.inl (.inl (.oracle z))) u) = .pure (g z, u) := by
        obtain ⟨_ | _, ⟨_ | _, _⟩, _⟩ := u <;> rfl
      rw [one, one, PMF.pure_map, e]
      exact ⟨rfl, fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact tr⟩
    have still {x' : Call F T N} {f : Reply F T N x' → Reply F T N x} (e : exchange F T N s w x b = (fun r => (f r, b)) <$> call (R := Reply F T N) x')
        (r r') (a : answer F T N C test x (lift s h (b₀, (b₁, κ, c), l)) = pure (r, lift s h (b₀, (b₁, κ, c), l)))
        (a' : answer F T N C test x' (b₀, (b₁, κ, c), l) = pure (r', b₀, (b₁, κ, c), l)) (same : f r' = r) :=
      next e (by rw [a, a', ← same]; exact (PMF.pure_map (fun r => (f r.1, lift s h r.2)) (r', b₀, (b₁, κ, c), l)).symm) fun y m => by rw [a'] at m; cases (PMF.mem_support_pure_iff ..).1 m; exact tr
    rcases x with (x | d) | ch
    · by_cases hx : x.isOracle
      · rcases x with z | _ | _ | _ <;> try cases hx
        cases z
        case halvesSk y => exact next rfl (ora (.halvesSk y) (.halvesSk (Equiv.swap s w.seed y)) id rfl).1 (ora (.halvesSk y) (.halvesSk (Equiv.swap s w.seed y)) id rfl).2
        case halvesOk y => exact next rfl (ora (.halvesOk y) (.halvesOk (Equiv.swap s w.seed y)) id rfl).1 (ora (.halvesOk y) (.halvesOk (Equiv.swap s w.seed y)) id rfl).2
        all_goals exact next rfl (ora _ _ id rfl).1 (ora _ _ id rfl).2
      have e : exchange F T N s w (.inl (.inl x)) b = (fun r => (id r, b)) <$> call (R := Reply F T N) (.inl (.inl x)) := by
        rcases x with z | _ | _ | _ <;> first | rfl | exact (hx rfl).elim
      cases b₀
      · exact still e _ _ (if_neg fun u => u.elim nofun hx) (if_neg fun u => u.elim nofun hx) rfl
      cases b₁
      · have no (u : Now F T N) (h₀ : u.1 = true) (h₁ : u.2.1.1 = false) : answer F T N C test (.inl (.inl x)) u = pure (Tamper.refusal F T N x, u) := by
          obtain ⟨_, ⟨_, κ, c⟩, l⟩ := u
          cases h₀; cases h₁
          rcases x with z | ⟨i, run, _ | (_ | _ | _ | _ | _ | _ | _)⟩ | i | ⟨_, y⟩ <;> first | rfl | exact (hx rfl).elim | exact y.elim
        exact still e _ _ (no _ rfl rfl) (no _ rfl rfl) rfl
      refine next e ?_ fun _ m => ?_
      · refine (fixed_map ..).trans ((congrArg _ ((fixed_map ..).trans (congrArg _ ((fixed_map ..).trans
          (congrArg _ (answer_lift blind s w.seed g x hx c)))))).trans (Eq.symm ((congrArg _ ((fixed_map ..).trans (congrArg _
            ((fixed_map ..).trans (congrArg _ (fixed_map ..)))))).trans ?_)))
        simp only [PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun r => congrArg (fun y => (r.1, true, (true, _, _), y ++ l)) (entries_lift blind s fit κ c x r.1).symm)
      · obtain ⟨y, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (_ ∈ PMF.support ·) (fixed_map ..)).mp m)
        obtain ⟨y, m₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (_ ∈ PMF.support ·) (fixed_map ..)).mp m₁)
        obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (_ ∈ PMF.support ·) (fixed_map ..)).mp m₂)
        exact ⟨fun _ => rfl, fun u => (u rfl).elim⟩
    · have e : exchange F T N s w (.inl (.inr d)) b = (fun r => (id r, b)) <$> call (R := Reply F T N) (.inl (.inr { d with
        handle := some (d.handle.getD (F.hash (.sharing (d.table (fill b (seeded s w))).toPublished T N))) })) := rfl
      cases b₀
      · exact still e () () rfl rfl rfl
      cases b₁
      swap; · exact still e () () rfl rfl rfl
      refine next e (Eq.trans ?_ (PMF.pure_map ..).symm) fun _ m => ?_
      · refine congrArg (fun y => PMF.pure ((), true, (true, _, (⟨_, y, _⟩ : Config (scheme F T N))), l)) (funext fun i => ?_)
        have := (tr.2 nofun i).2 rfl
        dsimp only at this
        show d.state F T N C (ringElement κ.ok) i (liftState s (some h) (c.state i)) = liftState s none (({ d with
          handle := some (d.handle.getD (F.hash (.sharing (d.table (fill b (seeded s w))).toPublished T N))) } : Change).state F T N C
            (ringElement κ.ok) i (c.state i))
        generalize c.state i = u at this
        obtain ⟨⟨_, _, _, _, _, _, _⟩, _, _⟩ := u
        cases this
        rfl
      · cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨fun _ => rfl, fun u => (u rfl).elim⟩
    · cases b₀
      swap
      · exact next rfl (PMF.pure_map (fun r : Option Bodies × Now F T N => (r.1, lift s h r.2)) (none, true, (b₁, κ, c), l)).symm
          fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact tr
      cases b₁
      swap; · exact absurd (tr.1 rfl) nofun
      have law : ch.draw (liftKeys s κ) = (ch.draw κ).map (liftKeys s) := by
        simp only [Choice.draw, bind, pure, PMF.map_bind, PMF.pure_map]; rfl
      refine next rfl ?_ fun r m => ?_
      · refine (fixed_map ..).trans ((congrArg _ ((Proof.Text.fixed_sample ..).trans law)).trans ((PMF.map_comp ..).trans (Eq.symm
          ((congrArg _ ((fixed_map ..).trans (congrArg _ (Proof.Text.fixed_sample ..)))).trans (PMF.map_comp ..)))))
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (_ ∈ PMF.support ·) (fixed_map ..)).mp m)
        exact ⟨fun _ => rfl, fun _ i => ⟨fun b' => (tr.2 nofun i).1 b', fun _ => (tr.2 nofun i).1 _⟩⟩
/-- The game from the keys, the polynomial and the keys of pairs on. -/
def onKeys (test : Test E) (A : Adversary F T N) (κ : Keys) (x : Fin (T - 1) → RQ) (K : Party × Party → Key) : Prog Oracle Oracle.Ans Prop :=
  let u (i : Party) : State E := ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
  rest F T N C test (A (hide (κ.table, fun i => if i ∈ C then some (u i) else none))) (false, (false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, u, ()⟩), [])
/-- The game after ρ and the seed are drawn. -/
def onSeeds (test : Test E) (ρ seed : Key) (A : Adversary F T N) : Prog Oracle Oracle.Ans Prop := do
  let M ← call (Oracle.expandA ρ); let a ← call (Oracle.halvesSk seed); let a' ← call (Oracle.halvesOk seed)
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  let x ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  onKeys C test A ⟨⟨⟨ρ, image M s, seed, b, b'⟩, M, a, a'⟩, s, Γ, g, sk, ok⟩ x K
/-- The adversary reseeded, once it has drawn s. -/
def shown (A : Adversary F T N) : Adversary F T N := fun y => Prod.fst <$>
  (A (seeded s y.1, fun i => (y.2 i).map fun u => { u with secrets.table := seeded s u.secrets.table })).serve (exchange F T N s y.1) 0
include blind fit in
theorem keys_eq (A : Adversary F T N) (κ x K) : fixed (turned s κ.table.seed g) (onKeys C test A (liftKeys s κ) x K) =
    fixed g (onKeys C test (shown s A) κ x K) := by
  let u (i : Party) : State E := ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
  let y := hide (κ.table, fun i => if i ∈ C then some (u i) else none)
  have := rest_lift (F := F) (T := T) (N := N) blind s C g fit (fill 0 κ.table) (F.hash (.sharing (seeded s κ.table).toPublished T N))
    (A (seeded s y.1, fun i => (y.2 i).map fun u => { u with secrets.table := seeded s u.secrets.table }))
    (false, (false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, u, ()⟩), []) 0 ⟨nofun, fun _ _ => ⟨fun _ => rfl, nofun⟩⟩
  refine Eq.trans ?_ this
  refine congrArg (fun p => fixed _ (rest F T N C test (A p) _)) (Prod.ext rfl (funext fun i => ?_))
  by_cases m : i ∈ C <;> simp only [y, hide, m, if_true, if_false] <;> rfl
omit g in
include blind fit in
theorem seeds_eq (ρ) (A : Adversary F T N) : lazy Oracle.dist (onSeeds C test ρ s A) (fun _ => none) True =
    lazy Oracle.dist (onSeeds C test ρ t (shown s A)) (fun _ => none) True := by
  have : ∀ z : Oracle, Countable z.Ans := fun z => by cases z <;> infer_instance
  rw [← lazy_turn s t]
  suffices e : ∀ g, fixed g ((onSeeds C test ρ s A).via (turn s t)) = fixed g (onSeeds C test ρ t (shown s A)) from
    le_antisymm (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).le) (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).ge)
  intro g
  have ask {β : Type} (g : (z : Oracle) → z.Ans) (z : Oracle) (f : z.Ans → Prog Oracle Oracle.Ans β) : fixed g (call z >>= f) = fixed g (f (g z)) := rfl
  rw [fixed_turn, onSeeds, onSeeds, ask, ask, ask, ask, ask, ask, show turned s t g (.halvesSk s) = g (.halvesSk t) from congrArg (fun y => g (.halvesSk y)) (Equiv.swap_apply_left ..),
    show turned s t g (.halvesOk s) = g (.halvesOk t) from congrArg (fun y => g (.halvesOk y)) (Equiv.swap_apply_left ..)]
  iterate 9 refine congrArg (PMF.bind _) (funext fun _ => ?_)
  exact keys_eq blind s C g fit A ⟨⟨⟨ρ, _, t, _, _⟩, _, _, _⟩, _, _, _, _, _⟩ _ _
end Graupel.IdealKeygen.Seeding
namespace Graupel.IdealKeygen
open Classical Common Common.Threshold Seeding
theorem reseeds : Reseeds := fun E F T N C seeds A blind => by
  have : ∀ z : Oracle, Countable z.Ans := fun z => by cases z <;> infer_instance
  have tied (seeds test A) : forgeTied seeds F T N C test A = (lazy Oracle.dist (sample (unif Key) >>= fun ρ => sample (seeds ρ) >>= fun s =>
      onSeeds C test ρ s A) (fun _ => none) True).toReal := congrArg (fun p : PMF Prop => (p True).toReal) (Out.law_random ..)
  have plain (test A) : forgeTied (fun _ => unif Key) F T N C test A = forge F T N C test A := rfl
  refine ⟨fun test fit => ?_, fun s κ p => ?_, fun _ _ _ => rfl, fun _ => plain _ _, fun n => ?_⟩
  · rw [← plain, tied, tied]
    refine congrArg ENNReal.toReal ?_
    have later (ρ t) : lazy Oracle.dist (onSeeds C test ρ t (reseeded seeds F T N A)) (fun _ => none) True =
        lazy Oracle.dist (sample (seeds ρ) >>= fun s => onSeeds C test ρ t (shown s A)) (fun _ => none) True := by
      suffices e : ∀ g, fixed g (onSeeds C test ρ t (reseeded seeds F T N A)) = fixed g (sample (seeds ρ) >>= fun s => onSeeds C test ρ t (shown s A)) from
        le_antisymm (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).le) (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).ge)
      intro g
      refine Eq.trans ?_ (show (seeds ρ).bind (fun s => fixed g (onSeeds C test ρ t (shown s A))) = _ from rfl)
      iterate 9 refine Eq.trans (congrArg (PMF.bind _) (funext fun _ => ?_)) (PMF.bind_comm ..)
      rfl
    have draw {β : Type} (μ : PMF β) (f : β → Prog Oracle Oracle.Ans Prop) : lazy Oracle.dist (sample μ >>= f) (fun _ => none) True =
      ∑' b, μ b * lazy Oracle.dist (f b) (fun _ => none) True := PMF.bind_apply ..
    simp only [draw, later]
    refine tsum_congr fun ρ => congrArg _ ?_
    simp only [fun s t => (seeds_eq blind s C t fit ρ A).symm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · obtain ⟨-, rest⟩ := blind s p.table
    obtain ⟨va, re, -⟩ := rest p.id
    funext a k v
    simp only [Tamper.Release.Opens, va, re]
  · have keep (c : Call F T N → Bool) (same : ∀ s t x b, Law.Calls c (exchange F T N s t x b) (1 * (c x).toNat)) (h : ∀ x, Law.Calls c (A x) n) (x) :
        Law.Calls c (reseeded seeds F T N A x) n := fun s _ => Law.calls_map.2 (by
      have serve {α : Type} (p : Prog (Call F T N) (Reply F T N) α) : ∀ n b, Law.Calls c p n → Law.Calls c (p.serve (exchange F T N s x.1) b) n := by
        induction p with
        | ret a => exact fun _ _ _ => trivial
        | draw q k ih => exact fun n b u y m => ih y n b (u y m)
        | ask y k ih =>
          intro n b u
          have := calls_add (same s x.1 y b) fun r => ih r.1 _ r.2 (u.2 r.1)
          rwa [one_mul, Nat.add_sub_cancel' u.1] at this
      exact serve _ _ _ (h _))
    refine ⟨keep _ fun s t x b => ?_, keep _ fun s t x b => ?_⟩ <;>
      rcases x with ((z | _ | _ | _) | _) | _ <;> (try cases z) <;> exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.IdealKeygen
