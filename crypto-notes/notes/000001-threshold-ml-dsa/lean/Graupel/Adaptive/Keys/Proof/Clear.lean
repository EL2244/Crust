import Graupel.Adaptive.Keys.Proof.Plan
import Graupel.Adaptive.Keys.Statement.Clear
import Graupel.Adaptive.Whole.Proof.MirrorOuterReal
import Graupel.Adaptive.Whole.Proof.NumAll
import Graupel.Proof.Tamper.Release.Clear
/-! # Under adaptive corruption: the record in the clear, and the order of the counts -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Reached via_leaves serve_leaves self_leaves serve_eq)
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Release (Test Opens Clear)
open scoped ENNReal
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) {α β : Type}
attribute [local irreducible] Tamper.Short

/-! ## The order of the counts -/
/-- The record changes no reply. -/
theorem blind (test test' : Test E) (p : Prog _ (Reply S F T N) β) : ∀ (s : Play F T N) l,
    (fun r => (r.1, { r.2 with record := [] })) <$> p.serve (answer S F T N test) s =
      (fun r => (r.1, { r.2 with record := [] })) <$> p.serve (answer S F T N test') { s with record := l } := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun s l => congrArg (Prog.draw q) (funext fun b => ih b s l)
  | ask x k ih =>
    intro s l
    refine (mb ..).trans (Eq.trans ?_ (mb ..).symm)
    rcases x with (x | d) | c <;> simp only [answer] <;> split_ifs
    any_goals exact ih _ _ _
    all_goals
      refine (bm ..).trans (Eq.trans ?_ (bm ..).symm)
      exact bind_congr fun r => ih _ _ _
theorem chance_blind (test test' : Test E) (P) (A : Adversary S F T N) :
    chance S F T N test (fun _ => P) A = chance S F T N test' (fun _ => P) A := by
  refine congrArg (Env.random Query.law).Pr (bind_congr fun y => ?_)
  let f (r : Forgery types × Play F T N) := (fun forged => r.2.changed ∧ Short r.2.κ ∧ forged) <$> (model F T N).forged 4 P r.1 r.2.g
  have e (test) : (A y.1).serve (answer S F T N test) ⟨false, false, y.2.1, y.2.2, []⟩ >>= f = ((fun r => (r.1, { r.2 with record := [] })) <$>
    (A y.1).serve (answer S F T N test) ⟨false, false, y.2.1, y.2.2, []⟩) >>= f := Eq.symm (bm ..)
  exact (e test).trans ((congrArg (· >>= f) (blind F T N test test' _ _ [])).trans (e test').symm)
theorem chance_mono (test : Test E) {new new'} (h : ∀ l w f, new l w f → new' l w f) (A : Adversary S F T N) :
    chance S F T N test new A ≤ chance S F T N test new' A := by
  let p := opening F T N >>= fun y => (A y.1).serve (answer S F T N test) ⟨false, false, y.2.1, y.2.2, []⟩ >>= fun r =>
    (·, r) <$> (model F T N).valid r.2.g.log 4 r.1
  have a (new) : chance S F T N test new A = (Env.random Query.law).Pr
      ((fun x => x.2.2.changed ∧ Short x.2.2.κ ∧ x.1 ∧ new x.2.2.record x.2.2.g.log x.2.1) <$> p) := by
    unfold chance
    refine congrArg (Env.random Query.law).Pr (Eq.symm ((mb ..).trans (bind_congr fun y => (mb ..).trans
      (bind_congr fun r => (mm ..).trans (Eq.symm ?_)))))
    exact mm ..
  rw [a, a]
  exact Env.pr_mono_map _ _ fun _ _ => .imp_right (.imp_right (.imp_right (h _ _ _)))
theorem answered_le : Later := fun _ _ F T N A test => (chance_blind F T N _ test _ A).trans_le
  (chance_mono F T N test (fun _ _ f n y _ => Falls.Mirror.new_mono _ _ (fun _ _ u => u.1) f (n y)) A)

/-! ## Games that agree on most keys -/
/-- The two programs have one law on the random oracles, from each table. -/
def Same (p p' : Prog Query Query.Ans α) : Prop :=
  ∀ t, lawWith (Env.random Query.law).answer p t = lawWith (Env.random Query.law).answer p' t
theorem Same.bind {P : α → Prop} {p : Prog Query Query.Ans α} {f g : α → Prog Query Query.Ans β} (h : Leaves P p)
    (e : ∀ a, P a → Same (f a) (g a)) : Same (p >>= f) (p >>= g) := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact fun t => congrArg q.bind (funext fun b => ih b (h b) t)
  | ask x k ih => exact fun t => congrArg (PMF.bind _) (funext fun r => ih r.1 (h r.1) r.2)
theorem Same.draw (q : PMF α) {f g : α → Prog Query Query.Ans β} (e : ∀ a ∈ q.support, Same (f a) (g a)) :
    Same (.draw q f) (.draw q g) := fun t => PMF.ext fun b => tsum_congr fun a => by
  by_cases m : a ∈ q.support
  · exact congrArg (q a * · b) (e a m t)
  · rw [not_not.1 m, zero_mul, zero_mul]
/-- The dealer's keys, drawn on the oracles of the adaptive game. -/
abbrev dealing : Prog Query Query.Ans Keys := keyGen.via fun z => call (R := Query.Ans) (.inl z)
theorem near {f f' : Keys → Prog Query Query.Ans Prop} {bad : Keys → Prop} {ε : ℝ} (h0 : 0 ≤ ε) (same : ∀ κ, ¬ bad κ → Same (f κ) (f' κ))
    (h : keyGenDist.toOuterMeasure {κ | bad κ} ≤ .ofReal ε) :
    (Env.random Query.law).Pr (dealing >>= f) ≤ (Env.random Query.law).Pr (dealing >>= f') + ε := by
  let H := (Env.random Query.law).answer
  let s₀ : (Env.random Query.law).σ := fun _ => none
  let μ := lawWith H dealing s₀
  have form (f : Keys → Prog Query Query.Ans Prop) : (Env.random Query.law).law (dealing >>= f) True =
      ∑' r, μ r * ((lawWith H (f r.1) r.2).map Prod.fst) True := by
    have e : (Env.random Query.law).law (dealing >>= f) = (lawWith H (dealing.bind f) s₀).map Prod.fst := PMF.pure_bind _ _
    rw [e, lawWith_bind, PMF.map_bind, PMF.bind_apply]
  have few : ∑' r, μ r * (if bad r.1 then 1 else 0) ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) h
    have e : lazy Query.law dealing (fun _ => none) = keyGenDist := Hop.Moment.tables.1 _ _ _ _ _ Oracle.dist Query.law
      Sum.inl (fun _ v => v) keyGen Sum.inl_injective fun _ => PMF.map_id _
    have : keyGenDist = μ.map Prod.fst := e.symm.trans (Common.Channels.Quantum.lazy_eq_lawAns _ _ _)
    rw [this, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    by_cases u : bad r.1 <;> simp [Set.indicator, u]
  have le : (Env.random Query.law).law (dealing >>= f) True ≤ (Env.random Query.law).law (dealing >>= f') True + .ofReal ε := by
    rw [form, form]
    refine le_trans ?_ (add_le_add le_rfl few)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    by_cases u : bad r.1
    · rw [if_pos u]; exact (PMF.coe_le_one _ _).trans le_add_self
    · rw [same _ u]; exact le_self_add
  unfold Env.Pr
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) le).trans ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h0]

/-! ## The two tests on reached states -/
theorem stays {p : Party → Secrets} (x : Move (scheme F T N)) (g : Config (scheme F T N)) (h : ∀ i, Reached (p i) (g.state i).1) :
    Leaves (fun r => ∀ i, Reached (p i) (r.2.state i).1) ((model F T N).answer x g) := by
  cases x with
  | oracle z => exact fun _ => h
  | corrupt i => rw [Model.answer]; split_ifs <;> exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]
    split_ifs
    swap; · exact h
    intro c
    refine Leaves.bind (P := fun _ => True) (p := .ret c) trivial fun c _ => ?_
    refine Leaves.bind (P := fun r : (_ × State E × List (State E)) × _ => Reached (p i) r.1.2.1)
      (serve_leaves (P := fun r : _ × State E × List (State E) => Reached (p i) r.2.1) _ (via_leaves _ ?_) _) ?_
    · cases input (State.secrets (g.state i).1) x with
      | none => exact h i
      | some y => exact Leaves.map _ (via_leaves _ ((self_leaves _).mono fun y u => .step (h i) u))
    · rintro ⟨⟨y, s⟩, z⟩ u j
      by_cases e : j = i
      · subst e; exact (congrArg (fun (s : State E × List (State E)) => Reached _ s.1) (dif_pos rfl)).mpr u
      · exact (congrArg (fun (s : State E × List (State E)) => Reached _ s.1) (dif_neg e)).mpr (h j)
theorem same_entries {test test' : Test E} {κ : Keys} {g : Config (scheme F T N)}
    (h : ∀ i run t rid view live, State.run (g.state i).1 run = .told t rid view live → ∀ a, ∀ k ∈ live a, ∀ v,
      test κ (State.secrets (g.state i).1) a k v ↔ test' κ (State.secrets (g.state i).1) a k v) (x r) :
    entries F T N test κ g x r = entries F T N test' κ g x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  unfold entries
  dsimp only
  cases told : State.run (g.state i).1 run with
  | told t rid view live =>
    dsimp only
    refine List.filterMap_congr fun b _ => ?_
    cases m : live b with
    | none => rfl
    | some k =>
      cases v' b with
      | none => rfl
      | some l => exact if_congr (h i run t rid view live told b k m l) rfl rfl
  | _ => rfl

/-! ## The game in three stages -/
/-- The rest of the game, from the state s. -/
def remains (test : Test E) (p : Prog _ (Reply S F T N) (Forgery types)) (s : Play F T N) : Prog Query Query.Ans Prop :=
  p.serve (answer S F T N test) s >>= fun r => (fun forged => r.2.changed ∧ Short r.2.κ ∧ forged) <$>
    (model F T N).forged 4 (fun w f => ∀ y z, (model F T N).New w (Released F T N r.2.record w y z) true 4 f) r.1 r.2.g
/-- The evaluator is right after each change that leaves short errors. -/
def Fine (E : Evaluator) (κ : Keys) : Prop := ∀ d : Change, Short (d.moved κ) → E.Right (d.moved κ)
variable (S) in
/-- The change left long errors, or the records agree and the evaluator is right for the keys, or will be after a change that
passes. -/
def Agree (s : Play F T N) (l : List Release.Entry) : Prop := (s.chosen ∧ s.changed ∧ ¬ Short s.κ) ∨ s.record = l ∧ if s.changed then
    s.chosen ∧ E.Right s.κ ∧ ∃ p : Party → Secrets, ∀ i, (p i).table = s.κ.table ∧ Reached (p i) (s.g.state i).1
  else (∀ i, ∃ p, (s.g.state i).1 = (⟨p, fun _ => .idle, fun _ => none⟩ : State E)) ∧
    if s.chosen then Fine E s.κ else ∀ c, ∀ y ∈ (S.draw c s.κ).support, Fine E (withParts s.κ y)
theorem answer_early (test : Test E) (x a κ g l) : answer S F T N test (.inl (.inl x)) ⟨a, false, κ, g, l⟩ =
    (fun r => (r.1, ⟨a, false, κ, r.2, l⟩)) <$> early F T N x g := rfl
theorem answer_late (test : Test E) (x a κ g l) : answer S F T N test (.inl (.inl x)) ⟨a, true, κ, g, l⟩ =
    (fun r => (r.1, ⟨a, true, κ, r.2, entries F T N test κ g x r.1 ++ l⟩)) <$> (model F T N).answer x g := rfl
theorem remains_same (p : Prog _ (Reply S F T N) (Forgery types)) : ∀ s l, Agree S F T N s l →
    Same (remains F T N Clear p s) (remains F T N Opens p { s with record := l }) := by
  induction p with
  | ret a =>
    rintro s l (⟨-, -, long⟩ | ⟨rfl, -⟩)
    swap; · exact fun _ => rfl
    refine fun t => congrArg (lawWith _ · t) ((mm ..).trans (Eq.trans (congrArg (· <$> _) (funext fun _ => propext ?_)) (mm ..).symm))
    simp only [long, false_and, and_false]
  | draw q k ih => exact fun s l h => .draw q fun b _ => ih b s l h
  | ask x k ih =>
    rintro ⟨a, b, κ, g, l₀⟩ l h
    have step {γ : Type} {q : Prog Query Query.Ans γ} {f f'} {P} (e : answer S F T N Clear x ⟨a, b, κ, g, l₀⟩ = f <$> q)
        (e' : answer S F T N Opens x ⟨a, b, κ, g, l⟩ = f' <$> q) (u : Leaves P q) (v : ∀ r, P r → ∃ l', f' r =
          ((f r).1, { (f r).2 with record := l' }) ∧ Agree S F T N (f r).2 l') :
        Same (remains F T N Clear (.ask x k) ⟨a, b, κ, g, l₀⟩) (remains F T N Opens (.ask x k) ⟨a, b, κ, g, l⟩) := fun t => by
      refine (congrArg (lawWith _ · t) ((Law.bind_assoc ..).trans ((congrArg (· >>= _) e).trans (bm ..)))).trans (Eq.trans ?_
        (congrArg (lawWith _ · t) ((Law.bind_assoc ..).trans ((congrArg (· >>= _) e').trans (bm ..)))).symm)
      refine Same.bind u (fun r m => ?_) t
      obtain ⟨l', c, d⟩ := v r m
      rw [c]; exact ih _ _ l' d
    rcases x with (x | d) | c
    · cases b
      · obtain ⟨-, u, -⟩ | ⟨rfl, h⟩ := h
        · cases u
        refine step (answer_early ..) (answer_early ..) (P := fun r => r.2.state = g.state) ?_ fun r m => ⟨_, rfl, .inr ⟨rfl, ?_⟩⟩
        · rcases x with z | _ | _ | ⟨_, x⟩
          exacts [fun _ => rfl, rfl, by simp only [early, Model.answer]; split_ifs <;> rfl, x.elim]
        · exact (if_neg nofun).mpr ⟨m ▸ ((if_neg nofun).mp h).1, ((if_neg nofun).mp h).2⟩
      · obtain dead | ⟨rfl, ch, right, p, h⟩ := h
        · exact step (answer_late ..) (answer_late ..) (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _)
            fun r _ => ⟨_, rfl, .inl dead⟩
        refine step (answer_late ..) (answer_late ..) (stays F T N x g fun i => (h i).2) fun r m =>
          ⟨_, rfl, .inr ⟨?_, ch, right, p, fun i => ⟨(h i).1, m i⟩⟩⟩
        exact congrArg (· ++ _) (same_entries F T N (fun i _ _ _ _ _ e =>
          Tamper.Release.Reading.reads right (h i).1 (h i).2 e) x r.1)
    · by_cases c : a ∧ ¬ b
      swap
      · exact step (q := pure ()) (P := fun _ => True) (f := fun _ => ((), ⟨a, b, κ, g, l₀⟩)) (f' := fun _ => ((), ⟨a, b, κ, g, l⟩))
          (congrArg (fun s => pure ((), s)) (if_neg c)) (congrArg (fun s => pure ((), s)) (if_neg c)) trivial fun _ _ => ⟨l, rfl, h⟩
      refine step (q := pure ()) (P := fun _ => True) (f := fun _ => ((), ⟨a, true, d.moved κ, changed F T N d κ g, l₀⟩))
        (f' := fun _ => ((), ⟨a, true, d.moved κ, changed F T N d κ g, l⟩))
        (congrArg (fun s => pure ((), s)) (if_pos c)) (congrArg (fun s => pure ((), s)) (if_pos c)) trivial fun _ _ => ⟨l, rfl, ?_⟩
      obtain ⟨-, u, -⟩ | ⟨e, h⟩ := h
      · exact (c.2 u).elim
      by_cases ok : Short (d.moved κ)
      swap; · exact .inl ⟨c.1, rfl, ok⟩
      replace h := (if_neg c.2).mp h
      refine .inr ⟨e, c.1, (if_pos c.1).mp h.2 d ok, fun i => ((changed F T N d κ g).state i).1.secrets, fun i => ⟨rfl, ?_⟩⟩
      obtain ⟨p, e⟩ := h.1 i
      simp only [changed]
      erw [e]; exact .start
    · cases a
      swap
      · exact step (q := pure ()) (P := fun _ => True) (f := fun _ => (none, ⟨true, b, κ, g, l₀⟩)) (f' := fun _ => (none, ⟨true, b, κ, g, l⟩))
          rfl rfl trivial fun _ _ => ⟨l, rfl, h⟩
      refine Same.draw (S.draw c κ) fun y m => ih _ ⟨true, b, withParts κ y, g, l₀⟩ l ?_
      obtain ⟨u, -⟩ | ⟨e, h⟩ := h
      · cases u
      cases b
      · exact .inr ⟨e, h.1, h.2 c y m⟩
      · cases h.1
theorem cleared : Cleared := fun S E F T N A ε pos right => by
  let go (test : Test E) (κ : Keys) : Prog Query Query.Ans Prop := do
    let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
    remains F T N test (A (fill 0 κ.table, fun _ => none)) ⟨false, false, κ, ⟨⟨κ.table, []⟩,
      fun i => (⟨Graupel.Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩, []), ()⟩, []⟩
  have e (test) : forgeBy S F T N test A = (Env.random Query.law).Pr (dealing >>= go test) := by
    unfold forgeBy chance opening Tamper.dealer
    simp only [via_bind, via_sample, via_pure]
    rfl
  rw [e, e]
  refine near pos (fun κ h => .draw _ fun a _ => .draw _ fun K _ => remains_same F T N _ _ [] (.inr ⟨rfl, ?_⟩)) right
  exact ⟨fun _ => ⟨_, rfl⟩, fun c y m d ok => by_contra fun u => h ⟨c, y, m, d, ok, u⟩⟩

/-! ## The dealer whose output is not altered -/
/-- The game from the dealer's keys on, with the answers ans. -/
def fromKeys (A : Adaptive.Adversary F T N) (ans : Keys → (x : Move (scheme F T N)) → Config (scheme F T N) × List Release.Entry →
    Prog Query Query.Ans (x.Reply × Config (scheme F T N) × List Release.Entry)) (κ : Keys) : Prog Query Query.Ans Prop := do
  let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let r ← (A (κ.table, fun _ => none)).serve (ans κ)
    (⟨⟨κ.table, []⟩, fun i => (⟨Graupel.Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩, []), ()⟩, [])
  (model F T N).forged 4 (fun w f => ∀ y z, (model F T N).New w (Released F T N r.2.2 w y z) true 4 f) r.1 r.2.1
def clearing (κ : Keys) (x : Move (scheme F T N)) (g : Config (scheme F T N) × List Release.Entry) :
    Prog Query Query.Ans (x.Reply × Config (scheme F T N) × List Release.Entry) :=
  (fun r => (r.1, r.2, entries F T N Clear κ g.1 x r.1 ++ g.2)) <$> (model F T N).answer x g.1
theorem keys_same (A : Adaptive.Adversary F T N) (t : 1 ≤ T) (κ) (h : ¬ ¬ E.Right κ) :
    fromKeys F T N A (clearing F T N) κ = fromKeys F T N A (fun _ => Adaptive.answer F T N) κ := by
  unfold fromKeys
  refine congrArg _ (funext fun a => congrArg _ (funext fun K => congrArg (· >>= _) ?_))
  refine serve_eq (I := fun g => ∀ i, Reached (Graupel.Release.dealt F T N κ a K i) (g.1.state i).1) (fun x g u => ?_)
    (fun x g u => Leaves.map _ (stays F T N x g.1 u)) _ _ fun _ => .start
  refine congrArg (· <$> _) (funext fun r => congrArg (fun l => (r.1, r.2, l ++ g.2)) ?_)
  generalize r.1 = r
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  unfold entries Adaptive.entries
  dsimp only
  cases told : State.run (g.1.state i).1 run with
  | told s rid view live =>
    dsimp only
    refine List.filterMap_congr fun b _ => ?_
    cases m : live b with
    | none => rfl
    | some k =>
      cases v' b with
      | none => rfl
      | some v =>
        obtain ⟨-, -, ⟨α, block⟩, iff⟩ := Release.decrypts E κ T a _ (fun j => (g.1.state j).1) (not_not.1 h) t
          (fun _ => ⟨rfl, rfl, rfl, rfl⟩) u i run s rid view live told b k m
        exact if_congr ⟨fun c => (iff α block v).2 (c α block), fun o α' block' => (iff α' block' v).1 o⟩ rfl rfl
  | _ => rfl
theorem inClear : InClear := fun E F T N A ε qH M t l l' pos right b => by
  have e : forgeClear F T N A = (Env.random Query.law).Pr (dealing >>= fromKeys F T N A (clearing F T N)) := by
    unfold forgeClear Tamper.dealer
    simp only [via_bind, via_sample, via_pure]
    rfl
  have e' : forgeUnreleased F T N A = (Env.random Query.law).Pr (dealing >>= fromKeys F T N A fun _ => Adaptive.answer F T N) := by
    unfold forgeUnreleased
    simp only [scheme, deal, via_bind, via_sample, via_pure]
    rfl
  have same := keys_same F T N A t
  have a := near pos (fun κ h _ => congrArg (lawWith _ · _) (same κ h)) right
  have c := near pos (fun κ h _ => congrArg (lawWith _ · _) (same κ h).symm) right
  have d := Falls.atRelease E F T N A ε qH M t l l' pos right b
  rw [← e, ← e'] at a c
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  unfold Adaptive.limit bound at *
  linarith
end Graupel.Adaptive.After
