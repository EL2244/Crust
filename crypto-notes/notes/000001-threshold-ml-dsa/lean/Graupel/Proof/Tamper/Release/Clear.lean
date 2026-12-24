import Common.Tools.Law
import Graupel.Proof.Release.Clear
import Graupel.Proof.Tamper.Late
import Graupel.Statement.Tamper.Release.Claim
/-! # Graupel after a tampered key generation: the record in the clear, and the order of the counts -/
noncomputable section
namespace Graupel.Tamper.Release.Reading
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Entry Reached bind_leaves stays reads_phase)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
attribute [local irreducible] Short

abbrev Now := Bool × Keys × Config (scheme F T N)
/-- The rest of the game, from the state s. -/
def rest (test : Test E) (p : Prog (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) (Forgery types))
    (s : Now F T N × List Entry) : Prog Oracle Oracle.Ans Prop := p.serve (answer F T N C test) s >>= fun r =>
  (fun forged => r.2.1.1 ∧ Short r.2.1.2.1 ∧ forged) <$> Graupel.Release.goal F T N r.2.2 r.1 r.2.1.2.2
theorem same_entries {test test' : Test E} {κ : Keys} {g : Config (scheme F T N)}
    (h : ∀ i run t rid view live, State.run (g.state i) run = .told t rid view live → ∀ a, ∀ k ∈ live a, ∀ v,
      test κ (State.secrets (g.state i)) a k v ↔ test' κ (State.secrets (g.state i)) a k v) (x r) :
    entries F T N test κ g x r = entries F T N test' κ g x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals rfl
  unfold entries
  dsimp only
  cases told : State.run (g.state i) run with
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
/-- On keys for which the evaluator is right, the two tests agree on each attempt that waits for step W3. -/
theorem reads {κ : Keys} (right : E.Right κ) {p : Secrets} {s : State E} (table : p.table = κ.table) (reach : Reached p s)
    {run t rid view live} (told : s.run run = .told t rid view live) (a) (k) (m : k ∈ live a) (v) :
    Clear κ s.secrets a k v ↔ Opens κ s.secrets a k v := by
  have now := reach.sound.run run
  rw [told] at now
  obtain ⟨⟨α, made, passes⟩, good⟩ := now.2 a k m
  rw [table] at made
  have iff (α) (block : k.1.block = E.eval κ.table α) : Opens κ s.secrets a k v ↔
      let r := rejectionTest (generate (seedOf κ.sk) α) a.position k.2.2 κ.s κ.Γ; v = r.1 ∧ r.2 (rangeOf v) := by
    have test := right.test α a.position k.2.2 p.id (block ▸ passes) good
    unfold Opens
    rw [reach.sound.secrets, table, block]
    exact reads_phase E κ test.1 (test.2 _)
  exact ⟨fun c => (iff α made).2 (c α made), fun o α' block => (iff α' block).1 o⟩
/-- The change left long errors, or the records agree and the evaluator is right for the keys, or will be after a change that
passes. -/
def Agree (u : Now F T N) (l l' : List Entry) : Prop := (u.1 ∧ ¬ Short u.2.1) ∨ l = l' ∧ ∃ p : Party → Secrets,
  (∀ i, (p i).table = u.2.1.table) ∧ if u.1 then E.Right u.2.1 ∧ ∀ i, Reached (p i) (u.2.2.state i) else
    (∀ d : Change, Short (d.moved u.2.1) → E.Right (d.moved u.2.1)) ∧
      ∀ i, u.2.2.state i = (⟨p i, fun _ => .idle, fun _ => none⟩ : State E)
theorem rest_eq (p) : ∀ u l l', Agree F T N u l l' → rest F T N C Clear p (u, l) = rest F T N C Opens p (u, l') := by
  induction p with
  | ret a =>
    rintro u l l' (⟨-, long⟩ | ⟨rfl, -⟩)
    swap; · rfl
    refine (mm ..).trans (Eq.trans (congrArg (· <$> _) (funext fun _ => propext ?_)) (mm ..).symm)
    simp only [long, false_and, and_false]
  | draw q k ih => exact fun u l l' h => congrArg (Prog.draw q) (funext fun b => ih b u l l' h)
  | ask x k ih =>
    rintro ⟨b, κ, g⟩ l l' h
    rcases x with x | d
    · refine (Law.bind_assoc ..).trans ((bm ..).trans (Eq.trans ?_ ((Law.bind_assoc ..).trans (bm ..)).symm))
      refine bind_leaves (P := fun r => Agree F T N r.2 (entries F T N Clear κ g x r.1 ++ l) (entries F T N Opens κ g x r.1 ++ l'))
        ?_ fun r u => ih r.1 r.2 _ _ u
      rcases h with dead | ⟨rfl, p, table, h⟩
      · simp only [Tamper.answer]
        split_ifs
        exacts [Leaves.map _ (Leaves.of_forall (fun _ => .inl dead) _), .inl dead]
      cases b
      · have same (r) : entries F T N Clear κ g x r ++ l = entries F T N Opens κ g x r ++ l :=
          congrArg (· ++ l) (same_entries F T N (fun i _ _ _ _ _ e => by rw [h.2 i] at e; cases e) x r)
        rcases x with z | _ | _ | ⟨_, x⟩
        exacts [fun _ => .inr ⟨rfl, p, table, h⟩, .inr ⟨same _, p, table, h⟩, .inr ⟨rfl, p, table, h⟩, x.elim]
      · have same (r) : entries F T N Clear κ g x r = entries F T N Opens κ g x r :=
          same_entries F T N (fun i _ _ _ _ _ e => reads h.1 (table i) (h.2 i) e) x r
        exact Leaves.map _ ((stays F T N x g h.2).mono fun r u => .inr ⟨by rw [same], p, table, h.1, u⟩)
    · refine ih () _ l l' ?_
      cases b
      swap; · exact h
      obtain ⟨u, -⟩ | ⟨rfl, p, table, h⟩ := h
      · cases u
      by_cases ok : Short (d.moved κ)
      swap; · exact .inl ⟨rfl, ok⟩
      refine .inr ⟨rfl, fun i => (d.state F T N C (ringElement κ.ok) i ⟨p i, fun _ => .idle, fun _ => none⟩).secrets,
        fun i => congrArg d.table (table i), h.1 d ok, fun i => ?_⟩
      show Reached _ (d.state F T N C _ i (g.state i))
      rw [h.2 i]; exact .start
/-- The game from the dealer's keys on. -/
def fromKeys (test : Test E) (A : Adversary F T N) (κ : Keys) : Prog Oracle Oracle.Ans Prop := do
  let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let state (i : Party) : State E := ⟨Graupel.Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩
  rest F T N C test (A (κ.table, fun i => if i ∈ C then some (state i) else none))
    ((false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩), [])
theorem forge_eq (test : Test E) (A : Adversary F T N) :
    forge F T N C test A = (Env.random Oracle.dist).Pr (keyGen >>= fromKeys F T N C test A) :=
  congrArg (Env.random Oracle.dist).Pr ((Law.bind_assoc _ _ _).trans ((Law.bind_assoc keyGen _ _).trans rfl))
/-- Two games that agree on all keys outside a set of chance ε. -/
theorem near {f f' : Keys → Prog Oracle Oracle.Ans Prop} {bad : Keys → Prop} {ε : ℝ} (h0 : 0 ≤ ε) (same : ∀ κ, ¬ bad κ → f κ = f' κ)
    (h : keyGenDist.toOuterMeasure {κ | bad κ} ≤ .ofReal ε) :
    (Env.random Oracle.dist).Pr (keyGen >>= f) ≤ (Env.random Oracle.dist).Pr (keyGen >>= f') + ε := by
  let H := (Env.random Oracle.dist).answer
  let s₀ : (Env.random Oracle.dist).σ := fun _ => none
  let μ := lawWith H keyGen s₀
  have form (f : Keys → Prog Oracle Oracle.Ans Prop) : (Env.random Oracle.dist).law (keyGen >>= f) True =
      ∑' r, μ r * ((lawWith H (f r.1) r.2).map Prod.fst) True := by
    have e : (Env.random Oracle.dist).law (keyGen >>= f) = (lawWith H (keyGen.bind f) s₀).map Prod.fst := PMF.pure_bind _ _
    rw [e, lawWith_bind, PMF.map_bind, PMF.bind_apply]
  have few : ∑' r, μ r * (if bad r.1 then 1 else 0) ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) h
    have : keyGenDist = μ.map Prod.fst := Common.Channels.Quantum.lazy_eq_lawAns _ _ _
    rw [this, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    by_cases u : bad r.1 <;> simp [Set.indicator, u]
  have le : (Env.random Oracle.dist).law (keyGen >>= f) True ≤ (Env.random Oracle.dist).law (keyGen >>= f') True + .ofReal ε := by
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
theorem keys_eq (A : Adversary F T N) (κ : Keys) (h : ¬ ∃ d : Change, Short (d.moved κ) ∧ ¬ E.Right (d.moved κ)) :
    fromKeys F T N C Clear A κ = fromKeys F T N C Opens A κ :=
  congrArg _ (funext fun a => congrArg _ (funext fun K => rest_eq F T N C _ (false, κ, _) [] [] (.inr ⟨rfl,
    Graupel.Release.dealt F T N κ a K, fun _ => rfl, (if_neg nofun).mpr ⟨fun d ok => by_contra fun u => h ⟨d, ok, u⟩, fun _ => rfl⟩⟩)))
/-- The record changes no reply. -/
theorem drop {β : Type} (test : Test E) (p : Prog _ (Named (Moves F T N) Change) β) (u l) :
    (fun r => (r.1, r.2.1)) <$> p.serve (answer F T N C test) (u, l) = p.serve (Tamper.answer F T N C) u := by
  induction p generalizing u l with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b u l)
  | ask x k ih =>
    refine (mb ..).trans ?_
    rcases x with x | d <;> exact (bm ..).trans (bind_congr fun r => ih r.1 r.2 _)
end Graupel.Tamper.Release.Reading
namespace Graupel.Tamper.Release
open Classical Finset Common Common.Threshold Reading
theorem inClear : InClear := fun E F T N C A ε pos right => by
  have a := near pos (keys_eq F T N C A) right
  have b := near pos (fun κ h => (keys_eq F T N C A κ h).symm) right
  rw [← forge_eq, ← forge_eq] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem later : Later := fun E F T N C A test => by
  let p := opening F T N C >>= fun y => (A y.1).serve (answer F T N C test) ((false, y.2), []) >>= fun r =>
    (·, r) <$> (model F T N).valid r.2.1.2.2.log 4 r.1
  have a (m) : Tamper.forge F T N C m A = (Env.random Oracle.dist).Pr
      ((fun x => x.2.2.1.1 ∧ Short x.2.2.1.2.1 ∧ x.1 ∧ Unsigned F T N m x.2.2.1.2.2.log x.2.1) <$> p) := by
    unfold Tamper.forge
    refine congrArg (Env.random Oracle.dist).Pr (Eq.symm ((mb ..).trans (bind_congr fun y => ?_)))
    rw [← drop F T N C test _ _ [], bm, mb]
    refine bind_congr fun r => (mm ..).trans (Eq.symm ?_); exact mm ..
  have b : forge F T N C test A = (Env.random Oracle.dist).Pr ((fun x => x.2.2.1.1 ∧ Short x.2.2.1.2.1 ∧ x.1 ∧ ∀ y z,
      (model F T N).New x.2.2.1.2.2.log (Graupel.Release.Released F T N x.2.2.2 x.2.2.1.2.2.log y z) true 4 x.2.1) <$> p) :=
    by
    unfold forge
    refine congrArg (Env.random Oracle.dist).Pr (Eq.symm ((mb ..).trans (bind_congr fun y => (mb ..).trans
      (bind_congr fun r => (mm ..).trans (Eq.symm ?_)))))
    exact mm ..
  rw [a, a, b]
  refine ⟨Env.pr_mono_map _ _ fun _ _ => .imp_right (.imp_right (.imp_right ?_)),
    Env.pr_mono_map _ _ fun _ _ => .imp_right (.imp_right (.imp_right fun h y z k l ⟨r, own, enough, all, exact⟩ => h y k l ⟨r, own,
      enough.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left (·.1)))),
      fun c m u => (all c m u).1, exact⟩))⟩
  have up {w : Log (scheme F T N)} {y c r} (u : Finished F T N w y c r) : w.Released y.1 c r :=
    let ⟨_, run, _, _, a, b, _⟩ := u; ⟨c, rfl, run, a, b⟩
  exact fun h y k l ⟨r, a, enough, all, exact⟩ => h y.1 k l ⟨r, a, enough.trans (card_le_card fun c m =>
    mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left up))), fun c m z => up (all c m z), exact⟩
end Graupel.Tamper.Release
