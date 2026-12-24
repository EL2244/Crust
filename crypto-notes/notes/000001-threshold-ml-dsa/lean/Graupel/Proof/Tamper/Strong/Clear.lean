import Graupel.Proof.Tamper.Release.Clear
import Graupel.Proof.Tamper.Release.Tied
import Graupel.Proof.Tamper.Strong.Wider
import Graupel.Proof.Top.OutCoins
import Graupel.Statement.Tamper.Strong.Claim
open Common.Hop
/-! # Graupel after a tampered key generation: the record in the clear and the order of the tests, for each goal -/
noncomputable section
namespace Graupel.Tamper.Strong.Reading
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Release (Entry bind_leaves stays)
open Graupel.Release.Marks (Mark)
open Graupel.Tamper.Release (Test Opens Clear entries both_left both_right both_sub)
open Graupel.Tamper.Release.Reading (Now same_entries reads Agree)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α β : Type} (win : List Mark → Goal (scheme F T N) α)
attribute [local irreducible] Short

/-- A comparison of the last steps at each fixed table compares the runs. -/
theorem pr_le {p : Prog Oracle Oracle.Ans β} {P : β → Prop} (hp : Leaves P p) {f f' : β → Prog Oracle Oracle.Ans Prop}
    (h : ∀ g b, P b → fixed g (f b) True ≤ fixed g (f' b) True) :
    (Env.random Oracle.dist).Pr (p >>= f) ≤ (Env.random Oracle.dist).Pr (p >>= f') := by
  have e (q : Prog Oracle Oracle.Ans Prop) : (Env.random Oracle.dist).Pr q =
      (lazy Oracle.dist ((fun b : Prop => decide b) <$> q) (fun _ => none) true).toReal := by
    rw [lazy_map, Proof.Hops.Core.map_decide, ← Graupel.Out.law_random]; rfl
  rw [e, e]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.Text.lazy_of_fixed _ fun g => ?_)
  rw [fixed_map, fixed_map, Proof.Hops.Core.map_decide, Proof.Hops.Core.map_decide, fixed_bind, fixed_bind, PMF.bind_apply,
    PMF.bind_apply]
  exact avg_le_avg fun b m => h g b (Graupel.Out.leaves_fixed g hp b m)
/-- The last step, which reads the goal only if the keys passed. -/
def gated (a : α) (s : Now F T N × List Entry) : Prog Oracle Oracle.Ans Prop :=
  if s.1.1 ∧ Short s.1.2.1 then win (blank s.2) a s.1.2.2 else pure False
/-- The rest of the game, from the state s. -/
def rest (test : Test E) (p : Prog (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) α) (s : Now F T N × List Entry) :
    Prog Oracle Oracle.Ans Prop := p.serve (Release.answer F T N C test) s >>= fun r => gated F T N win r.1 r.2
theorem rest_eq (p) : ∀ u l l', Agree F T N u l l' → rest F T N C win Clear p (u, l) = rest F T N C win Opens p (u, l') := by
  induction p with
  | ret a =>
    rintro u l l' (⟨-, long⟩ | ⟨rfl, -⟩)
    swap; · rfl
    exact (if_neg fun c => long c.2).trans (if_neg fun c => long c.2).symm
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
      show Graupel.Release.Reached _ (d.state F T N C _ i (g.state i))
      rw [h.2 i]; exact .start
variable (A : Given E → Prog (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) α)
/-- The run up to the last step. -/
def played (test : Test E) : Prog Oracle Oracle.Ans (α × Now F T N × List Entry) :=
  opening F T N C >>= fun y => (A y.1).serve (Release.answer F T N C test) ((false, y.2), [])
theorem success_gated (test : Test E) : (course F T N C test).success C win A =
    (Env.random Oracle.dist).Pr (played F T N C A test >>= fun r => gated F T N win r.1 r.2) := by
  have e : (course F T N C test).success C win A = (Env.random Oracle.dist).Pr (played F T N C A test >>= fun r =>
      (fun won => (r.2.1.1 ∧ Short r.2.1.2.1) ∧ won) <$> win (blank r.2.2) r.1 r.2.1.2.2) :=
    congrArg (Env.random Oracle.dist).Pr ((bm ..).trans (Law.bind_assoc ..).symm)
  have last (g) (r : α × Now F T N × List Entry) : fixed g ((fun won => (r.2.1.1 ∧ Short r.2.1.2.1) ∧ won) <$>
      win (blank r.2.2) r.1 r.2.1.2.2) = fixed g (gated F T N win r.1 r.2) := by
    unfold gated
    split_ifs with u
    · simp only [u, and_self, true_and, id_map']
    · simp only [u, false_and, fixed_map]
      exact PMF.map_const ..
  rw [e]
  exact le_antisymm (pr_le (leaves_true _) fun g r _ => (congrArg (· True) (last g r)).le)
    (pr_le (leaves_true _) fun g r _ => (congrArg (· True) (last g r)).ge)
/-- The game from the dealer's keys on. -/
def fromKeys (test : Test E) (κ : Keys) : Prog Oracle Oracle.Ans Prop := do
  let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let state (i : Party) : State E := ⟨Graupel.Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩
  rest F T N C win test (A (κ.table, fun i => if i ∈ C then some (state i) else none))
    ((false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩), [])
theorem success_eq (test : Test E) : (course F T N C test).success C win A =
    (Env.random Oracle.dist).Pr (keyGen >>= fromKeys F T N C win A test) :=
  (success_gated ..).trans (congrArg (Env.random Oracle.dist).Pr ((Law.bind_assoc _ _ _).trans ((Law.bind_assoc _ _ _).trans
    ((Law.bind_assoc keyGen _ _).trans rfl))))
theorem keys_eq (κ : Keys) (h : ¬ ∃ d : Change, Short (d.moved κ) ∧ ¬ E.Right (d.moved κ)) :
    fromKeys F T N C win A Clear κ = fromKeys F T N C win A Opens κ :=
  congrArg _ (funext fun a => congrArg _ (funext fun K => rest_eq F T N C win _ (false, κ, _) [] [] (.inr ⟨rfl,
    Graupel.Release.dealt F T N κ a K, fun _ => rfl, (if_neg nofun).mpr ⟨fun d ok => by_contra fun u => h ⟨d, ok, u⟩, fun _ => rfl⟩⟩)))
/-- A wider test gives a longer record, so a goal that a longer record makes harder is reached less often. -/
theorem success_le {test test' : Test E} (h : ∀ κ p a k v, test κ p a k v → test' κ p a k v)
    (harder : ∀ g l l' a c, l ⊆ l' → fixed g (win (blank l') a c) True ≤ fixed g (win (blank l) a c) True) :
    (course F T N C test').success C win A ≤ (course F T N C test).success C win A := by
  let p := opening F T N C >>= fun y => (A y.1).serve (Release.both F T N C test test') ((false, y.2), [], [])
  have a : played F T N C A test = (fun r => (r.1, r.2.1, r.2.2.1)) <$> p :=
    Eq.symm ((mb ..).trans (bind_congr fun y => both_left ..))
  have b : played F T N C A test' = (fun r => (r.1, r.2.1, r.2.2.2)) <$> p :=
    Eq.symm ((mb ..).trans (bind_congr fun y => both_right ..))
  rw [success_gated, success_gated, a, b, bm, bm]
  refine pr_le (P := fun r => r.2.2.1 ⊆ r.2.2.2) (leaves_bind (leaves_true _) fun y _ =>
    both_sub F T N C h _ _ _ _ (List.Subset.refl _)) fun g r s => ?_
  unfold gated
  dsimp only
  split_ifs
  exacts [harder g _ _ _ _ s, le_rfl]
end Graupel.Tamper.Strong.Reading
namespace Graupel.Tamper.Strong
open Common Common.Threshold Reading
open Graupel.Release.Marks (Mark)
open Graupel.Release.Marks.Up (fixed_point)
open Graupel.Tamper.Release (Test Opens Clear)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- For each goal, the counts on ciphertexts and in the clear differ by ε at most. -/
theorem inClear {α : Type} (win : List Mark → Goal (scheme F T N) α)
    (A : Given E → Prog (Move (scheme F T N) ⊕ Change) (Named (Moves F T N) Change) α) {ε : ℝ} (pos : 0 ≤ ε) (right : Correct E ε) :
    |(course F T N C Clear).success C win A - (course F T N C Opens).success C win A| ≤ ε := by
  have a := Release.Reading.near pos (keys_eq F T N C win A) right
  have b := Release.Reading.near pos (fun κ h => (keys_eq F T N C win A κ h).symm) right
  rw [← success_eq, ← success_eq] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩
/-- A wider test excuses more points. -/
theorem wider {test test' : Test E} (h : ∀ κ p a k v, test κ p a k v → test' κ p a k v) (A : Lister F T N) :
    forge F T N C test' A ≤ forge F T N C test A := by
  refine success_le F T N C _ A h fun g l l' a c s => ?_
  rw [fixed_point, fixed_point, PMF.pure_apply, PMF.pure_apply]
  split_ifs with u v
  exacts [le_rfl, (v (eq_true (Longer.off s (of_eq_true u.symm))).symm).elim, zero_le, le_rfl]
end Graupel.Tamper.Strong
