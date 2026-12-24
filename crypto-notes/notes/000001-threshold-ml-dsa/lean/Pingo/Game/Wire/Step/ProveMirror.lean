import Pingo.Game.Wire.Logic
import Pingo.Game.Wire.Step.ProveFold
import Pingo.Game.Wire.Step.ProveFrame

/-! # Pingo: the mirror's side of an honest proof -/
noncomputable section
namespace Pingo.Game.Prove
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- What holds inside the step Prove of `j` on the content `ct`, which began on `s₀` and `L₀`. -/
structure Proving (X : Ctx Γ) (h : Ghost Γ) (ct : Dig) (j : Place Γ) (s₀ : Mir Γ) (L₀ : Rec Γ) (s : Mir Γ) (L : Rec Γ) : Prop where
  fine : ¬ s.truth.bad
  tabs : Tabs X.g X.C X.p.key s L
  names : Names X.g X.C X.p.key s L h
  shut : Shut X.C s
  record : L₀ <:+ L
  agree : Agree ct j s₀.ledger s.ledger
  shape : s = moved s₀ s.ledger s.book.table s.book.calls s.truth.bad s.truth.vals s.truth.vecs
  owner : ∀ y ∈ s₀.ledger.place ct, h.owner y.1 j ≠ none

theorem folded_new (l : Ledger Γ) (ct j x a) : Ledger.folded (⟨.coin ct j x, a⟩ :: l) ct j = l.folded ct j ++ [(x, a)] :=
  (Ledger.folded_hit ..).trans (if_pos rfl)

namespace Proving
variable {X : Ctx Γ} {h : Ghost Γ} {ct : Dig} {j : Place Γ} {s₀ s s' : Mir Γ} {L₀ L L' : Rec Γ} (D : Proving X h ct j s₀ L₀ s L)
include D
theorem tapes : s.truth.tapes = s₀.truth.tapes := by rw [D.shape]; rfl
theorem att : s.truth.att = s₀.truth.att := by rw [D.shape]; rfl
theorem leaf : s.book.leaf = s₀.book.leaf := by rw [D.shape]; rfl
theorem refold (l T K bad vals vecs) : moved s l T K bad vals vecs = moved s₀ l T K bad vals vecs := by rw [D.shape]; rfl
theorem quiet (U : Unmoved) (q : Quiet X.C s L s' L') (b : ¬ s'.truth.bad) (t : Tabs X.g X.C X.p.key s' L') :
    Proving X h ct j s₀ L₀ s' L' := by
  have u := U Γ X s L s' L' h q
  refine ⟨b, t, u.1 D.names, u.2.1 D.shut, D.record.trans q.record, D.agree.trans (quiet_agree q ct j), ?_, D.owner⟩
  have e := D.shape
  have e1 := q.book; have e2 := q.foul; have e3 := q.truth
  rw [e] at e1 e2
  have e4 : s'.truth.vals = s.truth.vals := by rw [e3]
  have e5 : s'.truth.vecs = s.truth.vecs := by rw [e3]
  rw [e4, e5]; rw [e] at e3
  obtain ⟨_, _, _, _⟩ := s'
  exact congr (congr (congr (congrArg Mir.mk e1) rfl) e2) e3
theorem call (K : Calls) (U : Unmoved) (z : Ora Γ) (ne : ∀ y, z ≠ .other (.fips y)) :
    X.Tri (M.oracle X.C X.p.key X.part z) s L fun b s' L' =>
      X.g z = b ∧ Proving X h ct j s₀ L₀ s' L' ∧ Quiet X.C s L s' L' ∧ L'.Has z b := fun r hr => by
  refine (K Γ X z s L h D.fine D.tabs D.names (.inl D.shut) r hr).imp_right fun ⟨e, b, t, q, m⟩ => ⟨e.symm, D.quiet U q b t, q, ?_⟩
  rw [e]; refine t.table _ _ ?_
  rcases z with _ | _ | _ | _ | (_ | _ | _ | _ | _ | y) <;> first | exact m | exact (ne _ rfl).elim
theorem step {x : Inner Γ} (a : x.Ans) (f : Folds ct j x) (al : Ledger.Allows X.C s.truth.tapes s.ledger s.truth.pick x)
    (e : Ledger.proved (⟨x, a⟩ :: s.ledger) ct j = s.ledger.proved ct j) (vals vecs) :
    Proving X h ct j s₀ L₀ (moved s (⟨x, a⟩ :: s.ledger) s.book.table s.book.calls s.truth.bad vals vecs) L := by
  have A := f.agree a al
  exact ⟨D.fine, A.tabs_same D.tabs e, names_fold D.names f al (D.agree.place ▸ D.owner) fun k y e' => D.names.vals _ _ k y (e ▸ e'),
    A.shut D.shut, D.record, D.agree.trans A, D.refold .., D.owner⟩

theorem folding (K : Calls) (U : Unmoved) {pid b Y k y w} (n l : ℕ) (hl : l + n = 8) (d : Dig) (A B : ℕ → F)
    (pl : s.ledger.place ct = some (pid, b, Y)) (pr : s.ledger.proved ct j = some (k, y)) (we : s.ledger.weighed ct j = some w)
    (fo : (s.ledger.folded ct j).length = l) (ve : s.truth.vecs ct j = (A, B)) :
    let μ := levelAt (foldMask s₀.truth.tapes Y ct k j); let t := (foldOn X.g μ (n + 1) l d A B).1
    X.Tri (M.folding X.C X.p.key X.part j ct (n + 1) l d (Folding.sent (2 ^ n) A B (μ l))) s L fun r s' L' =>
      r = (List.ofFn t.v, t.x) ∧ Proving X h ct j s₀ L₀ s' L' ∧ L <:+ L' ∧ s'.ledger.proved ct j = some (k, y) ∧
      s'.ledger.weighed ct j = some w ∧ s'.ledger.folded ct j = s.ledger.folded ct j ++ coinsOf t ∧ Levels L' l d t := by
  intro μ t
  induction n generalizing l d A B s L with
  | zero =>
    unfold M.folding
    refine (D.call K U _ (by simp)).seq (fun a s1 L1 ⟨e, D1, q, has⟩ => ?_) fun _ =>
      .seq (.inner ..) fun x => by cases x; exacts [.fmap (.folding ..), .pure _]
    by_cases fl : Prod.snd a = 0 ∨ Prod.snd a = 1
    · exact .broken (.inl (.inr (.inr (.inr (.inl ⟨_, _, _, a, has, fl⟩)))))
        (.seq (.inner ..) fun x => by cases x; exacts [.fmap (.folding ..), .pure _])
    obtain ⟨q1, q2, q3, -⟩ := quiet_folds q ct j
    have pl1 := (congrFun (quiet_agree q ct j).place ct).trans pl
    have ve1 : s1.truth.vecs ct j = (A, B) := by rw [q.truth]; exact ve
    have al : s1.ledger.Allows X.C s1.truth.tapes s1.truth.pick (.coin ct j (Prod.snd a)) :=
      ⟨by simp [q2, we], by rw [q3, fo]; omega, fun e => fl (.inl e), fun e => fl (.inr e)⟩
    obtain rfl : l = 8 := by omega
    refine .after (M.run_sure _ _ al trivial (a := .inr (Folding.halve (2 ^ 0) a.2 A 0))
      (t := { s1.truth with vecs := fun c j' => if (c, j') = (ct, j) then
        (Folding.halve (2 ^ 0) a.2 A, Folding.halve (2 ^ 0) a.2 B) else s1.truth.vecs c j' }) ?_) ?_
    · simp only [truth, pl1, q1, pr, q3, fo, ve1, Option.bind_some, Option.map_some, Option.elim_some]
      rfl
    · refine .pure ⟨?_, D1.step (x := .coin ct j a.2) _ ⟨rfl, rfl⟩ al rfl _ _, q.record, q1.trans pr, q2.trans we, ?_, ?_⟩
      · subst e; rfl
      · subst e; exact (folded_new ..).trans (by rw [q3]; rfl)
      · subst e; exact .cons has ⟨fun _ => _, rfl, fun i => i.elim0⟩
  | succ n ih =>
    unfold M.folding
    refine (D.call K U _ (by simp)).seq (fun a s1 L1 ⟨e, D1, q, has⟩ => ?_) fun _ =>
      .seq (.inner ..) fun x => by cases x; exacts [.fmap (.folding ..), .pure _]
    by_cases fl : Prod.snd a = 0 ∨ Prod.snd a = 1
    · exact .broken (.inl (.inr (.inr (.inr (.inl ⟨_, _, _, a, has, fl⟩)))))
        (.seq (.inner ..) fun x => by cases x; exacts [.fmap (.folding ..), .pure _])
    obtain ⟨q1, q2, q3, -⟩ := quiet_folds q ct j
    have pl1 := (congrFun (quiet_agree q ct j).place ct).trans pl
    have ve1 : s1.truth.vecs ct j = (A, B) := by rw [q.truth]; exact ve
    have al : s1.ledger.Allows X.C s1.truth.tapes s1.truth.pick (.coin ct j (Prod.snd a)) :=
      ⟨by simp [q2, we], by rw [q3, fo]; omega, fun e => fl (.inl e), fun e => fl (.inr e)⟩
    have lt : l + 1 < 9 := by omega
    refine .after (M.run_sure _ _ al trivial (a := .inl (Folding.sent (2 ^ n) (Folding.halve (2 ^ (n + 1)) a.2 A)
      (Folding.halve (2 ^ (n + 1)) a.2 B) (μ (l + 1)))) (t := { s1.truth with vecs := fun c j' => if (c, j') = (ct, j) then
        (Folding.halve (2 ^ (n + 1)) a.2 A, Folding.halve (2 ^ (n + 1)) a.2 B) else s1.truth.vecs c j' }) ?_) ?_
    · simp only [truth, pl1, q1, pr, q3, fo, ve1, Option.bind_some, Option.map_some, Option.elim_some, dif_pos lt, D1.tapes,
        show 8 - l = n + 1 by omega, show 7 - l = n by omega, μ, levelAt]
    · refine .map ((ih (D1.step (x := .coin ct j a.2) _ ⟨rfl, rfl⟩ al rfl _ _) (l + 1) (by omega) a.1 _ _ pl1 (q1.trans pr) (q2.trans we) ?_ ?_).mono
        fun r s2 L2 ⟨e2, D2, g2, p2, w2, f2, l2⟩ => ⟨?_, D2, q.record.trans g2, p2, w2, ?_, ?_⟩)
      · exact (congrArg List.length (folded_new ..)).trans (by rw [List.length_append, q3, fo]; rfl)
      · exact if_pos rfl
      · subst e; rw [e2]; exact Prod.ext (List.ofFn_succ (f := t.v)).symm rfl
      · subst e
        refine f2.trans ((congrArg (· ++ _) (folded_new ..)).trans ?_)
        rw [q3, List.append_assoc]
        exact congrArg _ (coinsOf_cons _ _ (foldOn X.g μ (n + 1) (l + 1) _ _ _).1).symm
      · subst e; exact .cons (g2.subset has) l2
end Proving
end Pingo.Game.Prove
