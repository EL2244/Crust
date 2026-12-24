import Sylvanite.Spec.Bridge
import Sylvanite.Spec.Lemmas.Math.Oracle.Bets
import Sylvanite.Spec.Lemmas.Math.Oracle.BridgeLemmas
import Sylvanite.Spec.Lemmas.Eqns.Math.Oracle.BridgeLemmas
/-!
The oracle on strings, answered one string at a time, against the oracle that draws all strings
of a typed query at once.
-/
open PMF
namespace Sylvanite.Bridge
variable {Bq A Q : Type} {R : Q → Type} (β : Bridge Bq A Q R)

theorem dec_enc (x : Σ q, β.I q) : β.dec (β.enc x) = some x := Function.partialInv_left β.enc_inj x

theorem dec_eq_some {b : Bq} {x : Σ q, β.I q} (h : β.dec b = some x) : β.enc x = b :=
  (β.enc_inj.isPartialInv x b).1 h

/-- All answers of one typed query. -/
abbrev W (q : Q) : Type := β.I q → A

abbrev S3 := Log Q β.W × Log Bq (RB Bq A)

variable [DecidableEq Bq] [DecidableEq Q] [Fintype A] [Nonempty A]

/-- Draws the answers of a typed query together. -/
noncomputable def h3 (b : Bq) (s : β.S3) : PMF (A × β.S3) :=
  match β.dec b with
  | some ⟨q, i⟩ => (ro (unif β.W) q s.1).map fun o => (o.1 i, (o.2, s.2))
  | none => (ro (unif (RB Bq A)) b s.2).map fun o => (o.1, (s.1, o.2))

def record (b : Bq) (a : A) (L : Log Bq (RB Bq A)) : Log Bq (RB Bq A) :=
  if L.get b = none then ⟨b, a⟩ :: L else L

/-- `h3`, keeping also the list of strings asked. -/
noncomputable def h4 (b : Bq) (s : β.S3 × Log Bq (RB Bq A)) :
    PMF (A × (β.S3 × Log Bq (RB Bq A))) :=
  (β.h3 b s.1).map fun o => (o.1, (o.2, record b o.1 s.2))

/-- The typed queries with a string in the table. -/
noncomputable def qs : Log Bq (RB Bq A) → List Q
  | [] => []
  | e :: L => match β.dec e.1 with
    | some x => if x.1 ∈ qs L then qs L else x.1 :: qs L
    | none => qs L

noncomputable def junk (L : Log Bq (RB Bq A)) : Log Bq (RB Bq A) :=
  L.filter fun e => (β.dec e.1).isNone

def merge (L : Log Bq (RB Bq A)) (q : Q) (w : β.W q) : β.W q :=
  fun i => (L.get (β.enc ⟨q, i⟩)).getD (w i)

noncomputable def cond (L : Log Bq (RB Bq A)) (q : Q) : PMF (β.W q) :=
  (unif β.W q).map (β.merge L q)

noncomputable def κ₁ (L : Log Bq (RB Bq A)) : PMF (β.S3 × Log Bq (RB Bq A)) :=
  (prodLog (β.cond L) (β.qs L)).map fun LW => ((LW, β.junk L), L)

omit [DecidableEq Bq] [Fintype A] [Nonempty A] in
theorem qs_nodup (L : Log Bq (RB Bq A)) : (β.qs L).Nodup := by
  induction L with
  | nil => simp [qs]
  | cons e L ih =>
    unfold qs; split
    · split <;> simp_all
    · exact ih

omit [Fintype A] [Nonempty A] in
theorem mem_qs {L : Log Bq (RB Bq A)} {q : Q} :
    q ∈ β.qs L ↔ ∃ i, L.get (β.enc ⟨q, i⟩) ≠ none := by
  simp only [Ne, Log.get_eq_none, not_not]
  induction L with
  | nil => simp [qs]
  | cons e L ih =>
    obtain ⟨b, a⟩ := e
    simp only [List.keys_cons, List.mem_cons, exists_or, ← ih]
    rw [qs]; split
    · rename_i x hx
      obtain rfl := β.dec_eq_some hx
      have : (∃ i, β.enc ⟨q, i⟩ = β.enc x) ↔ q = x.1 :=
        ⟨fun ⟨i, h⟩ => congrArg Sigma.fst (β.enc_inj h), fun h => by subst h; exact ⟨x.2, rfl⟩⟩
      rw [this]
      split
      · rename_i h; exact ⟨.inr, fun h' => h'.elim (fun e => e ▸ h) id⟩
      · simp
    · rename_i hx
      have : ¬ ∃ i, β.enc ⟨q, i⟩ = b := fun ⟨i, h⟩ => by
        rw [← h, dec_enc] at hx; cases hx
      simp [this]

omit [DecidableEq Q] [Fintype A] [Nonempty A] in
theorem get_junk {b : Bq} (hb : β.dec b = none) (L : Log Bq (RB Bq A)) :
    (β.junk L).get b = L.get b := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨b', a⟩ := e
    by_cases e : b = b'
    · subst e; simp [junk, hb]
    · rw [Log.get_cons_ne e, ← ih]
      simp only [junk, List.filter_cons]
      split
      · exact Log.get_cons_ne e _ _
      · rfl

omit [DecidableEq Q] in
theorem cond_cons_ne {b : Bq} (a : A) (L : Log Bq (RB Bq A)) {q : Q}
    (h : ∀ i, β.enc ⟨q, i⟩ ≠ b) : β.cond (⟨b, a⟩ :: L) q = β.cond L q := by
  unfold cond; congr 1; funext w i; simp only [merge]; rw [Log.get_cons_ne (h i)]

omit [DecidableEq Q] in
theorem cond_reveal {L : Log Bq (RB Bq A)} {q : Q} {i : β.I q} (h : L.get (β.enc ⟨q, i⟩) = none) :
    ((β.cond L q).map fun w => (w i, w)) = (unif (RB Bq A) (β.enc ⟨q, i⟩)).bind fun a =>
      (β.cond (⟨β.enc ⟨q, i⟩, a⟩ :: L) q).map fun w => (a, w) := by
  unfold cond
  conv_lhs => rw [unif, ← Bets.uniform_update (M := fun _ : β.I q => A) i]
  simp only [PMF.map_bind, PMF.map_comp]
  congr 1; funext a; congr 1; funext w
  have : β.merge L q (Function.update w i a) = β.merge (⟨β.enc ⟨q, i⟩, a⟩ :: L) q w := by
    funext j
    by_cases e : j = i
    · subst e; simp [merge, h]
    · have : β.enc ⟨q, j⟩ ≠ β.enc ⟨q, i⟩ := fun h => e (by simpa using β.enc_inj h)
      simp [merge, Log.get_cons_ne this, e]
  simp only [Function.comp, this]
  simp [merge]

theorem step₁ (b : Bq) (L : Log Bq (RB Bq A)) :
    ((ro (unif (RB Bq A)) b L).bind fun o => (β.κ₁ o.2).map fun t => (o.1, t)) =
      (β.κ₁ L).bind (β.h4 b) := by
  cases hd : β.dec b with
  | none =>
    have hne : ∀ q i, β.enc ⟨q, i⟩ ≠ b := fun q i h => by rw [← h, dec_enc] at hd; cases hd
    cases hg : L.get b with
    | some a =>
      simp [κ₁, h4, h3, hd, ro_of_some _ hg, ro_of_some _ ((β.get_junk hd L).trans hg),
        PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.pure_map, record, hg]
      rfl
    | none =>
      have e1 : ∀ a, β.cond (⟨b, a⟩ :: L) = β.cond L := fun a =>
        funext fun q => β.cond_cons_ne a L (hne q)
      have e2 : ∀ a, β.junk (⟨b, a⟩ :: L) = ⟨b, a⟩ :: β.junk L := fun a => by simp [junk, hd]
      simp only [κ₁, h4, h3, hd, ro_of_none _ hg, ro_of_none _ ((β.get_junk hd L).trans hg),
        PMF.bind_map, PMF.map_comp, Function.comp_def, record, hg, qs, e1, e2, if_true]
      simp only [PMF.map, Function.comp_def]
      rw [PMF.bind_comm]
  | some x =>
    obtain ⟨q, i⟩ := x
    obtain rfl := β.dec_eq_some hd
    have rhs : (β.κ₁ L).bind (β.h4 (β.enc ⟨q, i⟩)) =
        ((prodLog (β.cond L) (β.qs L)).bind fun LW =>
          (ro (unif β.W) q LW).map fun o => (o.1 i, o.2)).map
          fun o => (o.1, ((o.2, β.junk L), record (β.enc ⟨q, i⟩) o.1 L)) := by
      simp only [κ₁, h4, h3, hd, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [rhs]
    cases hg : L.get (β.enc ⟨q, i⟩) with
    | some a =>
      rw [prodLog_old (unif β.W) (fun w => w i) (PMF.pure a) (fun _ => β.cond L) ?_
        (fun _ _ _ => rfl) (β.mem_qs.2 ⟨i, by simp [hg]⟩) (β.qs_nodup L)]
      · simp [κ₁, ro_of_some _ hg, PMF.map_comp, Function.comp_def, record, hg]
      · simp [cond, PMF.map_comp, Function.comp_def, merge, hg]
    | none =>
      have hne : ∀ a q', q' ≠ q → β.cond (⟨β.enc ⟨q, i⟩, a⟩ :: L) q' = β.cond L q' :=
        fun a q' h => β.cond_cons_ne a L fun j e => h (congrArg Sigma.fst (β.enc_inj e))
      have e2 : ∀ a, β.junk (⟨β.enc ⟨q, i⟩, a⟩ :: L) = β.junk L := fun a => by simp [junk, hd]
      by_cases hq : q ∈ β.qs L
      · rw [prodLog_old (unif β.W) (fun w => w i) _ _ (β.cond_reveal hg) hne hq (β.qs_nodup L)]
        simp [κ₁, ro_of_none _ hg, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
          record, hg, qs, hd, hq, e2]
      · have e3 : β.cond L q = unif β.W q := by
          have : β.merge L q = id := by
            funext w j
            have : L.get (β.enc ⟨q, j⟩) = none := by
              by_contra h; exact hq (β.mem_qs.2 ⟨j, h⟩)
            simp [merge, this]
          rw [cond, this, PMF.map_id]
        rw [prodLog_new (unif β.W) (fun w => w i) _ _ (e3 ▸ β.cond_reveal hg) hne hq]
        simp [κ₁, ro_of_none _ hg, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
          record, hg, qs, hd, hq, e2]

/-- Every run against the oracle on strings extends to a run of `h4`. -/
theorem run₁ {α} (c : Comp Bq (RB Bq A) α) :
    ((c.run (ro (unif (RB Bq A))) []).bind fun o => (β.κ₁ o.2).map fun t => (o.1, t)) =
      c.run β.h4 (([], []), []) := by
  rw [Comp.run_kernel β.κ₁ (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun b L _ => β.step₁ b L) c [] trivial]
  simp [κ₁, qs, prodLog, junk, PMF.pure_map]

end Sylvanite.Bridge
