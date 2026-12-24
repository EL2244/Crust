import Ml87.Glaze.Joined.Proof.Pool.SimTools
-- A copy of `Glaze.Joined.Proof.Pool.SimTop` at the constants of ML-DSA-87.
/-! # The cases of the last hop give the hop -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal

variable {Γ : Setting} {ν : PMF (Option Trial)} (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ)
theorem under_keeps_top : under (flat ν C Qa true true true) (keeps (V := Mid.Ans) fun _ : Bytes => Common.unif Out) =
    topHost ν C Qa := by
  funext x s
  rcases x with x | x
  · simp only [under, keeps, lawWith_map, lawWith_call, topHost, PMF.map_comp]; rfl
  · rcases e : s.1 x with _ | v
    · simp only [under, keeps, e, lawWith_map, lawWith_sample, topHost, PMF.map_comp]
      rw [ro_none _ e, PMF.map_comp]; congr!
    · simp only [under, keeps, e, lawWith_pure, topHost, PMF.pure_map]
      rw [ro_some _ e, PMF.pure_map]
theorem top_key (i l : Party Γ.ρ) (s : Below Γ) : lawWith (topHost ν C Qa) (mid (.key i l)) s =
    .pure (if i ∈ C ∨ l ∈ C then s.2.2.2.1.pair i l else 0, s) := by
  simp only [mid, lawWith_call, topHost, flat, lower, under, upper, keyed, coinLayer, base, keyHost, lawWith_map, PMF.pure_map]
/-- The check of a signature reads the same table on both sides. -/
theorem accepts_follows (pub pub') (pk : PK) (m : Bytes) (σ : Sig) (s : Below Γ) (T : Tab (Hashes Γ)) (e : ∀ x, T (.inl x) = s.1 x) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.2 = s.2) 1 0
      (lawWith (topHost ν C Qa) (((pooled Γ ν).verify pub pk m σ).via oracles) s)
      (lawWith (envHost Γ) ((scheme Γ).verify pub' pk m σ) T) := by
  have a : ((pooled Γ ν).verify pub pk m σ).via oracles = (accepts (call : _ → P Out) 75 pk m σ).via hash :=
    (via_accepts' ..).trans (via_accepts' hash (call : _ → P Out) ..).symm
  have b : (scheme Γ).verify pub' pk m σ = (accepts (call : _ → P Out) 75 pk m σ).via
      fun x => call (R := Hashes Γ) (.inl x) := by rw [via_accepts']; rfl
  rw [a, b, lawWith_via, lawWith_via]
  refine (coupled_run (Bad := fun _ => False) (Inv := fun (u : Below Γ) (T : Tab (Hashes Γ)) => (∀ x, T (.inl x) = u.1 x) ∧ u.2 = s.2)
    (fun _ _ h => h.elim) (fun x u T h => ?_) _ ⟨e, rfl⟩).mono (fun r r' h => ?_) le_rfl le_rfl
  · rw [hash, lawWith_call, lawWith_call, topHost, envHost]
    rcases c : u.1 x with _ | v
    · rw [ro_none _ c, ro_none _ ((h.1 x).trans c), PMF.map_comp]
      refine Coupled.map ((Coupled.refl _).mono (fun v v' e => .inr ⟨e, fun y => ?_, h.2⟩) le_rfl le_rfl)
      subst e
      by_cases c : y = x
      · subst c; simp
      · simp [c, h.1]
    · rw [ro_some _ c, ro_some _ ((h.1 x).trans c), PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, h⟩)
  · rcases h with h | h
    exacts [h.elim, ⟨h.1, h.2.2⟩]
theorem verdict_follows (k : Public) (f : Forgery (types Γ)) {s : Left Γ ν} {t : Right Γ ν} (h : Rel C k s t) (st) :
    mean (lawWith (topHost ν C Qa) (((model₂ Γ _ _ Qa Qs).unapproved 0 f ⟨s.log, st, fun _ => none, {}⟩).via oracles) s.2) (fun r => ind r.1) ≤
    mean (lawWith (envHost Γ) ((model Γ Qa Qs).unapproved 0 f t.cfg) t.table) fun r => ind r.1 := by
  have a : Alike (model₂ Γ _ _ Qa Qs) (model Γ Qa Qs) s.log t.cfg.log :=
    ⟨fun _ => rfl, fun _ => by rw [h.logs.pub], rfl, fun i => (h.logs.corrupt i).2.trans (h.logs.corrupt i).1.symm,
      fun i run x => (h.logs.started i run x).symm, fun i run y => (h.logs.noted i run y).symm⟩
  simp only [Model.unapproved, Model.forged, Model.valid, via_bind, via_pure, bind_assoc, pure_bind, lawWith_seq, mean_bind, lawWith_pure,
    mean_pure]
  refine (accepts_follows C Qa s.log.pub t.cfg.log.pub f.origin.key f.msg f.sig s.2 t.table h.tables.hash _ _ (fun _ => ind_le_one _) ?_).trans_eq
    (by rw [one_mul, add_zero])
  rintro r r' ⟨e, -⟩
  exact ind_mono fun p => ⟨⟨e ▸ p.1.1, a.protects p.1.2⟩, a.new p.2⟩
theorem start_rel (a : Rho × Mat) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) :
    let k : Public := (a, image a.2 d.secret); let pub := (k, d.estimate ∅)
    Rel (ν := ν) C k ((⟨pub, C.toList.map .corrupt⟩, fun i => ({}, { key := d.heldBy i, pair := 0 })), fun _ => none, {}, {}, { K := K }, {}, {})
      ((⟨pub, C.toList.map .corrupt⟩, fun i => ((k, {}, { key := ⟨0, 0⟩, pair := fun l => if l ∈ C then K (min l i) (max l i) else 0 }),
        fun _ => none), {}), ⟨⟨pub, C.toList.map .corrupt⟩, dealt k d K, fun _ => none⟩, fun _ => none) := by
  intro k pub
  refine ⟨rfl, ⟨rfl, rfl, fun i => ?_, fun i run x => ?_, fun i run y => ?_, ?_, ?_, List.nil_sublist _, ?_⟩,
    ⟨fun _ => rfl, fun _ => rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩, ?_, ⟨fun i _ => ?_, fun i _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
    fun i _ id => .none⟩, ⟨fun _ => by simp, by simp⟩, ?_⟩
  · simp [Log.Corrupt]
  · simp [Log.Started]
  · simp [Log.Noted]
  · simp [joins, List.filterMap_map, comp_def]
  · simp [answers, List.filterMap_map, comp_def]
  · simp [joins₂, List.filterMap_map, comp_def]
  · funext z; cases z <;> rfl
  · simp
  · refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  · simp only [KeySt.pair, min_comm, max_comm]; rfl
  · simp [Left.Bad]

theorem law_world (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) :
    (world Γ).env.law p True = mean (lawWith (envHost Γ) p fun _ => none) fun r => ind r.1 := by
  have e : (world Γ).env = Env.random laws := congrArg Env.random (funext fun x => by cases x <;> rfl)
  have law : (Env.random (laws (Γ := Γ))).law p = (lawWith (envHost Γ) p fun _ => none).map Prod.fst := PMF.pure_bind ..
  refine (congrArg (fun E : Env (Bytes ⊕ Ora Γ) (Hashes Γ) => E.law p True) e).trans ?_
  rw [law, ← mean_ind_true, mean_map]
theorem simulated_of (h₁ : OnOracles) (h₀ : OnIdeal) (h₂ : OnJoin) (h₃ : OnToss) (h₄ : OnPool) (h₅ : OnCommit) (h₆ : OnScore) (h₇ : OnProve)
    (h₈ : OnAnswer) : Simulated := by
  intro Γ ν C n A row _ few cnt
  have all (k) (x : Move (pooled Γ ν)) : Follows ν C n.Qa n.Qs k x := by
    rcases x with x | ⟨i, run, x | x⟩ | i | ⟨c, x⟩
    · exact h₁ _ _ _ _ _ _ _ row few rfl
    · exact h₁ _ _ _ _ _ _ _ row few rfl
    · cases x
      exacts [h₂ _ _ _ _ _ _ _ row few rfl, h₃ _ _ _ _ _ _ _ row few rfl, h₄ _ _ _ _ _ _ _ row few rfl, h₄ _ _ _ _ _ _ _ row few rfl,
        h₄ _ _ _ _ _ _ _ row few rfl, h₅ _ _ _ _ _ _ _ row few rfl,
        h₅ _ _ _ _ _ _ _ row few rfl, h₆ _ _ _ _ _ _ _ row few rfl, h₇ _ _ _ _ _ _ _ row few rfl, h₈ _ _ _ _ _ _ _ row few rfl]
    · exact h₁ _ _ _ _ _ _ _ row few rfl
    · exact h₀ _ _ _ _ _ _ _ row few rfl
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine le_of_le_of_eq ?_ (law_world _).symm
  rw [mean_run]
  simp only [caller, aside, mean_lawWith_map, mean_lawWith_serve, under_keeps_top, lawWith_seq, lawWith_sample, mean_bind, mean_map,
    Model.game, Model.play, bind_assoc, pure_bind, realize, dealing, lawWith_pure, mean_pure]
  rw [mean_comm]
  refine mean_mono _ fun a _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun d _ => mean_mono _ fun K _ => ?_
  simp only [playing, lawWith_seq, lawWith_each_fixed fun i => lawWith_each_fixed fun l => top_key C n.Qa i l _, PMF.pure_bind,
    mean_bind, mean_lawWith_serve, KeySt.pair]
  have view : (fun i => if i ∈ C then some ((((a, image a.2 d.secret), ({} : Ledger Γ), (
      { key := d.heldBy i, pair := fun l => if i ∈ C ∨ l ∈ C then K (min i l) (max i l) else 0 } : Vault Γ)), fun _ => none) : State₂ Γ)
      else none) = fun i => (if i ∈ C then some (dealt (a, image a.2 d.secret) d K i) else none).map (·, fun _ => none) := by
    funext i; split_ifs with c
    · simp only [c, true_or, if_true]; rfl
    · rfl
  have pairs (i : Party Γ.ρ) : (fun l => if l ∈ C then
      (if l ∈ C then some (dealt (a, image a.2 d.secret) d K l) else none).elim 0 (·.2.2.pair i) else 0) =
      fun l => if l ∈ C then K (min l i) (max l i) else 0 := by
    funext l; split_ifs <;> rfl
  rw [view]
  simp only [pairs]
  have key := coupled_run (left_stays ν C n.Qa n.Qs _) (all _)
    (A (((a, image a.2 d.secret), d.estimate ∅), fun i =>
      (if i ∈ C then some (dealt (a, image a.2 d.secret) d K i) else none).map (·, fun _ => none))) (start_rel C a d K)
  simp only [Coupled, one_mul, add_zero] at key
  refine key _ _ (fun _ => mean_le _ fun _ _ => ind_le_one _) ?_
  rintro ⟨f, s⟩ ⟨f', t⟩ (bad | ⟨rfl, rel⟩)
  · exact (mean_le _ fun r hr => (ind_neg fun h => h.2 (lawWith_inv (top_stays ν C n.Qa) _ bad r hr)).le).trans zero_le
  · exact (mean_mono _ fun r _ => ind_mono fun h => h.1).trans (verdict_follows C n.Qa n.Qs _ f rel _)

end Glaze.Game.Joined.Hybrid
