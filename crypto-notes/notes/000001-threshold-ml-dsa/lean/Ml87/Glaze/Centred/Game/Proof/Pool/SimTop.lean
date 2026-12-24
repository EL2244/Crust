import Ml87.Glaze.Centred.Game.Proof.Pool.SimTools
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimTop` at the constants of ML-DSA-87.
/-! # The cases of the last hop give the hop -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

section Verdict
variable {τ : Types} {O O' : Type} {RO : O → Type} {RO' : O' → Type} {S : Scheme τ O RO} {S' : Scheme τ O' RO'}
/-- Two logs that show the same cards, keys, corruptions and commands, and no notes. -/
structure Alike (M : Model S) (M' : Model S') (w : Log S) (w' : Log S') : Prop where
  card : ∀ i, S.card w.pub i = S'.card w'.pub i
  given : ∀ h, S.given w.pub h ↔ S'.given w'.pub h
  tolerates : M.tolerates = M'.tolerates
  corrupt : ∀ i, w.Corrupt i ↔ w'.Corrupt i
  started : ∀ i run x, w.Started i run x ↔ w'.Started i run x
  noted : ∀ i run y, ¬ w.Noted i run y ∧ ¬ w'.Noted i run y
variable {M : Model S} {M' : Model S'} {w : Log S} {w' : Log S'} (a : Alike M M' w w')
include a
theorem Alike.protects {h : Holding τ} (p : M.Protects w false h) : M'.Protects w' false h := by
  refine ⟨p.1.elim (fun g => .inl ((a.given h).1 g)) fun ⟨c, _, i, _, run, aux, _, n⟩ => absurd n (a.noted ..).1, fun h' r => ?_⟩
  have r' : M.Reach w false h h' := by
    induction r with
    | first => exact .first
    | next _ g ih =>
      obtain ⟨aux, g⟩ := g
      refine ih.next ⟨aux, ?_⟩
      simp only [Bool.false_eq_true, if_false, Log.Party, a.card, a.started] at g ⊢
      exact g
  have := p.2 h' r'
  simp only [Model.Fit, Model.Honest, Log.Party, a.card, a.corrupt, (a.noted _ _ _).1, (a.noted _ _ _).2, a.tolerates, exists_false,
    and_false] at this ⊢
  exact this
theorem Alike.new {f : Forgery τ} (p : M.New w w.Approved false 0 f) : M'.New w' w'.Approved false 0 f := by
  intro h l t
  have e : h = f.origin := by
    cases l with
    | first => rfl
    | next _ _ _ g => obtain ⟨i, -, run, aux, -, n⟩ := g; exact absurd n (a.noted ..).2
  refine p f.origin .first ?_
  subst e
  simp only [Model.Trivial, Log.Approved, Log.Party, a.card, a.started, Matrix.cons_val_zero] at t ⊢
  exact t
end Verdict

variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)
theorem under_keeps_top : under (flat C Qa Qr true true true) (keeps (V := Mid.Ans) fun _ : Bytes => Common.unif Out) =
    topHost C Qa Qr := by
  funext x s
  rcases x with x | x
  · simp only [under, keeps, lawWith_map, lawWith_call, topHost, PMF.map_comp]; rfl
  · rcases e : s.1 x with _ | v
    · simp only [under, keeps, e, lawWith_map, lawWith_sample, topHost, PMF.map_comp]
      rw [ro_none _ e, PMF.map_comp]; congr!
    · simp only [under, keeps, e, lawWith_pure, topHost, PMF.pure_map]
      rw [ro_some _ e, PMF.pure_map]
theorem lawWith_each_fixed {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} :
    ∀ {n : ℕ} {f : Fin n → Prog Q R α} {g : Fin n → α}, (∀ i, lawWith h (f i) s = .pure (g i, s)) →
      lawWith h (each n f) s = .pure (g, s)
  | 0, _, _, _ => by rw [each_zero, lawWith_pure]; congr; exact funext fun i => i.elim0
  | n + 1, f, g, e => by
    rw [each_succ]
    simp only [lawWith_seq, e, PMF.pure_bind, lawWith_each_fixed fun i : Fin n => e i.succ, lawWith_pure, Fin.cons_self_tail]
    rw [show (fun i : Fin n => g i.succ) = Fin.tail g from rfl, Fin.cons_self_tail]
theorem top_key (i l : Party Γ.ρ) (s : Below Γ) : lawWith (topHost C Qa Qr) (mid (.key i l)) s =
    .pure (if i ∈ C ∨ l ∈ C then s.2.2.2.1.pair i l else 0, s) := by
  simp only [mid, lawWith_call, topHost, flat, lower, under, upper, keyed, coinLayer, base, keyHost, lawWith_map, PMF.pure_map]
/-- The check of a signature reads the same table on both sides. -/
theorem accepts_follows (pub pub') (pk : PK) (m : Bytes) (σ : Sig) (s : Below Γ) (T : Tab (Hashes Γ)) (e : ∀ x, T (.inl x) = s.1 x) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.2 = s.2) 1 0
      (lawWith (topHost C Qa Qr) (((scheme₂ Γ).verify pub pk m σ).via oracles) s)
      (lawWith (envHost Γ) ((scheme Γ).verify pub' pk m σ) T) := by
  have a : ((scheme₂ Γ).verify pub pk m σ).via oracles = (accepts (call : _ → P Out) 75 pk m σ).via hash :=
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
theorem verdict_follows (k : Public) (f : Forgery (types Γ)) {s : Left Γ} {t : Right Γ} (h : Rel C k s t) (st) :
    mean (lawWith (topHost C Qa Qr) (((model₂ Γ Qa Qs Qr).unapproved 0 f ⟨s.log, st, {}⟩).via oracles) s.2) (fun r => ind r.1) ≤
    mean (lawWith (envHost Γ) ((model Γ Qa Qs).unapproved 0 f t.cfg) t.table) fun r => ind r.1 := by
  have a : Alike (model₂ Γ Qa Qs Qr) (model Γ Qa Qs) s.log t.cfg.log :=
    ⟨fun _ => rfl, fun _ => by rw [h.logs.pub], rfl, fun i => (h.logs.corrupt i).2.trans (h.logs.corrupt i).1.symm,
      fun i run x => (h.logs.started i run x).symm, fun i run y => (h.logs.noted i run y).symm⟩
  simp only [Model.unapproved, Model.forged, Model.valid, via_bind, via_pure, bind_assoc, pure_bind, lawWith_seq, mean_bind, lawWith_pure,
    mean_pure]
  refine (accepts_follows C Qa Qr s.log.pub t.cfg.log.pub f.origin.key f.msg f.sig s.2 t.table h.tables.hash _ _ (fun _ => ind_le_one _) ?_).trans_eq
    (by rw [one_mul, add_zero])
  rintro r r' ⟨e, -⟩
  exact ind_mono fun p => ⟨⟨e ▸ p.1.1, a.protects p.1.2⟩, a.new p.2⟩
theorem start_rel (a : Rho × Mat) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) :
    let k : Public := (a, image a.2 d.secret); let pub := (k, d.estimate ∅)
    Rel C k ((⟨pub, C.toList.map .corrupt⟩, fun i => ({}, { key := d.heldBy i, pair := 0 })), fun _ => none, {}, {}, { K := K }, {}, {})
      ((⟨pub, C.toList.map .corrupt⟩, fun i => ((k, {}, { key := ⟨0, 0⟩, pair := fun l => if l ∈ C then K (min l i) (max l i) else 0 }),
        fun _ => none), {}), ⟨⟨pub, C.toList.map .corrupt⟩, dealt k d K, fun _ => none⟩, fun _ => none) := by
  intro k pub
  refine ⟨rfl, ⟨rfl, rfl, fun i => ?_, fun i run x => ?_, fun i run y => ?_, ?_, ?_, List.nil_sublist _⟩,
    ⟨fun _ => rfl, fun _ => rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, ?_, ⟨fun i _ => ?_, ?_, fun i _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
    fun i _ id => .none⟩, ⟨fun _ => by simp, by simp⟩, ?_⟩
  · simp [Log.Corrupt]
  · simp [Log.Started]
  · simp [Log.Noted]
  · simp [joins, List.filterMap_map, comp_def]
  · simp [answers, List.filterMap_map, comp_def]
  · funext z; cases z <;> rfl
  · simp
  · constructor <;> simp
  · simp only [KeySt.pair, min_comm, max_comm]; rfl
  · simp
  · simp [Left.Bad]

theorem law_world (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) :
    (world Γ).env.law p True = mean (lawWith (envHost Γ) p fun _ => none) fun r => ind r.1 := by
  have e : (world Γ).env = Env.random laws := congrArg Env.random (funext fun x => by cases x <;> rfl)
  have law : (Env.random (laws (Γ := Γ))).law p = (lawWith (envHost Γ) p fun _ => none).map Prod.fst := PMF.pure_bind ..
  refine (congrArg (fun E : Env (Bytes ⊕ Ora Γ) (Hashes Γ) => E.law p True) e).trans ?_
  rw [law, ← mean_ind_true, mean_map]
theorem simulated_of (h₁ : OnOracles) (h₂ : OnJoin) (h₃ : OnList) (h₄ : OnPool) (h₅ : OnCommit) (h₆ : OnScore) (h₇ : OnProve)
    (h₈ : OnAnswer) : Simulated := by
  intro Γ C n Qr A _ row few cnt
  have all (k) (x : Move (scheme₂ Γ)) : Follows C n.Qa n.Qs Qr k x := by
    rcases x with x | ⟨i, run, x | x⟩ | i | ⟨c, x⟩
    · exact h₁ _ _ _ _ _ _ _ row few rfl
    · exact h₁ _ _ _ _ _ _ _ row few rfl
    · cases x
      exacts [h₂ _ _ _ _ _ _ _ row few rfl, h₃ _ _ _ _ _ _ _ row few rfl, h₄ _ _ _ _ _ _ _ row few rfl, h₄ _ _ _ _ _ _ _ row few rfl,
        h₄ _ _ _ _ _ _ _ row few rfl, h₄ _ _ _ _ _ _ _ row few rfl, h₄ _ _ _ _ _ _ _ row few rfl, h₅ _ _ _ _ _ _ _ row few rfl,
        h₅ _ _ _ _ _ _ _ row few rfl, h₆ _ _ _ _ _ _ _ row few rfl, h₇ _ _ _ _ _ _ _ row few rfl, h₈ _ _ _ _ _ _ _ row few rfl]
    · exact h₁ _ _ _ _ _ _ _ row few rfl
    · exact h₁ _ _ _ _ _ _ _ row few rfl
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine le_of_le_of_eq ?_ (law_world _).symm
  rw [mean_run]
  simp only [caller, aside, mean_lawWith_map, mean_lawWith_serve, under_keeps_top, lawWith_seq, lawWith_sample, mean_bind, mean_map,
    Model.game, Model.play, bind_assoc, pure_bind, realize]
  rw [mean_comm]
  refine mean_mono _ fun a _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun d _ => mean_mono _ fun K _ => ?_
  simp only [playing, lawWith_seq, lawWith_each_fixed fun i => lawWith_each_fixed fun l => top_key C n.Qa Qr i l _, PMF.pure_bind,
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
  have key := coupled_run (left_stays C n.Qa n.Qs Qr _) (all _)
    (A (((a, image a.2 d.secret), d.estimate ∅), fun i =>
      (if i ∈ C then some (dealt (a, image a.2 d.secret) d K i) else none).map (·, fun _ => none))) (start_rel C a d K)
  simp only [Coupled, one_mul, add_zero] at key
  refine key _ _ (fun _ => mean_le _ fun _ _ => ind_le_one _) ?_
  rintro ⟨f, s⟩ ⟨f', t⟩ (bad | ⟨rfl, rel⟩)
  · exact (mean_le _ fun r hr => (ind_neg fun h => h.2 (lawWith_inv (top_stays C n.Qa Qr) _ bad r hr)).le).trans zero_le
  · exact (mean_mono _ fun r _ => ind_mono fun h => h.1).trans (verdict_follows C n.Qa n.Qs Qr _ f rel _)

end Glaze.Game.Hybrid
