import Sylvanite.Spec.Math.Quantum.PrfPwExp
import Sylvanite.Proof.Math.Quantum.PrfPwCore
import Sylvanite.Proof.Math.Quantum.PrfInto
/-!
Lemmas for the witness game on one key as an experiment with calls for the symbols: its probability, its independence
from the symbols of that key, and its hash and symbol calls.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite

theorem Comp.subst_congr_cost {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ}
    {h h' : ∀ q, Comp Q' R' (R q)} (e : ∀ q, w q = 0 → h q = h' q) {c : Comp Q R α}
    (hc : c.Cost w 0) : c.subst h = c.subst h' := by
  generalize hn : 0 = n at hc
  induction hc with
  | pure => rfl
  | sample p k n _ ih => exact congrArg (Comp.sample p) (funext fun b => ih b hn)
  | query q k n _ ih =>
    simp only [Comp.subst, e q (by omega)]
    exact congrArg _ (funext fun r => ih r (by omega))

namespace Quantum.Into
open Sylvanite.Comp hiding pure
variable {Q Q' Y α : Type} {R : Q → Type} {R' : Q' → Type} {RY : Y → Type} (J : Into R R')
  [DecidableEq Q] [DecidableEq Q']

theorem exists_tab (L' : Log Q' R') :
    ∃ L : Log Q R, J.emb.Joined L' [] L ∧ ∀ e ∈ L, ∃ e' ∈ L', (J.img e.1).1 = e'.1 := by
  induction L' with
  | nil => exact ⟨[], J.emb.joined_nil, by simp⟩
  | cons e L' ih =>
    obtain ⟨L, h, m⟩ := ih
    obtain ⟨x, r⟩ := e
    by_cases hx : ∃ q, (J.img q).1 = x
    · obtain ⟨q, rfl⟩ := hx
      refine ⟨⟨q, (J.img q).2 r⟩ :: L, fun q' => ?_, ?_⟩
      · by_cases e : q' = q
        · subst e; simp [emb]
        · rw [Log.get_cons_ne e, h q']
          simp only [emb, Option.elim]
          rw [Log.get_cons_ne fun a => e (J.inj _ _ a)]
      · simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp, true_or, true_and]
        exact fun a ha => .inr (m a ha)
    · refine ⟨L, fun q => ?_, fun a ha => (m a ha).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩⟩
      rw [h q]
      simp only [emb, Option.elim]
      rw [Log.get_cons_ne fun a => hx ⟨q, a⟩]

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]

theorem pr_exp {M : Reg Q} (c : Exp R M Y RY) (g) {L' L} (h : J.emb.Joined L' [] L) :
    (J.exp c).pr g L' = c.pr g L := by
  have e : Sylvanite.out (unif R') (den ask ((J.exp c).with g)) L' =
      Sylvanite.out (unif R') ((den ask (c.with g)).subst J.up) L' :=
    out_congr_eval fun H => by rw [eval_up, eval_den, eval_den, evalAt_exp]
  rw [Exp.pr, e, Exp.pr, Sylvanite.out, run_subst]
  congr 1
  refine run_fst_eq (fun L₁ L => J.emb.Joined L₁ [] L) (fun q L₁ L h => ?_) _ h
  simpa [up] using (J.emb.step_emb h (q := q) rfl).map_left

end Quantum.Into

namespace Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u) (G : Syms S u) (n : Fin u)

variable {M : Reg (Q S QR)} {α : Type}

theorem witExp_congr {G' : Syms S u} (h : ∀ j ≠ n, G j = G' j) (B : Adv S u RR M α) (E) :
    witExp K G n B E = witExp K G' n B E := by
  have : @onKey S u QR RR G n = @onKey S u QR RR G' n := by
    funext i β c; unfold onKey; split_ifs with e; exacts [rfl, by rw [h i e]]
  have : symSrv (RR := RR) K G n = symSrv K G' n := by
    funext q s; rcases q with q | _ | _ | _ <;> simp only [symSrv, this]
  rw [witExp, this]; rfl

theorem eval_symSrv (g : S.SymQ → S.P.F) (H : ∀ q, R S RR q) (q s) :
    ((symSrv K G n q s).subst (ansY g)).eval H = (witSrv K (Function.update G n g) q s).eval H := by
  have e : ∀ {β} (c : SM S RR β), (c.subst (ansY g)).eval H = c.eval (joinH H g) := fun c =>
    eval_subst_of _ _ _ (by rintro (q | q) <;> rfl) c
  have sy : ∀ (g : S.SymQ → S.P.F) h μ γ, (S.symbol h μ γ).eval g = PMF.pure (symOf (fun a => g (h, a)) μ γ) := by
    intro g h μ γ; unfold symbol symOf; split_ifs <;> simp [PMF.pure_map]
  have l : ∀ {β} (c : Comp (Q S QR) (R S RR) β), (liftL c : SM S RR β).eval (joinH H g) = c.eval H :=
    fun c => eval_subst_of _ _ _ (fun _ => rfl) c
  have r : ∀ i {β} (c : S.Sym β), (onKey G n i c : SM S RR β).eval (joinH H g) =
      c.eval (Function.update G n g i) := fun i _ c => by
    unfold onKey; split_ifs with h
    · subst h; rw [Function.update_self]; exact eval_subst_of _ _ _ (fun _ => rfl) c
    · rw [Function.update_of_ne h]; exact eval_subst_of _ _ _ (fun _ => rfl) c
  rw [e]
  rcases q with q | ⟨i, t, ct, w⟩ | ⟨i, t, x⟩ | _
  · simp only [symSrv, witSrv, eval_map, l]
  · simp only [symSrv, witSrv, eval_bind, l]
    congr 1; funext a
    cases S.H.toH a with
    | none => rfl
    | some h =>
      dsimp only
      split_ifs
      all_goals first | rfl | skip
      all_goals
        cases s.1.lookup ((i, t), ct) with
        | some => rfl
        | none => simp only [eval_bind, eval_forFin_det _ fun j => sy _ h _ _, PMF.pure_bind,
            eval_map, *]; try rfl
  · simp only [symSrv, witSrv, eval_bind, l]
    congr 1; funext a
    cases S.H.toH a with
    | none => rfl
    | some h =>
      simp only [eval_bind, l, r, eval_ask, PMF.pure_bind]
      congr 1; funext b
      split_ifs
      · rfl
      · simp only [eval_map, l]
  · rfl

theorem cost_symSrv (a b : ℕ) (q s) : (symSrv (RR := RR) K G n q s).Cost (Sum.elim (fun _ => a) fun _ => b)
    (Sum.elim (fun _ => a) (fun q => PQ.wE q * (2 * a + (S.P.nMain + S.P.nChk) * b) +
      PQ.wV q * (3 * a + b)) q) := by
  have h : ∀ q, (liftL (askH q) : SM S RR _).Cost (Sum.elim (fun _ => a) fun _ => b) a := fun q =>
    (Cost.ask (w := fun _ => a) _).liftL
  have y : ∀ h μ γ, (S.symbol h μ γ).Cost (fun _ => b) b := fun h μ γ => by
    unfold symbol; split_ifs; exacts [.pure _ _, (Cost.ask _).map _]
  have o : ∀ i {β} {c : S.Sym β} {m}, c.Cost (fun _ => b) m →
      (onKey G n i c : SM S RR β).Cost (Sum.elim (fun _ => a) fun _ => b) m := fun i _ _ _ h => by
    unfold onKey; split_ifs; exacts [h.liftR, Cost.subst (fun _ => .pure _ _) h]
  rcases q with q | ⟨i, t, ct, w⟩ | ⟨i, t, x⟩ | _
  · exact ((Cost.ask (w := fun _ => a) _).liftL).map _
  · refine ((h _).bind (m := (S.P.nMain + S.P.nChk) * b + a) fun r => ?_).mono
      (by simp [PQ.wE, PQ.wV]; omega)
    split
    · dsimp only
      split_ifs
      all_goals first | exact .pure _ _ | skip
      all_goals
        split
        · exact .pure _ _
        refine (o _ (cost_forFin fun j => y _ _ _)).bind fun c => ?_
        first | exact .pure _ _ | exact (((h _).map _).bind (m := 0) fun _ => .pure _ _)
    · exact .pure _ _
  · refine ((h _).bind (m := a + (b + a)) fun r => ?_).mono (by simp [PQ.wE, PQ.wV]; omega)
    split
    · refine (h _).bind fun _ => (o _ (Cost.ask _)).bind fun _ => ?_
      split_ifs; exacts [.pure _ _, (h _).map _]
    · exact .pure _ _
  · exact .pure _ _

theorem cost_witExp {a b m} {B : Adv S u RR M α} (E) (h : B.Cost (weight a (Sum.elim (fun _ => a)
    fun q => PQ.wE q * (2 * a + (S.P.nMain + S.P.nChk) * b) + PQ.wV q * (3 * a + b))) m) :
    (witExp K G n B E).Cost (weight a (Sum.elim (fun _ => a) fun _ => b)) m := by
  refine (Cost.sim ?_ h _).map _
  rintro ((I | q) | q) s
  exacts [(Cost.ask _).map _, (Cost.ask _).map _, (cost_symSrv K G n a b q s).liftR]

variable [DecidableEq QR] [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]

theorem witExp_pr (B : Adv S u RR M α) (E g L) :
    (witExp K G n B E).pr g L = Pr (witLaw K (Function.update G n g) B L) (E ·.1) := by
  classical
  have e : (witExp K G n B E).with g = (fun o => decide (E o.1)) <$>
      B.sim (onCalls fun q s => (symSrv K G n q s).subst (ansY g)) ([], none) := by
    rw [Exp.with, witExp, subst_map, subst_sim]
    congr 2; funext x s
    rcases x with o | q
    · rfl
    · simp only [onCalls, liftR, subst_subst]; congr 1; funext y; cases y <;> rfl
  have e' := out_congr_eval (c := den ask (B.sim (onCalls fun q s => (symSrv K G n q s).subst (ansY g))
      ([], none))) (c' := den ask (witProg K (Function.update G n g) B)) (L := L) (L' := L) fun H => by
    rw [eval_den, eval_den, witProg, evalAt_onCalls, evalAt_onCalls]; simp only [eval_symSrv]
  rw [Exp.pr, e, Local.den_map, witLaw, ← e']
  simp only [Sylvanite.out, run_map, Privacy.Pr_map, decide_eq_true_eq]

variable {K G n} {B : Adv S u RR M α} {T qE qV : ℕ}

theorem witExp_hash (h : Bounded B T qE qV) (E) : (witExp K G n B E).Cost
    (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) (T + 2 * qE + 3 * qV) :=
  cost_witExp K G n E (((h.hash.add (h.eval.smul 2)).add (h.value.smul 3)).mono_weight (by
    rintro ((_ | _) | _ | (_ | _ | _)) <;> simp [weight, PQ.wE, PQ.wV]))

theorem witExp_sym (h : Bounded B T qE qV) (E) : (witExp K G n B E).Cost
    (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) ((S.P.nMain + S.P.nChk) * qE + qV) :=
  cost_witExp K G n E (((h.eval.smul _).add h.value).mono_weight (by
    rintro ((_ | _) | _ | (_ | _ | _)) <;> simp [weight, PQ.wE, PQ.wV]))

end Suite.QPrf
end Sylvanite
