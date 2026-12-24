import Moulin.JCoinsDef
import Moulin.JCoinsA
import Lang.CostBudget
/-! From the game on the code to the game over the oracle on Pt. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Classical
attribute [local irreducible] envLaw Orc.goodPads

namespace Blk
/-- The own points of a party without keys are fresh. -/
def Free (W : Num → Com) (w : World Lang.Store) (τ : Table Pt Big) : Prop :=
  ∀ p, Honest W p → w.ek p = none → look τ (.key (party p)) = none ∧ look τ (.hedge (party p)) = none
theorem coins_le {code : Entry → Lang.Proc} {W : Num → Com} (hW : ∀ d, (W d).Fit) (E : Env) (pad : Orc.Pad) {β : Type}
    (A : Prog (Cmd XQ) Threshold.Ans β) (fin : β × World Lang.Store → Orc Bool) (w : World Lang.Store) (τ τ' : Table Pt Big)
    (h : ∀ z, ¬ Own z → look τ z = look τ' z) (hf : Free W w τ') :
    (((A.via (fun w q => onto (askE E pad) (step (codeMachine code) W w q)) w).bind fun r => onto (askE E pad) (fin r)).run
        (lazy (univ Big)) τ).E (fun r => ind r.1) ≤
      (((A.via (stepP code W E pad) w).bind fun r => onto (askE E pad) (fin r)).run (lazy (univ Big)) τ').E fun r => ind r.1 := by
  induction A generalizing w τ τ' with
  | ret a =>
    exact run_pub _ (asks_onto _ (asks_askE E pad) _) (LazyTools.rets_true _) τ τ' h _ _ fun _ _ _ _ _ _ => Rat.le_refl
  | coin d k ih => simp only [via, Prog.bind, run, E_bind]; exact E_mono _ fun b => ih b w τ τ' h hf
  | ask q k ih =>
    simp only [via, Orc.bind_bind]
    rw [E_run_bind, E_run_bind]
    by_cases c : ∃ p, q = .make p ∧ Honest W p ∧ w.ek p = none
    case neg =>
      have e : stepP code W E pad w q = onto (askE E pad) (step (codeMachine code) W w q) := by
        cases q with
        | make p => simp only [stepP, step, if_neg fun h => c ⟨p, rfl, h⟩, onto]
        | _ => rfl
      rw [e]
      exact run_pub _ (asks_onto _ (asks_askE E pad) _) (rets_onto _ (step_keeps _ W w q)) τ τ' h _ _ fun a t t' pa h1 h2 =>
        ih a.1 a.2 t t' h1 fun p hp hn => by rw [h2 (.key _) trivial, h2 (.hedge _) trivial]; exact hf p hp (pa p hn)
    case pos =>
        obtain ⟨p, rfl, c⟩ := c
        obtain ⟨f1, f2⟩ := hf p c.1 c.2
        simp only [stepP, step, if_pos c, onto, run, E_bind, iid, E_map, E_pure, onto_map]
        rw [E_lazy_none f1, ← E_y]
        refine E_mono _ fun x => ?_
        rw [E_lazy_none (by simp only [look, reduceCtorEq, if_false]; exact f2), ← E_y]
        refine E_mono _ fun y => ?_
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine run_pub (p := fun r => ∃ e, r.2.ek = E2E.upd w.ek p (some e)) _ (LazyTools.asks_map (asks_onto _ (asks_askE E pad) _) _)
          (LazyTools.rets_map _ fun _ => ⟨_, rfl⟩) _ _ (fun z hz => ?_) _ _ fun a t t' ⟨e, pa⟩ h1 h2 => ih a.1 a.2 t t' h1 fun p' hp hn => ?_
        · simp only [look]
          rw [if_neg fun (c : Pt.hedge _ = z) => hz (c ▸ trivial), if_neg fun (c : Pt.key _ = z) => hz (c ▸ trivial)]
          exact h z hz
        · rw [pa] at hn
          have ne : p' ≠ p := fun c => by simp [E2E.upd, c] at hn
          have np : party p ≠ party p' := fun z => ne (party_inj hW c.1 hp z).symm
          have := hf p' hp (by simpa only [E2E.upd, if_neg ne] using hn)
          rw [h2 (.key _) trivial, h2 (.hedge _) trivial]
          simpa only [look, reduceCtorEq, if_false, Pt.key.injEq, Pt.hedge.injEq, np] using this
end Blk
theorem to_pt (code : Entry → Lang.Proc) (W : Num → Com) (hW : ∀ d, (W d).Fit) (C : Nat)
    (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (A : Adv XQ) (q n : Nat) (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isCall n) :
    succ (codeMachine code) W Fips.verify A ≤ (1 + 1 / 2 ^ 125) ^ (q + C * n + 2 ^ 10) *
      (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameP code W E pad A) ind) + 1 / 2 ^ 279 + ((q + C * n + 31 : Nat) : Rat) / 2 ^ 400 := by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) C := fun e s x =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1
  refine Rat.le_trans (Blk.strict_le _ W C hK A q n hq hn) (Rat.add_le_add_right.2 ?_)
  have hT : Budget (fun _ => 1) ((A.via (step (codeMachine code) W) (start _)).bind fun r => won (codeMachine code) W r.2 Orc.strict r.1)
      (q + C * n + 2 ^ 10) := by
    refine (Budget.via (Blk.step_budget _ W C hK) (hq.add (hn.scale C)) _).bind fun r => ?_
    unfold won
    split
    · trivial
    · split
      · exact Orc.budget_map (Orc.budget_map ((Orc.verify_budget ..).mono (by decide)) _) _
      · trivial
  have e1 := Orc.env_le id (fun _ _ h => h)
    ((A.via (step (codeMachine code) W) (start _)).bind fun r => won (codeMachine code) W r.2 Orc.strict r.1) ind (test_ind id)
  unfold succ Dist.Pr
  rw [show (fun a b : XQ => propDecidable (a = b)) = fun a b => instDecidableEqProd a b from
    funext fun _ => funext fun _ => Subsingleton.elim _ _]
  refine Rat.le_trans e1 (Rat.add_le_add_right.2 ?_)
  rw [← E_mul_left]
  refine E_mono _ fun E => ?_
  rw [← E_mul_left]
  refine E_mono _ fun pad => Rat.le_trans (blocks_le _ _ (Orc.budget_tr (fun _ _ _ => Nat.le_refl 1) hT) ind ind_nonneg) ?_
  refine Rat.mul_le_mul_of_nonneg_left ?_ (Rat.pow_nonneg (by decide +kernel))
  rw [Blk.onto_tr, Blk.onto_bind, Blk.onto_via]
  unfold runP gameP
  exact Blk.coins_le hW E pad A (fun r => won (codeMachine code) W r.2 Orc.strict r.1) _ [] [] (fun _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩
end Threshold.Moulin
