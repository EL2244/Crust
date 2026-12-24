import Moulin.JBlocks
import Moulin.JRedDef
import Oracle.RunOut
import Oracle.GenBase
/-! Programs over other points; the strict verifier; points that only a set-up asks. -/
namespace Threshold.Moulin.Blk
open Skel Skel.Prog Skel.Dist E2E E2E.RO MM Classical
open Threshold.Orc (budget_map map_bind' none_le strict)

section
variable {Q A Q' A' C B τ α β : Type} (f : Q → Prog Q' A' A)
theorem onto_bind (T : Prog Q A α) (g : α → Prog Q A β) : onto f (T.bind g) = (onto f T).bind fun a => onto f (g a) := by
  induction T with
  | ret a => rfl
  | ask q k ih => simp only [Prog.bind, onto, Orc.bind_bind]; exact congrArg _ (funext ih)
  | coin d k ih => exact congrArg _ (funext ih)
theorem onto_map (T : Prog Q A α) (g : α → β) : onto f (T.map g) = (onto f T).map g := onto_bind ..
theorem onto_via (impl : τ → C → Prog Q A (B × τ)) (T : Prog C B α) (t : τ) :
    onto f (T.via impl t) = T.via (fun t c => onto f (impl t c)) t := by
  induction T generalizing t with
  | ret a => rfl
  | ask q k ih => simp only [via, onto_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
  | coin d k ih => exact congrArg _ (funext fun b => ih b t)
theorem rets_onto {p : α → Prop} {T : Prog Q A α} (h : LazyTools.Rets p T) : LazyTools.Rets p (onto f T) := by
  induction T with
  | ret a => exact h
  | ask q k ih => exact LazyTools.rets_bind _ fun a => ih a (h a)
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem asks_onto {p : Q' → Prop} (h : ∀ q, Asks p (f q)) (T : Prog Q A α) : Asks p (onto f T) := by
  induction T with
  | ret a => trivial
  | ask q k ih => exact LazyTools.asks_bind (h q) ih
  | coin d k ih => exact ih
end
theorem onto_tr {α : Type} (E : Env) (pad : Orc.Pad) (T : Orc α) : onto askP (Orc.tr (Orc.answer id E pad) T) = onto (askE E pad) T := by
  induction T with
  | ret a => rfl
  | coin d k ih => exact congrArg _ (funext ih)
  | ask p k ih =>
    cases e : Orc.answer id E pad p with
    | inl y => rw [Orc.tr_inl e, ih]; simp only [onto, askE, e, Sum.elim_inl, Prog.bind]
    | inr z => rw [Orc.tr_inr e]; simp only [onto, askE, e, Sum.elim_inr, ih]

theorem step_budget {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (K : Nat)
    (hK : ∀ e s x, Budget (fun _ => 1) (m.exec e s x) K) (w : World σ) (q : Cmd Q) :
    Budget (fun _ => 1) (step m W w q) (q.isXof + K * q.isCall) := by
  have k : ∀ e s x, Budget (fun _ => 1) (m.exec e s x) (0 + K * 1) := fun e s x => (hK e s x).mono (by omega)
  cases q with
  | xof p => exact ⟨Nat.le_add_right .., fun _ => trivial⟩
  | make p => simp only [step]; split; exact fun ys _ => budget_map (k ..) _; trivial
  | claim p ek => trivial
  | copy h kg => trivial
  | hear p inp => simp only [step]; split; exact budget_map (k ..) _; trivial
  | start p e other a b inp coins =>
    simp only [step]
    split
    · split; exact budget_map (k ..) _; trivial
    · trivial
  | call h e inp msg =>
    simp only [step]
    split
    · split; exact budget_map (k ..) _; trivial
    · trivial
theorem strict_le {σ : Type} (m : Machine XQ σ) (W : Num → Com) (K : Nat) (hK : ∀ e s x, Budget (fun _ => 1) (m.exec e s x) K)
    (A : Adv XQ) (q n : Nat) (hq : Budget Cmd.isXof A q) (hn : Budget Cmd.isCall A n) :
    succ m W Fips.verify A ≤ succ m W Orc.strict A + ((q + K * n + 57 : Nat) : Rat) / 2 ^ 528 := by
  let sel : Forgery × World σ → Option (Bytes × Bytes × Bytes) := fun r =>
    if r.2.flag then none else if ¬ r.2.NoGood W ∧ r.2.Born m r.1.1.nat ∧ ¬ r.2.Signed W r.1.1.nat r.1.2.1.nat then
      some (r.1.1.nat, r.1.2.1.nat, r.1.2.2.nat) else none
  have b := @none_le (fun a b => propDecidable (a = b)) ((A.via (step m W) (start σ)).map sel) (q + K * n)
    (budget_map (Budget.via (step_budget m W K hK) (hq.add (hn.scale K)) _) _)
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 b)
  unfold succ Dist.Pr
  rw [map_bind', E_run_bind, E_run_bind, E_run_bind, ← E_add]
  refine E_mono _ fun r => ?_
  simp only [won, sel]
  split
  · simp [run]
  · split
    · simp only [strict, E_run_map]
      rw [← E_add]
      refine E_mono _ fun v => ?_
      rcases v.1 with _ | _ | _ <;> decide +kernel
    · simp [run]

def Own : Pt → Prop
  | .hedge _ | .key _ => True
  | _ => False
theorem asks_askE (E : Env) (pad : Orc.Pad) (p : XQ) : Asks (fun z => ¬ Own z) (askE E pad p) := by
  unfold askE
  cases Orc.answer id E pad p with
  | inl y => trivial
  | inr z =>
    refine ⟨?_, fun _ => trivial⟩
    unfold route
    split
    · exact id
    · split <;> exact id
/-- A program that asks no own point runs alike from tables that differ in own points only. -/
theorem run_pub {α : Type} {p : α → Prop} {u : List Big} (T : Prog Pt Big α) (hA : Asks (fun z => ¬ Own z) T) (hp : LazyTools.Rets p T)
    (τ τ' : Table Pt Big) (h : ∀ z, ¬ Own z → look τ z = look τ' z) (f f' : α × Table Pt Big → Rat)
    (hf : ∀ a t t', p a → (∀ z, ¬ Own z → look t z = look t' z) → (∀ z, Own z → look t' z = look τ' z) → f (a, t) ≤ f' (a, t')) :
    (T.run (lazy u) τ).E f ≤ (T.run (lazy u) τ').E f' := by
  induction T generalizing τ τ' with
  | ret a => simp only [run, E_pure]; exact hf a τ τ' hp h fun _ _ => rfl
  | coin d k ih => simp only [run, E_bind]; exact E_mono_supp fun b hb => ih b (hA b) (hp b hb) τ τ' h hf
  | ask x k ih =>
    simp only [run, E_bind]
    cases e : look τ' x with
    | some y => rw [E_lazy_some ((h x hA.1).trans e), E_lazy_some e]; exact ih y (hA.2 y) (hp y) τ τ' h hf
    | none =>
      rw [E_lazy_none ((h x hA.1).trans e), E_lazy_none e]
      refine E_mono _ fun y => ih y (hA.2 y) (hp y) _ _ (fun z hz => by simp only [look, h z hz]) fun a t t' pa h1 h2 =>
        hf a t t' pa h1 fun z hz => ?_
      rw [h2 z hz]
      exact if_neg fun (c : x = z) => hA.1 (c ▸ hz)
theorem party_inj {W : Num → Com} (hW : ∀ d, (W d).Fit) {p p' : Id} (h : Honest W p) (h' : Honest W p') (e : party p = party p') : p = p' := by
  have a := (hW p.1).2.2.2.1; have b := (hW p'.1).2.2.2.1
  have c := congrArg (·.2.val) e
  have l := h.1; have l' := h'.1
  simp only [party, Fin.val_ofNat] at c
  exact Prod.ext (Fin.ext (congrArg (·.1) e)) (by omega)
/-- No command takes a key away. -/
theorem step_keeps {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (q : Cmd Q) :
    LazyTools.Rets (fun r => ∀ p, r.2.ek p = none → w.ek p = none) (step m W w q) := by
  have k : ∀ (p p' : Id) (e : Bytes), E2E.upd w.ek p (some e) p' = none → w.ek p' = none := fun p p' e h => by
    unfold E2E.upd at h
    split at h
    · cases h
    · exact h
  cases q with
  | xof p => exact fun _ _ h => h
  | make p => simp only [step]; split; exact fun ys _ => LazyTools.rets_map _ fun _ p' => k p p' _; exact fun _ h => h
  | claim p ek => simp only [step, LazyTools.Rets]; split; exact fun p' => k p p' _; exact fun _ h => h
  | copy h kg => exact fun _ h => h
  | hear p inp => simp only [step]; split; exact LazyTools.rets_map _ fun _ _ h => h; exact fun _ h => h
  | start p e other a b inp coins =>
    simp only [step]
    split
    · split; exact LazyTools.rets_map _ fun _ _ h => h; exact fun _ h => h
    · exact fun _ h => h
  | call h e inp msg =>
    simp only [step]
    split
    · split; exact LazyTools.rets_map _ fun _ _ h => h; exact fun _ h => h
    · exact fun _ h => h
end Threshold.Moulin.Blk
