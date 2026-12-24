import Moulin.UDef
import Moulin.JCoins
/-! The game with the record, over the oracle on Pt. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Classical Blk
attribute [local irreducible] envLaw Orc.goodPads

theorem coins_note {code : Entry → Lang.Proc} {W : Num → Com} (hW : ∀ d, (W d).Fit) (E : Env) (pad : Orc.Pad) {β : Type}
    (A : Prog (Cmd XQ) Threshold.Ans β) (fin : β × World Lang.Store × List (Past Lang.Store) → Orc Bool) (w : World Lang.Store)
    (l : List (Past Lang.Store)) (τ τ' : Table Pt Big) (h : ∀ z, ¬ Own z → look τ z = look τ' z) (hf : Free W w τ') :
    (((A.via (withNote fun w q => onto (askE E pad) (step (codeMachine code) W w q)) (w, l)).bind fun r => onto (askE E pad) (fin r)).run
        (lazy (univ Big)) τ).E (fun r => ind r.1) ≤
      (((A.via (withNote (stepP code W E pad)) (w, l)).bind fun r => onto (askE E pad) (fin r)).run (lazy (univ Big)) τ').E fun r => ind r.1 := by
  induction A generalizing w l τ τ' with
  | ret a =>
    exact run_pub _ (asks_onto _ (asks_askE E pad) _) (LazyTools.rets_true _) τ τ' h _ _ fun _ _ _ _ _ _ => Rat.le_refl
  | coin d k ih => simp only [via, Prog.bind, run, E_bind]; exact E_mono _ fun b => ih b w l τ τ' h hf
  | ask q k ih =>
    simp only [via, withNote, Orc.bind_bind, Orc.map_bind']
    rw [E_run_bind, E_run_bind]
    by_cases c : ∃ p, q = .make p ∧ Honest W p ∧ w.ek p = none
    case neg =>
      have e : stepP code W E pad w q = onto (askE E pad) (step (codeMachine code) W w q) := by
        cases q with
        | make p => simp only [stepP, step, if_neg fun h => c ⟨p, rfl, h⟩, onto]
        | _ => rfl
      rw [e]
      exact run_pub _ (asks_onto _ (asks_askE E pad) _) (rets_onto _ (step_keeps _ W w q)) τ τ' h _ _ fun a t t' pa h1 h2 =>
        ih a.1 a.2 _ t t' h1 fun p hp hn => by rw [h2 (.key _) trivial, h2 (.hedge _) trivial]; exact hf p hp (pa p hn)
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
          (LazyTools.rets_map _ fun _ => ⟨_, rfl⟩) _ _ (fun z hz => ?_) _ _ fun a t t' ⟨e, pa⟩ h1 h2 => ih a.1 a.2 _ t t' h1 fun p' hp hn => ?_
        · simp only [look]
          rw [if_neg fun (c : Pt.hedge _ = z) => hz (c ▸ trivial), if_neg fun (c : Pt.key _ = z) => hz (c ▸ trivial)]
          exact h z hz
        · rw [pa] at hn
          have ne : p' ≠ p := fun c => by simp [E2E.upd, c] at hn
          have np : party p ≠ party p' := fun z => ne (party_inj hW c.1 hp z).symm
          have := hf p' hp (by simpa only [E2E.upd, if_neg ne] using hn)
          rw [h2 (.key _) trivial, h2 (.hedge _) trivial]
          simpa only [look, reduceCtorEq, if_false, Pt.key.injEq, Pt.hedge.injEq, np] using this

theorem orderly_one {σ : Type} {l : List (Ev σ)} (h : orderly l) : (replies l).length = 1 := by
  have k : ∀ l : List (Ev σ), (replies l).length =
      (l.filterMap fun | .commit _ => some true | .reply .. => some false | _ => none).count false := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => cases x <;> simp [replies] at ih ⊢ <;> exact ih
  unfold orderly at h
  rw [k]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;> exact (congrArg (List.count false) h).trans rfl
/-- Without a fault, a command writes at most one stored share. -/
theorem step_files {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (q : Cmd Q) :
    LazyTools.Rets (fun r => r.2.flag = false → w.flag = false ∧ r.2.files.length ≤ w.files.length + q.isCall) (step m W w q) := by
  have z : ∀ n, w.flag = false → w.flag = false ∧ w.files.length ≤ w.files.length + n := fun _ h => ⟨h, Nat.le_add_right ..⟩
  have k : ∀ P c priv put, LazyTools.Rets (fun r => r.2.flag = false → w.flag = false ∧ r.2.files.length ≤ w.files.length + 1)
      (w.run m P c priv put) := fun P c priv put => LazyTools.rets_map _ fun l h => by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Classical.not_not] at h
    have a := orderly_one h.2
    have := List.length_filter_le (fun o : Bytes × Bytes => decide (o.2 ≠ [])) (replies l)
    exact ⟨h.1.1, by simp only [List.length_append, List.length_map]; omega⟩
  cases q with
  | xof p => exact fun _ => z _
  | make p =>
    simp only [step]; split
    · exact fun ys _ => LazyTools.rets_map _ fun _ h => z _ (by simp only [Bool.or_eq_false_iff] at h; exact h.1.1)
    · exact z _
  | claim p ek => simp only [step, LazyTools.Rets]; split <;> exact z _
  | copy h kg => exact z _
  | start p e other a b inp coins =>
    simp only [step]
    split
    · split; exact k ..; exact z _
    · exact z _
  | call h e inp msg =>
    simp only [step]
    split
    · split; exact k ..; exact z _
    · exact z _
theorem budget_rets {Q A α β : Type} {c : Q → Nat} {p : α → Prop} {T : Prog Q A α} {f : α → Prog Q A β} {n k : Nat} (h : Budget c T n)
    (hp : LazyTools.Rets p T) (hf : ∀ a, p a → Budget c (f a) k) : Budget c (T.bind f) (n + k) := by
  induction T generalizing n with
  | ret a => exact (hf a hp).mono (Nat.le_add_left ..)
  | ask q g ih => exact ⟨Nat.le_trans h.1 (Nat.le_add_right ..), fun a => (ih a (h.2 a) (hp a)).mono (by have := h.1; omega)⟩
  | coin d g ih => exact fun b hb => ih b (h b hb) (hp b hb)
theorem rets_bind {Q A α β : Type} {p : α → Prop} {p' : β → Prop} {T : Prog Q A α} {f : α → Prog Q A β} (h : LazyTools.Rets p T)
    (hf : ∀ a, p a → LazyTools.Rets p' (f a)) : LazyTools.Rets p' (T.bind f) := by
  induction T with
  | ret a => exact hf a h
  | ask q g ih => exact fun a => ih a (h a)
  | coin d g ih => exact fun b hb => ih b (h b hb)
theorem via_files {Q σ α : Type} (m : Machine Q σ) (W : Num → Com) (A : Prog (Cmd Q) Threshold.Ans α) : ∀ n k (s : World σ × List (Past σ)),
    Budget Cmd.isCall A n → (s.1.flag = false → s.1.files.length ≤ k) →
    LazyTools.Rets (fun r => r.2.1.flag = false → r.2.1.files.length ≤ k + n) (A.via (withNote (step m W)) s) := by
  induction A with
  | ret a => exact fun n k s _ h f => Nat.le_trans (h f) (Nat.le_add_right ..)
  | coin d g ih => exact fun n k s hb h b sb => ih b n k s (hb b sb) h
  | ask q g ih =>
    intro n k s hb h
    simp only [via, withNote, Orc.map_bind']
    refine rets_bind (step_files m W s.1 q) fun r hr => ?_
    have := ih r.1 (n - q.isCall) (k + q.isCall) (r.2, note s.1 q r ++ s.2) (hb.2 _) fun f => by have := hr f; have := h this.1; dsimp only; omega
    rwa [show k + q.isCall + (n - q.isCall) = k + n by have := hb.1; omega] at this

theorem to_note (code : Entry → Lang.Proc) (W : Num → Com) (hW : ∀ d, (W d).Fit) (C : Nat)
    (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) {α : Type} (A : Prog (Cmd XQ) Threshold.Ans α) (q n : Nat) (hq : A.Budget Cmd.isXof q)
    (hn : A.Budget Cmd.isCall n) :
    (((A.via (stepL (codeMachine code) W) (start _, [])).bind fun s => lost W (codeMachine code) s.2).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      (1 + 1 / 2 ^ 125) ^ (q + C * n + 480 * n) * (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameL code W E pad A) ind) + 1 / 2 ^ 279 := by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) C := fun e s x =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1
  rw [stepL_eq]
  have hT : Budget (fun _ => 1) ((A.via (withNote (step (codeMachine code) W)) (start _, [])).bind fun s => lost W (codeMachine code) s.2)
      (q + C * n + 480 * n) := by
    refine budget_rets (Budget.via (fun (s : World Lang.Store × List (Past Lang.Store)) c => Orc.budget_map (step_budget _ W C hK s.1 c) _) (hq.add (hn.scale C)) _)
      (via_files _ W A n 0 _ hn fun _ => Nat.le_refl _) fun r hr => ?_
    unfold lost
    split
    · trivial
    · next f =>
      have := hr (by simpa using f)
      exact Orc.budget_map ((Orc.budget_mapM (k := 480) (fun _ => Orc.budget_map (Orc.expandA_budget _) _) _).mono (by
        first | exact Nat.mul_le_mul_left _ (by omega) | (rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)))) _
  have e1 := Orc.env_le id (fun _ _ h => h)
    ((A.via (withNote (step (codeMachine code) W)) (start _, [])).bind fun s => lost W (codeMachine code) s.2) ind (test_ind id)
  unfold Dist.Pr
  refine Rat.le_trans e1 (Rat.add_le_add_right.2 ?_)
  rw [← E_mul_left]
  refine E_mono _ fun E => ?_
  rw [← E_mul_left]
  refine E_mono _ fun pad => Rat.le_trans (blocks_le _ _ (Orc.budget_tr (fun _ _ _ => Nat.le_refl 1) hT) ind ind_nonneg) ?_
  refine Rat.mul_le_mul_of_nonneg_left ?_ (Rat.pow_nonneg (by decide +kernel))
  rw [onto_tr, onto_bind, onto_via, show (fun t c => onto (askE E pad) (withNote (step (codeMachine code) W) t c)) =
    withNote fun w c => onto (askE E pad) (step (codeMachine code) W w c) from funext fun _ => funext fun _ => onto_map ..]
  unfold runP gameL
  exact coins_note hW E pad A (fun r => lost W (codeMachine code) r.2) _ _ [] [] (fun _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩
end Threshold.Moulin
