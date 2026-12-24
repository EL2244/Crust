import Moulin.TDef
import Moulin.JCoins
/-! The game with a clock, over the oracle on Pt. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Classical
attribute [local irreducible] envLaw Orc.goodPads

/-- A step st under the clock. -/
noncomputable def ticking {Q σ X A : Type} (C : Clock) (st : World σ → Cmd Q → Prog X A (Threshold.Ans × World σ)) (s : World σ × Time) (c : Timed Q) :
    Prog X A (Threshold.Ans × World σ × Time) :=
  match inner C s.1 s.2 c with
  | none => .ret (.seen [], s.1, later C s.1 s.2 s.1.procs.length c)
  | some q => (st s.1 q).map fun r => (r.1, r.2, later C s.1 s.2 r.2.procs.length c)
theorem stepT_eq {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (C : Clock) : stepT m W C = ticking C (step m W) := by
  funext s c
  cases c with
  | tick d => rfl
  | base c =>
    cases c with
    | call h e inp msg =>
      simp only [stepT, ticking, inner, later]
      cases s.1.procs[h]? <;> cases s.2.procs[h]? <;> try rfl
      dsimp only
      split <;> rfl
    | _ => rfl
theorem inner_cost {Q σ : Type} {C : Clock} {w : World σ} {t : Time} {c : Timed Q} {q : Cmd Q} (e : inner C w t c = some q) :
    c.cost Cmd.isXof = q.isXof ∧ c.cost Cmd.isCall = q.isCall ∧ c.cost Cmd.isMake = q.isMake ∧ c.cost Cmd.isKeyRun = q.isKeyRun ∧
      c.cost Cmd.isKeygen = q.isKeygen := by
  cases c with
  | tick d => cases e
  | base c =>
    cases c with
    | call h en inp msg =>
      simp only [inner] at e
      split at e
      · split at e <;> cases e
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · cases e
    | start p en => cases e; cases en <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | _ => cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem ticking_budget {Q σ X A : Type} {C : Clock} {st : World σ → Cmd Q → Prog X A (Threshold.Ans × World σ)} {f : X → Nat} {a b : Nat}
    (h : ∀ w q, Budget f (st w q) (a * q.isXof + b * q.isCall)) (s) (c : Timed Q) :
    Budget f (ticking C st s c) (a * c.cost Cmd.isXof + b * c.cost Cmd.isCall) := by
  unfold ticking
  split
  · trivial
  · next q e => rw [(inner_cost e).1, (inner_cost e).2.1]; exact Orc.budget_map (h ..) _
noncomputable def gameT (code : Entry → Lang.Proc) (W : Num → Com) (C : Clock) (E : Env) (pad : Orc.Pad) (A : Prog (Timed XQ) Threshold.Ans Forgery) :
    Prog Pt Big Bool :=
  (A.via (ticking C (stepP code W E pad)) (start _, {})).bind fun r => onto (askE E pad) (wonT (codeMachine code) W C Orc.strict r.1 r.2)

namespace Blk
theorem coins_step {code : Entry → Lang.Proc} {W : Num → Com} (hW : ∀ d, (W d).Fit) (E : Env) (pad : Orc.Pad) (q : Cmd XQ) (w : World Lang.Store)
    (τ τ' : Table Pt Big) (h : ∀ z, ¬ Own z → look τ z = look τ' z) (hf : Free W w τ') (F F' : (Threshold.Ans × World Lang.Store) × Table Pt Big → Rat)
    (ih : ∀ a t t', (∀ z, ¬ Own z → look t z = look t' z) → Free W a.2 t' → F (a, t) ≤ F' (a, t')) :
    ((onto (askE E pad) (step (codeMachine code) W w q)).run (lazy (univ Big)) τ).E F ≤ ((stepP code W E pad w q).run (lazy (univ Big)) τ').E F' := by
  by_cases c : ∃ p, q = .make p ∧ Honest W p ∧ w.ek p = none
  case neg =>
    have e : stepP code W E pad w q = onto (askE E pad) (step (codeMachine code) W w q) := by
      cases q with
      | make p => simp only [stepP, step, if_neg fun h => c ⟨p, rfl, h⟩, onto]
      | _ => rfl
    rw [e]
    exact run_pub _ (asks_onto _ (asks_askE E pad) _) (rets_onto _ (step_keeps _ W w q)) τ τ' h _ _ fun a t t' pa h1 h2 =>
      ih a t t' h1 fun p hp hn => by rw [h2 (.key _) trivial, h2 (.hedge _) trivial]; exact hf p hp (pa p hn)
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
      (LazyTools.rets_map _ fun _ => ⟨_, rfl⟩) _ _ (fun z hz => ?_) _ _ fun a t t' ⟨e, pa⟩ h1 h2 => ih a t t' h1 fun p' hp hn => ?_
    · simp only [look]
      rw [if_neg fun (c : Pt.hedge _ = z) => hz (c ▸ trivial), if_neg fun (c : Pt.key _ = z) => hz (c ▸ trivial)]
      exact h z hz
    · rw [pa] at hn
      have ne : p' ≠ p := fun c => by simp [E2E.upd, c] at hn
      have np : party p ≠ party p' := fun z => ne (party_inj hW c.1 hp z).symm
      have := hf p' hp (by simpa only [E2E.upd, if_neg ne] using hn)
      rw [h2 (.key _) trivial, h2 (.hedge _) trivial]
      simpa only [look, reduceCtorEq, if_false, Pt.key.injEq, Pt.hedge.injEq, np] using this
theorem coins_time {code : Entry → Lang.Proc} {W : Num → Com} (hW : ∀ d, (W d).Fit) (C : Clock) (E : Env) (pad : Orc.Pad) {β : Type}
    (A : Prog (Timed XQ) Threshold.Ans β) (fin : β × World Lang.Store × Time → Orc Bool) (w : World Lang.Store) (T : Time)
    (τ τ' : Table Pt Big) (h : ∀ z, ¬ Own z → look τ z = look τ' z) (hf : Free W w τ') :
    (((A.via (ticking C fun w q => onto (askE E pad) (step (codeMachine code) W w q)) (w, T)).bind fun r => onto (askE E pad) (fin r)).run
        (lazy (univ Big)) τ).E (fun r => ind r.1) ≤
      (((A.via (ticking C (stepP code W E pad)) (w, T)).bind fun r => onto (askE E pad) (fin r)).run (lazy (univ Big)) τ').E fun r => ind r.1 := by
  induction A generalizing w T τ τ' with
  | ret a =>
    exact run_pub _ (asks_onto _ (asks_askE E pad) _) (LazyTools.rets_true _) τ τ' h _ _ fun _ _ _ _ _ _ => Rat.le_refl
  | coin d k ih => simp only [via, Prog.bind, run, E_bind]; exact E_mono _ fun b => ih b w T τ τ' h hf
  | ask c k ih =>
    simp only [via, ticking]
    cases inner C w T c with
    | none => exact ih _ w _ τ τ' h hf
    | some q =>
      simp only [Orc.bind_bind, Orc.map_bind']
      rw [E_run_bind, E_run_bind]
      exact coins_step hW E pad q w τ τ' h hf _ _ fun a t t' h1 h2 => ih a.1 a.2 _ t t' h1 h2
theorem onto_ticking {Q A Q' A' σ : Type} (f : Q → Prog Q' A' A) (C : Clock) (st : World σ → Cmd XQ → Prog Q A (Threshold.Ans × World σ)) :
    (fun s c => onto f (ticking C st s c)) = ticking C fun w q => onto f (st w q) := by
  funext s c
  unfold ticking
  split
  · rfl
  · exact onto_map ..
end Blk

theorem to_time (code : Entry → Lang.Proc) (W : Num → Com) (hW : ∀ d, (W d).Fit) (C : Clock) (N : Nat)
    (hC : ∀ e, ∃ n, n ≤ N ∧ (code e).cost = some n) (A : Prog (Timed XQ) Threshold.Ans Forgery) (q n : Nat) (hq : A.Budget (·.cost Cmd.isXof) q)
    (hn : A.Budget (·.cost Cmd.isCall) n) :
    (((A.via (stepT (codeMachine code) W C) (start _, {})).bind fun s => wonT (codeMachine code) W C Fips.verify s.1 s.2).run
      (lazy (MM.univ Y)) []).Pr (·.1) ≤ (1 + 1 / 2 ^ 125) ^ (q + N * n + 2 ^ 10) *
      (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gameT code W C E pad A) ind) + 1 / 2 ^ 279 + ((q + N * n + 17 : Nat) : Rat) / 2 ^ 400 := by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) N := fun e s x =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1
  rw [stepT_eq]
  have hA : Budget (fun _ => 1) (A.via (ticking C (step (codeMachine code) W)) (start _, {})) (q + N * n) :=
    (Budget.via (ticking_budget (a := 1) fun w c => (Blk.step_budget _ W N hK w c).mono (by omega)) ((hq.scale 1).add (hn.scale N)) _).mono (by omega)
  generalize hB : A.via (ticking C (step (codeMachine code) W)) (start _, {}) = B at hA
  have s1 : ((B.bind fun s => wonT (codeMachine code) W C Fips.verify s.1 s.2).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      ((B.bind fun s => wonT (codeMachine code) W C Orc.strict s.1 s.2).run (lazy (MM.univ Y)) []).Pr (·.1) +
        ((q + N * n + 17 : Nat) : Rat) / 2 ^ 400 := by
    let sel : Forgery × World Lang.Store × Time → Option (Bytes × Bytes × Bytes) := fun r =>
      if r.2.1.flag then none else if (Calm W C r.2.2 ∨ ¬ r.2.1.NoGood W) ∧ r.2.1.Born (codeMachine code) r.1.1.nat ∧ ¬ r.2.1.Signed W r.1.1.nat r.1.2.1.nat then
        some (r.1.1.nat, r.1.2.1.nat, r.1.2.2.nat) else none
    have b := Orc.none_le (B.map sel) (q + N * n) (Orc.budget_map hA _)
    refine Rat.le_trans ?_ (Rat.add_le_add_left.2 b)
    unfold Dist.Pr
    rw [Orc.map_bind', E_run_bind, E_run_bind, E_run_bind, ← E_add]
    refine E_mono _ fun r => ?_
    simp only [wonT, sel]
    split
    · simp [run]
    · split
      · simp only [Orc.strict, E_run_map]
        rw [← E_add]
        refine E_mono _ fun v => ?_
        rcases v.1 with _ | _ | _ <;> decide +kernel
      · simp [run]
  refine Rat.le_trans s1 (Rat.add_le_add_right.2 ?_)
  have hT : Budget (fun _ => 1) (B.bind fun r => wonT (codeMachine code) W C Orc.strict r.1 r.2) (q + N * n + 2 ^ 10) := by
    refine hA.bind fun r => ?_
    unfold wonT
    split
    · trivial
    · split
      · exact Orc.budget_map (Orc.budget_map ((Orc.verify_budget ..).mono (by decide)) _) _
      · trivial
  have e1 := Orc.env_le id (fun _ _ h => h) (B.bind fun r => wonT (codeMachine code) W C Orc.strict r.1 r.2) ind (test_ind id)
  unfold Dist.Pr
  refine Rat.le_trans e1 (Rat.add_le_add_right.2 ?_)
  rw [← E_mul_left]
  refine E_mono _ fun E => ?_
  rw [← E_mul_left]
  refine E_mono _ fun pad => Rat.le_trans (blocks_le _ _ (Orc.budget_tr (fun _ _ _ => Nat.le_refl 1) hT) ind ind_nonneg) ?_
  refine Rat.mul_le_mul_of_nonneg_left ?_ (Rat.pow_nonneg (by decide +kernel))
  rw [Blk.onto_tr, Blk.onto_bind, ← hB, Blk.onto_via, Blk.onto_ticking]
  unfold runP gameT
  exact Blk.coins_time hW C E pad A (fun r => wonT (codeMachine code) W C Orc.strict r.1 r.2) _ _ [] [] (fun _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩
end Threshold.Moulin
