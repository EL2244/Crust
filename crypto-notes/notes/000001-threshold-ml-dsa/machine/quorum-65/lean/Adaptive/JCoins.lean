import Adaptive.JBlind
/-! From the games on the code to the games over the oracle on Pt. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Classical
attribute [local irreducible] envLaw Orc.goodPads

variable {C τ α : Type} (G : Over C Lang.Store τ) (code : Entry → Lang.Proc) (W : Num → Com) (t : τ) (N : Nat) (A : AdvA C α) {q n : Nat}
theorem late_step_budget {σ X Z : Type} (G : Over C σ τ) {st : (Num → Com) → World σ → Cmd XQ → Prog X Z (Threshold.Ans × World σ)} {f : X → Nat} {a b : Nat}
    (h : ∀ W w q, Budget f (st W w q) (a * q.isXof + b * q.isCall)) (s) (c : Adaptive C) :
    Budget f (G.adaptive st s c) (a * G.cost Cmd.isXof 0 c + b * G.cost Cmd.isCall 1 c) := by
  cases c with
  | corrupt p => trivial
  | base c =>
    simp only [Over.adaptive, Over.step]
    split
    · refine Orc.budget_map ?_ _
      split
      · trivial
      · next q e =>
        obtain ⟨q', e1, -, e2, e3, -⟩ := G.alike _ _ _ _ e
        simp only [Over.cost, Adaptive.cost, e1, Option.map_some, Option.getD_some, e2, e3]
        exact Orc.budget_map (h ..) _
    · trivial
theorem late_budget (hC : ∀ e, ∃ n, n ≤ N ∧ (code e).cost = some n) (hq : A.Budget (G.cost Cmd.isXof 0) q) (hn : A.Budget (G.cost Cmd.isCall 1) n) (s) :
    Budget (fun _ => 1) (A.via (G.adaptive (step (codeMachine code))) s) (q + N * n) := by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) N := fun e s x =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1
  exact (Budget.via (late_step_budget G (a := 1) fun W w c => (Blk.step_budget _ W N hK w c).mono (by omega))
    ((hq.scale 1).add (hn.scale N)) _).mono (by omega)
theorem onto_late {σ X Z X' Z' : Type} (G : Over C σ τ) (f : X → Prog X' Z' Z) (st : (Num → Com) → World σ → Cmd XQ → Prog X Z (Threshold.Ans × World σ)) :
    (fun s c => onto f (G.adaptive st s c)) = G.adaptive fun W w q => onto f (st W w q) := by
  funext s c
  cases c with
  | corrupt p => rfl
  | base c =>
    simp only [Over.adaptive, Over.step]
    split
    · rw [Blk.onto_map]
      split
      · rfl
      · rw [Blk.onto_map]
    · rfl
theorem coins_late (E : Env) (pad : Orc.Pad) (fin : α × State Lang.Store τ → Orc Bool) (w : World Lang.Store) (hW : ∀ d, (W d).Fit)
    (a a' : Table Pt Big) (h : ∀ z, ¬ Blk.Own z → look a z = look a' z) (hf : Blk.Free W w a') :
    (((A.via (G.adaptive fun W w q => onto (askE E pad) (step (codeMachine code) W w q)) (W, w, t)).bind fun r => onto (askE E pad) (fin r)).run
        (lazy (univ Big)) a).E (fun r => ind r.1) ≤
      (((A.via (G.adaptive fun W => stepP code W E pad) (W, w, t)).bind fun r => onto (askE E pad) (fin r)).run (lazy (univ Big)) a').E
        fun r => ind r.1 := by
  induction A generalizing W w t a a' with
  | ret x =>
    exact Blk.run_pub _ (Blk.asks_onto _ (Blk.asks_askE E pad) _) (LazyTools.rets_true _) a a' h _ _ fun _ _ _ _ _ _ => Rat.le_refl
  | coin d k ih => simp only [via, Prog.bind, run, E_bind]; exact E_mono _ fun b => ih b W t w hW a a' h hf
  | ask c k ih =>
    cases c with
    | corrupt p =>
      simp only [via, Over.adaptive, Prog.bind]
      by_cases f : Corruptible W p
      · simp only [if_pos f]; exact ih _ _ t _ (fit_corruption hW f.2) a a' h fun x hx e => hf x (honest_corruption.1 hx).1 (by
          unfold World.shed at e
          split at e
          · exact (st_upd_ne _ _ (honest_corruption.1 hx).2).symm.trans e
          · exact e)
      · simp only [if_neg f]; exact ih _ W t w hW a a' h hf
    | base c =>
      simp only [via, Over.adaptive, Over.step]
      split
      · cases G.inn w t c with
        | none => exact ih _ W _ w hW a a' h hf
        | some q =>
          simp only [Orc.bind_bind, Orc.map_bind']
          rw [E_run_bind, E_run_bind]
          exact Blk.coins_step hW E pad q w a a' h hf _ _ fun x y y' h1 h2 => ih _ W _ x.2 hW y y' h1 h2
      · exact ih _ W t w hW a a' h hf
/-- m bounds the queries of play and end. -/
theorem to_ptA (hW : ∀ d, (W d).Fit) (fin : α → State Lang.Store τ → Orc Bool) {m : Nat}
    (hm : Budget (fun _ => 1) ((A.via (G.adaptive (step (codeMachine code))) (W, start _, t)).bind fun r => fin r.1 r.2) m) :
    chance (G.adaptive (step (codeMachine code))) (W, start _, t) fin A ≤
      fac m * (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gamePA G code W t E pad A fin) ind) + 1 / 2 ^ 278 := by
  unfold chance Dist.Pr
  refine env_pt _ hm ind (test_ind id) fun E pad => ?_
  rw [Blk.onto_bind, Blk.onto_via, onto_late]
  unfold runP gamePA
  exact coins_late G code W t A E pad (fun r => fin r.1 r.2) _ hW [] [] (fun _ _ => rfl) fun _ _ _ => ⟨rfl, rfl⟩
/-- The end of a forgery: the flag, or a test and the verifier. -/
noncomputable def judge {S : Type} (flag : S → Bool) (ok : Forgery → S → Prop) (verify : Bytes → Bytes → Bytes → Orc (Option Bool)) (o : Forgery) (s : S) :
    Orc Bool := if flag s then .ret true else if ok o s then (verify o.1.nat o.2.1.nat o.2.2.nat).map (· != some false) else .ret false
theorem strict_leA {D R S : Type} (st : S → D → Orc (R × S)) (s : S) (B : Prog D R Forgery) (flag ok) {m : Nat} (h : Budget (fun _ => 1) (B.via st s) m) :
    chance st s (judge flag ok Fips.verify) B ≤ chance st s (judge flag ok Orc.strict) B + ((m + 31 : Nat) : Rat) / 2 ^ 400 ∧
    Budget (fun _ => 1) ((B.via st s).bind fun r => judge flag ok Orc.strict r.1 r.2) (m + 2 ^ 10) := by
  unfold chance
  generalize B.via st s = X at h
  constructor
  · let sel : Forgery × S → Option (Bytes × Bytes × Bytes) := fun r =>
      if flag r.2 then none else if ok r.1 r.2 then some (r.1.1.nat, r.1.2.1.nat, r.1.2.2.nat) else none
    have b := Orc.none_le (X.map sel) m (Orc.budget_map h _)
    refine Rat.le_trans ?_ (Rat.add_le_add_left.2 b)
    unfold Dist.Pr
    rw [Orc.map_bind', E_run_bind, E_run_bind, E_run_bind, ← E_add]
    refine E_mono _ fun r => ?_
    simp only [judge, sel]
    split
    · simp [run]
    · split
      · simp only [Orc.strict, E_run_map]
        rw [← E_add]
        refine E_mono _ fun v => ?_
        rcases v.1 with _ | _ | _ <;> decide +kernel
      · simp [run]
  · refine h.bind fun r => ?_
    unfold judge
    split
    · trivial
    · split
      · exact Orc.budget_map (Orc.budget_map ((Orc.verify_budget ..).mono (by decide)) _) _
      · trivial
/-- The clock as a game over step. -/
noncomputable def overT {σ : Type} (C : Clock) : Over (Timed XQ) σ Time where
  cmd := Timed.cmd
  inn w t c := inner C w t c
  post w t c r := later C w t r.2.procs.length c
  alike w t c q e := by
    cases c with
    | tick d => cases e
    | base c =>
      refine ⟨c, rfl, ?_⟩
      cases c with
      | call h en inp msg =>
        simp only [inner] at e
        split at e
        · split at e <;> cases e
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases e
      | start p en => cases e; cases en <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | _ => cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem stepT_over {σ : Type} (m : Machine XQ σ) (C : Clock) : stepT m W C = (overT C).step (step m W) := by
  rw [stepT_eq]; funext s c
  unfold ticking Over.step overT
  dsimp only
  cases inner C s.1 s.2 c <;> rfl
theorem stepTA_eq {σ : Type} (m : Machine XQ σ) (C : Clock) : stepTA m C = (overT C).adaptive (step m) := by
  funext s c
  cases c with
  | corrupt p => rfl
  | base c => simp only [stepTA, adaptive, Over.adaptive, stepT_over]; rfl
end Threshold.Moulin
