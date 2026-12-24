import Adaptive.SeedCoinsA
/-! From the code to the oracle on Pt. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC E2E.AG E2E.AN Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {W : Num → Com}
attribute [local irreducible] envLaw Orc.goodPads

variable {C τ α : Type} (G : Over C Lang.Store τ) (t : τ) (A : AdvA C α)
theorem makes_over1 {σ τ : Type} (f) : (over1 (σ := σ) (τ := τ) f).Makes := fun _ _ _ _ => Iff.rfl
theorem makes_overT {σ : Type} (D : Clock) : (overT (σ := σ) D).Makes := fun w t c p => by
  cases c with
  | tick d => exact Iff.rfl
  | base c =>
    cases c with
    | call h e inp msg =>
      refine ⟨nofun, fun z => ?_⟩
      simp only [overT, inner] at z
      split at z
      · split at z <;> cases z
      · cases z
    | start p e => exact ⟨nofun, nofun⟩
    | _ => exact Iff.rfl
theorem shown_budget {N q n : Nat} (hC : ∀ e, ∃ n, n ≤ N ∧ (code e).cost = some n) (hq : A.Budget (G.cost Cmd.isXof 0) q)
    (hn : A.Budget (G.cost Cmd.isCall 1) n) (s) :
    Budget (fun _ => 1) (A.via (shown G.cmd fun x => G.adaptive (step ((codeMachine code).fix x))) s) (q + N * n) := by
  have one : ∀ x s c, Budget (fun _ => 1) (G.adaptive (step ((codeMachine code).fix x)) s c) (1 * G.cost Cmd.isXof 0 c + N * G.cost Cmd.isCall 1 c) :=
    fun x => late_step_budget G (a := 1) fun W w c => (Blk.step_budget _ W N (fun e _ _ =>
      let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1) w c).mono (by omega)
  refine (Budget.via (fun s c => ?_) ((hq.scale 1).add (hn.scale N)) _).mono (by omega)
  cases c with
  | base c => exact fun _ _ => Orc.budget_map (one ..) _
  | corrupt p => exact Orc.budget_map (one ..) _
/-- A corruption leaves the keys of the others. -/
theorem corruption_keys {y : World Lang.Store} {p : Id} (h : Corruptible W p) : ∃ y' : World Lang.Store,
    (∀ (X R : Type) (st : _ → _ → _ → Prog X R _), G.adaptive st (W, y, t) (.corrupt p) = .ret (.inr (y.loot p), corruption W p, y', t)) ∧
      ∀ q, q ≠ p → y'.ek q = y.ek q :=
  ⟨_, fun _ _ _ => Over.corrupted h, fun _ e => (shed_ne e).1⟩
theorem coins_shown (hG : G.Makes) (E : Env) (pad : Orc.Pad) (fin : α → State Lang.Store τ → Orc Bool) (w : World Lang.Store) (tb : Id → Bytes)
    (hW : ∀ d, (W d).Fit) (a a' : Table Pt Big) (h : ∀ z, ¬ Blk.Own z → look a z = look a' z) (hf : Coined W w tb a') :
    (((A.via (fun s c => onto (askE E pad) (shown G.cmd (fun x => G.adaptive (step ((codeMachine code).fix x))) s c)) ((W, w, t), tb)).bind
        fun r => onto (askE E pad) (fin r.1 r.2.1)).run (lazy (univ Big)) a).E (fun r => ind r.1) ≤
      (((A.via (G.lateS fun W => stepP code W E pad) (W, w, t)).bind fun r => onto (askE E pad) (fin r.1 r.2)).run (lazy (univ Big)) a').E
        fun r => ind r.1 := by
  induction A generalizing W w t tb a a' with
  | ret x =>
    exact Blk.run_pub _ (Blk.asks_onto _ (Blk.asks_askE E pad) _) (LazyTools.rets_true _) a a' h _ _ fun _ _ _ _ _ _ => Rat.le_refl
  | coin d k ih => simp only [via, Prog.bind, Prog.run, E_bind]; exact E_mono _ fun b => ih b t w tb hW a a' h hf
  | ask c k ih =>
    rw [via, via, Orc.bind_bind, Orc.bind_bind]
    cases c with
    | corrupt p =>
      by_cases f : Corruptible W p
      · obtain ⟨y', e1, e2⟩ := corruption_keys G t (y := w) f
        have go := fun b => ih b t y' tb (fit_corruption hW f.2) a a' h (hf.same fun x hx =>
          ⟨(honest_corruption.1 hx).1, e2 x (honest_corruption.1 hx).2, rfl, rfl, rfl⟩)
        simp only [shown, Over.lateS, e1]
        by_cases n : w.ek p = none
        · rw [if_neg fun z => z.2 n, ((hf p f.1).1 n).2.2]; exact go _
        · obtain ⟨x, y, k1, k2, k3⟩ := (hf p f.1).2 n
          rw [if_pos ⟨f, n⟩, k3]
          simp only [askCoins, Prog.bind, Prog.run, E_bind]
          rw [E_lazy_some k1, E_lazy_some k2]
          exact go _
      · simp only [shown, Over.lateS, Over.held f]
        rw [if_neg fun z => f z.1]
        exact ih _ t w tb hW a a' h hf
    | base c =>
      have nn : ∀ (T : PP Bool) b, 0 ≤ (T.run (lazy (univ Big)) b).E fun r => ind r.1 := fun _ _ => E_nonneg _ fun _ => ind_nonneg _
      have idle : ∀ x, (∀ p, G.cmd c ≠ some (.make p)) →
          Coined W w (fun p => if G.cmd c = some (.make p) ∧ w.ek p = none then x else tb p) a' := fun x e =>
        hf.same fun p hp => ⟨hp, rfl, if_neg fun z => e p z.1, rfl, rfl⟩
      simp only [shown, Over.lateS, onto, Prog.bind, Prog.run, E_bind]
      by_cases hc : ∀ p ∈ (G.cmd c).bind w.actor, Honest W p
      · simp only [Over.go hc, Over.step]
        cases e : G.inn w t c with
        | none => exact E_le_const _ (nn ..) fun ys _ => ih _ _ w _ hW a a' h (idle _ fun p z => by rw [(hG w t c p).1 z] at e; cases e)
        | some q =>
          simp only [Blk.onto_map, Orc.map_bind']
          refine Rat.le_trans (le_of_eq' (E_congr _ fun ys => E_run_bind ..)) (Rat.le_trans ?_ (le_of_eq' (E_run_bind ..).symm))
          refine coins_stepS hW E pad q w tb a a' h hf _ _ (fun _ => nn ..) fun ys x y y' h1 h2 => ih _ _ x.2 _ hW y y' h1 ?_
          simpa only [hG w t c, e, Option.some.injEq] using h2
      · simp only [Over.stop hc]
        exact E_le_const _ (nn ..) fun ys _ => ih _ _ w _ hW a a' h (idle _ fun p z => hc (by rw [z]; nofun))
theorem to_ptS (hG : G.Makes) (hW : ∀ d, (W d).Fit) (fin : α → State Lang.Store τ → Orc Bool) {m : Nat}
    (hm : Budget (fun _ => 1) ((A.via (shown G.cmd fun x => G.adaptive (step ((codeMachine code).fix x))) ((W, start _, t), fun _ => [])).bind
      fun r => fin r.1 r.2.1) m) :
    chance (shown G.cmd fun x => G.adaptive (step ((codeMachine code).fix x))) ((W, start _, t), fun _ => []) (fun o s => fin o s.1) A ≤
      fac m * (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gamePS G code W t E pad A fin) ind) + 1 / 2 ^ 278 := by
  unfold chance Dist.Pr
  refine env_pt _ hm ind (test_ind id) fun E pad => ?_
  rw [Blk.onto_bind, Blk.onto_via]
  unfold runP gamePS
  exact coins_shown G t A hG E pad fin _ _ hW [] [] (fun _ _ => rfl) fun _ _ => ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun z => absurd rfl z⟩
end Threshold.Moulin
