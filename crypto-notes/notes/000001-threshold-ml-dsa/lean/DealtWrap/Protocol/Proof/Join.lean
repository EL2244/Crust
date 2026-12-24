import DealtWrap.Protocol.Proof.Keys
import DealtWrap.Proof.LawRound
import DealtWrap.Proof.Run
import Gyre.Online.Proof.Top
import Common.Tools.Calls
/-! # From single steps to whole games -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open SealedScalar (Moves Costs costs_of_calls)
open Gyre.Online (Closed masks maskSample law_matrix law_sample_mean law_draw law_bind' law_ret wins valid Log)
open LowerBounds.Exact (fixedHash)
open scoped ENNReal
set_option synthInstance.maxSize 4096
variable {S : Setting}

/-! ## The game below the simulator, with and without the note of its draws -/
theorem mean_coins (φ : Pair → Vec 5 (ZMod M) → Vec 6 (ZMod 16) → ℝ≥0∞) : (mean (unif Coins) fun w => φ w.masks w.2.1 w.2.2) =
    mean masks fun m => mean (unif _) fun xi => mean (unif _) fun u => φ m xi u := by
  rw [mean_unif_prod, mean_unif_prod]
  unfold masks boxInt
  simp only [bind, pure, mean_bind, mean_pure, Functor.map, mean_unif_prod, Function.comp_def]
  rfl
/-- The game's own host. -/
def plain (g : Ctx S) (y : Empty ⊕ form.Ask) (st : form.State) : PMF (Two (fun _ : Empty => Unit) Form.Ask.Reply y × form.State) :=
  LowerBounds.Exact.law (form.host (fun y => call y) (fixedHash g.H) (.of g.a₀ g.t) (real (fixedHash g.H) g.A g.s) y st)
attribute [local irreducible] Passes in
theorem low_abs (g : Ctx S) (a) (y) (u : form.State × (Slot S → Option Coins)) :
    (low g a y u).map (fun r => (r.1, r.2.1)) = plain g y u.1 := by
  obtain ⟨st, gh⟩ := u
  rcases y with y | (⟨k, m⟩ | k | ⟨i, c⟩)
  · exact y.elim
  · refine ext_mean fun φ => ?_
    have e : plain g (.inr (.sign k m)) st = (LowerBounds.Exact.law (sign (fixedHash g.H) g.A g.s k (muOf g.H g.a₀ g.t m))).bind fun r =>
        .pure (r.1, ⟨(m, r.2) :: st.log, st.held⟩) :=
      (law_bind' (sign (fixedHash g.H) g.A g.s k (muOf g.H g.a₀ g.t m)) _).trans (congrArg _ (funext fun r => law_ret _))
    rw [e, law_sign]
    simp only [low, mean_map, mean_bind, mean_pure]
    exact mean_coins fun m' xi u => φ ((tryOut g.H g.A g.s k _ m' xi u).1, ⟨(m, (tryOut g.H g.A g.s k _ m' xi u).2) :: st.log, st.held⟩)
  · refine ext_mean fun φ => ?_
    have e : plain g (.inr (.spoil k)) st = masks.bind fun m => (draw g.A (maskSample g.A m)).bind fun d =>
        .pure (early k (d.view k g.s 0), ⟨st.log, st.held ++ [some fun c => late k (d.view k g.s c)]⟩) :=
      (law_draw _ _).trans (congrArg _ (funext fun m => (law_draw _ _).trans (congrArg _ (funext fun d => law_ret _))))
    rw [e]
    simp only [low, mean_map, mean_bind, mean_pure, draw_eq]
    exact mean_coins fun m xi u => φ (early k ((Drawn.of g.A (maskSample g.A m) xi u).view k g.s 0),
      ⟨st.log, st.held ++ [some fun c => late k ((Drawn.of g.A (maskSample g.A m) xi u).view k g.s c)]⟩)
  · exact (PMF.pure_map _ _).trans (law_ret _).symm
theorem ideal_abs (g : Ctx S) (x : Call S) (j : Ideal S) : (idealHost g x j).map (fun r => (r.1, r.2.1, r.2.2.1)) =
    under (plain g) (simulate g.H g.a₀ g.t g.points) x (j.1, j.2.1) := by
  rw [idealHost, under, under, ← lawWith_abs Prod.fst (low_abs g x.slot), PMF.map_comp, PMF.map_comp]
  rfl
theorem law_serve {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → Closed (R x × σ)) (p : Prog Q R α) (s : σ) :
    LowerBounds.Exact.law (p.serve h s) = lawWith (fun x s => LowerBounds.Exact.law (h x s)) p s := by
  induction p generalizing s with
  | ret a => exact law_ret _
  | draw q k ih => exact (law_draw _ _).trans (congrArg _ (funext fun b => ih b s))
  | ask x k ih => exact (law_bind' _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))

/-! ## The two games -/
def Sim.start : Sim S := ⟨fun _ => none, fun _ => none, fun _ => none, 0, .empty⟩
def Ideal.start : Ideal S := (.start, ⟨[], []⟩, fun _ => none)
def State.start : State S := ⟨fun _ => none, fun _ => none, .empty⟩
variable (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) (B : Adversary S)
/-- The chance of a win at the end of the protocol. -/
def ending (g : Ctx S) (o : Bytes × Sig) (σ : State S) : ℝ≥0∞ :=
  valid g.H (.of g.a₀ g.t) o * ind (if strong then ¬ σ.Given g.H g.a₀ g.s o.1 o.2 else ¬ σ.Signed o.1)
def realVal (g : Ctx S) : ℝ≥0∞ :=
  mean (lawWith (realHost g) (B ((g.a₀, g.t), leaked g.points)) (.start, fun _ => none)) fun r => ending strong g r.1 r.2.1
def idealVal (g : Ctx S) : ℝ≥0∞ :=
  mean (lawWith (idealHost g) (B ((g.a₀, g.t), leaked g.points)) .start) fun r => wins g.H (.of g.a₀ g.t) strong r.1 r.2.2.1.log

theorem real_eq : chance H expandA strong B = (mean (unif Rho) fun rho => mean Stock.key fun s => mean (sharing S s) fun p =>
    realVal strong B ⟨H, (rho, expandA rho), s, p⟩).toReal := by
  refine (Env.pr_eq_mean _ _).trans (congrArg ENNReal.toReal ((mean_pure _ _).trans ?_))
  refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun rho => (mean_lawWith_sample_seq ..).trans
    (congrArg _ (funext fun s => (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun p => ?_))))))
  refine (mean_lawWith_seq ..).trans ((mean_lawWith_serve ..).trans (congrArg _ (funext fun r => ?_)))
  obtain ⟨P, e⟩ : ∃ P : Prop, (∀ {Q : Type} {R : Q → Type}, (accepts (fun x => pure (H x)) 55
      (.of (rho, expandA rho) (image (expandA rho) s)) r.1.1 r.1.2 : Prog Q R Prop) = pure P) := ⟨_, rfl⟩
  have v : valid H (.of (rho, expandA rho) (image (expandA rho) s)) r.1 = ind P := by
    refine (congrArg (fun z => LowerBounds.Exact.law z True) e).trans ?_
    exact (mean_ind_true _).symm.trans ((congrArg (mean · ind) (law_ret P)).trans (mean_pure _ _))
  unfold ending
  dsimp only
  rw [v, e, ← ind_and]
  exact mean_pure _ _

theorem ideal_eq : (World.plain H expandA).Pr (game _ strong (reduce H expandA B)) = (mean (unif Rho) fun rho =>
    mean Stock.key fun s => mean (unif _) fun p => idealVal strong B ⟨H, (rho, expandA rho), s, p⟩).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (law_sample_mean _ _ _).trans (congrArg _ (funext fun p => ?_))
  let g : Ctx S := ⟨H, (rho, expandA rho), s, p⟩
  refine (congrArg (mean · ind) (law_bind' _ _)).trans ((mean_bind _ _ _).trans ?_)
  refine (congrArg (mean · _) (law_serve _ _ _)).trans ?_
  refine (mean_lawWith_map (plain g) ..).trans ((mean_lawWith_serve ..).trans ?_)
  refine (congrArg (mean · _) (lawWith_abs (fun j : Ideal S => (j.1, j.2.1)) (ideal_abs g) _ Ideal.start).symm).trans ?_
  refine (mean_map ..).trans (congrArg _ (funext fun r => ?_))
  refine (congrArg (mean · ind) (law_bind' (accepts (fixedHash H) 55 (.of g.a₀ g.t) r.1.1 r.1.2) _)).trans ?_
  rw [mean_bind, wins, valid, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by rw [← ind_and]; exact (congrArg (mean · ind) (law_ret _)).trans (mean_pure _ _))

theorem idealVal_leaked (a₀ s) (p : Party S → Vec 5 Fq) :
    idealVal strong B ⟨H, a₀, s, p⟩ = idealVal strong B ⟨H, a₀, s, fun i => (leaked p i).getD 0⟩ := by
  have e : leaked (fun i => (leaked p i).getD 0) = leaked p := funext fun i => by
    by_cases c : i ∈ S.corrupt <;> simp [leaked, c]
  have h : idealHost (⟨H, a₀, s, p⟩ : Ctx S) = idealHost ⟨H, a₀, s, fun i => (leaked p i).getD 0⟩ := by
    funext x
    unfold idealHost
    rw [simulate_leaked]
    congr 1
  simp only [idealVal, e, h]

/-! ## The first and the last step -/
theorem inv_start (g : Ctx S) (N : ℕ) : Inv g N N .start where
  room := by
    have : (Ideal.start : Ideal S).1.Taken = ∅ := Set.eq_empty_of_forall_notMem fun d h => by
      rcases h with ⟨z, h⟩ | ⟨a, x, h, -⟩
      · cases z <;> cases h
      · cases h
    simp [this]
  apart z z' d _ _ h := by cases z <;> cases h
  sets n G h := by cases h
  vectors n i D h := by cases h
  ready n i h := absurd h (notMem_empty _)
  stores a h := absurd rfl h
  unstored _ _ := rfl
  records a i x h := by cases h
  tries a G h := by cases h
  spoils := rfl
  places a a' n e e' x h := by cases h
  log e h := by cases h
theorem real_start (g : Ctx S) (h) : (Ideal.start : Ideal S).real g h = (.start, fun _ => none) := by
  refine Prod.ext rfl (funext fun z => ?_)
  cases z <;> rfl

theorem ending_le {g : Ctx S} {N n} {j : Ideal S} (i : Inv g N n j) (h) (o) :
    ending strong g o (j.real g h).1 ≤ wins g.H (.of g.a₀ g.t) strong o j.2.1.log := by
  refine mul_le_mul' le_rfl (ind_mono ?_)
  have sets (n) (G) (e : G ∈ j.1.sets n) : (Ring.real g ⟨G, j.1.log.vector n, h.1 n⟩) ∈ (j.real g h).1.sets n := by
    simp only [Ideal.real, Ideal.ring, show j.1.sets n = some G from e, Option.map_some]; rfl
  cases strong
  · simp only [Bool.false_eq_true, if_false]
    refine mt fun m => ?_
    obtain ⟨e, he, q⟩ := List.mem_map.1 m
    obtain ⟨a, G, hG, x, -, w, -, all, -⟩ := i.log e he
    exact ⟨a, _, sets _ G hG, fun l hl => (all l hl).imp fun y hy => ⟨hy.1, by rw [hy.2]; exact q⟩⟩
  · simp only [if_true]
    refine mt fun m => ?_
    obtain ⟨a, G, hG, x, hx, w, hw, all, e⟩ := i.log _ m
    refine ⟨a, _, sets _ G hG, Spot.real g ⟨⟨G, j.1.log.vector a.1, h.1 a.1⟩, x, j.1.log.records a, w, h.2 a⟩, ?_, all, ?_⟩
    · simp only [Ideal.real, Ideal.spot, Ideal.ring, show j.1.sets a.1 = some G from hG, show j.1.stores a = some x from hx,
        show j.2.2 a = some w from hw, Option.map_some, Option.bind_some, Option.getD_some]; rfl
    · unfold Ctx.signed at e
      dsimp only at e
      split_ifs at e with pass
      exact ⟨pass, Option.some.inj e⟩

theorem realVal_le (st : ∀ x : Call S, Answers x) {n m : ℕ} (w : Within B n m) (g : Ctx S) (good : g.Good) :
    realVal strong B g ≤ idealVal strong B g + reads n m * δ S (reads n m) := by
  set N := reads n m
  have c : Costs Call.cost (B ((g.a₀, g.t), leaked g.points)) N := costs_of_calls (w := 5) (w _).1.law (w _).2.law
  have one (o σ) : ending strong g o σ ≤ 1 := mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _)
  have := Moves.run (Inv.mono (g := g) (N := N)) (fun x => st x g N good) c 0 .start (by rw [zero_add]; exact inv_start g N)
    (fun r => ending strong g r.1 r.2.1) (fun r => wins g.H (.of g.a₀ g.t) strong r.1 r.2.2.1.log) (fun _ => one ..) fun o j i => by
      rw [mean_reals]
      exact le_add_right (mean_le _ fun h _ => ending_le strong i h o)
  rw [mean_reals] at this
  simp only [real_start, mean_const] at this
  have z : Ψ (Ideal.start : Ideal S) = 0 := by
    have : {z | (Ideal.start : Ideal S).1.table z ≠ none ∧ (Ideal.start : Ideal S).1.Early z} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z h => h.1 rfl
    simp [Ψ, this]
  rwa [z, add_zero] at this
end DealtWrap.Protocol
