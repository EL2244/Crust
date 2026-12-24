import Gyre.Circuit.Proof.ReduceJoin
import Common.Ladder.Proof.Each
/-! # The box game is the online game of the reduction -/
noncomputable section
namespace Gyre.Circuit.Reduce
open Common hiding law
open Classical Gyre.Online
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal
variable (H : Bytes → Out) (E : Rho → Mat) (strong : Bool) (𝒜 : Adversary)
attribute [local irreducible] prepare keyPrepare keyFinish finish Circ.run openings outcome

/-- The rule for winning. -/
def last (pk : PK) (o : Bytes × Sig) (log : Log) : Closed Prop := do
  pure ((← accepts (fixedHash H) 55 pk o.1 o.2) ∧ if strong then (o.1, some o.2) ∉ log else o.1 ∉ log.map Prod.fst)
def signer (a : Rho × Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (m : Bytes) (log : Log) :
    Closed (List (List Fq) × Log) :=
  pure ((finish H a.2 t s1 r (muOf H (.of a t) m)).run.1, (m, (finish H a.2 t s1 r (muOf H (.of a t) m)).run.2) :: log)
/-- The box game once the key is made. -/
def rest (opened : List (List Fq)) (x : Rho × Vec 6 Fq) (s1 : Vec 5 Fq) : Closed Prop :=
  (𝒜 ((x.1, E x.1), x.2) opened).serve (respond (prepare (E x.1)) (signer H (x.1, E x.1) x.2 s1)) ([], []) >>= fun r =>
    last H strong (.of (x.1, E x.1) x.2) r.1 r.2.2
theorem game_eq : game H E strong 𝒜 = sample (unif (KeyTape Fq)) >>= fun κ => (keyPrepare κ).run.2.elim (pure False)
    fun k => rest H E strong 𝒜 (keyPrepare κ).run.1 (keyFinish E k).run.2 k.s1 := by
  unfold game
  refine congrArg _ (funext fun κ => ?_)
  rcases (keyPrepare κ).run with ⟨o, _ | k⟩
  · rfl
  · simp only [Option.elim]
    rfl
/-- The host of the online game. -/
def host (a : Rho × Mat) (s : Pair) : (x : Empty ⊕ Ask) → Log → Closed (Two (fun _ : Empty => Unit) (fun _ => Shown) x × Log)
  | .inl y, log => (·, log) <$> call y
  | .inr (d, m), log => do
    let r ← attempt (fixedHash H) a.2 s d (← digest (fixedHash H) (.of a (Common.image a.2 s)) m)
    pure (r.1, (m, r.2) :: log)
theorem online_eq (B : Forger (.plain H E)) : Online.game (.plain H E) strong B =
    (sample (unif Rho) >>= fun rho => sample Stock.key >>= fun s =>
      (B ((rho, E rho), Common.image (E rho) s)).serve (host H (rho, E rho) s) [] >>= fun r =>
        last H strong (.of (rho, E rho) (Common.image (E rho) s)) r.1 r.2 : Closed Prop) := by
  refine congrArg (Prog.draw (unif Rho)) (funext fun rho => congrArg (Prog.draw Stock.key) (funext fun s => ?_))
  refine congrArg₂ (fun h k => (Prog.serve h (B ((rho, E rho), Common.image (E rho) s)) [] >>= k : Closed Prop))
    (funext fun x => funext fun log => ?_) rfl
  rcases x with y | ⟨d, m⟩ <;> rfl
/-- How the reduction answers a message. -/
def passOn (r : Ready Fq) (m : Bytes) (_ : Unit) :
    Prog (Empty ⊕ Ask) (Two (fun _ : Empty => Unit) fun _ => Shown) (List (List Fq) × Unit) :=
  (fun x => (openings r.d x, ())) <$> call (R := Two _ fun _ => Shown) (Sum.inr (r.d, m))
theorem toOnline_eq (pk : Key) : toOnline H E 𝒜 pk = sample (unif (KeyTape Fq)) >>= fun κ =>
    (keyPrepare κ).run.2.elim (pure ([], ⟨[], 0, fun _ => true⟩)) fun _ =>
      Prod.fst <$> (𝒜 pk (keyPrepare κ).run.1).serve (respond (prepare pk.1.2) passOn) ([], ()) := by
  unfold toOnline
  refine congrArg _ (funext fun κ => ?_)
  rcases (keyPrepare κ).run with ⟨o, _ | k⟩ <;> rfl
theorem passOn_law (a : Rho × Mat) (s : Pair) (r : Ready Fq) (m : Bytes) (log : Log) :
    (law ((passOn r m ()).serve (host H a s) log)).map (fun y => (y.1.1, y.2)) =
      late (fun (δ : Draw) r => δ.ready a.2 r.d) (fun r m t => law (signer H a (Common.image a.2 s) (modq s.1) r m t))
        r m log := by
  have e : (passOn r m ()).serve (host H a s) log =
      ((attempt (fixedHash H) a.2 s r.d (muOf H (.of a (Common.image a.2 s)) m) >>= fun x =>
        pure (x.1, (m, x.2) :: log)) >>= fun y => pure ((openings r.d y.1, ()), y.2) : Closed _) := rfl
  rw [e, law_bind, law_bind, attempt_law]
  simp only [law_pure, late, signer, finish_run, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.map_bind, PMF.pure_map,
    Function.comp_def]
theorem law_bind_true {α : Type} (p : Closed α) (f : α → Closed Prop) :
    law (p >>= f) True = avg (law p) fun a => law (f a) True := by rw [law_bind, PMF.bind_apply]; rfl
theorem avg_map {α β : Type} (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) :=
  tsum_map_mul p f φ
/-- With one key, the two games agree. -/
theorem keyed (hP : Prepares) (opened : List (List Fq)) (rho : Rho) (s : Pair) :
    law ((Prod.fst <$> (𝒜 ((rho, E rho), Common.image (E rho) s) opened).serve (respond (prepare (E rho)) passOn) ([], ())).serve
        (host H (rho, E rho) s) [] >>= fun r => last H strong (.of (rho, E rho) (Common.image (E rho) s)) r.1 r.2) True =
      law (rest H E strong 𝒜 opened (rho, Common.image (E rho) s) (modq s.1)) True := by
  obtain ⟨Φ, hΦ⟩ := hP (E rho)
  rw [rest, law_bind_true, law_bind_true, Law.map_eq, Law.serve_bind, law_bind', serve_serve, law_serve]
  simp only [passOn_law, respond_law, PMF.bind_map, Function.comp_def]
  rw [← late_run (G := runs (prepare (E rho))) (rd := fun (δ : Draw) r => δ.ready (E rho) r.d) Φ hΦ, avg_bind]
  refine tsum_congr fun r => congrArg _ ?_
  exact (congrArg (avg · _) (law_ret _)).trans (avg_pure _ _)
/-- The triple of a void key generation does not verify. -/
theorem last_void (pk : PK) (log : Log) : law (last H strong pk ([], ⟨[], 0, fun _ => true⟩) log) True = law (pure False) True := by
  have h : ¬ weight (fun _ : Fin (6 * 256) => true) ≤ 55 := by simp [weight]
  refine congrArg (law · True) ?_
  exact congrArg (fun p => (pure p : Closed Prop)) (propext ⟨fun x => h x.1.2, False.elim⟩)
theorem unif_key {α : Type} (f : KeyDraw → PMF α) : (unif KeyDraw).bind f = (unif Rho).bind fun rho =>
    (unif (Vec 5 (Fin 9))).bind fun a => (unif (Vec 6 (Fin 9))).bind fun b => f (a, b, rho) := by
  rw [Ladder.unif_prod, Ladder.unif_prod]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm (unif Rho)]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.bind_comm]

theorem law_draw_serve {α β γ σ Q : Type} {R : Q → Type} (κ : PMF α) (f : α → Prog Q R β) (h : (x : Q) → σ → Closed (R x × σ))
    (s : σ) (g : β × σ → Closed γ) : law ((sample κ >>= f).serve h s >>= g) = κ.bind fun a => law ((f a).serve h s >>= g) :=
  law_draw _ _
theorem redraw {T D α : Type} [Fintype T] [Nonempty T] [Fintype D] [Nonempty D] (Ψ : T × D ≃ T × D) (F : T → PMF α)
    (F' : T → D → PMF α) (h : ∀ κ k, F (Ψ (κ, k)).1 = F' κ k) :
    (unif T).bind F = (unif D).bind fun k => (unif T).bind fun κ => F' κ k := by
  rw [PMF.bind_comm]
  conv_lhs => rw [← Ladder.unif_fst (α := T) (β := D), ← Ladder.unif_map_equiv Ψ, PMF.bind_map, PMF.bind_map,
    Ladder.unif_prod]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, h]
theorem elim_map {L M : Type} {β : Type 1} {x y : L × Option M} {a : M} (h : y = (x.1, x.2.map fun _ => a)) (v : β) (f : L → M → β) :
    y.2.elim v (fun k => f y.1 k) = x.2.elim v fun _ => f x.1 a := by
  subst h
  obtain ⟨o, _ | _⟩ := x <;> rfl
theorem keyed_or_void (hP : Prepares) (x : List (List Fq) × Option (Material Fq)) (rho : Rho) (s : Pair) :
    law (x.2.elim (pure False) fun _ => rest H E strong 𝒜 x.1 (rho, Common.image (E rho) s) (modq s.1)) True =
    law ((x.2.elim (pure ([], ⟨[], 0, fun _ => true⟩)) fun _ => Prod.fst <$>
      (𝒜 ((rho, E rho), Common.image (E rho) s) x.1).serve (respond (prepare (E rho)) passOn) ([], ())).serve (host H (rho, E rho) s) []
        >>= fun r => last H strong (.of (rho, E rho) (Common.image (E rho) s)) r.1 r.2) True := by
  obtain ⟨o, _ | k⟩ := x
  · exact (last_void H strong _ []).symm
  · exact (keyed H E strong 𝒜 hP o rho s).symm
theorem equal (hP : Prepares) (hG : Generates) :
    law (game H E strong 𝒜) True = law (Online.game (.plain H E) strong (toOnline H E 𝒜)) True := by
  obtain ⟨⟨Ψ, hΨ⟩, hF⟩ := hG
  have h2 : law (game H E strong 𝒜) = (unif KeyDraw).bind fun k => (unif (KeyTape Fq)).bind fun κ =>
      law ((keyPrepare κ).run.2.elim (pure False)
        fun _ => rest H E strong 𝒜 (keyPrepare κ).run.1 (k.2.2, Common.image (E k.2.2) k.key) (modq k.key.1)) := by
    rw [game_eq, law_bind, law_sample]
    refine redraw Ψ _ _ fun κ k => ?_
    refine congrArg law ((elim_map (hΨ κ k) _ fun o k => rest H E strong 𝒜 o (keyFinish E k).run.2 k.s1).trans ?_)
    rw [hF]
    rfl
  rw [h2, unif_key, online_eq, law_bind, law_sample, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun rho => congrArg _ ?_
  have hk {α : Type} (f : Pair → PMF α) : Stock.key.bind f = (unif (Vec 5 (Fin 9))).bind fun a =>
      (unif (Vec 6 (Fin 9))).bind fun b => f (KeyDraw.key (a, b, rho)) := by
    simp only [Stock.key, boxInt, Ladder.pmf_bind, Ladder.pmf_pure, Ladder.pmf_map, PMF.bind_bind, PMF.bind_map,
      PMF.pure_bind, Function.comp_def]
    rfl
  rw [law_bind, law_sample, hk, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => congrArg _ ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun b => congrArg _ ?_
  rw [toOnline_eq, law_draw_serve, PMF.bind_apply, PMF.bind_apply]
  exact tsum_congr fun κ => congrArg _ (keyed_or_void H E strong 𝒜 hP (keyPrepare κ).run rho (KeyDraw.key (a, b, rho)))

theorem starts (N : ℕ) (h : ∀ pk v, (𝒜 pk v).Calls (· matches .message ..) N) : Starts _ (toOnline H E 𝒜) N := by
  intro pk
  rw [toOnline_eq]
  intro κ
  show Prog.Calls _ ((keyPrepare κ).run.2.elim _ _) N
  cases (keyPrepare κ).run.2 with
  | none => trivial
  | some _ =>
    refine calls_bind (n := 0) (calls_serve (fun x s => ?_) (h pk _) _) fun _ => trivial
    obtain ⟨as, t⟩ := s
    cases x with
    | start => exact fun _ => trivial
    | step i => trivial
    | message i m =>
      rw [respond_message]
      cases readyAt (runs (prepare pk.1.2)) as i with
      | none => trivial
      | some r => exact ⟨le_rfl, fun _ => trivial⟩
    | disclose i => trivial
end Gyre.Circuit.Reduce

namespace Gyre.Circuit
theorem reduces_of (hP : Prepares) (hG : Generates) : Reduces := fun H E strong 𝒜 =>
  ⟨congrArg ENNReal.toReal (Reduce.equal H E strong 𝒜 hP hG), Reduce.starts H E 𝒜⟩
end Gyre.Circuit
