import Gyre.Circuit.Released.Proof.Join
import Gyre.Circuit.Proof.Reduce
import Gyre.Online.Proof.Top
/-! # From the box game to the game with held masks -/
noncomputable section
namespace Gyre.Circuit.Released
open Common hiding law
open Classical Gyre.Circuit.Reduce
open Gyre.Online (Closed Shown View muOf valid attempt law_ret law_draw law_bind' law_bind law_map law_sample)
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal
variable (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary)
attribute [local irreducible] prepare keyPrepare keyFinish finish Circ.run outcome

/-- The key that the circuit makes may be drawn first, apart from the openings of its preparation. -/
theorem over_key (hG : Generates) (F : List (List Fq) → Rho × Vec 6 Fq → Vec 5 Fq → ℝ≥0∞) :
    mean (unif (KeyTape Fq)) (fun κ => (keyPrepare κ).run.2.elim 0 fun k => F (keyPrepare κ).run.1 (keyFinish E k).run.2 k.s1) =
      mean (unif Rho) fun rho => mean Stock.key fun s => mean (unif (KeyTape Fq)) fun κ =>
        (keyPrepare κ).run.2.elim 0 fun _ => F (keyPrepare κ).run.1 (rho, Common.image (E rho) s) (modq s.1) := by
  obtain ⟨⟨Ψ, hΨ⟩, hF⟩ := hG
  have h := redraw Ψ
    (fun κ => PMF.pure ((keyPrepare κ).run.2.elim 0 fun k => F (keyPrepare κ).run.1 (keyFinish E k).run.2 k.s1))
    (fun κ k => PMF.pure ((keyPrepare κ).run.2.elim 0 fun _ =>
      F (keyPrepare κ).run.1 (k.2.2, Common.image (E k.2.2) k.key) (modq k.key.1))) fun κ k => by
      rw [hΨ, ← hF E k]
      cases (keyPrepare κ).run.2 <;> rfl
  have hk {α : Type} (rho : Rho) (f : Pair → PMF α) : ((unif (Vec 5 (Fin 9))).bind fun a =>
      (unif (Vec 6 (Fin 9))).bind fun b => f (KeyDraw.key (a, b, rho))) = Stock.key.bind f := by
    simp only [Stock.key, boxInt, Ladder.pmf_bind, Ladder.pmf_pure, Ladder.pmf_map, PMF.bind_bind, PMF.bind_map,
      PMF.pure_bind, Function.comp_def]
    rfl
  rw [unif_key] at h
  have h' := h.trans (congrArg _ (funext fun rho => hk rho fun s => (unif (KeyTape Fq)).bind fun κ => PMF.pure
    ((keyPrepare κ).run.2.elim 0 fun _ => F (keyPrepare κ).run.1 (rho, Common.image (E rho) s) (modq s.1))))
  simpa only [mean_bind, mean_pure, id] using congrArg (mean · id) h'
/-- The verifier's verdict beside a rule on the log. -/
def closing {β : Type} (pk : PK) (P : (Bytes × Sig) × β → Prop) (z : (Bytes × Sig) × β) : Closed Prop := do
  pure ((← accepts (fixedHash H) 55 pk z.1.1 z.1.2) ∧ P z)
theorem verdict {β : Type} (p : Closed ((Bytes × Sig) × β)) (pk : PK) (P : (Bytes × Sig) × β → Prop) :
    mean (law (p >>= closing H pk P)) ind = mean (law p) fun z => valid H pk z.1 * ind (P z) := by
  rw [law_bind, mean_bind]
  refine congrArg _ (funext fun z => ?_)
  rw [closing, law_bind, mean_bind, valid, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by rw [← ind_and]; exact (congrArg (mean · ind) (law_ret _)).trans (mean_pure _ _))

def completion (a : Rho × Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (m : Bytes) : List (List Fq) × Option Sig :=
  (finish H a.2 t s1 r (muOf H (.of a t) m)).run
def keyed (opened : List (List Fq)) (x : Rho × Vec 6 Fq) (s1 : Vec 5 Fq) : ℝ≥0∞ :=
  mean (law ((𝒜 ((x.1, E x.1), x.2) opened).serve (signing (prepare (E x.1)) (completion H (x.1, E x.1) x.2 s1)) ([], [])))
    fun z => valid H (.of (x.1, E x.1) x.2) z.1 * ind (¬ Given z.2.1 z.2.2 z.1.1 z.1.2)
def rest (opened : List (List Fq)) (x : Rho × Vec 6 Fq) (s1 : Vec 5 Fq) : Closed Prop :=
  (𝒜 ((x.1, E x.1), x.2) opened).serve (signing (prepare (E x.1)) (completion H (x.1, E x.1) x.2 s1)) ([], []) >>=
    closing H (.of (x.1, E x.1) x.2) fun z => ¬ Given z.2.1 z.2.2 z.1.1 z.1.2
theorem game_prog : game H E 𝒜 = sample (unif (KeyTape Fq)) >>= fun κ => (keyPrepare κ).run.2.elim (pure False)
    fun k => rest H E 𝒜 (keyPrepare κ).run.1 (keyFinish E k).run.2 k.s1 := by
  unfold game
  refine congrArg _ (funext fun κ => ?_)
  rcases (keyPrepare κ).run with ⟨o, _ | k⟩
  · rfl
  · simp only [Option.elim]
    rfl
theorem game_eq : law (game H E 𝒜) True = mean (unif (KeyTape Fq)) fun κ => (keyPrepare κ).run.2.elim 0 fun k =>
    keyed H E 𝒜 (keyPrepare κ).run.1 (keyFinish E k).run.2 k.s1 := by
  rw [game_prog, ← mean_ind_true, law_bind, law_sample, mean_bind]
  refine congrArg _ (funext fun κ => ?_)
  cases (keyPrepare κ).run.2 with
  | none => exact (congrArg (mean · ind) (law_ret _)).trans ((mean_pure _ _).trans (ind_neg id))
  | some k => simp only [Option.elim, rest, keyed, verdict]

open Online.Released (Entry openAt)
def book : Book Shown Entry :=
  ⟨fun m x s => ⟨m, x, s, false⟩, fun e => { e with opened := true }, (·.shown), fun e => (e.msg, e.sig), (·.opened),
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
abbrev Replies := Two (fun _ : Empty => Unit) Online.Released.Call.Reply
/-- The host of the game with held masks. -/
def host (a : Rho × Mat) (s : Pair) : (x : Empty ⊕ Online.Released.Call) → List Entry → Closed (Replies x × List Entry)
  | .inl y, es => (·, es) <$> call y
  | .inr (.inl (d, m)), es => do
    let r ← attempt (fixedHash H) a.2 s d (← digest (fixedHash H) (.of a (Common.image a.2 s)) m)
    pure (r.1.1, es ++ [⟨m, r.1, r.2, false⟩])
  | .inr (.inr i), es => pure (openAt i es)
theorem released_prog (B : Online.Released.Forger (.plain H E)) : Online.Released.game (.plain H E) B =
    (sample (unif Rho) >>= fun rho => sample Stock.key >>= fun s =>
      (B ((rho, E rho), Common.image (E rho) s)).serve (host H (rho, E rho) s) [] >>=
        closing H (.of (rho, E rho) (Common.image (E rho) s))
          fun z => ¬ ∃ e ∈ z.2, e.opened ∧ e.msg = z.1.1 ∧ e.sig = some z.1.2 : Closed Prop) := by
  refine congrArg (Prog.draw (unif Rho)) (funext fun rho => congrArg (Prog.draw Stock.key) (funext fun s => ?_))
  refine congrArg₂ (fun h k => (Prog.serve h (B ((rho, E rho), Common.image (E rho) s)) [] >>= k : Closed Prop))
    (funext fun x => funext fun es => ?_) rfl
  rcases x with y | ⟨d, m⟩ | i <;> rfl
theorem released_eq (B : Online.Released.Forger (.plain H E)) : law (Online.Released.game (.plain H E) B) True =
    mean (unif Rho) fun rho => mean Stock.key fun s =>
      mean (law ((B ((rho, E rho), Common.image (E rho) s)).serve (host H (rho, E rho) s) [])) fun z =>
        valid H (.of (rho, E rho) (Common.image (E rho) s)) z.1 *
          ind (¬ ∃ e ∈ z.2, book.out e ∧ book.pair e = (z.1.1, some z.1.2)) := by
  rw [released_prog, ← mean_ind_true, law_bind, law_sample, mean_bind]
  refine congrArg _ (funext fun rho => ?_)
  rw [law_bind, law_sample, mean_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [verdict]
  simp only [book, Prod.mk.injEq]
def early (r : Ready Fq) (m : Bytes) : Prog (Empty ⊕ Online.Released.Call) Replies (List (List Fq)) :=
  (fun v => openings r.d (v, none)) <$> call (R := Replies) (.inr (.inl (r.d, m)))
def last (j : ℕ) : Prog (Empty ⊕ Online.Released.Call) Replies (List Fq) := (·.elim [] masked) <$> call (R := Replies) (.inr (.inr j))
theorem toReleased_eq (pk : Online.Key) : toReleased H E 𝒜 pk = sample (unif (KeyTape Fq)) >>= fun κ =>
    (keyPrepare κ).run.2.elim (pure ([], ⟨[], 0, fun _ => true⟩)) fun _ =>
      Prod.fst <$> (𝒜 pk (keyPrepare κ).run.1).serve (relay (prepare pk.1.2) early last) ([], []) := by
  unfold toReleased
  refine congrArg _ (funext fun κ => ?_)
  rcases (keyPrepare κ).run with ⟨o, _ | k⟩ <;> rfl
theorem openings_split (d : Vec 6 Fq) (x : Shown) : openings d x = openings d (x.1, none) ++ (x.2.map masked).toList := by
  obtain ⟨v, _ | m⟩ := x
  exacts [(List.append_nil _).symm, rfl]
attribute [local irreducible] openings masked
theorem keyed_le' (hP : Prepares) (o : List (List Fq)) (rho : Rho) (s : Pair) :
    keyed H E 𝒜 o (rho, Common.image (E rho) s) (modq s.1) ≤
      mean (law ((Prod.fst <$> (𝒜 ((rho, E rho), Common.image (E rho) s) o).serve (relay (prepare (E rho)) early last)
        ([], [])).serve (host H (rho, E rho) s) [])) fun z => valid H (.of (rho, E rho) (Common.image (E rho) s)) z.1 *
          ind (¬ ∃ e ∈ z.2, book.out e ∧ book.pair e = (z.1.1, some z.1.2)) := by
  obtain ⟨Φ, hΦ⟩ := hP (E rho)
  refine keyed_le (prepare (E rho)) (K := book) (rd := fun (δ : Draw) r => δ.ready (E rho) r.d)
    (att := fun r m => law (attempt (fixedHash H) (E rho) s r.d (muOf H (.of (rho, E rho) (Common.image (E rho) s)) m)))
    (first := fun r x => openings r.d (x.1, none)) (tail := fun x => x.2.map masked) (fun r m es => ?_) (fun j es => ?_) Φ hΦ
    (fun r m => ?_) _ _
  · have e : (early r m).serve (host H (rho, E rho) s) es =
        ((attempt (fixedHash H) (E rho) s r.d (muOf H (.of (rho, E rho) (Common.image (E rho) s)) m) >>= fun x =>
          pure (x.1.1, es ++ [⟨m, x.1, x.2, false⟩])) >>= fun y => pure (openings r.d (y.1, none), y.2) : Closed _) := rfl
    rw [e, bind_assoc, law_bind]
    exact congrArg _ (funext fun y => law_ret _)
  · refine (law_ret ((openAt j es).1.elim [] masked, (openAt j es).2)).trans (congrArg PMF.pure ?_)
    unfold openAt
    rcases es[j]? with _ | ⟨m, ⟨v, _ | x⟩, σ, o⟩ <;> rfl
  · rw [attempt_law, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun δ => ?_)
    simp only [completion, finish_run, Function.comp, ← openings_split]
theorem serve_draw {α β σ Q : Type} {R : Q → Type} (κ : PMF α) (f : α → Prog Q R β) (h : (x : Q) → σ → Closed (R x × σ)) (s : σ)
    (φ : β × σ → ℝ≥0∞) : mean (law ((sample κ >>= f).serve h s)) φ = mean κ fun a => mean (law ((f a).serve h s)) φ :=
  (congrArg (mean · φ) (law_draw κ fun a => (f a).serve h s)).trans (mean_bind _ _ _)
theorem le_released (hP : Prepares) (hG : Generates) :
    law (game H E 𝒜) True ≤ law (Online.Released.game (.plain H E) (toReleased H E 𝒜)) True := by
  rw [game_eq, released_eq, over_key E hG]
  refine mean_mono _ fun rho _ => mean_mono _ fun s _ => ?_
  rw [toReleased_eq, serve_draw]
  refine mean_mono _ fun κ _ => ?_
  cases (keyPrepare κ).run.2 with
  | none => exact zero_le
  | some k => exact keyed_le' H E 𝒜 hP _ rho s
theorem reduces_of (hP : Prepares) (hG : Generates) : Reduces := fun H E 𝒜 => by
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_, fun N h pk => ?_⟩
  · exact le_released H E 𝒜 hP hG
  · rw [toReleased_eq]
    intro κ
    show Prog.Calls _ ((keyPrepare κ).run.2.elim _ _) N
    cases (keyPrepare κ).run.2 with
    | none => trivial
    | some _ =>
      exact calls_bind (n := 0) (calls_serve (calls_relay _ (early := early) (last := last) (o := Online.Released.isStart)
        (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => ⟨le_rfl, fun _ => trivial⟩) (h pk _) _) fun _ => trivial
end Gyre.Circuit.Released
