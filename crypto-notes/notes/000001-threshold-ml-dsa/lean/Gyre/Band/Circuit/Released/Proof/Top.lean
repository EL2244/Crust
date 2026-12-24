import Gyre.Band.Circuit.Released.Statement
import Gyre.Band.Circuit.Proof.Finish
import Gyre.Circuit.Released.Proof.Top
/-! # Wide masks: from the box game to the game with held masks -/
noncomputable section
namespace Gyre.Band.Circuit.Released
open Common hiding law
open Classical
open Gyre.Circuit (Adversary KeyTape keyPrepare keyFinish Circ Generates)
open Gyre.Circuit.Reduce (calls_bind calls_serve)
open Gyre.Circuit.Released (place Log Given relay Book signing closing over_key keyed_le serve_draw calls_relay)
open Gyre.Online (Closed muOf valid law_ret law_bind law_sample)
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal
variable (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary)
attribute [local irreducible] prepare keyPrepare keyFinish finish Circ.run outcome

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
  | some k => simp only [Option.elim, rest, keyed, Gyre.Circuit.Released.verdict]

open Band.Released (Entry openAt)
def book : Book Shown Entry :=
  ⟨fun m x s => ⟨m, x, s, false⟩, fun e => { e with opened := true }, (·.shown), fun e => (e.msg, e.sig), (·.opened),
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
abbrev Replies := Two (fun _ : Empty => Unit) Band.Released.Call.Reply
/-- The host of the game with held masks. -/
def host (a : Rho × Mat) (s : Pair) : (x : Empty ⊕ Band.Released.Call) → List Entry → Closed (Replies x × List Entry)
  | .inl y, es => (·, es) <$> call y
  | .inr (.inl (d, m)), es => do
    let r ← attempt (fixedHash H) a.2 s d (← digest (fixedHash H) (.of a (Common.image a.2 s)) m)
    pure (Band.Released.early r.1, es ++ [⟨m, r.1, r.2, false⟩])
  | .inr (.inr i), es => pure (openAt i es)
theorem released_prog (B : Band.Released.Forger (.plain H E)) : Band.Released.game (.plain H E) B =
    (sample (unif Rho) >>= fun rho => sample Stock.key >>= fun s =>
      (B ((rho, E rho), Common.image (E rho) s)).serve (host H (rho, E rho) s) [] >>=
        closing H (.of (rho, E rho) (Common.image (E rho) s))
          fun z => ¬ ∃ e ∈ z.2, e.opened ∧ e.msg = z.1.1 ∧ e.sig = some z.1.2 : Closed Prop) := by
  refine congrArg (Prog.draw (unif Rho)) (funext fun rho => congrArg (Prog.draw Stock.key) (funext fun s => ?_))
  refine congrArg₂ (fun h k => (Prog.serve h (B ((rho, E rho), Common.image (E rho) s)) [] >>= k : Closed Prop))
    (funext fun x => funext fun es => ?_) rfl
  rcases x with y | ⟨d, m⟩ | i <;> rfl
theorem released_eq (B : Band.Released.Forger (.plain H E)) : law (Band.Released.game (.plain H E) B) True =
    mean (unif Rho) fun rho => mean Stock.key fun s =>
      mean (law ((B ((rho, E rho), Common.image (E rho) s)).serve (host H (rho, E rho) s) [])) fun z =>
        valid H (.of (rho, E rho) (Common.image (E rho) s)) z.1 *
          ind (¬ ∃ e ∈ z.2, book.out e ∧ book.pair e = (z.1.1, some z.1.2)) := by
  rw [released_prog, ← mean_ind_true, law_bind, law_sample, mean_bind]
  refine congrArg _ (funext fun rho => ?_)
  rw [law_bind, law_sample, mean_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [Gyre.Circuit.Released.verdict]
  simp only [book, Prod.mk.injEq]
def early (r : Ready Fq) (m : Bytes) : Prog (Empty ⊕ Band.Released.Call) Replies (List (List Fq)) :=
  (fun v => openings r.d (v.1, v.2, none)) <$> call (R := Replies) (.inr (.inl (r.d, m)))
def last (j : ℕ) : Prog (Empty ⊕ Band.Released.Call) Replies (List Fq) := (·.elim [] masked) <$> call (R := Replies) (.inr (.inr j))
theorem toReleased_eq (pk : Online.Key) : toReleased H E 𝒜 pk = sample (unif (KeyTape Fq)) >>= fun κ =>
    (keyPrepare κ).run.2.elim (pure ([], ⟨[], 0, fun _ => true⟩)) fun _ =>
      Prod.fst <$> (𝒜 pk (keyPrepare κ).run.1).serve (relay (prepare pk.1.2) early last) ([], []) := by
  unfold toReleased
  refine congrArg _ (funext fun κ => ?_)
  rcases (keyPrepare κ).run with ⟨o, _ | k⟩ <;> rfl
theorem openings_split (d : Vec 6 Fq) (x : Shown) : openings d x = openings d (x.1, x.2.1, none) ++ (x.2.2.map masked).toList := by
  obtain ⟨v, o, _ | m⟩ := x
  exacts [(List.append_nil _).symm, by simp only [openings, Option.elim, List.append_nil]; rfl]
attribute [local irreducible] openings masked
theorem keyed_le' (hP : Prepares) (o : List (List Fq)) (rho : Rho) (s : Pair) :
    keyed H E 𝒜 o (rho, Common.image (E rho) s) (modq s.1) ≤
      mean (law ((Prod.fst <$> (𝒜 ((rho, E rho), Common.image (E rho) s) o).serve (relay (prepare (E rho)) early last)
        ([], [])).serve (host H (rho, E rho) s) [])) fun z => valid H (.of (rho, E rho) (Common.image (E rho) s)) z.1 *
          ind (¬ ∃ e ∈ z.2, book.out e ∧ book.pair e = (z.1.1, some z.1.2)) := by
  obtain ⟨Φ, hΦ⟩ := hP (E rho)
  refine keyed_le (prepare (E rho)) (K := book) (rd := fun (δ : Draw) r => δ.ready (E rho) r.d)
    (att := fun r m => law (attempt (fixedHash H) (E rho) s r.d (muOf H (.of (rho, E rho) (Common.image (E rho) s)) m)))
    (first := fun r x => openings r.d (x.1, x.2.1, none)) (tail := fun x => x.2.2.map masked) (fun r m es => ?_) (fun j es => ?_) Φ hΦ
    (fun r m => ?_) _ _
  · have e : (early r m).serve (host H (rho, E rho) s) es =
        ((attempt (fixedHash H) (E rho) s r.d (muOf H (.of (rho, E rho) (Common.image (E rho) s)) m) >>= fun x =>
          pure (Band.Released.early x.1, es ++ [⟨m, x.1, x.2, false⟩])) >>= fun y =>
            pure (openings r.d (y.1.1, y.1.2, none), y.2) : Closed _) := rfl
    rw [e, bind_assoc, law_bind]
    exact congrArg _ (funext fun y => law_ret _)
  · refine (law_ret ((openAt j es).1.elim [] masked, (openAt j es).2)).trans (congrArg PMF.pure ?_)
    unfold openAt
    rcases es[j]? with _ | ⟨m, ⟨v, w, _ | x⟩, σ, o⟩ <;> rfl
  · rw [attempt_law, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun δ => ?_)
    simp only [completion, finish_run, Function.comp, ← openings_split]
theorem le_released (hP : Prepares) (hG : Generates) :
    law (game H E 𝒜) True ≤ law (Band.Released.game (.plain H E) (toReleased H E 𝒜)) True := by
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
      exact calls_bind (n := 0) (calls_serve (calls_relay _ (early := early) (last := last) (o := Band.Released.isStart)
        (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => ⟨le_rfl, fun _ => trivial⟩) (h pk _) _) fun _ => trivial
end Gyre.Band.Circuit.Released
