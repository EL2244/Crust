import Gyre.Engine.Proof.SchemeNode
import Gyre.Engine.Proof.SchemeJoin
import Gyre.Engine.Proof.Oracle
/-! # The common game, at a fixed hash, is the watched game around the relay -/
noncomputable section
namespace Gyre.Engine.Scheme
open Common Common.Threshold Gyre.Circuit Classical Finset Function
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat) {α β : Type}

abbrev TabG (p : Setup) := HashIn p → Option (Ext Fq)
abbrev TabA (p : Setup) := (z : Ask p) → Option z.Reply
/-- `H` is a function, and `G` is drawn as it is read. -/
def ground : (x : Oracle p) → TabG p → PMF (Oracle.Ans p x × TabG p)
  | .inl y, T => .pure (H y, T)
  | .inr x, T => match T x with
    | some v => .pure (v, T)
    | none => (unif (Ext Fq)).map fun v => (v, update T x (some v))
theorem fixed_keeps (c : Prog (Oracle p) (Oracle.Ans p) α) (T : TabG p) :
    fixed H (c.serve (keeps (V := fun _ : Bytes => Out) fun _ => unif (Ext Fq)) T) = lawWith (ground H) c T := by
  induction c generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with y | x
    · exact (ih _ T).trans (PMF.pure_bind (H y, T) fun r => lawWith (ground H) (k r.1) r.2).symm
    · show fixed H ((keeps (V := fun _ : Bytes => Out) (fun _ => unif (Ext Fq)) (.inr x) T).bind _) = (ground H (.inr x) T).bind _
      simp only [keeps, ground]
      cases T x with
      | some v => exact (ih v T).trans (PMF.pure_bind (v, T) fun r => lawWith (ground H) (k r.1) r.2).symm
      | none =>
        rw [PMF.bind_map]
        exact congrArg (unif (Ext Fq)).bind (funext fun v => ih v _)
theorem chanceAt_eq (c : Prog (Oracle p) (Oracle.Ans p) Prop) :
    chanceAt H c = (mean (lawWith (ground H) c fun _ => none) fun r => Common.ind r.1).toReal := by
  rw [chanceAt, Env.Pr, aside, Env.law_map, Env.law_fixed, fixed_keeps, ← mean_ind_true, mean_map]
theorem ground_up (c : Prog Bytes (fun _ => Out) α) (T : TabG p) :
    lawWith (ground H) (c.via fun y => call (R := Oracle.Ans p) (.inl y)) T = (fixed H c).map (·, T) := by
  induction c with
  | ret a => exact (PMF.pure_map (·, T) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih => exact (PMF.pure_bind (H x, T) fun r => lawWith (ground H) ((k r.1).via _) r.2).trans (ih _)
def padPart (T : TabA p) : PadIn p → Option Fq := fun x => T (.inr x)
def hashPart (T : TabA p) : TabG p := fun x => T (.inl x)
theorem pads_law (c : Act p Empty (fun _ => Unit) α) (T : TabA p) :
    lawWith (ground H) (c.serve pads (padPart T)) (hashPart T) =
      (lawWith (tableHost Ask.law) c T).map fun r => ((r.1, padPart r.2), hashPart r.2) := by
  rw [lawWith_serve]
  have := lawWith_abs (h := tableHost (Ask.law (p := p))) (fun T : TabA p => (padPart T, hashPart T))
    (h' := fun x (u : (PadIn p → Option Fq) × TabG p) => (lawWith (ground H) (pads x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2))
    (fun x T => ?_) c T
  · rw [← this, PMF.map_comp]; rfl
  rcases x with e | x | x
  · exact e.elim
  · simp only [pads, tableHost, lawWith_map, lawWith_call, ground, hashPart]
    cases hx : T (.inl x) with
    | some v => simp only [PMF.pure_map]
    | none =>
      simp only [PMF.map_comp, Ask.law]
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (Prod.ext (funext fun y => ?_) (funext fun y => ?_)))
      · simp [padPart]
      · by_cases e : y = x
        · subst e; simp [hashPart]
        · simp [hashPart, e]
  · simp only [pads, tableHost, padPart]
    cases hx : T (.inr x) with
    | some v => simp only [lawWith_pure, PMF.pure_map]
    | none =>
      simp only [lawWith_map, lawWith_sample, PMF.map_comp, Ask.law]
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (Prod.ext (funext fun y => ?_) (funext fun y => ?_)))
      · by_cases e : y = x
        · subst e; simp [padPart]
        · simp [padPart, e]
      · simp [hashPart]
theorem perform_law (ω : Coins p) (x : Option (Move p)) (s : State p) (T : TabA p) :
    lawWith (ground H) (perform E x (ω, s, padPart T)) (hashPart T) =
      (lawWith (tableHost Ask.law) (watch E H plainHook ω x (s, ())) T).map
        fun r => ((r.1.1, ω, r.1.2.1, padPart r.2), hashPart r.2) := by
  obtain ⟨H', a, b⟩ := (reading_spec (E := E) (plainHook (p := p)) ω x (s, ())).2 H
  simp only [perform]
  rw [lawWith_seq, ground_up, a, PMF.pure_map, PMF.pure_bind, lawWith_map]
  dsimp only
  rw [b, pads_law, PMF.map_comp]
  rfl
theorem serve_perform (ω : Coins p) (c : Prog (Option (Move p)) (fun _ => Seen p) α) (s : State p) (T : TabA p) :
    lawWith (ground H) (c.serve (perform E) (ω, s, padPart T)) (hashPart T) =
      (lawWith (tableHost Ask.law) (c.serve (watch E H plainHook ω) (s, ())) T).map
        fun r => ((r.1.1, ω, r.1.2.1, padPart r.2), hashPart r.2) := by
  induction c generalizing s T with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s T)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih =>
    show lawWith _ (Prog.bind _ _) _ = (lawWith _ (Prog.bind _ _) _).map _
    rw [lawWith_bind, lawWith_bind, perform_law, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih _ _ _)

abbrev Kept (p : Setup) (E : Rho → Mat) := Log (scheme p E) × (Party p → ℕ → Option ℕ)
abbrev config (ω : Coins p) (g : Kept p E) (s : State p) (T : TabA p) : Config (scheme p E) := ⟨g.1, g.2, ω, s, padPart T⟩
theorem answer_law (ω : Coins p) (x : Threshold.Move (scheme p E)) (g : Kept p E) (s : State p) (T : TabA p) :
    lawWith (ground H) ((model p E).answer x (config E ω g s T)) (hashPart T) =
      (lawWith (tableHost Ask.law) ((relay E H x g).serve (watch E H plainHook ω) (s, ())) T).map
        fun r => ((r.1.1.1, config E ω r.1.1.2 r.1.2.1 r.2), hashPart r.2) := by
  cases x with
  | oracle y =>
    rcases y with y | y
    · simp only [Model.answer, relay, lawWith_map, lawWith_call, ground, serve_pure, lawWith_pure, PMF.pure_map]
    · simp only [Model.answer, relay, lawWith_map, lawWith_call, ground, serve_map, serve_call, watch, answer, hashG, tableHost,
        hashPart, PMF.map_comp]
      have e : ∀ v : Ext Fq, Ext.read ((List.ofFn v).getD · 0) 0 = v := fun v => funext fun k => by
        rw [Ext.read, zero_add, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      cases hx : T (.inl y) with
      | some v => simp only [PMF.pure_map, comp_def, e]
      | none =>
        simp only [PMF.map_comp, comp_def, e, Ask.law]
        refine congrArg (PMF.map · _) (funext fun v => Prod.ext (Prod.ext rfl ?_) (funext fun z => ?_))
        · simp only [config]; congr 3; funext z; simp [padPart]
        · by_cases e : z = y
          · subst e; simp [hashPart]
          · simp [hashPart, e]
  | step i run x =>
    simp only [Model.answer, relay, Model.static, true_and]
    by_cases hc : ¬ g.1.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.1.Started i run t)
    · rw [if_pos hc, if_pos hc]
      have e : ((scheme p E).step i run x () (g.2 i)).serve ((scheme p E).link g.1.Corrupt i) (ω, s, padPart T) =
          (act E i run x (g.2 i)).serve (perform E) (ω, s, padPart T) := by
        refine (serve_via _ _ _ _).trans (congrArg (fun h => Prog.serve h _ _) (funext fun y => funext fun z => ?_))
        rw [serve_call]
        exact congrArg (perform E · z) (if_pos ⟨i, rfl, hc.1⟩)
      refine (lawWith_sample_seq _ _ _ _).trans ((PMF.pure_bind _ _).trans ?_)
      rw [lawWith_seq]
      refine (congrArg (PMF.bind · _) ((congrArg (lawWith _ · _) e).trans (serve_perform H E ω _ s T))).trans ?_
      rw [serve_map, lawWith_map, PMF.map_comp, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure ?_)
      dsimp only [comp, config]
      congr!
    · rw [if_neg hc, if_neg hc]
      simp only [serve_pure, lawWith_pure, PMF.pure_map]
  | corrupt i =>
    simp only [Model.answer, relay, Model.static, false_and, if_false, serve_pure, lawWith_pure, PMF.pure_map]
  | ideal c x =>
    simp only [Model.answer, relay]
    by_cases hc : ∀ i ∈ c, g.1.Corrupt i
    · have e : ¬ ∃ i ∈ c, ¬ g.1.Corrupt i := fun ⟨i, hi, h⟩ => h (hc i hi)
      rw [if_pos hc, if_pos hc, if_neg e, lawWith_map, perform_law]
      refine Eq.symm ((congrArg (fun c => (lawWith _ c T).map _) ((serve_map ..).trans (congrArg _ (serve_call ..)))).trans ?_)
      rw [lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
    · rw [if_neg hc, if_neg hc]
      simp only [serve_pure, lawWith_pure, PMF.pure_map]
theorem serve_law (ω : Coins p) (c : Prog (Threshold.Move (scheme p E)) Threshold.Move.Reply α) (g : Kept p E) (s : State p) (T : TabA p) :
    lawWith (ground H) (c.serve (model p E).answer (config E ω g s T)) (hashPart T) =
      (lawWith (tableHost Ask.law) ((c.serve (relay E H) g).serve (watch E H plainHook ω) (s, ())) T).map
        fun r => ((r.1.1.1, config E ω r.1.1.2 r.1.2.1 r.2), hashPart r.2) := by
  induction c generalizing g s T with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b g s T)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih =>
    show lawWith _ (Prog.bind _ _) _ = (lawWith _ (Prog.serve _ (relay E H x g >>= _) _) _).map _
    rw [lawWith_bind, answer_law, serve_seq, lawWith_seq, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih _ _ _ _)
end Gyre.Engine.Scheme
