import Rime.Mldsa87.Proof.EndPlantLaw
import Rime.Mldsa87.Proof.ToolBlend
import Rime.Proof.Oracle.Lifted.PadGamePFix
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Tool Rime.Kit
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn α : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

theorem val_carry {Q σ ω : Type} {R : Q → Type} (h : ω → (x : Q) → σ → PMF (R x × σ)) (fin : ω → α → σ → ℝ≥0∞)
    (p : Prog Q R α) (w : ω) (s : σ) :
    Hop.val (fun x st => (h st.1 x st.2).map fun r => (r.1, (st.1, r.2))) (fun a st => fin st.1 a st.2) p (w, s) =
      Hop.val (h w) (fin w) p s := by
  induction p generalizing s with
  | ret a => rw [val_ret, val_ret]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => rw [val_ask, val_ask, avg_map]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem fixed_startOf {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (real guard : Bool) :
    fixed g (startOf T real guard : Prog Z V _) =
      (unif Whole).bind fun ω => (startLaw (ρ := ρ) real guard).map fun y => (y.1, ω, y.2) := by
  simp only [startOf, startLaw, fixed_bind, fixed_sample, fixed_pure, PMF.map_bind]
  refine congrArg _ (funext fun ω => congrArg _ (funext fun i => ?_))
  rw [PMF.map_comp]; exact (PMF.bind_pure_comp _ _)

variable (g : (z : Deep ρ T) → z.Ans Cn)
def entVal (b : Bool) (a : Place ρ T) : EntV ρ :=
  let s := g (.seed a); let c := g (.coins a); let o := fun k => g (.own a k); let d := a.2.1
  if b ∧ Fit O d then (fun k => (s k).1, fun k => (s k).2, c, o, fun k => (chalW a.1 d c o k).map fun ch =>
      if g (.fail a) k then none else some (g (.zed a k (s k).1 ch)))
  else let op (k : Fin ρ.K) := (chalW a.1 d c o k).map fun ch => O.sum d.A #d.a.H ch d.a.e (d.offset k ch) (d.a.d k) (g (.dice a) k)
    (fun k => (op k).elim (s k).1 (·.1), fun k => (s k).2, c, o, fun k => (op k).map (·.2))
theorem fixed_entRoute (b : Bool) (a : Place ρ T) : fixed g (entRoute O b a) = .pure (entVal O g b a) := by
  unfold entRoute entVal
  simp only [deep, fixed_bind]
  rw [show fixed g (call (Deep.seed a) : Y ρ T Cn _) = .pure (g (.seed a)) from rfl, PMF.pure_bind,
    show fixed g (call (Deep.coins a) : Y ρ T Cn _) = .pure (g (.coins a)) from rfl, PMF.pure_bind,
    fixed_each (v := fun k => g (.own a k)) fun k => rfl, PMF.pure_bind]
  split_ifs with h
  · rw [fixed_bind, show fixed g (call (Deep.fail a) : Y ρ T Cn _) = .pure (g (.fail a)) from rfl, PMF.pure_bind, fixed_bind,
      fixed_each (v := fun k => (chalW a.1 a.2.1 (g (.coins a)) (fun k => g (.own a k)) k).elim 0 fun ch =>
        g (.zed a k (g (.seed a) k).1 ch)) fun k => by
          cases chalW a.1 a.2.1 (g (.coins a)) (fun k => g (.own a k)) k <;> rfl, PMF.pure_bind, fixed_pure]
    congr 1; refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun k => ?_))))
    dsimp only
    cases e : chalW a.1 a.2.1 (g (.coins a)) (fun k => g (.own a k)) k <;> simp [e]
  · rw [fixed_bind, show fixed g (call (Deep.dice a) : Y ρ T Cn _) = .pure (g (.dice a)) from rfl, PMF.pure_bind, fixed_pure]
def entHome : Deep ρ T → EQ ρ T → Prop
  | .seed a, c | .coins a, c | .own a _, c | .dice a, c | .fail a, c | .zed a .., c => c = .inl a
  | .old (.f y), c => c = .inr y
  | _, _ => False
def entRoutes (b : Bool) : (c : EQ ρ T) → Y ρ T Cn (Two (fun _ : Place ρ T => EntV ρ) (fun _ : Bytes => Out) c)
  | .inl a => entRoute O b a
  | .inr y => deep (.old (.f y))
def entPull (b : Bool) : (c : EQ ρ T) → Two (fun _ : Place ρ T => EntV ρ) (fun _ : Bytes => Out) c
  | .inl a => entVal O g b a
  | .inr y => g (.old (.f y))
def tabsE (ω : Whole) (b : Bool) : Tabs ρ T where
  γ h := ω.1 h
  base y := if y.length = 64 then ω.2 (toB64 y) else g (.old (.f y))
  u d tk mu := (entVal O g b (ω, d, tk, mu)).1
  offs d tk mu := (entVal O g b (ω, d, tk, mu)).2.1
  coins d tk mu := (entVal O g b (ω, d, tk, mu)).2.2.1
  own d tk mu := (entVal O g b (ω, d, tk, mu)).2.2.2.1
  may _ := True
  plants := True
  stops := True
  halt d tk mu l := (each ρ.K fun _ => Constants.coin O.φ).map fun fail =>
    decide (l ∧ ∃ k, ((entVal O g b (ω, d, tk, mu)).2.2.2.2 k).elim (fail k) Option.isNone)
  sums d tk mu p := keptZ d (entVal O g b (ω, d, tk, mu)).2.2.2.2 p

theorem nodraw_entRoute (b : Bool) (a : Place ρ T) : NoDraw (entRoute O b a) := by
  unfold entRoute
  refine nodraw_bind (fun _ => trivial) fun s => nodraw_bind (fun _ => trivial) fun c =>
    nodraw_bind (nodraw_each fun _ => fun _ => trivial) fun o => ?_
  dsimp only
  split_ifs
  · refine nodraw_bind (fun _ => trivial) fun fl => nodraw_bind (nodraw_each fun k => ?_) fun _ => trivial
    exact (fun o : Option Challenge => by cases o; exacts [trivial, fun _ => trivial] :
      ∀ o : Option Challenge, NoDraw (o.elim (pure 0 : Y ρ T Cn Pair) fun ch => deep (.zed a k (s k).1 ch))) _
  · exact nodraw_bind (fun _ => trivial) fun _ => trivial
theorem within_entRoute (b : Bool) (a : Place ρ T) : Within (entHome · (.inl a)) (entRoute O b a) := by
  unfold entRoute
  refine within_bind (within_call rfl) fun s => within_bind (within_call rfl) fun c =>
    within_bind (within_each fun _ => within_call rfl) fun o => ?_
  dsimp only
  split_ifs
  · refine within_bind (within_call rfl) fun fl => within_bind (within_each fun k => ?_) fun _ => trivial
    exact (fun o : Option Challenge => by cases o; exacts [trivial, within_call rfl] :
      ∀ o : Option Challenge, Within (entHome · (.inl a)) (o.elim (pure 0 : Y ρ T Cn Pair) fun ch => deep (.zed a k (s k).1 ch))) _
  · exact within_bind (within_call rfl) fun _ => trivial
def entGame (b real guard : Bool) (w : Win) (B : Caller ρ T) : Y ρ T Cn Bool :=
  (play (startOf T real guard) (fun x s => (fun r => (r.1, (s.1, r.2))) <$> engine O (entSrc O s.1) x s.2)
    (fun o s => close (entSrc O s.1) w o s.2) B).via (entRoutes O b)
theorem chance_entGame (b real guard : Bool) (w : Win) (B : Caller ρ T) :
    (entries (entLaw O b)).chance ((toEntries T O real guard w).run B) =
      (lazy (Deep.law O) (entGame O b real guard w B) (fun _ => none) true).toReal := by
  rw [chance_entries, entGame, lazy_route (entRoutes O b) entHome (fun c => ?_) (fun c => ?_) (fun y c c' h h' => ?_)
    (fun c => ?_)]
  · show _ = ((lazy (laws (entLaw O b) fun _ => unif Out) (play _ _ _ B) fun _ => none) true).toReal
    rw [Layer.run, aside, ← PadGame.lazy_two]
    exact congrArg (fun ν => ((lazy ν _ fun _ => none) true).toReal) (funext fun c => by cases c <;> rfl)
  · rcases c with a | y
    exacts [nodraw_entRoute O b a, fun _ => trivial]
  · rcases c with a | y
    exacts [within_entRoute O b a, within_call rfl]
  · rcases y with z | a | a | ⟨a, _⟩ | a | a | ⟨a, _, _, _⟩ | _
    all_goals first | exact h.trans h'.symm | skip
    · rcases z with y' | _ | _ | _ | _ | _
      all_goals first | exact h.trans h'.symm | exact h.elim
    · exact h.elim
  · rcases c with a | y
    exacts [lazy_entRoute O b a, lazy_call_fresh _ _]
theorem fixed_entRoutes (b : Bool) (c : EQ ρ T) : fixed g (entRoutes O b c) = .pure (entPull O g b c) := by
  rcases c with a | y
  exacts [fixed_entRoute O g b a, rfl]
theorem gives_entSrc (b : Bool) (ω : Whole) (sl : Slots ρ T) :
    Gives (entSrc O ω) (entPull O g b) (tabsE O g ω b) sl := by
  have ent (tk d mu) : fixed (entPull O g b) (eEntry ω tk d mu) = .pure (entVal O g b (ω, d, tk, mu)) := rfl
  have side (y : Bytes) : fixed (entPull O g b) (eSide (ρ := ρ) (T := T) y) = .pure (g (.old (.f y))) := rfl
  have place (y : Bytes) : (tabsE O g ω b).place sl y = if y.length = 1088 then (named (fun h => ω.1 h) sl (toDig y)).bind
      fun a => (spotE a.2 (toDig y) (entVal O g b (ω, a.2, a.1, toDig y)) y).map (entVal O g b (ω, a.2, a.1, toDig y)).2.2.2.1
      else none := by
    unfold Tabs.place; split_ifs
    · exact congrArg _ (funext fun a => if_pos trivial)
    · rfl
  have read (y : Bytes) : (tabsE O g ω b).read sl y = ((tabsE O g ω b).place sl y).getD ((tabsE O g ω b).base y) :=
    if_pos trivial
  refine ⟨fun h => rfl, fun y => ?_, fun y => ?_, fun tk d _ mu => ?_, fun tk d _ mu => ?_, fun tk d _ mu => ?_,
    fun tk d _ mu l => ?_, fun tk d _ mu p => ?_, fun _ _ => rfl, Iff.rfl⟩
  · rw [read, place]
    by_cases e : y.length = 64
    · simp only [entSrc, if_pos e, if_neg (show y.length ≠ 1088 by omega), Option.getD_none, tabsE]; rfl
    have base : (tabsE O g ω b).base y = g (.old (.f y)) := if_neg e
    simp only [entSrc, if_neg e, base]
    by_cases f : y.length = 1088
    · simp only [if_pos f]
      cases named (fun h => ω.1 h) sl (toDig y) with
      | none => exact side y
      | some a =>
        simp only [Option.elim, Option.bind_some]
        rw [fixed_bind, ent, PMF.pure_bind]
        cases spotE a.2 (toDig y) (entVal O g b (ω, a.2, a.1, toDig y)) y with
        | none => exact side y
        | some k => rfl
    · simp only [if_neg f, Option.getD_none]; exact side y
  · rw [place]
    by_cases f : y.length = 1088
    · simp only [entSrc, if_pos f]
      cases named (fun h => ω.1 h) sl (toDig y) with
      | none => rfl
      | some a =>
        simp only [Option.elim, Option.bind_some]
        rw [fixed_map, ent, PMF.pure_map]
        simp only [ne_eq, Option.map_eq_none_iff]
    · simp only [entSrc, if_neg f]; rfl
  · show fixed _ ((·.1) <$> eEntry ω tk d mu) = _
    rw [fixed_map, ent, PMF.pure_map]; rfl
  · show fixed _ ((·.2.1) <$> eEntry ω tk d mu) = _
    rw [fixed_map, ent, PMF.pure_map]; rfl
  · show fixed _ ((·.2.2.1) <$> eEntry ω tk d mu) = _
    rw [fixed_map, ent, PMF.pure_map]; rfl
  · show fixed _ (eEntry ω tk d mu >>= _) = _
    rw [fixed_bind, ent, PMF.pure_bind, fixed_map, fixed_sample]; rfl
  · show fixed _ (eEntry ω tk d mu >>= _) = _
    rw [fixed_bind, ent, PMF.pure_bind, fixed_sample]; rfl
theorem fixed_entGame (b real guard : Bool) (w : Win) (B : Caller ρ T) :
    fixed g (entGame O b real guard w B) true = avg (unif Whole) fun ω => avg (startLaw real guard) fun y =>
      Hop.val (step O (tabsE O g ω b)) (win (tabsE O g ω b) w) (B y.1) y.2 := by
  rw [entGame, fixed_via _ (fixed_entRoutes O g b), play, fixed_bind, fixed_startOf, bind_true, avg_bind]
  refine congrArg (avg (unif Whole)) (funext fun ω => ?_)
  rw [avg_map]
  refine congrArg (avg (startLaw real guard)) (funext fun y => ?_)
  dsimp only [comp]
  refine (fixed_run (entPull O g b) (fun x s => (fun r => (r.1, (s.1, r.2))) <$> engine O (entSrc O s.1) x s.2)
    (fun o s => close (entSrc O s.1) w o s.2) (B y.1) (ω, y.2)).trans ?_
  rw [← val_carry (fun ω => step O (tabsE O g ω b)) (fun ω => win (tabsE O g ω b) w)]
  have h1 : (fun (x : Call ρ T) (st : Whole × State ρ T) => fixed (entPull O g b)
      ((fun r => (r.1, (st.1, r.2))) <$> engine O (entSrc O st.1) x st.2)) =
      fun x st => (step O (tabsE O g st.1 b) x st.2).map fun r => (r.1, (st.1, r.2)) := by
    funext x st; rw [fixed_map, fixed_engine O (gives_entSrc O g b st.1 st.2.slots)]
  have h2 : (fun (a : Dig × Bytes) (st : Whole × State ρ T) => fixed (entPull O g b) (close (entSrc O st.1) w a st.2) true) =
      fun a st => win (tabsE O g st.1 b) w a st.2 := by
    funext a st; rw [fixed_close (gives_entSrc O g b st.1 st.2.slots)]; exact win_pure _ _ _ _
  rw [h1, h2]
end Rime.Mldsa87.Ideal
