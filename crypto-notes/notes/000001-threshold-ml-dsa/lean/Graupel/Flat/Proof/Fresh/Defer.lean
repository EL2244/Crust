import Graupel.Flat.Statement.Reductions.Signer
import Common.Hops.Proof.On
import Common.Hops.Proof.HiddenBase
/-! # Flat Graupel: data that an attempt draws when it is fixed may be drawn when it opens -/
noncomputable section
namespace Graupel.Flat.Signer.Anew
open Classical Function Common Common.Hop
open Common.Hop.Key (avg_bind' avg_comm)
open Graupel.Proof.Sign (Caps)
open scoped ENNReal

section
variable {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞}
  {h' : (x : Q) → τ → PMF (R x × τ)} {fin' : α → τ → ℝ≥0∞} (Fair : (σ → ℝ≥0∞) → Prop)
/-- A property of functions on states that means and steps keep holds for the value of each program. -/
theorem val_fair (mean : ∀ (β : Type) (q : PMF β) (F : β → σ → ℝ≥0∞), (∀ b, Fair (F b)) → Fair fun s => avg q (F · s))
    (last : ∀ a, Fair (fin a)) (step : ∀ x (F : R x × σ → ℝ≥0∞), (∀ r, Fair fun s => F (r, s)) → Fair fun s => avg (h x s) F)
    (p : Prog Q R α) : Fair (val h fin p) := by
  induction p with
  | ret a => exact (funext (val_ret h fin a)).symm ▸ last a
  | draw q k ih => exact (funext (val_draw h fin q k)).symm ▸ mean _ q _ ih
  | ask x k ih => exact (funext (val_ask h fin x k)).symm ▸ step x _ ih
/-- Two hosts that give each such function one mean give each program one value. -/
theorem val_same (proj : τ → σ) (fair : ∀ p : Prog Q R α, Fair (val h fin p)) (last : ∀ a t, fin' a t = fin a (proj t))
    (step : ∀ x t (F : R x × σ → ℝ≥0∞), (∀ r, Fair fun s => F (r, s)) →
      avg (h' x t) (fun r => F (r.1, proj r.2)) = avg (h x (proj t)) F)
    (p : Prog Q R α) : ∀ t, val h' fin' p t = val h fin p (proj t) := by
  induction p with
  | ret a => intro t; rw [val_ret, val_ret, last]
  | draw q k ih => intro t; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b t)
  | ask x k ih =>
    intro t; rw [val_ask, val_ask, ← step x t _ fun r => fair (k r)]
    exact congrArg _ (funext fun r => ih r.1 r.2)
end

variable {Q Z β γ ρ δ δ' σ κ : Type} {R : Q → Type} {V : Z → Type}
/-- Data, and a distribution from which the opening draws them anew. -/
abbrev Slot (δ : Type) := δ × PMF δ
def sure (d : δ) : Slot δ := (d, .pure d)
def stageMap (f : δ → δ') : Stage δ → Stage δ'
  | .new => .new | .fixed d => .fixed (f d) | .opened μ d => .opened μ (f d) | .told μ d => .told μ (f d) | .over => .over
def triesMap (f : δ → δ') (t : Tries β δ) : Tries β δ' := ⟨t.blocks, t.used, fun τ => stageMap f (t.stage τ), t.freed⟩
theorem map_put (f : δ → δ') (t : Tries β δ) (τ x) : triesMap f (t.put τ x) = (triesMap f t).put τ (stageMap f x) := by
  simp only [triesMap, Tries.put, Tries.mk.injEq, true_and, and_true]
  exact comp_update (stageMap f) t.stage τ x
theorem put_put (t : Tries β δ) (τ x y) : (t.put τ x).put τ y = t.put τ y := by simp only [Tries.put, update_idem]
theorem put_self (t : Tries β δ) (τ) : t.put τ (t.stage τ) = t := by simp only [Tries.put, update_eq_self]
theorem put_stage (t : Tries β δ) (τ x) : (t.put τ x).stage τ = x := update_self ..
theorem put_other (t : Tries β δ) {τ τ' : Name} (h : τ' ≠ τ) (x) : (t.put τ x).stage τ' = t.stage τ' := update_of_ne h ..
theorem put_comm (t : Tries β δ) {τ τ' : Name} (h : τ' ≠ τ) (x y) : (t.put τ x).put τ' y = (t.put τ' y).put τ x := by
  simp only [Tries.put, update_comm h]
/-- The attempt that a call names. -/
def nameOf : Call Z γ → Option Name
  | .use (.fix x) => x.τ | .use (.opens τ ..) => τ | .use (.tell τ _) => τ | .use (.close x) => x.τ | _ => none

variable (c : Code R V β γ ρ δ σ) (C : Caps) (pk : PK)
/-- The call fix is answered on the block b. -/
def Ready (x : Fix) (t : Tries β δ) (b : β) : Prop :=
  t.blocks[x.no]? = some b ∧ t.stage x.τ = .new ∧ (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries
def fixedAt (t : Tries β δ) (x : Fix) (d : δ) : Tries β δ := { t.put x.τ (.fixed d) with used := (x.no, x.k) :: t.used }
theorem serve_fix {x : Fix} {t : Tries β δ} {b : β} (h : Ready C x t b) (s : σ) : c.serve C pk (.use (.fix x)) (t, s) =
    (fun r => (some r.1, fixedAt t x r.2, s)) <$> c.fixes x b s := by
  rw [Code.serve, h.1, h.2.1]; exact if_pos h.2.2
theorem serve_unready {x : Fix} {t : Tries β δ} (h : ∀ b, ¬ Ready C x t b) (s : σ) :
    c.serve C pk (.use (.fix x)) (t, s) = pure (none, t, s) := by
  rw [Code.serve]; split
  · next b e e' => exact if_neg fun u => h b ⟨e, e', u⟩
  · rfl
/-- A call neither reads nor changes the stage of an attempt that it does not name. -/
theorem serve_put {x : Call Z γ} {τ : Name} (h : nameOf x ≠ some τ) (t : Tries β δ) (s : σ) (y : Stage δ) :
    c.serve C pk x (t.put τ y, s) = (fun r => (r.1, r.2.1.put τ y, r.2.2)) <$> c.serve C pk x (t, s) := by
  rcases x with z | x | x | ⟨τ', m, W⟩ | ⟨τ', r⟩ | x
  · simp only [Code.serve, Functor.map_map]
  · simp only [Code.serve, Functor.map_map]
    exact congrArg (· <$> _) (funext fun r => by cases r <;> rfl)
  all_goals have n := fun e => h (congrArg some e)
  · simp only [Code.serve, put_other t n, show (t.put τ y).blocks = t.blocks from rfl, show (t.put τ y).used = t.used from rfl]
    split
    · split_ifs
      · simp only [Functor.map_map, put_comm t n]; rfl
      · rfl
    · rfl
  · simp only [Code.serve, put_other t n]
    split
    · simp only [_root_.map_bind, Functor.map_map, put_comm t n]
    · rfl
  · simp only [Code.serve, put_other t n]
    split
    · split_ifs
      · simp only [Functor.map_map, put_comm t n]
      · rfl
    · rfl
  · simp only [Code.serve, put_other t n]
    split
    · simp only [Functor.map_map, put_comm t n]; rfl
    · rfl

variable (late : Fix → β → PMF (Vec 6 Fq × Slot δ))
/-- The code in which fix draws the reply and a distribution, and the opening draws the data from it. -/
def defer : Code R V β γ ρ (Slot δ) σ where
  ora := c.ora
  hash := c.hash
  more := c.more
  fixes x b _ := sample (late x b)
  opens d μ W s := sample d.2 >>= fun d => (fun r => (r.1, sure r.2.1, r.2.2)) <$> c.opens d μ W s
  tells d r s := Option.map (fun y => (y.1, sure y.2)) <$> c.tells d.1 r s
  closes x d s := c.closes x d.1 s
  frees x d := c.frees x d.1
/-- The value at a state is the mean of the values after the data of one fixed attempt are drawn. -/
def Fair (F : Tries β (Slot δ) × σ → ℝ≥0∞) : Prop := ∀ t s τ d, t.stage τ = .fixed d →
  F (t, s) = avg d.2 fun e => F (t.put τ (.fixed (sure e)), s)
variable (g : (z : Q) → R z)
theorem fixed_sample {α : Type} (p : PMF α) : fixed g (sample p : Prog Q R α) = p := PMF.bind_pure p
theorem fair_step (x : Call Z γ) (F : x.Reply V ρ × Tries β (Slot δ) × σ → ℝ≥0∞) (h : ∀ r, Fair fun s => F (r, s)) :
    Fair fun s => avg (fixed g ((defer c late).serve C pk x s)) F := fun t s τ d e => by
  by_cases n : nameOf x = some τ
  · rcases x with z | x | x | ⟨τ', m, W⟩ | ⟨τ', r⟩ | x
    · cases n
    · cases n
    all_goals obtain rfl := Option.some.inj n
    · have no (t : Tries β (Slot δ)) (d) (e : t.stage x.τ = .fixed d) (b) : ¬ Ready C x t b := fun r => by
        cases r.2.1.symm.trans e
      simp only [serve_unready _ C pk (no t d e), serve_unready _ C pk (no _ _ (put_stage ..)), fixed_pure, avg_pure]
      exact h none t s _ d e
    · simp only [Code.serve, e, put_stage, defer, fixed_bind, fixed_map, fixed_sample, avg_bind', avg_map, comp_def, put_put, sure,
        avg_pure]
      exact avg_comm ..
    · simp only [Code.serve, e, put_stage, fixed_pure, avg_pure]; exact h none t s _ d e
    · simp only [Code.serve, e, put_stage, fixed_pure, avg_pure]; exact h none t s _ d e
  · have own := serve_put (defer c late) C pk n t s (t.stage τ)
    rw [put_self] at own
    simp only [serve_put _ C pk n]
    rw [own]
    simp only [fixed_map, avg_map, comp_def]
    rw [avg_comm]
    refine congrArg _ (funext fun r => (h r.1 _ _ τ d ((put_stage ..).trans e)).trans ?_)
    simp only [put_put]
theorem fair_val {α : Type} {fin : α → List Bytes × σ → ℝ≥0∞} (p : Prog (Call Z γ) (Call.Reply V ρ) α) :
    Fair (val (fun x s => fixed g ((defer c late).serve C pk x s)) (fun a s => fin a (s.1.freed, s.2)) p) :=
  val_fair Fair (fun _ _ _ h t s τ d e => (congrArg _ (funext fun b => h b t s τ d e)).trans (avg_comm ..))
    (fun _ _ _ _ _ _ => (avg_const ..).symm) (fair_step c C pk late g) p
variable (split : ∀ x b s, fixed g (c.fixes x b s) = (late x b).bind fun y => y.2.2.map (y.1, ·))
include split
theorem same_step (x : Call Z γ) (t : Tries β δ × σ) (F : x.Reply V ρ × Tries β (Slot δ) × σ → ℝ≥0∞)
    (h : ∀ r, Fair fun s => F (r, s)) : avg (fixed g (c.serve C pk x t)) (fun r => F (r.1, triesMap sure r.2.1, r.2.2)) =
      avg (fixed g ((defer c late).serve C pk x (triesMap sure t.1, t.2))) F := by
  obtain ⟨t, s⟩ := t
  have stage (τ) : (triesMap sure t).stage τ = stageMap sure (t.stage τ) := rfl
  rcases x with z | x | x | ⟨τ, m, W⟩ | ⟨τ, r⟩ | x
  · simp only [Code.serve, fixed_map, avg_map]; rfl
  · simp only [Code.serve, fixed_map, avg_map]
    exact congrArg _ (funext fun r => by cases r <;> rfl)
  · by_cases r : ∃ b, Ready C x t b
    · obtain ⟨b, r⟩ := r
      have r' : Ready C x (triesMap sure t) b := ⟨r.1, (stage _).trans (congrArg _ r.2.1), r.2.2⟩
      rw [serve_fix _ C pk r, serve_fix _ C pk r']
      simp only [defer, fixed_map, split, fixed_sample, avg_map, avg_bind', comp_def]
      refine congrArg _ (funext fun y => ((h (some y.1) (fixedAt (triesMap sure t) x y.2) s x.τ y.2 (update_self ..)).trans ?_).symm)
      refine congrArg _ (funext fun e => congrArg (fun t => F (some y.1, t, s)) ?_)
      have := map_put sure t x.τ (.fixed e)
      simp only [fixedAt, triesMap, Tries.put, update_idem, Tries.mk.injEq, true_and, and_true] at this ⊢
      exact this.symm
    · have r' (b) : ¬ Ready C x (triesMap sure t) b := fun u => r ⟨b, u.1, by
        have := (stage _).symm.trans u.2.1
        revert this; cases t.stage x.τ <;> simp [stageMap], u.2.2⟩
      rw [serve_unready _ C pk (not_exists.1 r), serve_unready _ C pk r']
      simp only [fixed_pure, avg_pure]
  · cases e : t.stage τ <;> simp only [Code.serve, e, stage, stageMap, fixed_pure, avg_pure]
    simp only [defer, sure, fixed_bind, fixed_map, fixed_sample, avg_bind', avg_map, comp_def, avg_pure, map_put, stageMap]
  · cases e : t.stage τ <;> simp only [Code.serve, e, stage, stageMap, fixed_pure, avg_pure]
    split_ifs
    · simp only [defer, sure, fixed_map, avg_map, comp_def, map_put]
      exact congrArg _ (funext fun y => by cases y <;> rfl)
    · simp only [fixed_pure, avg_pure]
  · cases e : t.stage x.τ <;> simp only [Code.serve, e, stage, stageMap, fixed_pure, avg_pure]
    simp only [defer, sure, fixed_map, avg_map, comp_def]
    refine congrArg _ (funext fun y => congrArg (fun t => F (some y.1, t, y.2)) ?_)
    have := map_put sure t x.τ .over
    simp only [triesMap, Tries.put, Tries.mk.injEq, true_and, and_true] at this ⊢
    exact ⟨this, rfl⟩
/-- The run of a code has the value of the run with late draws. -/
theorem val_defer {α : Type} (fin : α → List Bytes × σ → ℝ≥0∞) (p : Prog (Call Z γ) (Call.Reply V ρ) α) (s : σ) :
    val (fun x s => fixed g (c.serve C pk x s)) (fun a s => fin a (s.1.freed, s.2)) p (.start, s) =
      val (fun x s => fixed g ((defer c late).serve C pk x s)) (fun a s => fin a (s.1.freed, s.2)) p (.start, s) :=
  val_same Fair (fun t : Tries β δ × σ => (triesMap sure t.1, t.2)) (fair_val c C pk late g) (fun _ _ => rfl)
    (same_step c C pk late g split) p (.start, s)
end Graupel.Flat.Signer.Anew
