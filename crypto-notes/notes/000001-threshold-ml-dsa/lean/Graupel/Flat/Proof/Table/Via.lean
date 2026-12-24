import Graupel.Flat.Proof.Plan.Lower
import Graupel.LockHides.Proof.Count
/-! # Flat Graupel: the signer's code through a route of its calls -/
noncomputable section
namespace Graupel.Flat.Signer.Routes
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Held Fine)
export Graupel.Proof.Sign.Table (via_each via_digest via_verify via_sample via_call via_via via_self avg_then avg_comm avg_prod
  lazy_sample lazy_call put put_ne put_same fromTable lazy_fromTable run_via tell asked_aside avg_le_of_sets)
variable {Q Q' Z Z' α β γ γ' ρ ρ' δ σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
  (r : (x : Q) → Prog Q' R' (R x))

/-- The code with each call answered by r. -/
def routed (c : Code R V β γ ρ δ σ) : Code R' V β γ ρ δ σ where
  ora z s := (c.ora z s).via r
  hash s y := (c.hash s y).via r
  more x n s := (c.more x n s).via r
  fixes x b s := (c.fixes x b s).via r
  opens d μ W s := (c.opens d μ W s).via r
  tells d y s := (c.tells d y s).via r
  closes x d s := (c.closes x d s).via r
  frees := c.frees
variable (C : Caps)
theorem via_code (c : Code R V β γ ρ δ σ) (pk : PK) (x : Call Z γ) (s : Tries β δ × σ) :
    (c.serve C pk x s).via r = (routed r c).serve C pk x s := by
  obtain ⟨t, s⟩ := s
  rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, y⟩ | x
  · exact Hop.via_map ..
  · exact Hop.via_map ..
  all_goals simp only [Code.serve]; split
  · split_ifs
    exacts [Hop.via_map .., rfl]
  · rfl
  · simp only [Hop.via_bind, Hop.via_map, via_digest]; rfl
  · rfl
  · split_ifs
    exacts [Hop.via_map .., rfl]
  · rfl
  · exact Hop.via_map ..
  · rfl
theorem via_forges (c : Code R V β γ ρ δ σ) (pk : PK) (o : Output) (s : Tries β δ × σ) :
    (c.forges pk o s).via r = (routed r c).forges pk o s := by
  rcases o with _ | f
  · rfl
  · simp only [Code.forges, forges, Option.elim, Hop.via_bind, Hop.via_pure, via_digest, via_verify]; rfl
variable (k : Holder)
theorem via_picked (H : Bytes → Prog Q R Out) (d : Try) (o) :
    (picked k H d o).via r = picked k (fun y => (H y).via r) d o := by
  simp only [picked, firstPick, Hop.via_bind, Hop.via_map, Hop.via_pure, via_each]
theorem via_closing (x : Close) (d : Try) (lock : Held → Prog Q R (x.Symbols × σ)) (masks) (s : σ) :
    (closing C x d lock masks s).via r = closing C x d (fun h => (lock h).via r) masks s := by
  unfold closing
  cases d.held
  · rfl
  · simp only [Option.elim]
    split_ifs <;> simp only [Hop.via_bind, Hop.via_map, Hop.via_pure, via_sample]
variable (up : (z : Inner) → Prog Q R z.Ans) (ora : (z : Z) → σ → Prog Q R (V z × σ))
  (more : γ → ℕ → σ → Prog Q R (Option (ρ × List Named × σ)))
theorem routed_real : routed r (real C k up ora more) =
    real C k (fun z => (up z).via r) (fun z s => (ora z s).via r) fun x n s => (more x n s).via r := by
  simp only [routed, real]
  congr 1
  · funext d μ W s
    simp only [Hop.via_bind, Hop.via_map, via_each, via_picked]
  · funext d y s
    simp only [telling]
    split_ifs
    · rfl
    · simp only [repicked, Hop.via_bind, Hop.via_pure, via_each, via_picked]
  · funext x d s
    simp only [via_closing, fullLock, matrices, Hop.via_bind, Hop.via_map, Hop.via_pure, via_each, via_sample]
theorem via_batch (label : (z : Label) → Prog Q R z.Ans) (K : GeneratorSeed) (x : Batch) (n : ℕ) (s : σ) :
    (batch C label K x n s).via r = batch C (fun z => (label z).via r) K x n s := by
  unfold batch
  split_ifs
  · simp only [Hop.via_bind, Hop.via_map, Hop.via_pure, via_sample, via_each]
  · rfl

/-! ## The calls of an attempt read the oracles Inner alone -/
def bare : Code Inner.Ans Inner.Ans Named Unit Unit Try Unit :=
  real C k call (fun z s => (·, s) <$> call z) fun _ _ _ => pure none
def trying (u : Use) (t : Tries Named Try) : Prog Inner Inner.Ans (Option u.Value × Tries Named Try × Unit) :=
  (bare C k).serve C k.pk (.use u) (t, ())
def ending (o : Output) (t : Tries Named Try) : Prog Inner Inner.Ans Bool := (bare C k).forges k.pk o (t, ())
def after (t r : Tries β δ) : Tries β δ := { r with blocks := t.blocks }
theorem closing_still (x : Close) (d : Try) (lock : Held → Prog Q R x.Symbols) (masks) (s : σ) (s' : σ') :
    closing C x d (fun h => (·, s) <$> lock h) masks s =
      (fun y => (y.1, s)) <$> closing C x d (fun h => (·, s') <$> lock h) masks s' := by
  unfold closing
  cases d.held
  · rfl
  · simp only [Option.elim]
    split_ifs
    · simp only [bind_map_left, _root_.map_bind, Functor.map_map]
    · simp only [LawfulMonad.pure_bind, Functor.map_map]
theorem use_still (ora' : (z : Z') → σ' → Prog Q R (V' z × σ')) (more' : γ' → ℕ → σ' → Prog Q R (Option (ρ' × List Named × σ')))
    (u : Use) (t : Tries Named Try) (s : σ) (s' : σ') : (real C k up ora more).serve C k.pk (.use u) (t, s) =
      (fun y => (y.1, after t y.2.1, s)) <$> (real C k up ora' more').serve C k.pk (.use u) (t, s') := by
  rcases u with x | ⟨τ, msg, W⟩ | ⟨τ, y⟩ | x <;> simp only [Code.serve] <;> split
  · split_ifs
    · simp only [real, Functor.map_map]; rfl
    · rfl
  · rfl
  · simp only [real, _root_.map_bind, Functor.map_map]; rfl
  · rfl
  · split_ifs
    · simp only [real, Functor.map_map]; rfl
    · rfl
  · rfl
  · simp only [real]
    rw [closing_still C x _ _ _ s s']
    simp only [Functor.map_map]; rfl
  · rfl
theorem real_use (u : Use) (t : Tries Named Try) (s : σ) : (real C k up ora more).serve C k.pk (.use u) (t, s) =
    (fun y => (y.1, after t y.2.1, s)) <$> (trying C k u t).via up := by
  rw [trying, via_code, bare, routed_real]
  simp only [via_call]
  exact use_still ..
theorem real_forges (o : Output) (t : Tries Named Try) (s : σ) :
    (real C k up ora more).forges k.pk o (t, s) = (ending C k o t).via up := by
  rw [ending, via_forges, bare, routed_real]
  simp only [via_call]
  rfl

/-! ## Counts -/
theorem calls_aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ} (h : Law.Calls Sum.isLeft p n) :
    Asks (aside ν p) n := by
  rw [Asks, aside, Law.calls_map]
  generalize (fun _ => none : Tab V) = T
  induction p generalizing n T with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb) T
  | ask y f ih =>
    rcases y with x | z
    · exact ⟨h.1, fun v => ih v (h.2 v) T⟩
    · rw [Prog.serve, keeps]
      cases T z with
      | some v => exact ih v (h.2 v) T
      | none => exact fun v _ => ih v (h.2 v) _
theorem calls_run {c : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {l : α → σ → Prog Q' R' β} (left : σ → ℕ)
    (step : ∀ x s m, left s ≤ m → Law.Spends c (h x s) m fun y j => left y.2 ≤ j) (last : ∀ a s, Law.Calls c (l a s) 0)
    (p : Prog Q R α) (s : σ) (m : ℕ) (le : left s ≤ m) : Law.Calls c (p.serve h s >>= fun y => l y.1 y.2) m := by
  induction p generalizing s m with
  | ret a => exact Law.calls_mono (last a s) (Nat.zero_le _)
  | draw p f ih => exact fun b _ => ih b s m le
  | ask x f ih =>
    refine Law.calls_bind.2 (Law.spends_bind.2 ((step x s m le).imp fun y j e => ?_))
    exact Law.calls_bind.1 (ih y.1 y.2 j e)
end Graupel.Flat.Signer.Routes
