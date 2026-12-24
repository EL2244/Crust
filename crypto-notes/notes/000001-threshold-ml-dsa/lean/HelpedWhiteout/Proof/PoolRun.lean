import HelpedWhiteout.Proof.PlanSessions
import HelpedWhiteout.Proof.NonceRuns
import HelpedWhiteout.Proof.Base
/-! # The player on nonces as a run on the oracles of the games -/
noncomputable section
namespace HelpedWhiteout.Sessions.Pool
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {w : ℕ} {σ α β : Type} (h : (x : Nonces.Call Place) → σ → PMF (x.Reply × σ))

/-- `H` and the simulator's own oracles pass on, and `h` answers the calls for nonces. -/
def down : (z : (Bytes ⊕ Nonces.Call Place) ⊕ Own G) → σ → On G (Below G z × σ)
  | .inl (.inl y), u => (·, u) <$> onH y
  | .inl (.inr x), u => sample (h x u)
  | .inr z, u => (·, u) <$> call (Sum.inr z)
theorem law_down (p : Low G α) : ∀ T' u T (U : Tab Pt.Ans), (∀ y, U (.inl (.inl y)) = T y) → (∀ z, U (.inr z) = T' z) →
    law (Prod.fst <$> (Prod.fst <$> p.serve (keeps Own.law) T').serve (Nonces.host h) u) T =
    lazy Pt.law (Prod.fst <$> p.serve (down h) u) U := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ => rfl
  | draw l k ih => exact fun T' u T U a b => congrArg l.bind (funext fun x => ih x T' u T U a b)
  | ask z k ih =>
    intro T' u T U a b
    rcases z with (y | x) | z
    · show law (.ask y fun o => Prod.fst <$> (Prod.fst <$> (k o).serve (keeps Own.law) T').serve (Nonces.host h) u) T =
        lazy Pt.law (.ask (.inl (.inl y)) fun o => Prod.fst <$> (k o).serve (down h) u) U
      rw [law]
      rcases e : T y with _ | o
      · rw [lazy_ask_none _ ((a y).trans e)]
        refine congrArg (unif Out).bind (funext fun o => ih o _ _ _ _ (fun y' => ?_) fun z => by simp [b])
        by_cases c : y' = y
        · subst c; simp
        · simp [c, a]
      · rw [lazy_ask_some _ ((a y).trans e)]; exact ih o _ _ _ _ a b
    · exact congrArg (h x u).bind (funext fun r => ih r.1 T' r.2 T U a b)
    · show law (Prod.fst <$> (Prod.fst <$> (keeps Own.law (.inr z) T').bind fun r => (k r.1).serve (keeps Own.law) r.2).serve
        (Nonces.host h) u) T = lazy Pt.law (.ask (.inr z) fun o => Prod.fst <$> (k o).serve (down h) u) U
      rw [keeps]
      rcases e : T' z with _ | o
      · rw [lazy_ask_none _ ((b z).trans e)]
        refine congrArg (Own.law z).bind (funext fun o => ih o _ _ _ _ (fun y => by simp [a]) fun z' => ?_)
        by_cases c : z' = z
        · subst c; simp
        · simp [c, b]
      · rw [lazy_ask_some _ ((b z).trans e)]; exact ih o _ _ _ _ a b
theorem law_beside (p : Low G α) (u : σ) : law (Flurry.beside h (aside Own.law p) u) (fun _ => none) =
    lazy Pt.law (Prod.fst <$> p.serve (down h) u) fun _ => none := by
  rw [Nonces.beside_eq]; exact law_down h p _ u _ _ (fun _ => rfl) fun _ => rfl

/-! ## Code that calls for no nonce -/
/-- The simulator's code `p` runs as `q` and leaves the game on nonces alone. -/
def Twin (p : Low G α) (q : On G α) : Prop := ∀ u, p.serve (down h) u = (·, u) <$> q
variable {h}
theorem Twin.pure (a : α) : Twin (G := G) h (pure a) (pure a) := fun _ => rfl
theorem Twin.bind {p : Low G α} {q} {f : α → Low G β} {f'} (a : Twin h p q) (b : ∀ x, Twin h (f x) (f' x)) :
    Twin h (p >>= f) (q >>= f') := fun u => by
  rw [serve_seq, a u, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun x => b x u)
theorem Twin.map {p : Low G α} {q} (f : α → β) (a : Twin h p q) : Twin h (f <$> p) (f <$> q) := a.bind fun _ => .pure _
theorem Twin.ite {c : Prop} [Decidable c] {p p' : Low G α} {q q'} (a : Twin h p q) (b : Twin h p' q') :
    Twin h (if c then p else p') (if c then q else q') := by split_ifs <;> assumption
theorem Twin.each {n : ℕ} {f : Fin n → Low G α} {f'} (a : ∀ i, Twin h (f i) (f' i)) : Twin h (each n f) (each n f') := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (a 0).bind fun _ => (ih fun i => a i.succ).bind fun _ => .pure _
theorem Twin.row {n : ℕ} {V : Type} [Zero V] (J : Finset (Fin n)) {f : Fin n → Low G V} {f'} (a : ∀ i, Twin h (f i) (f' i)) :
    Twin h (row J f) (row J f') := .each fun i => (a i).ite (.pure _)
theorem twin_lowH (y : Bytes) : Twin (G := G) h (lowH y) (onH y) := fun _ => rfl
theorem twin_padOf (x : Label G) (d : Dig) : Twin h (padOf x d) (onPad x d) := fun _ => rfl
theorem twin_readH (y : Bytes) (K : Kept G) : Twin h (readH y K) (aheadH true y K) := by
  unfold readH aheadH; rw [if_pos rfl]; cases K.set y; exacts [twin_lowH y, .pure _]
theorem twin_readCom (x : Label G) (sd : Seed) (K : Kept G) : Twin h (readCom x sd K) (onCom K.cells x sd) := by
  unfold readCom onCom; cases K.cells (x, sd); exacts [fun _ => rfl, .pure _]
variable {H : Bytes → Low G Out} {H' : Bytes → On G Out} (a : ∀ y, Twin h (H y) (H' y))
include a
theorem twin_challenged (A : Mat) {C : Label G → Seed → Low G (Dig × Pad G.b)} {C'} (b : ∀ x o, Twin h (C x o) (C' x o)) (S rq sd) :
    Twin h (challenged A H C S rq sd) (challenged A H' C' S rq sd) :=
  (Twin.row _ fun _ => b _ _).bind fun _ => .ite (.map _ ((a _).bind fun _ => (a _).bind fun _ => .pure _)) (.pure _)
theorem twin_recompute (pk m s) : Twin h (recompute H pk m s) (recompute H' pk m s) :=
  ((a _).bind fun _ => (a _).bind fun _ => .pure _).bind fun _ => (a _).bind fun _ => .pure _
theorem twin_verified (pk) (f : Output w) : Twin h (verified H pk f) (verified H' pk f) :=
  (Twin.each fun _ => (twin_recompute a _ _ _).bind fun _ => (a _).bind fun _ => .pure _).bind fun _ =>
    (Twin.each fun _ => twin_recompute a _ _ _).bind fun _ => .pure _
end HelpedWhiteout.Sessions.Pool
