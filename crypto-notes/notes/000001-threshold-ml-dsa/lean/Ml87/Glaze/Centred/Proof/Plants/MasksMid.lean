import Ml87.Glaze.Centred.Proof.Plants.MasksFrame
import Ml87.Glaze.Centred.Proof.Plants.MasksLaw
-- A copy of `Glaze.Centred.Proof.Plants.MasksMid` at the constants of ML-DSA-87.
/-! # The machine between the levels 3 and 4, which reads all masks at the first opening -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Masking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β σ τ : Type}

/-! ## One program under two hosts -/
section
variable {Q : Type} {A : Q → Type} {h : Host A σ} {h' : Host A τ} {E : Bool → ℝ≥0∞} {F : α → ℝ≥0∞} {I : σ → τ → Prop}
theorem follows_left {J : σ → Prop} {K : (τ → ℝ≥0∞) → Prop} (keep : ∀ x s r, J s → .inr r ∈ (h x s).support → J r.2) (good : ∀ p : Prog Q A α, K (val h' E p (F ·.1)))
    (step : ∀ x s t (G : A x × σ → ℝ≥0∞) (G' : A x × τ → ℝ≥0∞), J s → I s t → (∀ a, K fun t => G' (a, t)) → (∀ a s' t', I s' t' → G (a, s') ≤ G' (a, t')) →
      mean (h x s) (Sum.elim E G) ≤ mean (h' x t) (Sum.elim E G')) (p : Prog Q A α) {s t} (j : J s) (i : I s t) : val h E p (F ·.1) s ≤ val h' E p (F ·.1) t := by
  induction p generalizing s t with
  | ret a => rw [val_ret, val_ret]
  | draw l k ih => rw [val_draw, val_draw]; exact mean_mono _ fun b _ => ih b j i
  | ask x k ih =>
    rw [val_ask, val_ask]
    refine le_trans (mean_mono _ fun r hr => ?_) (step x s t (fun r => if J r.2 then val h E (k r.1) (F ·.1) r.2 else 0) _ j i (fun a => good (k a)) fun a _ _ i' => ?_)
    · cases r <;> [exact le_rfl; exact (if_pos (keep x s _ j hr)).ge]
    · dsimp only; split <;> [exact ih a ‹_› i'; exact zero_le]
theorem follows_right {J : τ → Prop} (keep : ∀ x s r, J s → .inr r ∈ (h' x s).support → J r.2)
    (step : ∀ x s t (G : A x × σ → ℝ≥0∞) (G' : A x × τ → ℝ≥0∞), J t → I s t → (∀ a s' t', I s' t' → G (a, s') ≤ G' (a, t')) →
      mean (h x s) (Sum.elim E G) ≤ mean (h' x t) (Sum.elim E G')) (p : Prog Q A α) {s t} (j : J t) (i : I s t) : val h E p (F ·.1) s ≤ val h' E p (F ·.1) t := by
  induction p generalizing s t with
  | ret a => rw [val_ret, val_ret]
  | draw l k ih => rw [val_draw, val_draw]; exact mean_mono _ fun b _ => ih b j i
  | ask x k ih =>
    rw [val_ask, val_ask]
    refine le_trans (step x s t _ (fun r => if J r.2 then val h' E (k r.1) (F ·.1) r.2 else ⊤) j i fun a _ _ i' => ?_) (mean_mono _ fun r hr => ?_)
    · dsimp only; split <;> [exact ih a ‹_› i'; exact le_top]
    · cases r <;> [exact le_rfl; exact (if_pos (keep x t _ j hr)).le]
end

/-! ## The machine -/
variable (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) (Qr : ℕ) (z : Stock Γ π R₀) (X : Fin R → Full Γ)
def showing (i : Party Γ.ρ) (r : Run π Γ.ρ) (m : Mach π D R) : Code π D R (Opened₅ × Mach π D R) := do
  let y := (m.parts r.sid).elim 0 (· i); let op : Opened₅ := (y.1, y.2, ← sample (Common.unif B32))
  (fun _ => (op, m)) <$> write (.commit r.sid i op) r.com
/-- The state with the list, the corrupt openings and the parts `p`. -/
def fixed (T : Tab (Ora₅.Ans (π := π) (ρ := Γ.ρ))) (r : Run π Γ.ρ) (m : Mach π D R) (p : Party Γ.ρ → Residue × Common.Vec 8 Fq) : Mach π D R := { m with
  echo := update m.echo r.sid (some (r.coms, fun l => if l ∈ C then (anyOf fun x => T (.commit r.sid l x) = some (r.coms l)).getD 0 else 0))
  parts := update m.parts r.sid (some p) }
/-- The masks of the pairs that `P` names. -/
def masksOf (P : Party Γ.ρ × Party Γ.ρ → Prop) (r : Run π Γ.ρ) (m : Mach π D R) : Code π D R (Party Γ.ρ × Party Γ.ρ → Residue) :=
  across fun p => if P p then fetch C p.1 ((m.owner (r.sid, p.1)).getD 0) (.mask r.salt {p.1, p.2}) else pure 0
def Mixed (p : Party Γ.ρ × Party Γ.ρ) : Prop := p.1 ∉ C ∧ p.2 ∈ C ∧ Γ.ρ.α₀ ≠ none
def Inside (p : Party Γ.ρ × Party Γ.ρ) : Prop := p.1 < p.2 ∧ p.1 ∉ C ∧ p.2 ∉ C ∧ Γ.ρ.α₀ ≠ none
def base (k : Fin R) (l : Party Γ.ρ) : Residue := modPair ((X k).2 l + ∑ V with Deals l V, (X k).1.2.1.piece V)
def images (k : Fin R) (l : Party Γ.ρ) : Common.Vec 8 Fq := let e := shows C U X k
  ∑ V : PieceSet Γ.ρ with ¬ V.1ᶜ ⊆ C, lagrange V (point l) • image e.1.2 ((known U e).piece V) + lagrange U (point l) • image e.1.2 ((X k).1.2.1.piece U)
def total (k : Fin R) (mask : Party Γ.ρ × Party Γ.ρ → Residue) : Residue := let e := shows C U X k
  if Γ.ρ.α₀ = none then 0 else modPair (e.2.1 - ∑ V with ∃ l ∈ C, Deals l V, (known U e).piece V) + ∑ i ∈ Cᶜ, signed C i fun l => mask (i, l)
def settling (r : Run π Γ.ρ) (m : Mach π D R) (k : Fin R) : Code π D R (Mach π D R) := do
  let T ← safe .peek; let mask ← masksOf C (Mixed C) r m; let w ← masksOf C (Inside C) r m
  pure (fixed C T r m fun l => (if Γ.ρ.α₀ = none then 0 else base X k l + signed C l (fun l' => mask (l, l')) + pads Cᶜ w l, images C U X k l))
def mid : (y : Inner π Γ) → Mach π D R → Code π D R (y.Ans × Mach π D R)
  | .act i run (.open r), m => if ¬ m.Allows C n Qr (.act i run (.open r)) then stop false else (fun x => (x.1, x.2.after C (.act i run (.open r)) x.1)) <$>
      ((if m.echo r.sid = none then (m.number r.sid).elim (pure m) (settling C U X r m) else pure m) >>= showing i r)
  | y, m => machine test C U n Qr 4 z X y m
variable {test C U n Qr z X} {j : ℕ} {m : Mach π D R} {S : Party Γ.ρ × Dig → Secrets Γ.ρ} {P : Parts Γ}
theorem mid_quiet {y} (q : Quiet 4 y) : mid test C U n Qr z X y m = machine test C U n Qr 4 z X y m := by
  rcases y with _ | _ | _ | ⟨_, _, x⟩ | _ | _ <;> (try cases x) <;> first | rfl | exact q.elim
theorem machine_open (hj : 2 ≤ j) (i run r) : machine test C U n Qr j z X (.act i run (.open r)) m =
    if ¬ m.Allows C n Qr (.act i run (.open r)) then stop false else (fun x => (x.1, x.2.after C (.act i run (.open r)) x.1)) <$>
      ((if m.echo r.sid = none then fixing C U j X r m else pure m) >>= showing i r) := by
  simp only [machine, answer, acting, show 1 ≤ j by omega, show ¬ j ≤ 1 by omega, true_and, if_false]
  split
  · rfl
  · split <;> rfl
theorem fixing_three (r) : fixing C U 3 X r m = (fun T => fixed C T r m fun l => let x := (m.secrets (l, (m.owner (r.sid, l)).getD 0)).op; (x.1, x.2.1)) <$> safe .peek := rfl
theorem fixing_four (r) {k} (e : m.number r.sid = some k) : fixing C U 4 X r m = (do
    let T ← safe .peek; let mask ← masksOf C (Mixed C) r m
    (fun p => fixed C T r m fun l => (p l, images C U X k l)) <$>
      sample (given (Common.unif (Party Γ.ρ → Residue)) fun p => (Γ.ρ.α₀ = none → p = 0) ∧ ∑ l ∈ Cᶜ, p l = total C U X k mask)) := by
  simp only [fixing, le_refl, if_true, e, Nat.reduceLeDiff, if_false, pure_bind]
  exact bind_congr fun T => congrArg (· >>= _) (congrArg across (funext fun p => if_congr .rfl rfl rfl))
theorem showing_put {i} (hi : i ∉ C) (a : Match C P m.parts) (r) : showing i r (put S P m) = lift S P <$> showing i r m := by
  unfold showing
  rw [show ((put S P m).parts r.sid).elim 0 (· i) = _ from a.at r.sid hi]
  simp only [map_bind, Functor.map_map]; rfl
theorem showing_free (i r) : Free Plain (showing i r m) := .bind (.sample _) fun _ => .map _ (.call trivial)

/-! ## Sums -/
theorem known_piece (k) {V : PieceSet Γ.ρ} : (known U (shows C U X k)).piece V = if V = U then 0 else (X k).1.2.1.piece V := by
  split
  · next c => subst c; simp [known, Keys.anyOf_none.2]
  · next c =>
    obtain ⟨l, hl⟩ : ∃ l, l ∈ U.1 \ V.1 := sdiff_nonempty.2 fun s => c (Subtype.ext (eq_of_subset_of_card_le s (V.2.trans U.2.symm).le).symm)
    obtain ⟨l, e, hl⟩ := Keys.anyOf_some (P := (· ∈ U.1 \ V.1)) hl
    simp only [known, e]; simp [shows, early, Deal.heldBy, mem_sdiff.1 hl]
theorem images_eq (k) {l} (hl : l ∉ C) : ∑ V, lagrange V (point l) • image (X k).1.1.2 (((X k).1.2.1.heldBy l).piece V) = images C U X k l := by
  have (V : PieceSet Γ.ρ) : lagrange V (point l) • image (X k).1.1.2 (((X k).1.2.1.heldBy l).piece V) =
      (if ¬ V.1ᶜ ⊆ C then lagrange V (point l) • image (X k).1.1.2 ((known U (shows C U X k)).piece V) else 0) +
        if V = U then lagrange U (point l) • image (X k).1.1.2 ((X k).1.2.1.piece U) else 0 := by
    by_cases c : l ∈ V.1
    · by_cases d : V = U
      · subst d; simp [Keys.lagrange_mem c]
      · simp [Keys.lagrange_mem c, d]
    · have : ¬ V.1ᶜ ⊆ C := fun s => hl (s (mem_compl.2 c))
      by_cases d : V = U
      · subst d; simp [known_piece, Deal.heldBy, Common.image_zero, c]
      · simp [known_piece, Deal.heldBy, this, c, d]
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true, images, sum_filter]; rfl
theorem total_eq (sz : Keys.Sizes Γ.ρ) (sub : C ⊆ U.1) (k) (hα : Γ.ρ.α₀ ≠ none) (sum : (X k).1.2.1.estimate ∅ = ∑ V, (X k).1.2.1.piece V + ∑ l ∈ Cᶜ, (X k).2 l) (mask) :
    total C U X k mask = ∑ l ∈ Cᶜ, (base X k l + signed C l fun l' => mask (l, l')) := by
  have : ∑ V with ∃ l ∈ C, Deals l V, (known U (shows C U X k)).piece V = ∑ l ∈ C, ∑ V with Deals l V, (X k).1.2.1.piece V := by
    rw [Keys.sum_dealt_on]
    refine sum_congr rfl fun V hV => known_piece k |>.trans (if_neg ?_)
    rintro rfl; obtain ⟨l, c, d⟩ := (mem_filter.1 hV).2; exact Keys.deals_not_mem d (sub c)
  simp only [total, if_neg hα, this, sum_add_distrib, base, ← Keys.modPair_sum]
  rw [show (shows C U X k).2.1 = _ from sum, ← Keys.sum_dealt sz, ← sum_add_sum_compl C]
  congr 2; abel

end Glaze.Game.Generated.Plants.Masking
