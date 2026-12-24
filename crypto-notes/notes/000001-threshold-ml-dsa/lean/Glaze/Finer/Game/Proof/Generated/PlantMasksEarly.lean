import Glaze.Finer.Game.Proof.Generated.PlantMasksTweak
import Glaze.Finer.Game.Proof.Generated.PlantMasksLaw
-- A copy of `Glaze.Game.Proof.Generated.PlantMasksEarly` for cells of 11 bits and more signers.
/-! # The masks of a view may be drawn early -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Masking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {α β σ : Type}

section Early
variable {Q Q' Ω : Type} {A : Q → Type} {A' : Q' → Type} {ν : PMF Ω} {F : Ω → α → α} {F' : Ω → β → β} {P : Ω → Prog Q A α} {p : Prog Q A α}
variable (ν F P p) in
/-- To draw `w` and run `P w` is to run `p`, draw `w` and apply `F w`. -/
def Early : Prop := ∀ (τ : Type) (g : (x : Q) → τ → PMF (A x × τ)) (u : τ) (φ : α × τ → ℝ≥0∞),
  mean ν (fun w => mean (lawWith g (P w) u) φ) = mean (lawWith g p u) fun r => mean ν fun w => φ (F w r.1, r.2)
theorem Early.of_eq (h : ∀ w, P w = F w <$> p) : Early ν F P p := fun τ g u φ => by
  simp only [h, mean_lawWith_map]; exact mean_comm ..
theorem Early.bind (h : Early ν F P p) {K : α → Prog Q A β} {K' : Ω → α → Prog Q A β} (hK : ∀ w, K' w = K)
    (h' : ∀ a, Early ν F' (fun w => K (F w a)) (K a)) : Early ν F' (fun w => P w >>= K' w) (p >>= K) := fun τ g u φ => by
  simp only [hK, mean_lawWith_seq]
  rw [h τ g u fun r => mean (lawWith g (K r.1) r.2) φ]
  exact mean_congr _ fun r _ => h' r.1 τ g r.2 φ
theorem Early.map (h : Early ν F P p) {G : α → β} {G' : Ω → α → β} (hG : ∀ w, G' w = G) (e : ∀ w a, G (F w a) = F' w (G a)) :
    Early ν F' (fun w => G' w <$> P w) (G <$> p) :=
  h.bind (K := fun a => pure (G a)) (fun w => by rw [hG]; rfl) fun a => .of_eq fun w => congrArg pure (e w a)
theorem Early.seq (p : Prog Q A α) {K : α → Prog Q A β} {K' : Ω → α → Prog Q A β} (h : ∀ a, Early ν F' (fun w => K' w a) (K a)) :
    Early ν F' (fun w => p >>= K' w) (p >>= K) := fun τ g u φ => by
  simp only [mean_lawWith_seq]
  rw [mean_comm]
  exact mean_congr _ fun r _ => h r.1 τ g r.2 φ
theorem Early.serve (f : Ω → σ → σ) {h : (x : Q') → σ → Prog Q A (A' x × σ)}
    (hh : ∀ x s, Early ν (fun w r => (r.1, f w r.2)) (fun w => h x (f w s)) (h x s)) (p : Prog Q' A' α) (s : σ) :
    Early ν (fun w r => (r.1, f w r.2)) (fun w => p.serve h (f w s)) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact .of_eq fun _ => rfl
  | draw d k ih => exact .seq (sample d) fun b => ih b s
  | ask x k ih => exact (hh x s).bind (fun _ => rfl) fun r => ih r.1 r.2
end Early

abbrev Pads (Γ : Setting) := Party Γ.ρ × Party Γ.ρ → Part
/-- The table with all masks of the view `v`. -/
def filled (v : Entries Γ.ρ) (w : Pads Γ) (T : Cell Γ → Option Part) (c : Cell Γ) : Option Part :=
  if c.1 = v then some ((T c).getD (w c.2)) else T c
def fill (v : Entries Γ.ρ) (w : Pads Γ) : Tweak Γ := ⟨filled v w, id, fun _ => id⟩
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R₀ : ℕ) (X : Fin R → Full Γ) (v : Entries Γ.ρ) (m : Mach Γ R)

theorem early_cell (T : Cell Γ → Option Part) (c : Cell Γ) : Early (Q := Hash₃ Γ) (A := Hashes₃ Γ) (Common.unif (Pads Γ))
    (fun w r => (r.1, filled v w r.2)) (fun w => cell (filled v w T) c (sample (Common.unif Part))) (cell T c (sample (Common.unif Part))) := by
  by_cases e : c.1 = v
  · rcases h : T c with _ | x
    · intro τ g u φ
      have a (w) : filled v w T c = some (w c.2) := by simp [filled, e, h]
      simp only [cell_some (a _), mean_lawWith_pure]
      unfold Game.cell
      simp only [h, Option.elim, mean_lawWith_map, mean_lawWith_sample]
      rw [mean_redraw c.2]
      refine mean_congr _ fun x _ => mean_congr _ fun w _ => congrArg φ ?_
      simp only [update_self, Prod.mk.injEq, true_and, and_true]
      funext d
      by_cases b : d = c
      · subst b; simp [filled, e, h]
      · unfold filled
        rw [upd_ne b]
        split_ifs with a
        · rw [update_of_ne fun z => b (Prod.ext (a.trans e.symm) z)]
        · rfl
    · refine .of_eq fun w => ?_
      rw [cell_some h, cell_some (x := x) (by simp [filled, e, h])]; rfl
  · refine .of_eq fun w => Spares.cell (fun T => ⟨if_neg e, fun x => funext fun d => ?_⟩) ..
    by_cases b : d = c
    · subst b; simp [filled, e]
    · simp only [filled, upd_ne b]
/-- The claim for one program on the state of the machine. -/
abbrev Fills (p : Mach Γ R → OnHash Γ (α × Mach Γ R)) (m : Mach Γ R) : Prop :=
  Early (Common.unif (Pads Γ)) (fun w r => (r.1, (fill v w).on r.2)) (fun w => p ((fill v w).on m)) (p m)
theorem fills_read (z) : Fills v (·.read z) m := .of_eq fun _ => read_on ..
theorem fills_ask (c x) : Fills v (·.ask C c x) m := by
  by_cases h : ∀ w, (fill v w).Misses c x
  · exact .of_eq fun w => ask_on C _ m c x (h w)
  · cases x with
    | mask v' l =>
      cases c with
      | none => exact (h fun _ _ e => nomatch e).elim
      | some i =>
        simp only [Fills, Mach.ask, board, Option.elim, Functor.map_map]
        exact (early_cell v m.board.masks _).map (fun _ => rfl) fun _ _ => rfl
    | _ => exact (h fun _ => trivial).elim
theorem fills_low (k i v' y) : Fills v (low C k i v' y) m := by
  rcases y with y | x
  · exact .of_eq fun _ => low_ora_on ..
  · exact fills_ask C v m _ x
theorem fills_byCode (k i run v' x) : Fills v (byCode test C k i run v' x) m :=
  (Early.serve (fun w => (fill v w).on) (fun y s => fills_low C v s k i v' y) (operate₅ test i run x (m.secrets (i, run), m.keys i)) m).map
    (fun _ => rfl) fun _ _ => rfl
theorem fills_drawParts (x v') : Fills v (drawParts C x v') m := by
  unfold Fills drawParts
  refine Early.bind (Early.serve (fun w (z : Board Γ) => { z with masks := filled v w z.masks }) (fun p z => ?_) _ m.board) (fun _ => rfl)
    fun r => .of_eq fun w => rfl
  exact (early_cell v z.masks _).map (fun _ => rfl) fun _ _ => rfl
theorem fills_committing (k i run t salt A) : Fills v (committing test C X · k i run t salt A) m := by
  unfold Fills committing
  show Early _ _ (fun w => (m.number (t.step 1)).elim _ _) ((m.number (t.step 1)).elim _ _)
  cases m.number (t.step 1) with
  | none => exact fills_byCode test C v m k i run (t.step 1) (.commit t salt A)
  | some r =>
    simp only [Option.elim]
    refine Early.bind (F := fun w r => (r.1, (fill v w).on r.2)) ?_ (fun _ => rfl) fun y => .of_eq fun w => rfl
    unfold masking
    split_ifs
    · exact .of_eq fun _ => rfl
    · exact Early.serve (fun w => (fill v w).on) (fun y s => fills_low C v s k i _ y) _ m
theorem fills_answer {k} (hk : k = 4 ∨ k = 5) (y) : Fills v (answer test C k X y) m := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact .of_eq fun _ => rfl
  · exact fills_read v m z
  · exact fills_ask C v m c x
  · cases x with
    | ora z => exact fills_read v m z
    | coin v' =>
      refine .of_eq fun w => ?_
      simp only [answer_coin test C X _ (show 2 ≤ k by omega), map_bind, Functor.map_map]
      refine bind_congr fun c => ?_
      rw [coined_on, numbering_on, Functor.map_map]
    | commit t salt A =>
      simp only [Fills, answer_commit test C X _ (show 4 ≤ k by omega)]
      refine Early.bind (fills_read v m (.salt (t.step 1) (m.coins (t.step 1)))) (fun _ => rfl) fun y => ?_
      refine Early.bind (fills_read v y.2 (.matrix y.1.2)) (fun _ => rfl) fun a => ?_
      simp only [seeded_on]
      exact fills_committing test C X v (seeded a.2 (t.step 1) salt A y.1 a.1) k i run t salt A
    | «open» t =>
      rcases hk with rfl | rfl
      · exact .of_eq fun _ => rfl
      · simp only [Fills, answer_open_five]
        show Early _ _ (fun w => (m.number (t.step 1)).elim _ fun r => (m.parts (t.step 1)).elim _ _ >>= _) _
        cases m.number (t.step 1) with
        | none => exact .of_eq fun _ => rfl
        | some r =>
          cases m.parts (t.step 1) with
          | none => exact (fills_drawParts C v m _ _).bind (fun _ => rfl) fun _ => .of_eq fun _ => rfl
          | some p => exact .of_eq fun _ => rfl
    | _ => exact fills_byCode test C v m k i run _ _
theorem machine_eq (k y) : machine test C n Qr R₀ k X y m =
    (fun r => (r.1, r.2.after y r.1)) <$> answer test C k X y (ready C n Qr R₀ m y) := rfl
theorem fills_machine {k} (hk : k = 4 ∨ k = 5) (y) : Fills v (machine test C n Qr R₀ k X y) m := by
  simp only [Fills, machine_eq, ready_on]
  exact (fills_answer test C X v _ hk y).map (fun _ => rfl) fun w a => by rw [after_on]
/-- **The masks of a view may be drawn early.** -/
theorem fills_run {k} (hk : k = 4 ∨ k = 5) (p : Prog (Inner Γ) Inner.Ans α) : Fills v (p.serve (machine test C n Qr R₀ k X)) m :=
  Early.serve (fun w => (fill v w).on) (fun y s => fills_machine test C n Qr R₀ X v s hk y) p m

end Glaze.Game.Generated.Plant.Masking
