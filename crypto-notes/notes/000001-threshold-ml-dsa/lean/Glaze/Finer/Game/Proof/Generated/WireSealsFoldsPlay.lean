import Glaze.Finer.Game.Proof.Generated.WireSealsFoldsTools
import Glaze.Finer.Game.Proof.Generated.WireServiceStep
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFoldsPlay` for cells of 11 bits and more signers.
/-! # A step of the inner game, at the desk and under the simulator -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Fold
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
open Gyre.Links (dist)
variable {Γ : Setting} {α β : Type} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {z z₀ : Stock π R₀} {test : Pair → Prop} {n : Numbers} {Qr : ℕ}

section Laws
variable {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ))
theorem law_closed (p : Prog Empty Nil α) (s : σ) : lawWith h (closed p) s = (dist p).map (·, s) := WireService.closed_same p σ h s
theorem law_board (bad c) (x : Ask₅ Γ) (b s) : lawWith h (board bad c x b) s = (dist (board bad c x b)).map (·, s) := by
  rw [← law_closed]; congr 1
  cases x with
  | mask v l => cases c with
    | none => rfl
    | some i => simp only [board, Option.elim_some, cell, closed]; cases b.masks (v, min i l, max i l) <;> rfl
  | coins x y => simp only [board, closed]; split <;> rfl
  | _ => rfl
theorem law_register (bad c) (x : Ask₆ π) (b s) : lawWith h (register bad c x b) s = (dist (register bad c x b)).map (·, s) := by
  rw [← law_closed, closed, WireService.via_register]
end Laws

abbrev Firsts (Γ : Setting) := Party Γ.ρ × ℕ → Option (Body Γ.ρ × (Party Γ.ρ → Shared32))
variable (R₀ test n Qr) in
/-- The inner game over random oracles, as a host. -/
abbrev inner := Common.under (ro (laws₅ (Γ := Γ))) (model₅ Γ test True R₀ n.Qa n.Qs Qr).answer
/-- The notes of the simulator, with the table `T` and the first messages `F`. -/
def bench (d : Desk π test) (T : Tab (Ora₆.Ans (ρ := Γ.ρ))) (F : Firsts Γ) : Bench π :=
  { table := T, register := d.register, count := d.count, first := F, view := d.view }
variable (C) in
def Bad (w : Log (scheme₅ Γ test)) : Prop := w.Corrupt = (· ∈ C)
theorem Bad.add {w : Log (scheme₅ Γ test)} (h : Bad C w) (i run x y notes) : Bad C (w.add (.step i run x y notes)) := by
  rw [Bad, ← h]; funext l; simp [Log.Corrupt, Log.add]
variable (C) in
/-- First messages differ, and both sides note the same keys for corrupt parties. -/
structure Fits (G F : Firsts Γ) (seen : Finset (Party Γ.ρ × Dig)) : Prop where
  some : ∀ k y, G k = some y → ∃ y', F k = some y' ∧ y'.1 = y.1 ∧ ∀ l ∈ C, y'.2 l = y.2 l
  none : ∀ k, G k = none → F k = none
  once : ∀ i r r' y y', G (i, r) = .some y → G (i, r') = .some y' → y.1 = y'.1 → r = r'
  seen : ∀ i r y, G (i, r) = .some y → (i, y.1.digest) ∈ seen

theorem law_ideal (d : Desk π test) (c x t) : lawWith (low C 4 z) (d.ideal C c x) t =
    (dist (board (· ∈ C) c x d.board)).map fun r => ((r.1, d.setBoard r.2), t) := by
  rw [Desk.ideal, lawWith_map, law_board, PMF.map_comp]; rfl
theorem law_askAs {g : Config (scheme₅ Γ test)} (h : Bad C g.log) {c} (hc : ∀ i ∈ c, i ∈ C) (x T) :
    inner R₀ test n Qr (.ideal c x) (g, T) = (dist (board (· ∈ C) c x g.shared)).map fun r => (some r.1, { g with shared := r.2 }, T) := by
  have h' : g.log.Corrupt = (· ∈ C) := h
  simp only [inner, Common.under, Model.answer, h', if_pos hc, lawWith_map, law_board, PMF.map_comp]; rfl
theorem law_read (g : Bench π) (y s) : lawWith (inner R₀ test n Qr) (g.read y) s =
    (ro Ora₆.law y g.table).map fun r => ((r.1, { g with table := r.2 }), s) := by
  rw [Bench.read]
  rcases e : g.table y with _ | v
  · rw [ro_none _ e, Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
  · rw [ro_some _ e, Option.elim_some, PMF.pure_map]; rfl
theorem law_key {i l : Party Γ.ρ} (hl : l ∈ C) (v s t) :
    lawWith (low C 4 z) (ask (.key (named v i l) s)) t = t.read (point C z (named v i l) s) := by
  have : ¬ ((named v i l).2.1 ∉ C ∧ (named v i l).2.2 ∉ C) := by
    simp only [named]; rcases le_total i l with e | e <;> simp [e, hl]
  simp only [ask, lawWith_call, low, if_neg this]; exact if_neg (by simp)
theorem mixed_skip (d : Desk π test) (v) (i) {l} (hl : l ∈ C) (t) : (∃ c, lawWith (low C 4 z) (d.mixed v i l) t = PMF.pure (c, t)) ∨
    ∃ (y : Ora₆ Γ.ρ) (g : y.Ans → Option B32), lawWith (low C 4 z) (d.mixed v i l) t = (t.read y).map fun r => (g r.1, r.2) := by
  rw [Desk.mixed]
  cases anyOf _ with
  | none => exact .inl ⟨_, rfl⟩
  | some y => exact .inr ⟨point C z (named v i l) (y.2 l), some, by rw [Option.elim_some, lawWith_map, law_key hl]; rfl⟩

/-- The desk with another board and flag. -/
def put (d : Desk π test) (b : Board Γ) (o : Prop) : Desk π test := { d with game := { d.game with shared := b }, odd := o }
theorem hosting_sim (d : Desk π test) (i : Party Γ.ρ) (t : Tabs Γ) (p : Calls₅ Γ α) (b o T) :
    Sim C z (p.serve (hosting C 2 z₀ i) (put d b o)) { t with five := T } (lawWith (ro laws₅) (p.serve ((scheme₅ Γ test).link (· ∈ C) i) b) T)
      fun a r => a.1.1 = r.1.1 ∧ (∃ o, a.1.2 = put d r.1.2 o) ∧ a.2 = { t with five := r.2 } := by
  induction p using Prog.induction_do generalizing b o T with
  | hp a => exact .pure ⟨rfl, ⟨o, rfl⟩, rfl⟩
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left]
    refine Sim.bind (P := fun a r => a = (r, { t with five := T })) (.of_law (l := l) rfl (PMF.map_id l).symm fun _ => rfl) ?_
    rintro _ r rfl; exact ih r b o T
  | hc x k ih =>
    simp only [serve_seq, serve_call, lawWith_seq]
    refine Sim.bind (P := fun a r => a.1.1 = r.1.1 ∧ (∃ o, a.1.2 = put d r.1.2 o) ∧ a.2 = { t with five := r.2 }) ?_ ?_
    swap; · rintro ⟨⟨a, _⟩, _⟩ ⟨⟨_, b⟩, T⟩ ⟨e₁, ⟨o, e₂⟩, e₃⟩; dsimp only at e₁ e₂ e₃; subst e₁ e₂ e₃; exact ih a b o T
    have own (x : Ask₅ Γ) (o) : Sim C z ((put d b o).ideal C (some i) x) { t with five := T }
        (lawWith (ro laws₅) ((scheme₅ Γ test).link (· ∈ C) i (.inr x) b) T)
        fun a r => a.1.1 = r.1.1 ∧ (∃ o, a.1.2 = put d r.1.2 o) ∧ a.2 = { t with five := r.2 } :=
      .of_law (law_ideal ..) (law_board ..) fun _ => ⟨rfl, ⟨o, rfl⟩, rfl⟩
    rcases x with y | x
    · refine .of_law (l := ro laws₅ y T) ?_ ?_ (f := fun r => ((r.1, put d b o), { t with five := r.2 })) (g := fun r => ((r.1, b), r.2))
        fun _ => ⟨rfl, ⟨o, rfl⟩, rfl⟩
      · simp only [hosting, lawWith_map, ask, lawWith_call, low, PMF.map_comp]; rfl
      · simp only [Scheme.link, lawWith_map, lawWith_call]
    cases x with
    | send v U l s => exact own _ _
    | mask v l =>
      simp only [hosting, le_refl, if_true]
      split
      next hl => exact .skip (fun _ => rfl) (mixed_skip _ v i hl _) (own _ o)
      · exact own _ o
    | _ => exact own _ o

variable (C) in
/-- What the two sides keep in step, beside the parts of the desk that stay as in `d`. -/
def Kept (d d' : Desk π test) : Prop := Bad C d'.game.log ∧ d'.first = d.first ∧ d'.seen = d.seen ∧ d'.log = d.log ∧ d'.clash = d.clash
theorem play_sim {d : Desk π test} (h : Bad C d.game.log) {i} (hi : i ∉ C) (run x t) :
    Sim C z (play C n Qr 2 z₀ i run x d) t (inner R₀ test n Qr (.step i run x) (d.game, t.five)) fun a r =>
      a.1.1 = r.1 ∧ r.2 = (a.1.2.game, a.2.five) ∧ a.2.six = t.six ∧ Kept C d a.1.2 ∧ ∀ T F, bench a.1.2 T F = bench d T F := by
  have h' : d.game.log.Corrupt = (· ∈ C) := h
  simp only [play, inner, Common.under, Model.answer, h', hi, not_false_eq_true, true_and, Nat.one_le_ofNat, true_imp_iff]
  split
  · rw [lawWith_sample_seq]
    erw [PMF.pure_bind]
    rw [← map_eq_pure_bind, lawWith_map, PMF.map_comp]
    refine .map ((hosting_sim d i t _ d.board d.odd t.five).mono ?_)
    rintro ⟨⟨a, _⟩, _⟩ ⟨⟨_, b⟩, T⟩ ⟨e₁, ⟨o, e₂⟩, e₃⟩; dsimp only at e₁ e₂ e₃; subst e₁ e₂ e₃
    exact ⟨rfl, Prod.ext (by dsimp only [Function.comp]; congr; exact Subsingleton.elim _ _) rfl, rfl, ⟨h.add .., rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  · rw [lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, rfl, ⟨h, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

variable (C) in
/-- The relation after a part of a step. -/
def After (d : Desk π test) (F : Firsts Γ) (a : (α × Desk π test) × Tabs Γ) (r : (α × Bench π) × Config (scheme₅ Γ test) × Tab (Hashes₅ Γ)) : Prop :=
  r = ((a.1.1, bench a.1.2 a.2.six F), a.1.2.game, a.2.five) ∧ Kept C d a.1.2
theorem acting_sim (e : z.id = z₀.id) {d : Desk π test} (h : Bad C d.game.log) {i} (hi : i ∉ C) (run x tr t F) :
    Sim C z (acting C n Qr 2 z₀ i run x tr d) t (lawWith (inner R₀ test n Qr) (stepping z i run x tr (bench d t.six F)) (d.game, t.five)) (After C d F) := by
  unfold acting stepping; rw [lawWith_call_seq]
  refine (play_sim h hi run x t).bind ?_
  rintro ⟨⟨o, d'⟩, t'⟩ ⟨_, _⟩ ⟨rfl, rfl, e₁, k, e₂⟩
  dsimp only at e₁ e₂ k ⊢
  rw [← e₁, ← e₂]
  rcases o.getD (.quiet, []) with ⟨y, notes⟩
  cases y with
  | signed a =>
    dsimp only
    rw [e, ← map_eq_pure_bind, ← map_eq_pure_bind, lawWith_map, law_closed, PMF.map_comp]
    exact .of_law (by rw [lawWith_map, law_closed, PMF.map_comp]) rfl fun _ => ⟨rfl, k⟩
  | quiet =>
    rcases x with (_ | _ | _ | _ | _) | (_ | _ | _ | _) <;> simp only [if_true, Bool.false_eq_true, if_false] <;> exact .pure ⟨rfl, k⟩
  | _ => exact .pure ⟨rfl, k⟩

end Glaze.Game.Generated.Seal.Fold
