import Glaze.Game.Proof.RimeKeys.WritesCells
/-! # Writing matrix and pair keys: the invariant, and the calls that are answered alike at both levels -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated (PairKeys)
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Writing (Anew Host anew_indep leaves_bind leaves_all leaves_map leaves_mono upd upd_self upd_of_ne rare card_seed card_digest)
variable {ρ : Row} {Γ : Setting} {R : ℕ} {σ β : Type}

/-! ## Names -/
abbrev Name (ρ : Row) := (Entries ρ × (Party ρ → B32)) ⊕ Rho ⊕ Dig
/-- What makes a cell unfit for a new key: the input of a salt, the seed of a matrix, or a salt. -/
def name : Cell ρ → Option (Name ρ)
  | .ora (.salt v c) => some (.inl (v, c)) | .ora (.matrix rho) => some (.inr (.inl rho)) | .key z => some (.inr (.inr z.1)) | _ => none
def names (T : Cells ρ) : Set (Name ρ) := {a | ∃ c, T c ≠ none ∧ name c = some a}
theorem names_update (T : Cells ρ) (c a) : names (update T c a) ⊆ names T ∪ {x | name c = some x} := fun b ⟨w, h, e⟩ => by
  by_cases k : w = c
  · exact .inr (k ▸ e)
  · exact .inl ⟨w, by rwa [update_of_ne k] at h, e⟩
theorem one_name (c : Cell ρ) : {x | name c = some x}.encard ≤ (1 : ℕ) :=
  Set.encard_le_one_iff.2 fun _ _ h h' => Option.some.inj (h.symm.trans h')
theorem cells_write (m : Mach Γ R) (z a) : cells (m.write z a) = update (cells m) (.ora z) (some a) :=
  (congrArg cells (put_ora m (cells m) z (some a)).symm).trans (cells_put ..)
/-- Numbers and entries of round 3 are as before, and the new names lie in `S`. -/
structure Within (S : Set (Name Γ.ρ)) (m m' : Mach Γ R) : Prop where
  number : m'.number = m.number
  count : m'.count = m.count
  made : m'.made = m.made
  names : names (cells m') ⊆ names (cells m) ∪ S
def Kept (c : ℕ) (m m' : Mach Γ R) : Prop := ∃ S : Set (Name Γ.ρ), S.encard ≤ c ∧ Within S m m'
section
variable {S S' : Set (Name Γ.ρ)} {m m' m'' : Mach Γ R} {c c' : ℕ}
theorem Within.refl (S) (m : Mach Γ R) : Within S m m := ⟨rfl, rfl, rfl, Set.subset_union_left⟩
theorem Within.trans (h : Within S m m') (h' : Within S' m' m'') : Within (S ∪ S') m m'' :=
  ⟨h'.number.trans h.number, h'.count.trans h.count, h'.made.trans h.made,
    h'.names.trans (Set.union_assoc .. ▸ Set.union_subset_union_left _ h.names)⟩
theorem Within.again (h : Within S m m') (h' : Within S m' m'') : Within S m m'' := Set.union_self S ▸ h.trans h'
theorem Within.write (m : Mach Γ R) (z a) : Within {x | name (.ora z) = some x} m (m.write z a) :=
  ⟨rfl, rfl, rfl, cells_write m z a ▸ names_update ..⟩
theorem Within.free (h : Within ∅ m m') : Kept c m m' := ⟨∅, by simp, h⟩
theorem Kept.refl (c) (m : Mach Γ R) : Kept c m m := (Within.refl ∅ m).free
theorem Kept.trans (h : Kept c m m') (h' : Kept c' m' m'') : Kept (c + c') m m'' :=
  let ⟨_, a, w⟩ := h; let ⟨_, a', w'⟩ := h'; ⟨_, (Set.encard_union_le ..).trans (by push_cast; gcongr), w.trans w'⟩
theorem Kept.mono (h : Kept c m m') (l : c ≤ c') : Kept c' m m' := let ⟨S, a, w⟩ := h; ⟨S, a.trans (Nat.cast_le.2 l), w⟩
end
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {n : Numbers} {Qr : ℕ} {runs : Party Γ.ρ → ℕ}
theorem read_kept (z) (m : Mach Γ R) : Leaves (fun r => Kept 1 m r.2) (m.read z) := by
  unfold Mach.read; cases m.table z
  exacts [fun a => ⟨_, one_name _, Within.write m z a⟩, Kept.refl 1 m]
/-- The name that a call of a resource can add. -/
def asked : Ask₇ Γ → Set (Name Γ.ρ) | .key salt _ => {.inr (.inr salt)} | _ => ∅
theorem ask_within (c x) (m : Mach Γ R) : Leaves (fun r => Within (asked x) m r.2) (m.ask C c x) := by
  have still (b : Board Γ) (e : b.keys = m.board.keys) : Within (asked x) m { m with board := b } :=
    ⟨rfl, rfl, rfl, (show cells { m with board := b } = cells m from funext fun c => by cases c; exacts [rfl, congrFun e _]) ▸ Set.subset_union_left⟩
  cases x with
  | sign x => cases c <;> exact still _ rfl
  | check l x => exact still _ rfl
  | key salt l =>
    rcases c with _ | i
    · exact still _ rfl
    simp only [Mach.ask, board, Option.elim_some, Game.cell]
    cases m.board.keys (salt, min i l, max i l) with
    | some a => exact still _ rfl
    | none => exact fun a => ⟨rfl, rfl, rfl, (congrArg (fun m => names (cells m)) (put_key m (cells m) _ (some a)).symm).subset.trans
        ((cells_put m _).symm ▸ (names_update ..).trans (Set.union_subset_union_right _ fun x e => (Option.some.inj e).symm))⟩
  | coins x y =>
    simp only [Mach.ask, board]
    split <;> exact fun _ => still _ rfl
theorem ask_kept (c x) (m : Mach Γ R) : Leaves (fun r => Kept (cost (.ask c x)) m r.2) (m.ask C c x) :=
  leaves_mono (ask_within c x m) fun r w => ⟨_, by cases x <;> simp [asked, cost], w⟩
theorem stepOn_within (i run x y z) (m : Mach Γ R) : Leaves (fun r => Within ∅ m r.2) (m.stepOn C i run x y z) :=
  leaves_host (I := Within ∅ m) (fun y m' w => by
    cases y
    exacts [leaves_any _ fun _ => w, leaves_mono (ask_within _ (.coins x _) m') fun _ => w.again]) _ (.refl _ m)
theorem ahead_kept (t salt A) (m : Mach Γ R) : Leaves (fun r => Kept 2 m r.2) (ahead t salt A m) :=
  leaves_bind (read_kept _ m) fun r a => leaves_map (read_kept _ r.2) fun _ b => let ⟨S, e, w⟩ := a.trans b; ⟨S, e, w.number, w.count, w.made, w.names⟩
theorem back_kept (i run t A p) (m : Mach Γ R) : Leaves (fun r => Kept 1 m r.2) (back j i run t A p m) := by
  rcases p with _ | p
  · exact Kept.refl 1 m
  rw [back, Option.elim_some]; split
  · exact leaves_any _ fun _ => Within.free ⟨rfl, rfl, rfl, Set.subset_union_left⟩
  · intro op
    exact leaves_map (read_kept (.pad t i op) { m with piece := update m.piece (i, run) p, op := update m.op (i, run) op })
      fun _ ⟨S, e, w⟩ => ⟨S, e, w.number, w.count, w.made, w.names⟩

/-! ## The invariant -/
/-- Matrix and pair keys. -/
abbrev Open (ρ : Row) := (Rho × Mat) × PairKeys ρ
def build (x : Fin R → Open ρ) (ψ : Fin R × Party ρ → Option Pair) (r : Fin R) : Made ρ := ((x r).1, fun l => ψ (r, l), (x r).2)
def both (μ : PMF (Fin R → Open ρ)) (ν : PMF (Fin R × Party ρ → Option Pair)) (G : (Fin R → Made ρ) → ℝ≥0∞) : ℝ≥0∞ :=
  mean μ fun x => mean ν fun ψ => G (build x ψ)
theorem both_mean {μ : PMF (Fin R → Open ρ)} {ν} (p : PMF β) (G : (Fin R → Made ρ) → β → ℝ≥0∞) :
    both μ ν (fun X => mean p (G X)) = mean p fun b => both μ ν (G · b) :=
  (congrArg _ (funext fun _ => mean_comm ..)).trans (mean_comm ..)
variable (test) in
/-- `μ` and `ν` are the distributions of the draws at level 3, given the state `m` of level 2. The calls to come cost `q`. -/
structure Inv (Q q : ℕ) (μ : PMF (Fin R → Open Γ.ρ)) (ν : PMF (Fin R × Party Γ.ρ → Option Pair)) (m : Mach Γ R) : Prop where
  number : ∀ v r, m.number v = some r → r < m.count ∧ ∀ v', m.number v' = some r → v' = v
  size : (names (cells m)).encard + q ≤ Q
  deals : ∀ r : Fin R, m.count ≤ r → Anew μ (Common.unif (Open Γ.ρ)) r
  pieces : ∀ r i, (m.count ≤ r.1 ∨ ∃ v, m.number v = some r ∧ m.made (v, i) = none) → Anew ν (samples.map (piece test)) (r, i)
theorem Inv.kept {Q q c μ ν} {m m' : Mach Γ R} (h : Inv test Q (q + c) μ ν m) (k : Kept c m m') : Inv test Q q μ ν m' := by
  obtain ⟨S, e, w⟩ := k
  refine ⟨w.number ▸ w.count ▸ h.number, le_trans ?_ h.size, w.count ▸ h.deals, w.number ▸ w.count ▸ w.made ▸ h.pieces⟩
  rw [Nat.cast_add, add_comm (q : ℕ∞), ← add_assoc]
  gcongr; exact ((Set.encard_le_encard w.names).trans (Set.encard_union_le ..)).trans (by gcongr)
/-- What the views that are still to be numbered can cost. -/
def left (Q count : ℕ) (R : ℕ) : ℝ≥0∞ := (R - count : ℕ) * (3 * Q / 2 ^ 256)
variable (test) in
/-- The values of the rest of a run at the levels 2 and 3. -/
structure Next (Q q : ℕ) (F : (β × Mach Γ R) × σ → ℝ≥0∞) (F' : (Fin R → Made Γ.ρ) → (β × Mach Γ R) × σ → ℝ≥0∞) : Prop where
  one : ∀ r, F r ≤ 1
  fills : ∀ a m h, Fills fun T => F ((a, put m T), h)
  le : ∀ a m h μ ν, Inv test Q q μ ν m → F ((a, m), h) ≤ both μ ν (fun X => F' X ((a, m), h)) + left Q m.count R
variable (test C j n Qr runs) in
/-- One call that comes in order. -/
def Step (y : Inner Γ) : Prop := ∀ (R : ℕ) (σ : Type) (H : Host Γ σ) (X₀ : Fin R → Made Γ.ρ) Q q F F' m h μ ν,
  Next test Q q F F' → Inv test Q (q + cost y) μ ν m → m.Allows C j n Qr runs y →
  mean (lawWith H (machine test C j n Qr runs 2 X₀ y m) h) F ≤
    both μ ν (fun X => mean (lawWith H (machine test C j n Qr runs 3 X y m) h) (F' X)) + left Q m.count R

/-! ## The other calls -/
variable (j) in
/-- The calls other than those that open the coin of `j` or hide an image. -/
def Other : Inner Γ → Prop | .act i _ (.coin _) => i ≠ j | .act _ _ (.hide ..) => False | _ => True
theorem answer_same (X X' : Fin R → Made Γ.ρ) (y) (o : Other j y) (m) : answer test C j 3 X' y m = answer test C j 2 X y m := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try rfl
  cases x with
  | hide => exact o.elim
  | coin v => exact (if_neg o).trans (if_neg o).symm
  | toss | «open» => simp only [answer, Nat.reduceLeDiff, le_refl]
  | _ => rfl
theorem answer_kept (X : Fin R → Made Γ.ρ) (y) (o : Other j y) (m) : Leaves (fun r => Kept (cost y) m r.2) (answer test C j 2 X y m) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact leaves_any _ fun _ => .refl ..
  · exact read_kept z m
  · exact ask_kept c x m
  cases x with
  | hide => exact o.elim
  | ora z => exact read_kept z m
  | sign x => exact ask_kept (some i) (.sign x) m
  | check l x => exact ask_kept (some i) (.check l x) m
  | toss =>
    rw [answer]; split
    · exact leaves_any _ fun _ => .refl ..
    · exact fun c => leaves_mono (read_kept (.coin i c) { m with coin := update m.coin (i, run) c })
        fun _ ⟨S, e, w⟩ => ⟨S, e, w.number, w.count, w.made, w.names⟩
  | coin v => rw [answer, if_neg o]; exact .refl ..
  | «open» t =>
    rw [answer]; split
    · exact leaves_any _ fun _ => ⟨_, one_name _, Within.write ..⟩
    · exact .refl ..
  | keep x => exact Within.free ⟨rfl, rfl, rfl, Set.subset_union_left⟩
  | load x =>
    refine leaves_bind (leaves_host (I := Within {.inr (.inr x.salt)} m) (fun l m' w =>
      leaves_mono (ask_within (some i) (.key x.salt l) m') fun _ => w.again) _ (.refl _ m)) fun r w => ?_
    exact ⟨_, (Set.encard_singleton _).trans_le (by exact_mod_cast i.pos), w.number, w.count, w.made, w.names⟩
  | session x y =>
    show Leaves _ ((m.states (i, x, process run)).elim _ _)
    cases m.states (i, x, process run)
    · exact .refl ..
    · exact leaves_map (stepOn_within i run x y _ m) fun _ w => Within.free ⟨w.number, w.count, w.made, w.names⟩
theorem machine_kept (X : Fin R → Made Γ.ρ) (y) (o : Other j y) {m : Mach Γ R} (a : m.Allows C j n Qr runs y) :
    Leaves (fun r => Kept (cost y) m r.2) (machine test C j n Qr runs 2 X y m) := by
  have before : Within ∅ m (m.before j y) := by
    rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact .refl ..
    cases x <;> first | exact .refl .. | (simp only [Mach.before]; split <;> exact ⟨rfl, rfl, rfl, Set.subset_union_left⟩)
  have after (b) (m' : Mach Γ R) : Within ∅ m' (m'.after y b) := by
    rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact .refl ..
    cases x <;> first | exact o.elim | exact ⟨rfl, rfl, rfl, Set.subset_union_left⟩ | (cases b <;> exact ⟨rfl, rfl, rfl, Set.subset_union_left⟩)
  rw [machine_of test a]
  exact leaves_map (answer_kept X y o _) fun r k => (((before.free (c := 0)).trans k).trans ((after ..).free (c := 0))).mono (by omega)
theorem step_plain (y : Inner Γ) (o : Other j y) : Step test C j n Qr runs y := by
  intro R σ H X₀ Q q F F' m t μ ν next inv al
  have e (X) : machine test C j n Qr runs 3 X y m = machine test C j n Qr runs 2 X₀ y m := by
    rw [machine_of test al, machine_of test al, answer_same X₀ X y o]
  simp only [e, both_mean, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  have k := lawWith_leaves (machine_kept X₀ y o al) t r hr
  have := next.le r.1.1 r.1.2 r.2 μ ν (inv.kept k)
  obtain ⟨_, -, w⟩ := k
  rwa [w.count] at this

end Glaze.Game.RimeKeys.Plant.Writing
