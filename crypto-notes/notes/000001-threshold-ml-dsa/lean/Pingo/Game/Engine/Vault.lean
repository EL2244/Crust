import Pingo.Game.Engine.Tools
import Common.Tools.Prog
/-! What the vault calls. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}

section Plain
variable {Q α β : Type} {R : Q → Type} {P : Q → Prop}
/-- Each call meets `P`. -/
abbrev Only (P : Q → Prop) (p : Prog Q R α) : Prop := Within P (fun _ => True) p
theorem only_pure (a : α) : Only P (pure a : Prog Q R α) := trivial
theorem only_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Only P p) (hf : ∀ a, Only P (f a)) : Only P (p >>= f) :=
  h.bind fun a _ => hf a
theorem only_map {p : Prog Q R α} {f : α → β} (h : Only P p) : Only P (f <$> p) := h.map fun _ _ => trivial
theorem only_ite {c : Prop} [Decidable c] {p q : Prog Q R α} (h : Only P p) (h' : Only P q) : Only P (if c then p else q) := by
  split_ifs <;> assumption
theorem only_elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Only P p) (hf : ∀ b, Only P (f b)) :
    Only P (o.elim p f) := by cases o; exacts [h, hf _]
theorem only_every {ι : Type} [Fintype ι] {f : ι → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (every f) :=
  (Within.every (Y := fun _ _ => True) h).mono (fun _ => id) fun _ _ => trivial
theorem only_below {n : Serial} {z : α} {f : Serial → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (below n z f) :=
  (Within.below h trivial).mono (fun _ => id) fun _ _ => trivial
theorem only_tree {node : ℕ → Dig → Dig → Prog Q R Dig} (h : ∀ p x y, Only P (node p x y)) (leaf d p) : Only P (tree node leaf d p) := by
  induction d generalizing p with
  | zero => trivial
  | succ d ih => exact only_bind (ih _) fun _ => only_bind (ih _) fun _ => h _ _ _
theorem only_path {node : ℕ → Dig → Dig → Prog Q R Dig} (h : ∀ p x y, Only P (node p x y)) (leaf n d p) :
    Only P (path node leaf n d p) := by
  induction n generalizing d p with
  | zero => trivial
  | succ n ih => exact only_bind (only_tree h _ _ _) fun _ => only_bind (ih _ _) fun _ => trivial
theorem only_climb {node : ℕ → Dig → Dig → Prog Q R Dig} (h : ∀ p x y, Only P (node p x y)) (p x l) : Only P (climb node p x l) := by
  induction l generalizing p x with
  | nil => trivial
  | cons y l ih =>
    unfold climb
    split_ifs <;> exact only_bind (h _ _ _) fun _ => ih _ _
end Plain

/-- The call names no pool. -/
abbrev Free (z : Ora Γ) : Prop := ∀ x, z ≠ poolAt x
theorem free_levels (r l h v) : Only Free (Folding.levels (S := Γ.shape) (F := F) r l h v) := by
  induction r generalizing l h with
  | zero => exact only_pure _
  | succ r ih => exact only_bind (Within.call fun _ => nofun) fun _ => only_bind (ih _ _ _) fun _ => only_pure _
theorem free_coins (π) : Only Free (Folding.coins (S := Γ.shape) (F := F) π) :=
  only_bind (Within.call fun _ => nofun) fun _ => only_bind (free_levels _ _ _ _) fun _ =>
    only_bind (Within.call fun _ => nofun) fun _ => only_pure _
theorem free_first (y) : Only Free (call (R := Ora.Ans (Γ := Γ)) (.first y) : Prog _ _ (Dig × (Fin 37 → F))) := ⟨fun _ => nofun, fun _ => trivial⟩
theorem free_view (y) : Only Free (call (R := Ora.Ans (Γ := Γ)) (.view y) : Prog _ _ (Dig × (Slot Γ → F))) := ⟨fun _ => nofun, fun _ => trivial⟩
theorem free_chain (v a) : Only Free (Folding.chain (S := Γ.shape) (F := F) v a) := ⟨fun _ => nofun, fun _ => trivial⟩
theorem only_oracles {α Ask : Type} {Ans : Ask → Type} {P : Ora Γ ⊕ Ask → Prop} (hP : ∀ z, Free z → P (.inl z))
    {p : Prog (Ora Γ) Ora.Ans α} (h : Only Free p) : Only P (onOracles (Ans := Ans) p) := h.via fun z hz => Within.call (hP z hz)

/-- A call of the vault that reads bits under the name `pid` alone and leaves the functionality alone. -/
def Calm (pid : Option Dig) : Ora Γ ⊕ Act Γ → Prop
  | .inl z => Free z
  | .inr (.start _) | .inr (.result _) => False
  | .inr (.score p ..) => pid = some p
  | .inr (.prove n _) => pid = some n.pid
  | .inr (.answer _ _ _ _ _ _ x) => ∀ p, pid = some (x p).name.pid
  | _ => True

variable {pid : Option Dig} {L : Layout Γ} {j : Place Γ}
theorem quiet_ora {z : Other Γ} (h : Free (.other z)) : Only (Quiet pid) (ora z) := Within.call h
theorem quiet_read {A : Finset (Party Γ)} {c : Cell Γ} (h : ∀ p b k j l, c = .bit p b k j l → pid = some p) :
    Only (Quiet pid) (ask (.read A c)) := Within.call h
attribute [local irreducible] Within every below
theorem quiet_cells {c : Cell Γ} (h : ∀ p b k j l, c = .bit p b k j l → pid = some p) : Only (Quiet pid) (cells L c) :=
  only_every fun _ => quiet_read h
theorem quiet_pieces (x) : Only (Quiet pid) (pieces L x) := only_map (quiet_cells nofun)
theorem quiet_pairs {c : Cell Γ} (h : ∀ p b k j l, c = .bit p b k j l → pid = some p) : Only (Quiet pid) (pairs L j c) :=
  only_every fun _ => quiet_read h
theorem quiet_bits {p : Dig} (h : pid = some p) (b k q) : Only (Quiet pid) (bits L p b k q) :=
  only_every fun _ => quiet_cells fun _ _ _ _ _ e => by cases e; exact h
theorem quiet_masks {n : Name Γ} (h : pid = some n.pid) (t p) : Only (Quiet pid) (masksOf L n t p) := by
  unfold masksOf
  exact only_bind (only_every fun _ => quiet_pieces _) fun _ => only_bind (only_every fun _ => quiet_pieces _) fun _ =>
    only_bind (only_every fun _ => quiet_pieces _) fun _ => only_bind (quiet_bits h _ _ _) fun _ => (only_pure _)
theorem quiet_folds (n : Name Γ) : Only (Quiet pid) (foldsOf L n) := only_every fun _ => quiet_cells nofun
theorem quiet_point {x : Item Γ} (h : pid = some x.name.pid) : Only (Quiet pid) (x.point L j) := by
  unfold Item.point
  exact only_bind (quiet_masks h _ _) fun _ => only_bind (quiet_folds _) fun _ => (only_pure _)
theorem quiet_prove {n : Name Γ} (h : pid = some n.pid) (part P a) : Only (Quiet pid) (prove part L j n P a) := by
  unfold prove
  exact only_bind (Within.sample _) fun _ => only_bind (quiet_masks h _ _) fun _ => only_elim (only_pure _) fun _ => only_ite
    (only_bind (only_oracles (fun _ => id) (free_first _)) fun _ => only_bind (quiet_folds _) fun _ =>
      only_bind (only_oracles (fun _ => id) ((Within.any _).serve (fun _ _ _ => free_chain _ _) _))
        fun _ => (only_pure _)) (only_pure _)

theorem quiet_vault (A part) {x : Ora Γ ⊕ Act Γ} (h : Calm pid x) (v : Vault Γ) : Only (Quiet pid) (Vault.serve A part L j x v) := by
  rcases x with z | x
  · exact only_map (only_oracles (fun _ => id) (Within.call h))
  cases x <;> simp only [Vault.serve, Vault.answer]
  case fresh => exact only_map (Within.sample _)
  case start | result => exact h.elim
  case kappa => exact only_map (only_every fun _ => quiet_pieces _)
  case leaf => exact only_bind (only_every fun _ => quiet_pieces _) fun _ => only_bind (Within.sample _) fun _ =>
      only_bind (Within.sample _) fun _ => only_map (quiet_ora fun _ => nofun)
  case point => exact only_map (quiet_cells nofun)
  case commit => exact only_bind (Within.sample _) fun _ => only_map (quiet_ora fun _ => nofun)
  case cells => exact only_elim (only_pure _) fun _ => only_bind (Within.sample _) fun _ => (only_bind
      (quiet_ora fun _ => nofun) fun _ => (only_pure _))
  case gate => exact only_map (quiet_read nofun)
  case reply => exact only_map (only_every fun _ => only_ite (only_bind (quiet_read nofun) fun _ => quiet_ora fun _ => nofun) (only_pure _))
  case score => exact only_elim (only_pure _) fun _ => only_bind (Within.sample _) fun _ => only_bind (quiet_bits h _ _ _) fun _ => (only_pure _)
  case prove => exact only_map (only_elim (only_pure _) fun _ => quiet_prove h _ _ _)
  case answer vw ct b k c γ x =>
    have rest : ∀ z : Option (Vec 5 Fq), Only (Quiet pid) (do
        let Δ ← every fun p => (x p).point L j
        (fun y => ((y, z), v)) <$> every fun p => if Keeps p then do
          let i := Γ.seat j b p
          let key ← cells L (.elem (.key vw (L.S i))); let blind ← cells L (.elem (.blind vw (L.S i)))
          let pad ← pairs L j (.elem (.pad vw (L.S i)))
          pure (some (Seeds.part Γ.places i key blind (across j pad) j (Folding.total γ Δ)))
        else pure none) := fun z =>
      only_bind (only_every fun p => quiet_point (h p)) fun _ => only_map (only_every fun _ => only_ite
        (only_bind (quiet_cells nofun) fun _ => only_bind (quiet_cells nofun) fun _ => only_bind (quiet_pairs nofun) fun _ => (only_pure _))
        (only_pure _))
    refine only_ite (only_bind (quiet_pairs nofun) fun _ => only_ite ?_ ?_) (only_bind (only_pure _) rest)
    · exact only_bind (quiet_cells nofun) fun _ => only_bind (quiet_ora fun _ => nofun) fun _ => only_bind (only_pure _) rest
    · exact only_bind (only_pure _) fun _ => only_bind (only_pure _) rest
end Pingo.Game.Engine
