import Pingo.Game.Engine.Counts
import Pingo.Game.Honest.Seats

/-! # Pingo, an honest run: the calls under the labels pool and content -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold Game.Engine
open scoped ENNReal
variable {Γ : Family} {α β ι : Type}

section General
variable {Q : Type} {R : Q → Type} {o : Q → Bool}
theorem calls_call (x : Q) : Law.Calls o (call x : Prog Q R _) (o x).toNat := ⟨le_rfl, fun _ => trivial⟩
theorem only_call {x : Q} (h : o x = false) : Only (o · = false) (call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem calls_each {n c : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Law.Calls o (f i) c) : Law.Calls o (each n f) (n * c) := by
  induction n with
  | zero => trivial
  | succ n ih => exact calls_mono (calls_bind (h 0) fun _ => calls_then (ih fun i => h i.succ) fun _ => only_pure _) (by rw [add_one_mul, add_comm])
theorem calls_ite {c : Prop} [Decidable c] {p q : Prog Q R α} {n} (h : Law.Calls o p n) (h' : Law.Calls o q n) :
    Law.Calls o (if c then p else q) n := by split_ifs; exacts [h, h']
theorem calls_elim {x : Option β} {p : Prog Q R α} {f : β → Prog Q R α} {n} (h : Law.Calls o p n) (h' : ∀ b, Law.Calls o (f b) n) :
    Law.Calls o (x.elim p f) n := by cases x; exacts [h, h' _]
theorem calls_pure (a : α) (n) : Law.Calls o (pure a : Prog Q R α) n := trivial
/-- A rare value at marked points. -/
theorem rare_marked {ν : (z : Q) → PMF (R z)} {W : (z : Q) → R z → Prop} {ε : ℝ≥0∞}
    (hw : ∀ z, mean (ν z) (fun v => ind (W z v)) ≤ (o z).toNat * ε) {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) :
    mean (lawWith (ro ν) p fun _ => none) (fun r => ind (∃ z v, r.2 z = some v ∧ W z v)) ≤ n * ε := by
  refine (mean_lawWith_le_calls (h := ro ν) (δ := ε) (Ψ := fun T => ind (∃ z v, T z = some v ∧ W z v)) (Inv := fun _ _ => True)
    (c := fun _ => false) (fun _ _ _ _ _ _ _ => trivial) (fun x T _ _ _ => ?_) hp (Prog.Calls.none p 0).law trivial).trans_eq (by simp)
  rcases h : T x with _ | w
  · rw [ro_none ν h, mean_map]
    refine (mean_mono (g' := fun v => ind (∃ z u, T z = some u ∧ W z u) + ind (W x v)) _ fun v _ =>
      (ind_mono fun ⟨z, u, e1, e2⟩ => ?_).trans (ind_or_le ..)).trans (by rw [mean_add, mean_const]; gcongr; exact hw x)
    dsimp only at e1
    by_cases hz : z = x
    · subst hz; rw [update_self] at e1; cases e1; exact .inr e2
    · rw [update_of_ne hz] at e1; exact .inl ⟨z, u, e1, e2⟩
  · rw [ro_some ν h, mean_pure]; exact le_self_add
end General

variable (a b : Bool)
/-- Marks the calls under the label pool if `a`, and those under the label content if `b`. -/
def mark : Ora Γ → Bool | .other (.digest (.pool ..)) => a | .other (.digest (.content ..)) => b | _ => false
def marks {Y : Type} : Ora Γ ⊕ Y → Bool | .inl z => mark a b z | .inr _ => false
def costs : Command (types Γ) ⊕ In Γ → Bool | .inr (.coins _) => a | .inr (.reveal ..) => b | _ => false
def moves : Move (scheme Γ) → Bool | .oracle z => mark a b z | .step _ _ x => costs a b x | _ => false
/-- No call is marked. -/
abbrev Idle {Y : Type} {V : Y → Type} (p : Prog (Ora Γ ⊕ Y) (Two Ora.Ans V) α) : Prop := Only (marks a b · = false) p
variable {a b} {L : Layout Γ} {j : Place Γ}
theorem idle_levels (r l h v) : Only (mark a b · = false) (Folding.levels (S := Γ.shape) (F := F) r l h v) := by
  induction r generalizing l h with
  | zero => exact only_pure _
  | succ r ih => exact only_bind (only_call rfl) fun _ => only_bind (ih _ _ _) fun _ => only_pure _
theorem idle_on {Y : Type} {V : Y → Type} {p : Prog (Ora Γ) Ora.Ans α} (h : Only (mark a b · = false) p) :
    Idle a b (onOracles (Ans := V) p) := h.via fun _ hz => only_call (o := marks a b) hz
theorem idle_first (y) : Only (mark a b · = false) (call (R := Ora.Ans (Γ := Γ)) (.first y) : Prog _ _ (Dig × (Fin 37 → F))) :=
  ⟨rfl, fun _ => trivial⟩
theorem idle_view (y) : Only (mark a b · = false) (call (R := Ora.Ans (Γ := Γ)) (.view y) : Prog _ _ (Dig × (Slot Γ → F))) :=
  ⟨rfl, fun _ => trivial⟩
theorem idle_chain (v s) : Only (mark a b · = false) (Folding.chain (S := Γ.shape) (F := F) v s) := ⟨rfl, fun _ => trivial⟩
theorem idle_ora {z : Other Γ} (h : mark a b (.other z) = false) : Idle a b (ora z) := only_call h
theorem idle_ask (x : Ask Γ) : Idle a b (ask x) := only_call rfl
theorem idle_hash {z : Other Γ} (h : mark a b (.other z) = false) : Idle a b (hash z) := only_call h
theorem idle_dig {z : Point Γ} (h : mark a b (.other (.digest z)) = false) : Idle a b (dig z) := only_call h
theorem idle_act (x : Act Γ) : Idle a b (act x) := only_call rfl
theorem idle_fips (p : P α) : Idle a b (fips (Γ := Γ) p) := (Within.any p).via fun _ _ => idle_hash rfl
theorem idle_node (p : Dig) (k i q x y) : Idle a b (nodeOf (Γ := Γ) p k i q x y) := idle_dig rfl
theorem calls_every [Fintype ι] {Q : Type} {R : Q → Type} {o : Q → Bool} {c : ℕ} {f : ι → Prog Q R α} (h : ∀ i, Law.Calls o (f i) c) :
    Law.Calls o (every f) (Fintype.card ι * c) := calls_map (calls_each fun _ => h _) _
attribute [local irreducible] Within every below

/-! ## The vault -/
theorem idle_cells (c : Cell Γ) : Idle a b (cells L c) := only_every fun _ => idle_ask _
theorem idle_pieces (x) : Idle a b (pieces L x) := only_map (idle_cells _)
theorem idle_pairs (c : Cell Γ) : Idle a b (pairs L j c) := only_every fun _ => idle_ask _
theorem idle_bits (p k k' q) : Idle a b (bits L p k k' q) := only_every fun _ => idle_cells _
theorem idle_masks (n : Name Γ) (t p) : Idle a b (masksOf L n t p) := by
  unfold masksOf
  exact only_bind (only_every fun _ => idle_pieces _) fun _ => only_bind (only_every fun _ => idle_pieces _) fun _ =>
    only_bind (only_every fun _ => idle_pieces _) fun _ => only_bind (idle_bits ..) fun _ => only_pure _
theorem idle_folds (n : Name Γ) : Idle a b (foldsOf L n) := only_every fun _ => idle_cells _
theorem idle_point (x : Item Γ) : Idle a b (x.point L j) := by
  unfold Item.point
  exact only_bind (idle_masks ..) fun _ => only_bind (idle_folds _) fun _ => only_pure _
theorem idle_prove (n : Name Γ) (part P s) : Idle a b (prove part L j n P s) := by
  unfold prove
  exact only_bind (Within.sample _) fun _ => only_bind (idle_masks ..) fun _ => only_elim (only_pure _) fun _ => only_ite
    (only_bind (idle_on (idle_first _)) fun _ => only_bind (idle_folds _) fun _ =>
      only_bind (idle_on ((Within.any _).serve (fun _ _ _ => idle_chain _ _) _)) fun _ => only_pure _) (only_pure _)
theorem idle_vault (A part) (x : Act Γ) (v : Vault Γ) : Idle a b (v.answer A part L j x) := by
  cases x <;> simp only [Vault.answer]
  case fresh => exact only_map (Within.sample _)
  case start | result | gate => exact only_map (idle_ask _)
  case kappa => exact only_map (only_every fun _ => idle_pieces _)
  case leaf => exact only_bind (only_every fun _ => idle_pieces _) fun _ => only_bind (Within.sample _) fun _ =>
      only_bind (Within.sample _) fun _ => only_map (idle_ora rfl)
  case point => exact only_map (idle_cells _)
  case commit => exact only_bind (Within.sample _) fun _ => only_map (idle_ora rfl)
  case cells => exact only_elim (only_pure _) fun _ => only_bind (Within.sample _) fun _ => only_bind (idle_ora rfl) fun _ => only_pure _
  case reply => exact only_map (only_every fun _ => only_ite (only_bind (idle_ask _) fun _ => idle_ora rfl) (only_pure _))
  case score => exact only_elim (only_pure _) fun _ => only_bind (Within.sample _) fun _ => only_bind (idle_bits ..) fun _ => only_pure _
  case prove => exact only_map (only_elim (only_pure _) fun _ => idle_prove ..)
  case answer vw ct k k' c γ x =>
    have rest : ∀ z : Option (Vec 5 Fq), Idle a b (do
        let Δ ← every fun p => (x p).point L j
        (fun y => ((y, z), v)) <$> every fun p => if Keeps p then do
          let i := Γ.seat j k p
          let key ← cells L (.elem (.key vw (L.S i))); let blind ← cells L (.elem (.blind vw (L.S i)))
          let pad ← pairs L j (.elem (.pad vw (L.S i)))
          pure (some (Seeds.part Γ.places i key blind (across j pad) j (Folding.total γ Δ)))
        else pure none) := fun z =>
      only_bind (only_every fun p => idle_point _) fun _ => only_map (only_every fun _ => only_ite
        (only_bind (idle_cells _) fun _ => only_bind (idle_cells _) fun _ => only_bind (idle_pairs _) fun _ => only_pure _) (only_pure _))
    refine only_ite (only_bind (idle_pairs _) fun _ => only_ite ?_ ?_) (only_bind (only_pure _) rest)
    · exact only_bind (idle_cells _) fun _ => only_bind (idle_ora rfl) fun _ => only_bind (only_pure _) rest
    · exact only_bind (only_pure _) fun _ => only_bind (only_pure _) rest
end Pingo.Honest
