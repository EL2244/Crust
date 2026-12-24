import Pingo.Game.Wire.CostDesks

/-! # Pingo: what the outer layer spends on a call of an oracle or of the vault

A call in the list of the book has paid for one more guess. A name that was counted has paid for its call `pool`. -/
noncomputable section
namespace Pingo.Game.Cost
open Classical Finset Function
open Common Common.Threshold
open scoped ENNReal
variable {Γ : Family} {α : Type}

/-- The weights of the calls of the outer layer. -/
structure Fees where (f g pool kappa toss score prove respond view : ℕ)
namespace Fees
variable (v : Fees)
def of : Bytes ⊕ Inner Γ → ℕ
  | .inl _ => v.f
  | .inr (.tryLeaf ..) | .inr (.trySd ..) | .inr (.tryTurn ..) | .inr (.tryGate ..) | .inr (.tryKey ..) => v.g
  | .inr (.pool _ L) => v.pool * (L.blocks * L.size) | .inr (.kappa ..) => v.kappa | .inr (.toss ..) => v.toss
  | .inr (.score ..) => v.score | .inr (.prove ..) => v.prove | .inr (.respond ..) => v.respond | .inr (.view ..) => v.view
  | _ => 0
def o : ℕ := v.f + 2 * v.g
def rates (L : Layout Γ) : Rates where
  o := v.o
  fresh := 0
  start := 0
  named := v.pool * (L.blocks * L.size)
  kappa := v.kappa
  leaf := 0
  point := L.blocks * L.size * v.toss
  note := 0
  commit := 0
  cells := 0
  gate := L.size * (17 * v.o)
  reply := 17 * v.o + L.size * (17 * v.o)
  score := v.score
  answer := v.view
  prove := v.prove + 10 * v.o
  respond := v.respond
end Fees
abbrev Title (Γ : Family) := Layout Γ × (Place Γ → Salt)
/-- The name was hashed, and its pool was started. -/
def Done (t : Tab (Ora.Ans (Γ := Γ))) (u : Dig → Layout Γ → Party Γ → Prop) (x : Title Γ) : Prop :=
  ∃ pid, t (.other (.digest (.pool x.1 x.2))) = some pid ∧ ∃ M i, u pid M i
/-- The attempts of the names that were counted and not yet started. -/
def credit (U : Set (Title Γ)) (t : Tab (Ora.Ans (Γ := Γ))) (u : Dig → Layout Γ → Party Γ → Prop) : ℝ≥0∞ :=
  ∑' x : Title Γ, if x ∈ U ∧ ¬ Done t u x then (x.1.blocks * x.1.size : ℕ) else 0
theorem credit_mono {U : Set (Title Γ)} {t t' u u'} (h : ∀ x, Done t u x → Done t' u' x) : credit U t' u' ≤ credit U t u :=
  ENNReal.tsum_le_tsum fun x => by
    split
    · rename_i e; rw [if_pos ⟨e.1, fun d => e.2 (h x d)⟩]
    · exact zero_le
theorem credit_update {U : Set (Title Γ)} {t u} {z : Ora Γ} (a : z.Ans)
    (h : t z = none ∨ ∀ L list, z ≠ .other (.digest (.pool L list))) : credit U (update t z (some a)) u ≤ credit U t u :=
  credit_mono fun x ⟨pid, e, e'⟩ => ⟨pid, by
    rw [update_of_ne, e]; rintro rfl
    rcases h with h | h
    · exact absurd (e.symm.trans h) (Option.some_ne_none _)
    · exact h _ _ rfl, e'⟩
/-- The potential, where `E` reads the desks and the runs that have begun. -/
def pot (v : Fees) (E : (Party Γ → Desk Γ) → (Party Γ → ℕ → Prop) → ℝ≥0∞) (U : Set (Title Γ)) (s : Book Γ) : ℝ≥0∞ :=
  E s.desk s.begun + (v.g * s.calls.length : ℕ) + v.pool * credit U s.table s.started

section Vault
variable {v : Fees} {E : (Party Γ → Desk Γ) → (Party Γ → ℕ → Prop) → ℝ≥0∞} {U : Set (Title Γ)} {c : ℕ}
theorem w_inner (x : Inner Γ) (h : v.of (.inr x) ≤ c := by exact le_rfl) : Pays v.of (pot v E U) (inner x) c :=
  .lift (.call (R := Two _ Inner.Ans) (.inr x) h)
theorem w_draw {β : Type} (p : PMF β) : Pays v.of (pot v E U) (draw p) c := .lift (.sample _)
theorem w_program (z : Other Γ) (a : z.Ans) (h : ∀ L list, z ≠ .digest (.pool L list) := by intros; nofun) :
    Pays v.of (pot v E U) (program z a) c :=
  .modify fun _ => add_le_add le_rfl (mul_le_mul_right (credit_update _ (.inr fun _ _ e => h _ _ (by injection e))) _)
theorem w_guess (z : Other Γ) : Pays v.of (pot v E U) (guess z) v.g := by
  unfold guess; split
  iterate 5 exact .bind (w_inner _) (b := 0) fun _ => .pure
  exacts [w_inner _, .pure]
theorem w_again (P : Other Γ → Prop) : Pays v.of (pot v E U) (again P) c := .intro fun s => by
  refine ((Pays.forM (w := v.of) (Φ := pot v E U) (f := fun z => do let _ ← guess z) (fun z => .bind (w_guess z) (b := 0) fun _ => .pure)
    (s.calls.filter fun z => decide (P z))).out { s with calls := s.calls.filter fun z => !decide (P z) }).trans (le_trans ?_ le_add_self)
  simp only [pot]
  rw [List.length_eq_length_filter_add (l := s.calls) fun z => decide (P z)]
  exact le_of_eq (by push_cast; ring)
theorem w_fresh (z : Ora Γ) : Pays v.of (pot v E U) (fresh z) (2 * v.g) := by
  unfold fresh; split
  · refine .mono (.bind (a := v.g) (.intro fun s => ?_) fun _ => .bind (w_guess _) (b := 0) fun _ => .elim (w_draw _) fun _ => .pure) (by omega)
    show pot v E U _ ≤ _
    simp only [pot, List.length_cons]
    exact le_of_eq (by push_cast; ring)
  · exact w_draw _
/-- The call that names a pool leaves its digest in the table. -/
theorem w_name (L : Layout Γ) (list : Place Γ → Salt) (s : Book Γ) :
    worst v.of (oracle (.other (.digest (.pool L list))) s)
      (fun r => if r.2.table (.other (.digest (.pool L list))) = some r.1 then pot v E U r.2 else ⊤) ≤ v.o + pot v E U s := by
  show worst v.of (((s.table (.other (.digest (.pool L list)))).elim _ pure : Keeping Γ _) s) _ ≤ _
  cases h : s.table (.other (.digest (.pool L list))) with
  | some a => exact (if_pos h).le.trans le_add_self
  | none =>
    refine iSup₂_le fun a _ => ?_
    show (if update s.table (.other (.digest (.pool L list))) (some a) (.other (.digest (.pool L list))) = some a then
      E s.desk s.begun + (v.g * (s.calls.length + 1) : ℕ) + v.pool * credit U (update s.table (.other (.digest (.pool L list))) (some a)) s.started
      else ⊤) ≤ _
    rw [if_pos (update_self ..)]
    simp only [pot, Fees.o]
    refine (add_le_add le_rfl (mul_le_mul_right (credit_update _ (.inl h)) _)).trans ?_
    push_cast
    calc _ ≤ (v.f + v.g : ℝ≥0∞) + _ := le_add_self
      _ = _ := by ring
theorem w_oracle (z : Ora Γ) : Pays v.of (pot v E U) (oracle z) v.o := by
  by_cases h : ∃ L list, z = .other (.digest (.pool L list))
  · obtain ⟨L, list, rfl⟩ := h
    exact .intro fun s => le_trans (worst_mono _ fun r => by split <;> [exact le_rfl; exact le_top]) (w_name L list s)
  unfold oracle; split
  · exact .lift (.call (R := Two _ Inner.Ans) (.inl _) (Nat.le_add_right ..))
  · refine .free .get fun _ => .elim (.mono (.bind (w_fresh _) (b := 0) fun _ => .free (.modify fun _ => ?_) fun _ => .pure)
      (Nat.le_add_left ..)) fun _ => .pure
    exact add_le_add le_rfl (mul_le_mul_right (credit_update _ (.inr fun _ _ e => h ⟨_, _, e⟩)) _)
theorem w_other (z : Other Γ) : Pays v.of (pot v E U) (other z) v.o := w_oracle _
variable (s : Small Γ) (C : Finset (Party Γ)) (L : Layout Γ) (j : Place Γ)
theorem w_opening (x m lst a) : Pays v.of (pot v E U) (opening C L x m lst a) (L.blocks * L.size * v.toss) := by
  unfold opening
  exact .free .get fun _ => .free (.elim (w_draw _) fun _ => .pure) fun _ => .free (w_program _ _) fun _ =>
    .free (.modify fun _ => le_rfl) fun _ => .forPool fun _ _ => .free .get fun _ => .bind (w_inner (.toss ..)) (b := 0) fun _ =>
      .forFree (fun _ => .ite (fun _ => w_program _ _) fun _ => .pure) _
theorem w_enter (pid ct b) : Pays v.of (pot v E U) (enter j pid ct b) 0 := by
  unfold enter
  refine .free .get fun s => ?_
  dsimp only
  refine .ite (fun _ => .free (w_inner (.content ..)) fun _ => .free (w_again _) fun _ => ?_) fun _ => ?_ <;>
  exact .ite (fun _ => .free (w_inner (.bind ..)) fun _ => .modify fun _ => le_rfl) fun _ => .modify fun _ => le_rfl
theorem w_folding (ct) (n l h u) : Pays v.of (pot v E U) (folding j ct n l h u) (n * v.o) := by
  induction n generalizing l h u with
  | zero => exact .pure
  | succ n ih =>
    unfold folding
    refine .mono (.bind (w_oracle _) (b := n * v.o) fun _ => .free (w_inner (.coin ..)) fun _ => ?_) (by rw [Nat.succ_mul, add_comm])
    split
    exacts [.map (ih ..), .pure]
include s
theorem w_expose (pid ct b msg p) : Pays v.of (pot v E U) (expose C L pid ct b msg p) (L.size * (17 * v.o)) := by
  unfold expose
  refine .free .get fun _ => .ite (fun _ => .bind ?_ (b := 0) fun _ => .free (w_inner (.opens ..)) fun _ => .free (w_program _ _) fun _ =>
    .free (.forFree (fun _ => .ite (fun _ => w_program _ _) fun _ => .pure) _) fun _ => .modify fun _ => le_rfl) fun _ => .pure
  unfold closing
  refine .free .get fun _ => ?_
  split
  · split
    · exact .ite (fun _ => .map (.mapRange le_rfl fun _ => .bind (.mapRange s.active fun _ => .ite (fun _ => .pure) fun _ => w_other _)
        (b := 0) fun _ => .pure)) fun _ => .pure
    · exact .pure
  · exact .pure
/-- **A call of the vault.** -/
theorem w_vault (y z msg) (x : Act Γ) : Pays v.of (pot v E U) (vault C L j y z msg x) ((v.rates L).w y (.inr x)) := by
  have started (pid : Dig) : Pays v.of (pot v E U) (modify fun s =>
      { s with started := fun p M i => s.started p M i ∨ (p, M, i) = (pid, L, L.S j) } : Keeping Γ Unit) 0 :=
    .modify fun _ => add_le_add le_rfl (mul_le_mul_right (credit_mono fun x ⟨p, e, M, i, e'⟩ => ⟨p, e, M, i, .inl e'⟩) _)
  cases x <;> unfold vault <;> dsimp only [Rates.w, Fees.rates]
  case fresh => exact w_draw _
  case start =>
    exact .free .get fun _ => .ite (fun _ => .mono (.bind (w_inner (.pool ..)) fun _ => started _) (by simp [Fees.of]))
      fun _ => .mono (started _) (Nat.zero_le _)
  case result => exact .free .get fun _ => .elim .pure fun _ => .map (w_inner (.coins ..))
  case kappa => exact w_inner (.kappa ..)
  case leaf =>
    exact .free (w_inner (.leaf ..)) fun _ => .free (w_again _) fun _ => .free (w_draw _) fun _ => .free (.modify fun _ => le_rfl) fun _ => .pure
  case point =>
    split
    · refine .free .get fun _ => .ite (fun _ => .free (w_inner (.list ..)) fun _ => .free (w_again _) fun _ => ?_) fun _ => ?_ <;>
      · refine .free (.modify fun _ => le_rfl) fun _ => .free (w_inner (.point ..)) fun _ => ?_
        split
        · exact .free .get fun _ => .ite (fun _ => .mono (.bind (w_opening ..) (b := 0) fun _ => .free (.modify fun _ => le_rfl) fun _ => .pure)
            (by omega)) fun _ => .free (.modify fun _ => le_rfl) fun _ => .pure
        · exact .pure
    · exact .pure
  case commit =>
    exact .free (w_inner (.commit ..)) fun _ => .free (w_again _) fun _ => .free (w_draw _) fun _ => .free (.modify fun _ => le_rfl) fun _ => .pure
  case cells => exact .free (w_inner (.cells ..)) fun _ => .free (.modify fun _ => le_rfl) fun _ => .pure
  case gate =>
    split
    · exact .free (w_enter ..) fun _ => .dite (fun _ => .free (w_inner (.gate ..)) fun _ => .free (w_program _ _) fun _ =>
        .free (.modify fun _ => le_rfl) fun _ => .bind (w_expose s ..) (b := 0) fun _ => .pure) fun _ => w_inner (.read ..) (Nat.zero_le _)
    · exact .pure
  case reply =>
    split
    · exact .free (w_enter ..) fun _ => .bind (.mapRange s.T fun _ => .ite (fun _ => .free (w_inner (.read ..)) fun _ => w_other _) fun _ => .pure)
        fun _ => .free (w_inner (.reply ..)) fun _ => .free (.modify fun _ => le_rfl) fun _ => .bind (w_expose s ..) (b := 0) fun _ => .pure
    · exact .pure
  case score => exact w_inner (.score ..)
  case prove =>
    exact .bind (w_inner (.prove ..)) fun _ => .elim .pure fun _ => .free .get fun _ => .free (w_program _ _) fun _ =>
      .mono (.bind (w_oracle (.first _)) fun _ => .free (w_inner (.weights ..)) fun _ => .bind (w_folding ..) (b := 0) fun _ => .pure) (by omega)
  case answer =>
    refine .free .get fun _ => .ite (fun _ => .bind (w_inner (.view ..)) fun _ => .free (w_again _) fun _ => ?_)
      fun _ => .mono (a := v.respond) ?_ (Nat.le_add_left ..) <;>
    · refine .free (.modify fun _ => le_rfl) fun _ => .ite (fun _ => .bind (.map (w_inner (.respond ..))) (b := 0) fun _ => ?_)
        fun _ => .free .pure fun _ => .mono (a := 0) ?_ (Nat.zero_le _) <;>
      exact .bind (.mapRange (a := 0) le_rfl fun _ => .ite (fun _ => .map (w_inner (.part ..))) fun _ => .pure) (b := 0) fun _ => .pure
end Vault
end Pingo.Game.Cost
