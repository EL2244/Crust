import OutsideTables.Proof.Wire.Ends.Defs
import MoulinCores.Proof.Cells
import Common.KeyOnly.Proof.Whole
import Common.KeyOnly.Proof.Fixed
import Common.KeyOnly.Proof.Swap

/-! # All games on one family of oracles, and the steps at the two ends -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fp)
open scoped ENNReal
variable {p : Profile} (R : Rings p)

/-- The hash and all cells. -/
abbrev U := Bytes ⊕ Cell R
abbrev UV : U R → Type := Two (fun _ => Out) (Cell.Val R)
def law : (z : U R) → PMF (UV R z) | .inl _ => unif Out | .inr c => Cell.law R c
abbrev Low := Prog (U R) (UV R)
variable {R} {α σ τ : Type}
def hashed (z : Bytes) : Low R Out := call (R := UV R) (.inl z)
def cells (c : Work R α) : Low R α := c.via fun z => call (R := UV R) (.inr z)
/-- The cell of a table, as in `lift`. -/
def cellOf : (z : Table R) → Work R z.Val | .oracle z => mine (.oracle z) | .mac b a j s => mine (.mac b a j s) | z => tab z
def tables (c : With R Bytes (fun _ => Out) α) : Low R α := c.via fun | .inl z => hashed z | .inr z => cells (cellOf z)
def chance (c : Low R Prop) : ℝ≥0∞ := lazy (law R) c (fun _ => none) True
/-- The host of a player, from the code for the moves. -/
def hostOf (k : (x : Move R) → σ → Low R (x.Reply × σ)) : (x : Bytes ⊕ Move R) → σ → Low R (Two (fun _ => Out) Move.Reply x × σ)
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => k x s
/-- The event on a book and a vault. -/
def ending (E : Event p α) (key : Key) (a : α) (v : Book p × Vault p) : Low R Prop := (E key a v.2.items v.1.key v.1.called v.1.signed).via hashed
/-- A whole run, from the code for the moves, the first state, and the book and the vault that the event reads. -/
def whole (E : Event p α) (P' : Player R α) (k : Key → (x : Move R) → σ → Low R (x.Reply × σ)) (s : σ) (view : σ → Book p × Vault p) : Low R Prop := do
  let key ← sample (ideal Stock.key)
  let r ← P'.serve (hostOf (k key)) s
  ending E key r.1 (view r.2)

variable (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key)
/-- The game on messages. -/
def wireMove (x : Move R) (s : Desk R × Vault p) : Low R (x.Reply × Desk R × Vault p) := tables (move C C' Cs cap key x s)
/-- The same, where Take also asks that the told commitments of honest helpers were sent. The field `noise` is not used. -/
def strictMove : (x : Move R) → State R → Low R (x.Reply × State R)
  | .hand a b ν, s => (fun r : Option (Handed R) × Desk R × Vault p => (r.1, { s with
      desk := r.2.1, vault := r.2.2, given := r.1.elim s.given fun u => update s.given b (update (s.given b) a (some u.sealed)) })) <$>
      wireMove C C' Cs cap key (.hand a b ν) (s.desk, s.vault)
  | .take j b w c mac, s => do
    let ok : Prop ← tables (macsHold C s.desk j b c mac)
    (fun r : Prop × Desk R × Vault p => (r.1, { s with desk := r.2.1, vault := r.2.2 })) <$> tables (Wire.booked C Cs cap key
      (ok ∧ ∀ x ∈ s.desk.book.orders b, ∀ a ∉ C, s.given b a = some (own c b x a)) (.take j b w c) (s.desk, s.vault))
  | x, s => (fun r => (r.1, { s with desk := r.2.1, vault := r.2.2 })) <$> wireMove C C' Cs cap key x (s.desk, s.vault)
/-- What answers the calls of `outer`. -/
def below (h : Host R) : (x : Bytes ⊕ Post R) → Board R → Low R (Two (fun _ => Out) Post.Reply x × Board R)
  | .inl z, B => (·, B) <$> hashed z
  | .inr x, B => cells (h x B)
def boardMove (h : Host R) (x : Move R) (s : State R × Board R) : Low R (x.Reply × State R × Board R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (outerMove C C' Cs cap key x s.1).serve (below h) s.2
/-- The vault beside the hash. -/
def guard : (x : Bytes ⊕ Ask p) → Vault p → Low R (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl z, V => (·, V) <$> hashed z
  | .inr x, V => sample (Vault.answer key x V)
/-- What answers the calls of the translator. -/
def above : (x : (Bytes ⊕ Call p) ⊕ Own R) → Book p × Vault p → Low R (Two (Two (fun _ => Out) Call.Reply) Own.Val x × Book p × Vault p)
  | .inl (.inl z), s => (·, s) <$> hashed z
  | .inl (.inr x), s => (fun r => (r.1.1, r.1.2, r.2)) <$> (Book.step C Cs cap (s.1.Lets x) x s.1).serve (guard key) s.2
  | .inr z, s => (·, s) <$> cells (mine z)
def stepsMove (x : Move R) (s : (Desk R × Notes R) × Book p × Vault p) : Low R (x.Reply × (Desk R × Notes R) × Book p × Vault p) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (relay C C' Cs cap x s.1).serve (above C Cs cap key) s.2
variable (E : Event p α) (P' : Player R α)
def wireGame : Low R Prop := whole E P' (wireMove C C' Cs cap) ({}, {}) fun s => (s.1.book, s.2)
def strictGame : Low R Prop := whole E P' (strictMove C C' Cs cap) {} fun s => (s.desk.book, s.vault)
def boardGame (h : Host R) : Low R Prop := whole E P' (fun key => boardMove C C' Cs cap key h) ({}, {}) fun s => (s.1.desk.book, s.1.vault)
def stepsGame : Low R Prop := whole E P' (stepsMove C C' Cs cap) (({}, {}), {}, {}) (·.2)

/-! ## The steps -/
def Normal : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (α : Type) (E : Event p α) (P' : Player R α),
  Pr (onWire C C' Cs cap E P') = (chance (wireGame C C' Cs cap E P')).toReal ∧
  (∀ h, odds h (absorb (outer C C' Cs cap E P')) = (chance (boardGame C C' Cs cap E P' h)).toReal) ∧
  Pr (onSteps C Cs cap E (translate C C' Cs cap P')) = (chance (stepsGame C C' Cs cap E P')).toReal
def StepMacs : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (ε ε' : ℝ) (α : Type) (E : Event p α)
  (P' : Player R α) (h g m u : ℕ), Fine C C' Cs R ε ε' → P'.Calls h g m u →
  chance (wireGame C C' Cs cap E P') ≤ chance (strictGame C C' Cs cap E P') + u * .ofReal ε
def StepReal : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (ε ε' : ℝ) (α : Type) (E : Event p α)
  (P' : Player R α) g, Fine C C' Cs R ε ε' →
  fixed g (strictGame C C' Cs cap E P') True ≤ fixed g (boardGame C C' Cs cap E P' (board C Cs cap (realForm C C' Cs))) True
def StepRelay : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (ε ε' : ℝ) (α : Type) (E : Event p α)
  (P' : Player R α) g, Fine C C' Cs R ε ε' →
  fixed g (boardGame C C' Cs cap E P' (board C Cs cap (lockForm C Cs True))) True ≤ fixed g (stepsGame C C' Cs cap E P') True

instance (z : U R) : Countable (UV R z) := by
  rcases z with _ | ((_ | _) | (z | _ | _ | _ | _ | _ | _ | _ | _)) | (z | _ | _ | _ | _ | _) <;> first | infer_instance | (cases z <;> infer_instance)
theorem chance_le {c c' : Low R Prop} (h : ∀ g, fixed g c True ≤ fixed g c' True) : chance c ≤ chance c' := by
  have := Whole.lift (law R) c c' (pure False) (pure False) 1 0 fun g => by
    simpa only [fixed_pure, pure_true, ind_neg not_false, add_zero, one_mul] using h g
  rwa [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, add_zero, one_mul] at this
theorem chance_top (c : Low R Prop) : chance c ≠ ⊤ := PMF.apply_ne_top _ _
theorem partReal_of (n : Normal) (a : StepMacs) (b : StepReal) : PartReal := fun p R C C' Cs cap ε ε' α E P' h g m u fine calls => by
  obtain ⟨e₁, e₂, -⟩ := n p R C C' Cs cap α E P'
  have ε0 : 0 ≤ ε := le_trans (by positivity) fine.rings.large.2.2.1
  have := (a p R C C' Cs cap ε ε' α E P' h g m u fine calls).trans
    (add_le_add (chance_le fun g => b p R C C' Cs cap ε ε' α E P' g fine) le_rfl)
  rw [e₁, e₂]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨chance_top _, ENNReal.mul_ne_top (by simp) (by simp)⟩) this).trans_eq ?_
  rw [ENNReal.toReal_add (chance_top _) (ENNReal.mul_ne_top (by simp) (by simp)), ENNReal.toReal_mul, ENNReal.toReal_ofReal ε0]; simp
theorem partRelay_of (n : Normal) (b : StepRelay) : PartRelay := fun p R C C' Cs cap ε ε' α E P' fine => by
  obtain ⟨-, e₂, e₃⟩ := n p R C C' Cs cap α E P'
  rw [e₂, e₃]
  exact ENNReal.toReal_mono (chance_top _) (chance_le fun g => b p R C C' Cs cap ε ε' α E P' g fine)

/-! ## Whole runs under fixed oracles -/
variable {C C' Cs cap key E P'} (g : (z : U R) → UV R z)
theorem fixed_serve {Q Z : Type} {A : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (A x × σ)) (c : Prog Q A α) (s : σ) :
    fixed g (c.serve h s) = lawWith (fun x s => fixed g (h x s)) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem fixed_whole (k : Key → (x : Move R) → σ → Low R (x.Reply × σ)) (s : σ) (view : σ → Book p × Vault p) : fixed g (whole E P' k s view) True =
    mean (ideal Stock.key) fun key => mean (lawWith (fun x s => fixed g (hostOf (k key) x s)) P' s) fun r => fixed g (ending E key r.1 (view r.2)) True := by
  simp only [whole, fixed_bind, fixed_sample, bind_true, fixed_serve]
/-- A relation that each move keeps, and under which the event reads the same. -/
theorem whole_le {k : Key → (x : Move R) → σ → Low R (x.Reply × σ)} {k' : Key → (x : Move R) → τ → Low R (x.Reply × τ)} {s t view view'}
    (Rel : Key → σ → τ → Prop) (first : ∀ key, Rel key s t)
    (step : ∀ key x s t, Rel key s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel key r.2 r'.2) 1 0 (fixed g (k key x s)) (fixed g (k' key x t)))
    (ends : ∀ key s t, Rel key s t → (view s).2.items = (view' t).2.items ∧ (view s).1.key = (view' t).1.key ∧
      (view s).1.called = (view' t).1.called ∧ (view s).1.signed = (view' t).1.signed) :
    fixed g (whole E P' k s view) True ≤ fixed g (whole E P' k' t view') True := by
  rw [fixed_whole, fixed_whole]
  refine mean_mono _ fun key _ => ?_
  have c : MoulinCores.Sim (Rel key) (fun x s => fixed g (hostOf (k key) x s)) fun x t => fixed g (hostOf (k' key) x t) := fun x s t h => by
    rcases x with z | x
    · simp only [hostOf, hashed, fixed_map, fixed_call, PMF.pure_map]; exact .pure ⟨rfl, h⟩
    · exact step key x s t h
  have := c.run P' (first key) (fun r => fixed g (ending E key r.1 (view r.2)) True) (fun r => fixed g (ending E key r.1 (view' r.2)) True)
    (fun _ => PMF.coe_le_one _ _) fun r r' ⟨e, h⟩ => by
      obtain ⟨a, b, c, d⟩ := ends key _ _ h
      simp only [ending, e, a, b, c, d, le_refl]
  rwa [one_mul, add_zero] at this

end OutsideTables.Wire.Ends
