import LargeTables.Proof.Wire.Ends.Kept
import MoulinCores.Proof.Wire.Relay.Sem
import Common.KeyOnly.Proof.Swap

/-! # Both games under a fixed function in place of the hash, as runs of the adversary beside one host -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Function Classical
open MoulinTables (Shares)
open MoulinCores.Wire.Relay (both mean_aside byG fixed_true spent_zero)
open scoped ENNReal
variable {p : Profile} {R : Rings p}

theorem bind_same {α β γ : Type} {Rel : β → γ → Prop} (μ : PMF α) {f : α → PMF β} {f' : α → PMF γ}
    (h : ∀ a ∈ μ.support, Coupled Rel 1 0 (f a) (f' a)) : Coupled Rel 1 0 (μ.bind f) (μ.bind f') := fun F F' h1 e => by
  rw [mean_bind, mean_bind, one_mul, add_zero]
  exact mean_mono _ fun a ha => by simpa only [one_mul, add_zero] using h a ha F F' h1 e
theorem bind_rel {α α' β γ : Type} {Rel₀ : α → α' → Prop} {Rel : β → γ → Prop} {μ : PMF α} {μ' : PMF α'} {f : α → PMF β} {f' : α' → PMF γ}
    (c : Coupled Rel₀ 1 0 μ μ') (h : ∀ a a', Rel₀ a a' → Coupled Rel 1 0 (f a) (f' a')) : Coupled Rel 1 0 (μ.bind f) (μ'.bind f') :=
  (c.bind h).mono (fun _ _ e => e) (by simp) (by simp)
/-- A fact on the support of the left side joins the relation. -/
theorem and_left {α β : Type} {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} {E : α → Prop} (c : Coupled Rel 1 0 μ μ') (h : ∀ a ∈ μ.support, E a) :
    Coupled (fun a b => Rel a b ∧ E a) 1 0 μ μ' := fun F F' h1 hF => by
  rw [mean_congr _ (g' := fun a => if E a then F a else 0) fun a ha => (if_pos (h a ha)).symm]
  refine c _ F' (fun a => ?_) fun a b r => ?_ <;> split_ifs with e
  exacts [h1 a, zero_le, hF a b ⟨r, e⟩, zero_le]

variable (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key)
/-- The function g beside the vault with the sampler. -/
def sampledBy : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => .pure (g z, V)
  | .inr z, V => Vault.sampled ν key z V
/-- The game on ideal steps as a host. -/
def ideal' : (x : Bytes ⊕ Call p) → Book p × Vault p → PMF (Two (fun _ => Out) Call.Reply x × Book p × Vault p)
  | .inl z, u => .pure (g z, u)
  | .inr x, u => (lawWith (sampledBy g ν key) (Book.step C Q x u.1) u.2).map fun o => (o.1.1, o.1.2, o.2)
def relayHost : (x : Bytes ⊕ Turn R) → Notes R → Relay R (Two (fun _ => Out) Turn.Reply x × Notes R)
  | .inl z, M => (·, M) <$> call (R := Two (Two (fun _ => Out) Call.Reply) Table.Val) (.inl (.inl z))
  | .inr x, M => M.turn C Q C' x
abbrev Tbl (R : Rings p) := Tab (Table.Val (R := R))
/-- What answers the operations, the posts of the caller, and the calls of the translator. -/
def low := under (ro (Cell.law (R := R))) (first C C')
def below := under (low (R := R) C C') (leanO C C')
def above := both (Table.law (R := R)) (ideal' g C Q ν key)
abbrev Left (R : Rings p) := State R × (Rec R × Mem R) × Side R × Cells R
abbrev Right (R : Rings p) := Notes R × Tbl R × Book p × Vault p
def hostL : (x : Bytes ⊕ Turn R) → Left R → PMF (Two (fun _ => Out) Turn.Reply x × Left R) := under (below (R := R) C C') (outerHost g C C' Q ν key)
def hostR : (x : Bytes ⊕ Turn R) → Right R → PMF (Two (fun _ => Out) Turn.Reply x × Right R) := under (above (R := R) g C Q ν key) (relayHost C C' Q)
def last (a : Bytes × Sig) (B : Book p) : ℝ≥0∞ := fixed (V := fun _ => Out) g (won key a B) True

theorem left {W : Type} (start : PMF (Key × W)) (A : W → Player R (Bytes × Sig)) : win₁ C C' (beside' (leanO C C') (outer g C C' Q ν start A)) =
    mean start fun y => mean (lawWith (hostL g C C' Q ν y.1) (A y.2) ({}, ({}, {}), {}, fun _ => none)) fun r => last g y.1 r.1 r.2.1.desk.book := by
  rw [win₁, under', mean_lawWith_serve, beside', mean_lawWith_map, mean_lawWith_serve, outer, mean_lawWith_sample_seq]
  refine mean_congr _ fun y _ => ?_
  rw [mean_lawWith_seq]
  refine (mean_lawWith_serve (below C C') (outerHost g C C' Q ν y.1) (A y.2) _ _ _).trans (mean_congr _ fun r _ => ?_)
  rw [mean_lawWith_sample, last, ← mean_ind_true]

def keeperBy : (x : Bytes ⊕ Ask p) → Vault p → P (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => (·, V) <$> call x
  | .inr x, V => sample (Vault.sampled ν key x V)
theorem right {W : Type} (start : PMF (Key × W)) (A : W → Player R (Bytes × Sig)) :
    fixed (V := fun _ => Out) g (gameShown ν C Q start fun w => translate C Q C' (A w)) True =
    mean start fun y => mean (lawWith (hostR g C C' Q ν y.1) (A y.2) ({}, fun _ => none, {}, {})) fun r => last g y.1 r.1 r.2.2.2.1 := by
  have e (w) : translate C Q C' (A w) = Prod.fst <$> aside Table.law ((A w).serve (relayHost C C' Q) {}) := by
    unfold translate; congr 3
  have w (B : W → Adversary p (Bytes × Sig)) : gameShown ν C Q start B = (do
      let y ← sample start
      let r ← (around C Q (B y.2)).serve (keeperBy ν y.1) {}
      won y.1 r.1.1 r.1.2) := by
    unfold gameShown; congr
  rw [w]
  simp only [fixed_bind, fixed_sample, bind_true]
  refine mean_congr _ fun y _ => ?_
  have k : (fun x s => fixed (V := fun _ => Out) g (keeperBy (p := p) ν y.1 x s)) = sampledBy g ν y.1 := by
    funext x s
    rcases x with x | x
    · simp only [keeperBy, fixed_map, fixed_call, PMF.pure_map, sampledBy]
    · exact fixed_sample _ _
  rw [fixed_lawWith, k, around, mean_lawWith_serve]
  have h : under (sampledBy g ν y.1) (fun (x : Bytes ⊕ Call p) B => match x, B with
      | .inl x, B => (·, B) <$> LargeTables.hash x | .inr x, B => Book.step C Q x B) = ideal' g C Q ν y.1 := by
    funext x u
    rcases x with x | x
    · simp only [under, LargeTables.hash, lawWith_map, lawWith_call, sampledBy, PMF.pure_map, ideal']
    · rfl
  refine (congrArg (fun h => mean (lawWith h _ _) _) h).trans ?_
  rw [e, mean_lawWith_map, mean_aside, mean_lawWith_serve]
  rfl

/-- A relation between the states of the two hosts that each move keeps gives the step. -/
theorem of_coupled {W : Type} (start : PMF (Key × W)) (A : W → Player R (Bytes × Sig)) (Rel : Key → Left R → Right R → Prop)
    (first : ∀ key, Rel key ({}, ({}, {}), {}, fun _ => none) ({}, fun _ => none, {}, {}))
    (step : ∀ key x s t, Rel key s t →
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel key r.2 r'.2) 1 0 (hostL (R := R) g C C' Q ν key x s) (hostR g C C' Q ν key x t))
    (ends : ∀ key s t, Rel key s t → s.1.desk.book.key = t.2.2.1.key ∧ s.1.desk.book.signed = t.2.2.1.signed) :
    win₁ C C' (beside' (leanO C C') (outer g C C' Q ν start A)) ≤
      fixed (V := fun _ => Out) g (gameShown ν C Q start fun w => translate C Q C' (A w)) True := by
  rw [left, right]
  refine mean_mono _ fun y _ => ?_
  have c := Coupled.run (Inv := fun _ => Rel y.1) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
    (fun x s t n _ r => (step y.1 x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A y.2) (n := 0) (spent_zero _) (first y.1)
  have := c (fun r => last g y.1 r.1 r.2.1.desk.book) (fun r => last g y.1 r.1 r.2.2.2.1) (fun _ => PMF.coe_le_one _ _)
    fun r r' ⟨e, _, i⟩ => by simp only [last, won, e, (ends y.1 _ _ i).1, (ends y.1 _ _ i).2, le_refl]
  rwa [pow_zero, one_mul, mul_zero, add_zero] at this

/-! ## Twins -/
/-- The tables stand in the cells. -/
def Same (T : Cells R) (T' : Tbl R) : Prop := ∀ z, T (.table z) = T' z
/-- Code on operations and code of the translator that make the same draws and read the same tables. The game below the translator is not called. -/
def Twin {α β : Type} (Rel : α → β → Prop) (c : Ops R α) (c' : Relay R β) : Prop := ∀ g Q ν key (S : Side R) T T' u, Same T T' →
  Coupled (fun r r' => Rel r.1 r'.1 ∧ Same r.2.2 r'.2.1 ∧ r'.2.2 = u) 1 0 (lawWith (low C C') c (S, T)) (lawWith (above g C Q ν key) c' (T', u))

/-- The memory of the board is that of the translator. -/
structure Alike (B : Rec R) (N : Mem R) (M : Notes R) : Prop where
  (who : M.who = B.who) (sent : M.sent = N.sent) (shut : M.shut = N.shut) (opened : M.opened = N.opened) (set : M.set = N.set)

end LargeTables.Wire.Ends.Relay
