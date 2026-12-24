import LargeFew.Proof.Wire.Outer
import MoulinCores.Proof.Wire.Relay.Sem
import Common.KeyOnly.Proof.Swap
import Common.Tools.Same

/-! # All games under a fixed function in place of the hash, as runs of the adversary beside code on cells -/
noncomputable section
namespace LargeFew.Wire.Ends
open Common Common.KeyOnly Function Classical
open MoulinCores.Wire.Relay (mean_aside byG fixed_true spent_zero)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α σ τ : Type}

abbrev Cells (R : Rings p) := Tab (Table.Val (R := R))
/-- The run of a player beside code on cells. -/
def score (h : (x : Bytes ⊕ Move R) → σ → OnCells R (Two (fun _ => Out) Move.Reply x × σ)) (s : σ) (A : Player R α) (φ : α → σ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith (under (ro Table.law) h) A (s, fun _ => none)) fun r => φ r.1 r.2.1
/-- A relation between the states that each move keeps. -/
theorem score_le {h : (x : Bytes ⊕ Move R) → σ → OnCells R (Two (fun _ => Out) Move.Reply x × σ)}
    {h' : (x : Bytes ⊕ Move R) → τ → OnCells R (Two (fun _ => Out) Move.Reply x × τ)} (Rel : σ × Cells R → τ × Cells R → Prop)
    (step : ∀ x u u', Rel u u' → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (under (ro Table.law) h x u) (under (ro Table.law) h' x u'))
    {s t} (first : Rel (s, fun _ => none) (t, fun _ => none)) (A : Player R α) {φ φ'} (one : ∀ a s, φ a s ≤ 1)
    (ends : ∀ a u u', Rel u u' → φ a u.1 ≤ φ' a u'.1) : score h s A φ ≤ score h' t A φ' := by
  have c := Coupled.run (Inv := fun _ => Rel) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
    (fun x s t n _ r => (step x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (spent_zero _) first
  have := c (fun r => φ r.1 r.2.1) (fun r => φ' r.1 r.2.1) (fun _ => one ..) fun r r' ⟨e, _, i⟩ => e ▸ ends _ _ _ i
  rwa [pow_zero, one_mul, mul_zero, add_zero] at this

variable (g : Bytes → Out) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (key : Key)
def last (a : Bytes × Sig) (B : Book p) : ℝ≥0∞ := fixed (V := fun _ => Out) g (won key a B) True
theorem last_le (a) (B : Book p) : last g key a B ≤ 1 := PMF.coe_le_one _ _
/-- The caller beside two boards. -/
def beside (a : TossBoard R σ) (b : SumBoard R τ) : (x : Bytes ⊕ Move R) → State R × σ × τ → OnCells R (Two (fun _ => Out) Move.Reply x × State R × σ × τ)
  | .inl z, u => pure (g z, u)
  | .inr x, u => (fun r => (r.1.1, r.1.2, r.2)) <$> (u.1.move g C Cs Q key x).serve (both a b) u.2
theorem win_outer (a : TossBoard R σ) (b : SumBoard R τ) (u : σ × τ) (A : Player R (Bytes × Sig)) : win (both a b) u (outer g C Cs Q A) =
    mean (ideal Stock.key) fun key => score (beside g C Cs Q key a b) ({}, u) A fun y s => last g key y s.1.book := by
  rw [win, mean_lawWith_serve, outer, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq, mean_lawWith_serve, score]
  have e : under (under (ro Table.law) (both a b)) (fun (x : Bytes ⊕ Move R) (s : State R) => match x, s with
      | .inl z, s => pure (g z, s) | .inr x, s => s.move g C Cs Q key x) = fun x w =>
      (under (ro Table.law) (beside g C Cs Q key a b) x ((w.1, w.2.1), w.2.2)).map fun r => (r.1, r.2.1.1, r.2.1.2, r.2.2) := by
    funext x w
    rcases x with x | x
    · simp only [under, beside, lawWith_pure, PMF.pure_map]
    · simp only [under, beside, lawWith_map, PMF.map_comp, lawWith_serve]; rfl
  have := lawWith_abs (h := under (ro Table.law) (beside g C Cs Q key a b)) (fun w : (State R × σ × τ) × Cells R => (w.1.1, w.1.2, w.2))
    (h' := under (under (ro Table.law) (both a b)) (fun (x : Bytes ⊕ Move R) (s : State R) => match x, s with
      | .inl z, s => pure (g z, s) | .inr x, s => s.move g C Cs Q key x)) (fun x w => by rw [e]) A (({}, u), fun _ => none)
  refine (congrArg (mean · _) this.symm).trans ?_
  rw [mean_map]
  exact mean_congr _ fun r _ => by rw [mean_lawWith_sample, last, ← mean_ind_true]

/-- Code that calls the hash and the tables, as code on cells. -/
def hashed (c : With R Bytes (fun _ => Out) α) : OnCells R α := c.via fun | .inl z => pure (g z) | .inr z => call (R := Table.Val) z
def wired : (x : Bytes ⊕ Move R) → Desk R → OnCells R (Two (fun _ => Out) Move.Reply x × Desk R)
  | .inl z, W => pure (g z, W)
  | .inr x, W => hashed g (move C C' Cs Q key x W)
theorem lawWith_hashed (c : With R Bytes (fun _ => Out) α) (T : Cells R) :
    lawWith (MoulinCores.Wire.Relay.both Table.law (byG g)) c (T, ()) = (lawWith (ro Table.law) (hashed g c) T).map fun r => (r.1, r.2, ()) := by
  induction c using Prog.induction_do generalizing T with
  | hp a => simp only [hashed, via_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [hashed, via_bind, via_sample, lawWith_sample_seq, PMF.map_bind] at ih ⊢; simp only [ih]
  | hc x k ih =>
    simp only [hashed, via_bind, via_call, lawWith_call_seq] at ih ⊢
    rcases x with x | x
    · simp only [MoulinCores.Wire.Relay.both, byG, PMF.pure_map, PMF.pure_bind, pure_bind, ih]
    · simp only [MoulinCores.Wire.Relay.both, lawWith_call_seq, PMF.map_bind, PMF.bind_map, comp_def, ih]
theorem fixed_game (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (game C C' Cs Q A) True =
    mean (ideal Stock.key) fun key => score (wired g C C' Cs Q key) {} A fun y W => last g key y W.book := by
  let H (key : Key) : (x : Bytes ⊕ Move R) → Desk R → With R Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × Desk R)
    | .inl z, W => (·, W) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, W => move C C' Cs Q key x W
  have e : game C C' Cs Q A = (do let key ← sample (ideal Stock.key); let r ← aside Table.law (A.serve (H key) {}); won key r.1 r.2.book) := by
    unfold game
    exact congrArg _ (funext fun y => congrArg₂ _ (by congr 2) rfl)
  rw [fixed_true, e, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq, mean_aside, mean_lawWith_serve, score]
  have := lawWith_abs (h := under (ro Table.law) (wired g C C' Cs Q key)) (fun w : Desk R × Cells R => (w.1, w.2, ()))
    (h' := under (MoulinCores.Wire.Relay.both Table.law (byG g)) (H key)) (fun x w => by
      rcases x with x | x
      · simp only [under, wired, H, lawWith_hashed, hashed, via_map, via_call, map_pure, lawWith_pure, PMF.pure_map]
      · simp only [under, wired, H, lawWith_hashed, PMF.map_comp]; rfl) A ({}, fun _ => none)
  refine (congrArg (mean · _) this.symm).trans ?_
  rw [mean_map]
  exact mean_congr _ fun r _ => by rw [last, fixed_true]

/-- The true answers. -/
def truly : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => .pure (g z, V)
  | .inr z, V => Vault.answer key z V
/-- The game on ideal steps as a host. -/
def steps : (x : Bytes ⊕ Call p) → Book p × Vault p → PMF (Two (fun _ => Out) (fun x => x.Reply × Book p) x × Book p × Vault p)
  | .inl z, u => .pure (g z, u)
  | .inr x, u => (lawWith (truly g key) (Book.step C Cs Q (u.1.Lets C x) x u.1) u.2).map fun r => (r.1, r.1.2, r.2)
/-- Code of the translator, as code on cells. -/
def relayed (c : Relay R α) (u : Book p × Vault p) : OnCells R (α × Book p × Vault p) :=
  c.serve (fun | .inl z, u => sample (steps g C Cs Q key z u) | .inr z, u => (·, u) <$> call (R := Table.Val) z) u
def translated : (x : Bytes ⊕ Move R) → Notes R × Book p × Vault p → OnCells R (Two (fun _ => Out) Move.Reply x × Notes R × Book p × Vault p)
  | .inl z, u => pure (g z, u)
  | .inr x, u => (fun r => (r.1.1, r.1.2, r.2)) <$> relayed g C Cs Q key (u.1.move C Cs x) u.2
theorem lawWith_relayed (c : Relay R α) (T : Cells R) (u) : lawWith (MoulinCores.Wire.Relay.both Table.law (steps g C Cs Q key)) c (T, u) =
    (lawWith (ro Table.law) (relayed g C Cs Q key c u) T).map fun r => (r.1.1, r.2, r.1.2) := by
  induction c using Prog.induction_do generalizing T u with
  | hp a => simp only [relayed, serve_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [relayed, serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.map_bind] at ih ⊢; simp only [ih]
  | hc x k ih =>
    simp only [relayed, serve_seq, serve_call, lawWith_call_seq] at ih ⊢
    rcases x with x | x
    · simp only [MoulinCores.Wire.Relay.both, lawWith_sample_seq, PMF.map_bind, PMF.bind_map, comp_def, ih]
    · simp only [MoulinCores.Wire.Relay.both, bind_map_left, lawWith_call_seq, PMF.map_bind, PMF.bind_map, comp_def, ih]
theorem fixed_translated (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (LargeFew.game C Cs Q (translate C Cs A)) True =
    mean (ideal Stock.key) fun key => score (translated g C Cs Q key) ({}, {}, {}) A fun y u => last g key y u.2.1 := by
  have w (B : Adversary p (Bytes × Sig)) : LargeFew.game C Cs Q B = (do
      let key ← sample (ideal Stock.key); let r ← (around C Cs Q B).serve (keeper key) {}; won key r.1.1 r.1.2) := by
    unfold LargeFew.game; congr
  rw [w]
  simp only [fixed_bind, fixed_sample, bind_true]
  refine mean_congr _ fun key _ => ?_
  have k : (fun x s => fixed (V := fun _ => Out) g (keeper (p := p) key x s)) = truly g key := by
    funext x s
    rcases x with x | x
    · simp only [keeper, fixed_map, fixed_call, PMF.pure_map, truly]
    · exact fixed_sample _ _
  rw [fixed_lawWith, k, around, mean_lawWith_serve]
  have h : under (truly g key) (fun (x : Bytes ⊕ Call p) B => match x, B with
      | .inl x, B => (·, B) <$> LargeFew.hash x | .inr x, B => (fun r => (r, r.2)) <$> Book.step C Cs Q (B.Lets C x) x B) = steps g C Cs Q key := by
    funext x u
    rcases x with x | x
    · simp only [under, LargeFew.hash, lawWith_map, lawWith_call, truly, PMF.pure_map, steps]
    · simp only [under, steps, lawWith_map, PMF.map_comp]; rfl
  refine (congrArg (fun h => mean (lawWith h _ _) _) h).trans ?_
  let H : (x : Bytes ⊕ Move R) → Notes R → Relay R (Two (fun _ => Out) Move.Reply x × Notes R)
    | .inl z, M => (·, M) <$> call (R := Two (Two (fun _ => Out) fun x : Call p => x.Reply × Book p) Table.Val) (.inl (.inl z))
    | .inr x, M => M.move C Cs x
  have e : translate C Cs A = Prod.fst <$> aside Table.law (A.serve H {}) := by unfold translate; congr 3
  rw [e, mean_lawWith_map, mean_aside, mean_lawWith_serve, score]
  have := lawWith_abs (h := under (ro Table.law) (translated g C Cs Q key)) (fun w : (Notes R × Book p × Vault p) × Cells R => (w.1.1, w.2, w.1.2))
    (h' := under (MoulinCores.Wire.Relay.both Table.law (steps g C Cs Q key)) H) (fun x w => by
      rcases x with x | x
      · simp only [under, translated, H, lawWith_map, lawWith_call, MoulinCores.Wire.Relay.both, steps, lawWith_pure, PMF.pure_map]
      · simp only [under, translated, H, lawWith_relayed, lawWith_map, PMF.map_comp]; rfl) A (({}, {}, {}), fun _ => none)
  refine (congrArg (mean · _) this.symm).trans ?_
  rw [mean_map]
  rfl

end LargeFew.Wire.Ends
