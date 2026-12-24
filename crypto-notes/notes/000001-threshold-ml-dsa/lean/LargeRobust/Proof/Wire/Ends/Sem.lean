import LargeRobust.Proof.Wire.Ends.Outer
import MoulinCores.Proof.Wire.Relay.Sem
import Common.KeyOnly.Proof.Swap
import Common.Tools.Same

/-! # All games under a fixed function in place of the hash, as runs of the adversary beside code on cells -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly Function Classical
open MoulinCores.Wire.Relay (mean_aside byG fixed_true spent_zero)
open LargeTables (Profile)
open LargeTables.Signer.Ruled (withHash)
open scoped ENNReal
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {α β α' β' γ σ τ : Type}

abbrev Cells (R : Rings W) := Tab (Table.Val (R := R))
/-- The run of a player beside code on cells. -/
def score (h : (x : Bytes ⊕ Move W) → σ → OnCells R (Two (fun _ => Out) Move.Reply x × σ)) (s : σ) (A : Player W α) (φ : α → σ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith (under (ro Table.law) h) A (s, fun _ => none)) fun r => φ r.1 r.2.1
/-- A relation between the states that each move keeps. -/
theorem score_le {h : (x : Bytes ⊕ Move W) → σ → OnCells R (Two (fun _ => Out) Move.Reply x × σ)}
    {h' : (x : Bytes ⊕ Move W) → τ → OnCells R (Two (fun _ => Out) Move.Reply x × τ)} (Rel : σ × Cells R → τ × Cells R → Prop)
    (step : ∀ x u u', Rel u u' → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (under (ro Table.law) h x u) (under (ro Table.law) h' x u'))
    {s t} (first : Rel (s, fun _ => none) (t, fun _ => none)) (A : Player W α) {φ φ'} (one : ∀ a s, φ a s ≤ 1)
    (ends : ∀ a u u', Rel u u' → φ a u.1 ≤ φ' a u'.1) : score h s A φ ≤ score h' t A φ' := by
  have c := Coupled.run (Inv := fun _ => Rel) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
    (fun x s t n _ r => (step x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (spent_zero _) first
  have := c (fun r => φ r.1 r.2.1) (fun r => φ' r.1 r.2.1) (fun _ => one ..) fun r r' ⟨e, _, i⟩ => e ▸ ends _ _ _ i
  rwa [pow_zero, one_mul, mul_zero, add_zero] at this

def Twin (Rel : α → β → Prop) (c : OnCells R α) (c' : OnCells R β) : Prop := ∀ T,
  Coupled (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2) 1 0 (lawWith (ro Table.law) c T) (lawWith (ro Table.law) c' T)
namespace Twin
variable {Rel : α → β → Prop} {Rel' : α' → β' → Prop} {c : OnCells R α} {c' : OnCells R β}
theorem pure {a b} (h : Rel a b) : Twin (R := R) Rel (pure a) (pure b) := fun _ => Coupled.pure ⟨h, rfl⟩
theorem bind {f : α → OnCells R α'} {f' : β → OnCells R β'} (h : Twin Rel c c') (k : ∀ a b, Rel a b → Twin Rel' (f a) (f' b)) : Twin Rel' (c >>= f) (c' >>= f') :=
  fun T => by
    rw [lawWith_seq, lawWith_seq]
    exact ((h T).bind (k₂ := 1) (ε₂ := 0) fun r r' z => by rw [← z.2]; exact k _ _ z.1 r.2).mono (fun _ _ e => e) (by simp) (by simp)
theorem refl (c : OnCells R α) : Twin Eq c c := fun _ => (Coupled.refl _).mono (fun _ _ e => ⟨congrArg _ e, congrArg _ e⟩) le_rfl le_rfl
theorem mono {Rel₂ : α → β → Prop} (h : Twin Rel c c') (i : ∀ a b, Rel a b → Rel₂ a b) : Twin Rel₂ c c' :=
  fun T => (h T).mono (fun _ _ z => ⟨i _ _ z.1, z.2⟩) le_rfl le_rfl
theorem map {f : α → α'} {f' : β → β'} (h : Twin (fun a b => Rel' (f a) (f' b)) c c') : Twin Rel' (f <$> c) (f' <$> c') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ _ z => pure z
/-- The same code, and then related code. -/
theorem same (c : OnCells R γ) {f : γ → OnCells R α} {f' : γ → OnCells R β} (k : ∀ a, Twin Rel (f a) (f' a)) : Twin Rel (c >>= f) (c >>= f') :=
  (refl c).bind fun _ _ e => e ▸ k _
theorem maps (c : OnCells R γ) {f : γ → α} {f' : γ → β} (k : ∀ a, Rel (f a) (f' a)) : Twin Rel (f <$> c) (f' <$> c) := map ((refl c).mono fun _ _ e => e ▸ k _)
theorem draws {l : PMF α} {l' : PMF β} (h : Coupled Rel 1 0 l l') : Twin (R := R) Rel (sample l) (sample l') := fun T => by
  rw [lawWith_sample, lawWith_sample]; exact Coupled.map (h.mono (fun _ _ z => ⟨z, rfl⟩) le_rfl le_rfl)
theorem of_same {d : OnCells R α} {d' : OnCells R β} (e : c.Same d) (e' : c'.Same d') (h : Twin Rel d d') : Twin Rel c c' := fun T => by
  rw [e _ _ T, e' _ _ T]; exact h T
theorem foldlM {f : α → γ → OnCells R α} {f' : β → γ → OnCells R β} (k : ∀ a b x, Rel a b → Twin Rel (f a x) (f' b x)) (l : List γ) {a b} (h : Rel a b) :
    Twin Rel (l.foldlM f a) (l.foldlM f' b) := by
  induction l generalizing a b with
  | nil => exact pure h
  | cons x l ih => rw [List.foldlM_cons, List.foldlM_cons]; exact (k a b x h).bind fun _ _ z => ih z
/-- A draw on the right side alone. -/
theorem right {l : PMF γ} {f' : γ → OnCells R β} (k : ∀ b ∈ l.support, Twin Rel c (f' b)) : Twin Rel c (sample l >>= f') := fun T F F' h1 e => by
  rw [lawWith_sample_seq, mean_bind, one_mul, add_zero, ← mean_const l (mean _ F)]
  exact mean_mono _ fun b hb => by simpa only [one_mul, add_zero] using k b hb T F F' h1 e
end Twin
/-- A law with itself, on its support. -/
theorem coupled_self (l : PMF γ) {f : γ → α} {f' : γ → β} {Rel : α → β → Prop} (h : ∀ a ∈ l.support, Rel (f a) (f' a)) : Coupled Rel 1 0 (l.map f) (l.map f') :=
  fun F F' _ e => by rw [mean_map, mean_map, one_mul, add_zero]; exact mean_mono _ fun a ha => e _ _ (h a ha)
theorem score_twin {h : (x : Bytes ⊕ Move W) → σ → OnCells R (Two (fun _ => Out) Move.Reply x × σ)}
    {h' : (x : Bytes ⊕ Move W) → τ → OnCells R (Two (fun _ => Out) Move.Reply x × τ)} (Rel : σ → τ → Prop)
    (step : ∀ x s t, Rel s t → Twin (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x t)) {s t} (first : Rel s t) (A : Player W α) {φ φ'}
    (one : ∀ a s, φ a s ≤ 1) (ends : ∀ a s t, Rel s t → φ a s ≤ φ' a t) : score h s A φ ≤ score h' t A φ' :=
  score_le (fun u u' => Rel u.1 u'.1 ∧ u.2 = u'.2) (fun x u u' z => Coupled.map (by
    rw [← z.2]; exact (step x _ _ z.1 u.2).mono (fun _ _ y => ⟨y.1.1, y.1.2, y.2⟩) le_rfl le_rfl)) ⟨first, rfl⟩ A one fun a _ _ z => ends a _ _ z.1

/-- Twins, unless the right side is dead. -/
def Until (dead : β → Prop) (Rel : α → β → Prop) (c : OnCells R α) (c' : OnCells R β) : Prop := ∀ T,
  Coupled (fun r r' => dead r'.1 ∨ Rel r.1 r'.1 ∧ r.2 = r'.2) 1 0 (lawWith (ro Table.law) c T) (lawWith (ro Table.law) c' T)
theorem Twin.until {dead} {Rel : α → β → Prop} {c : OnCells R α} {c'} (h : Twin Rel c c') : Until dead Rel c c' := fun T => (h T).mono (fun _ _ => .inr) le_rfl le_rfl
theorem Until.stop {dead} {Rel : α → β → Prop} (c : OnCells R α) {b} (h : dead b) : Until dead Rel c (pure b) := fun T F F' _ e => by
  rw [lawWith_pure, mean_pure, one_mul, add_zero]; exact mean_le _ fun a _ => e _ _ (.inl h)
theorem Until.same {dead} {Rel : α → β → Prop} (c : OnCells R γ) {f : γ → OnCells R α} {f'} (k : ∀ a, Until dead Rel (f a) (f' a)) : Until dead Rel (c >>= f) (c >>= f') :=
  fun T F F' h1 e => by
    rw [lawWith_seq, lawWith_seq, mean_bind, mean_bind, one_mul, add_zero]
    exact mean_mono _ fun r _ => by simpa only [one_mul, add_zero] using k r.1 r.2 F F' h1 e
theorem Until.map {dead dead'} {Rel : α' → β' → Prop} {c : OnCells R α} {c' : OnCells R β} {f : α → α'} {f' : β → β'} (h : Until dead (fun a b => Rel (f a) (f' b)) c c')
    (d : ∀ b, dead b → dead' (f' b)) : Until dead' Rel (f <$> c) (f' <$> c') := fun T => by
  rw [lawWith_map, lawWith_map]; exact Coupled.map ((h T).mono (fun _ _ z => z.imp_left (d _)) le_rfl le_rfl)
theorem score_until {h : (x : Bytes ⊕ Move W) → σ → OnCells R (Two (fun _ => Out) Move.Reply x × σ)}
    {h' : (x : Bytes ⊕ Move W) → τ → OnCells R (Two (fun _ => Out) Move.Reply x × τ)} (dead : τ → Prop) (Rel : σ → τ → Prop)
    (step : ∀ x s t, Rel s t → Until (fun r => dead r.2) (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x t)) (stay : ∀ x t, dead t → ∃ a, h' x t = pure (a, t))
    {s t} (first : Rel s t) (A : Player W α) {φ φ'} (one : ∀ a s, φ a s ≤ 1) (ends : ∀ a s t, Rel s t → φ a s ≤ φ' a t) (full : ∀ a t, dead t → φ' a t = 1) :
    score h s A φ ≤ score h' t A φ' := by
  have d (A : Player W α) (t T) (e : dead t) : mean (lawWith (under (ro Table.law) h') A (t, T)) (fun r => φ' r.1 r.2.1) = 1 := by
    induction A with
    | ret a => exact (mean_pure ..).trans (full a t e)
    | draw q k ih => simp only [lawWith, mean_bind, ih, mean_const]
    | ask x k ih => obtain ⟨a, z⟩ := stay x t e; simp only [lawWith, under, z, lawWith_pure, PMF.pure_map, PMF.pure_bind, ih]
  unfold score
  generalize (fun _ => none : Cells R) = T
  induction A generalizing s t T with
  | ret a => simp only [lawWith, mean_pure]; exact ends a s t first
  | draw q k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b first T
  | ask x k ih =>
    simp only [lawWith, mean_bind, under, mean_map]
    have := step x s t first T (fun r => mean (lawWith (under (ro Table.law) h) (k r.1.1) (r.1.2, r.2)) fun r => φ r.1 r.2.1)
      (fun r => mean (lawWith (under (ro Table.law) h') (k r.1.1) (r.1.2, r.2)) fun r => φ' r.1 r.2.1) (fun _ => mean_le _ fun _ _ => one ..) fun r r' z =>
        z.elim (fun e => (d _ _ _ e).symm ▸ mean_le _ fun _ _ => one ..) fun ⟨⟨e₁, e₂⟩, e₃⟩ => e₁ ▸ e₃ ▸ ih _ e₂ _
    rwa [one_mul, add_zero] at this

variable (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key)
def last (a : Bytes × Sig) (B : Book W) : ℝ≥0∞ := fixed (V := fun _ => Out) g (won key a B) True
theorem last_le (a) (B : Book W) : last g key a B ≤ 1 := PMF.coe_le_one _ _
abbrev Board (R : Rings W) (σ : Type) := (x : Post W) → σ → OnCells R (x.Reply × σ)
/-- The caller beside a board. -/
def beside (b : Board R σ) (x : Bytes ⊕ Move W) (u : State W × σ) : OnCells R (Two (fun _ => Out) Move.Reply x × State W × σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (host R g C C' Q key x u.1).serve b u.2
theorem win_outer (b : Board R σ) (u : σ) (A : Player W (Bytes × Sig)) : win b u (outer R g C C' Q A) =
    mean (ideal Stock.key) fun key => score (beside g C C' Q key b) ({}, u) A fun y s => if s.1.dead then 1 else last g key y s.1.book := by
  rw [win, mean_lawWith_serve, outer, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq, mean_lawWith_serve, score]
  have := lawWith_abs (h := under (ro Table.law) (beside g C C' Q key b)) (fun w : (State W × σ) × Cells R => (w.1.1, w.1.2, w.2))
    (h' := under (under (ro Table.law) b) (host R g C C' Q key)) (fun x w => by simp only [under, beside, lawWith_map, PMF.map_comp, lawWith_serve]; rfl) A
    (({}, u), fun _ => none)
  refine (congrArg (mean · _) this.symm).trans ?_
  rw [mean_map]
  refine mean_congr _ fun r _ => ?_
  rw [mean_lawWith_map, mean_lawWith_sample]
  split_ifs with e
  · simp only [e, true_or, ind_pos trivial, mean_const]
  · simp only [e, false_or]; rw [last, ← mean_ind_true]

/-- Code that calls the hash and the tables, as code on cells. -/
def hashed (c : With R Bytes (fun _ => Out) α) : OnCells R α := c.via fun | .inl z => pure (g z) | .inr z => call (R := Table.Val) z
def wired : (x : Bytes ⊕ Move W) → Desk W → OnCells R (Two (fun _ => Out) Move.Reply x × Desk W)
  | .inl z, D => pure (g z, D)
  | .inr x, D => hashed g (move C C' Q key x D)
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
theorem fixed_game (A : Player W (Bytes × Sig)) : fixed (V := fun _ => Out) g (game R C C' Q A) True =
    mean (ideal Stock.key) fun key => score (wired (R := R) g C C' Q key) {} A fun y D => last g key y D.book := by
  let H (key : Key) : (x : Bytes ⊕ Move W) → Desk W → With R Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × Desk W)
    | .inl z, D => (·, D) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, D => move C C' Q key x D
  have e : game R C C' Q A = (do let key ← sample (ideal Stock.key); let r ← aside (Table.law (R := R)) (A.serve (H key) {}); won key r.1 r.2.book) := by
    unfold game
    exact congrArg _ (funext fun y => congrArg₂ _ (by congr 2) rfl)
  rw [fixed_true, e, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq, mean_aside, mean_lawWith_serve, score]
  have := lawWith_abs (h := under (ro Table.law) (wired g C C' Q key)) (fun w : Desk W × Cells R => (w.1, w.2, ()))
    (h' := under (MoulinCores.Wire.Relay.both Table.law (byG g)) (H key)) (fun x w => by
      rcases x with x | x
      · simp only [under, wired, H, lawWith_hashed, hashed, via_map, via_call, map_pure, lawWith_pure, PMF.pure_map]
      · simp only [under, wired, H, lawWith_hashed, PMF.map_comp]; rfl) A ({}, fun _ => none)
  refine (congrArg (mean · _) this.symm).trans ?_
  rw [mean_map]
  exact mean_congr _ fun r _ => by rw [last, fixed_true]

/-- The game on ideal steps as a host. -/
def steps : (x : Bytes ⊕ Call W) → Book W × Vault W → PMF (Two (fun _ => Out) (fun x => x.Reply × Book W) x × Book W × Vault W)
  | .inl z, u => .pure (g z, u)
  | .inr x, u => (lawWith (withHash g (Vault.answer key)) (Book.step C C' Q x u.1) u.2).map fun r => (r.1, r.1.2, r.2)
/-- Code of the translator, as code on cells. -/
def relayed (c : Relay R α) (u : Book W × Vault W) : OnCells R (α × Book W × Vault W) :=
  c.serve (fun | .inl z, u => sample (steps g C C' Q key z u) | .inr z, u => (·, u) <$> call (R := Table.Val) z) u
def translated : (x : Bytes ⊕ Move W) → Notes W × Book W × Vault W → OnCells R (Two (fun _ => Out) Move.Reply x × Notes W × Book W × Vault W)
  | .inl z, u => pure (g z, u)
  | .inr x, u => (fun r => (r.1.1, r.1.2, r.2)) <$> relayed g C C' Q key (u.1.move C C' x) u.2
theorem lawWith_relayed (c : Relay R α) (T : Cells R) (u) : lawWith (MoulinCores.Wire.Relay.both Table.law (steps g C C' Q key)) c (T, u) =
    (lawWith (ro Table.law) (relayed g C C' Q key c u) T).map fun r => (r.1.1, r.2, r.1.2) := by
  induction c using Prog.induction_do generalizing T u with
  | hp a => simp only [relayed, serve_pure, lawWith_pure, PMF.pure_map]
  | hs β l k ih => simp only [relayed, serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.map_bind] at ih ⊢; simp only [ih]
  | hc x k ih =>
    simp only [relayed, serve_seq, serve_call, lawWith_call_seq] at ih ⊢
    rcases x with x | x
    · simp only [MoulinCores.Wire.Relay.both, lawWith_sample_seq, PMF.map_bind, PMF.bind_map, comp_def, ih]
    · simp only [MoulinCores.Wire.Relay.both, bind_map_left, lawWith_call_seq, PMF.map_bind, PMF.bind_map, comp_def, ih]
theorem fixed_translated (A : Player W (Bytes × Sig)) : fixed (V := fun _ => Out) g (LargeRobust.game C C' Q (translate R C C' A)) True =
    mean (ideal Stock.key) fun key => score (translated (R := R) g C C' Q key) ({}, {}, {}) A fun y u => last g key y u.2.1 := by
  have w (B : Adversary W (Bytes × Sig)) : LargeRobust.game C C' Q B = (do
      let key ← sample (ideal Stock.key); let r ← (around C C' Q B).serve (keeper key) {}; won key r.1.1 r.1.2) := by
    unfold LargeRobust.game; congr
  rw [w]
  simp only [fixed_bind, fixed_sample, bind_true]
  refine mean_congr _ fun key _ => ?_
  rw [MoulinCores.Hash.fixed_served, keeper_fixed, around, mean_lawWith_serve]
  have h : under (withHash g (Vault.answer key)) (fun (x : Bytes ⊕ Call W) B => match x, B with
      | .inl x, B => (·, B) <$> LargeRobust.hash x | .inr x, B => (fun r => (r, r.2)) <$> Book.step C C' Q x B) = steps g C C' Q key := by
    funext x u
    rcases x with x | x
    · simp only [under, LargeRobust.hash, lawWith_map, lawWith_call, withHash, PMF.pure_map, steps]
    · simp only [under, steps, lawWith_map, PMF.map_comp]; rfl
  refine (congrArg (fun h => mean (lawWith h _ _) _) h).trans ?_
  let H : (x : Bytes ⊕ Move W) → Notes W → Relay R (Two (fun _ => Out) Move.Reply x × Notes W)
    | .inl z, M => (·, M) <$> call (R := Two (Two (fun _ => Out) fun x : Call W => x.Reply × Book W) Table.Val) (.inl (.inl z))
    | .inr x, M => M.move C C' x
  have e : translate R C C' A = Prod.fst <$> aside (Table.law (R := R)) (A.serve H {}) := by unfold translate; congr 3
  rw [e, mean_lawWith_map, mean_aside, mean_lawWith_serve, score]
  have := lawWith_abs (h := under (ro Table.law) (translated g C C' Q key)) (fun w : (Notes W × Book W × Vault W) × Cells R => (w.1.1, w.2, w.1.2))
    (h' := under (MoulinCores.Wire.Relay.both Table.law (steps g C C' Q key)) H) (fun x w => by
      rcases x with x | x
      · simp only [under, translated, H, lawWith_map, lawWith_call, MoulinCores.Wire.Relay.both, steps, lawWith_pure, PMF.pure_map]
      · simp only [under, translated, H, lawWith_relayed, lawWith_map, PMF.map_comp]; rfl) A (({}, {}, {}), fun _ => none)
  refine (congrArg (mean · _) this.symm).trans ?_
  rw [mean_map]
  rfl

end LargeRobust.Wire.Ends
