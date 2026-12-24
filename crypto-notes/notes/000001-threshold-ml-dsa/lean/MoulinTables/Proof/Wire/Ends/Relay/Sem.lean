import MoulinTables.Proof.Wire.Ends.Outcomes
import MoulinCores.Proof.Wire.Relay.Sem
import MoulinCores.Proof.Profiles

/-! # Both games under a fixed function in place of the hash, and code that calls the further oracles alone -/
noncomputable section
namespace MoulinTables.Wire.Ends.Relay
open Common Common.KeyOnly Function Classical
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

/-! ## Twins -/
section Twin
variable {X X' α α' β β' σ σ' : Type} {A : X → Type} {A' : X' → Type}
/-- Two programs that make the same draws and the same calls of the further oracles, and end with related values. -/
inductive Twin (Rel : α → α' → Prop) : With R X A α → With R X' A' α' → Prop
  | ret {a a'} : Rel a a' → Twin Rel (.ret a) (.ret a')
  | draw {γ : Type} (μ : PMF γ) {k k'} : (∀ b, Twin Rel (k b) (k' b)) → Twin Rel (.draw μ k) (.draw μ k')
  | ask (z : Table R) {k k'} : (∀ b, Twin Rel (k b) (k' b)) → Twin Rel (.ask (.inr z) k) (.ask (.inr z) k')
namespace Twin
variable {Rel : α → α' → Prop} {Rel' : β → β' → Prop}
theorem pure {a a'} (h : Rel a a') : Twin (R := R) (A := A) (A' := A') Rel (Pure.pure a) (Pure.pure a') := .ret h
theorem bind {c : With R X A α} {c' : With R X' A' α'} {f : α → With R X A β} {f' : α' → With R X' A' β'} (h : Twin Rel c c')
    (hf : ∀ a a', Rel a a' → Twin Rel' (f a) (f' a')) : Twin Rel' (c >>= f) (c' >>= f') := by
  induction h with
  | ret h => exact hf _ _ h
  | draw μ _ ih => exact .draw μ ih
  | ask z _ ih => exact .ask z ih
theorem same {c : With R X A α} {c' : With R X' A' α} {f : α → With R X A β} {f' : α → With R X' A' β'} (h : Twin Eq c c')
    (hf : ∀ a, Twin Rel' (f a) (f' a)) : Twin Rel' (c >>= f) (c' >>= f') := h.bind fun a _ e => e ▸ hf a
theorem map {c : With R X A α} {c' : With R X' A' α'} {f : α → β} {f' : α' → β'} (h : Twin Rel c c') (hf : ∀ a a', Rel a a' → Rel' (f a) (f' a')) :
    Twin Rel' (f <$> c) (f' <$> c') := h.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f' a)) fun _ _ e => .ret (hf _ _ e)
theorem look (z : Table R) : Twin (A := A) (A' := A') Eq (look z) (look z) := .ask z fun _ => .ret rfl
theorem sample (μ : PMF α) : Twin (R := R) (A := A) (A' := A') Eq (sample μ) (sample μ) := .draw μ fun _ => .ret rfl
theorem each {n : ℕ} {f : Fin n → With R X A α} {f' : Fin n → With R X' A' α} (h : ∀ i, Twin Eq (f i) (f' i)) :
    Twin Eq (each n f) (each n f') := by
  induction n with
  | zero => exact .ret rfl
  | succ n ih => exact (h 0).same fun _ => (ih fun i => h i.succ).same fun _ => .ret rfl
theorem ite {P : Prop} {_ : Decidable P} {c d : With R X A α} {c' d' : With R X' A' α'} (h : P → Twin Rel c c') (h' : ¬ P → Twin Rel d d') :
    Twin Rel (if P then c else d) (if P then c' else d') := by split_ifs with e; exacts [h e, h' e]
theorem foldlM {γ : Type} {Rel : α → α' → Prop} {f : α → γ → With R X A α} {f' : α' → γ → With R X' A' α'} (l : List γ)
    (h : ∀ x ∈ l, ∀ a a', Rel a a' → Twin Rel (f a x) (f' a' x)) {a a'} (e : Rel a a') : Twin Rel (l.foldlM f a) (l.foldlM f' a') := by
  induction l generalizing a a' with
  | nil => exact .ret e
  | cons x l ih => exact (h x (by simp) _ _ e).bind fun _ _ e => ih (fun y hy => h y (by simp [hy])) e
theorem coupled {c : With R X A α} {c' : With R X' A' α'} (h : Twin Rel c c') (G : (x : X) → σ → PMF (A x × σ)) (G' : (x : X') → σ' → PMF (A' x × σ'))
    (T s s') : Coupled (fun r r' => Rel r.1 r'.1 ∧ r.2.1 = r'.2.1 ∧ r.2.2 = s ∧ r'.2.2 = s') 1 0
      (lawWith (both Table.law G) c (T, s)) (lawWith (both Table.law G') c' (T, s')) := by
  induction h generalizing T with
  | ret h => exact .pure ⟨h, rfl, rfl, rfl⟩
  | draw μ _ ih => exact bind_same μ fun b _ => ih b T
  | ask z _ ih =>
    show Coupled _ 1 0 ((both Table.law G (.inr z) (T, s)).bind _) ((both Table.law G' (.inr z) (T, s')).bind _)
    simp only [both, PMF.bind_map]
    exact bind_same _ fun b _ => ih b.1 b.2
end Twin
end Twin

/-! ## The two sides -/
variable (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ)
/-- The game on ideal steps as a host. -/
def ideal' (key : Key) : (x : Bytes ⊕ Call p) → Book p × Vault p → PMF (Two (fun _ => Out) Call.Reply x × Book p × Vault p)
  | .inl z, u => .pure (g z, u)
  | .inr x, u => (lawWith (beside g (Vault.answer key)) (Book.step C C' Q x u.1) u.2).map fun o => (o.1.1, o.1.2, o.2)
def boardHost (h : Host R) : (x : Bytes ⊕ Post R) → Board R → Code' R (Two (fun _ => Out) Post.Reply x × Board R)
  | .inl z, B => (·, B) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, B => h x B
def relayHost : (x : Bytes ⊕ Move R) → Desk R × Notes R → Relay R (Two (fun _ => Out) Move.Reply x × Desk R × Notes R)
  | .inl z, s => (·, s) <$> pass (.inl z)
  | .inr x, s => relay C C' Q x s
abbrev Cells (R : Rings p) := Tab (Table.Val (R := R))
/-- What answers the calls of `outer`. -/
def below : (x : Bytes ⊕ Post R) → Board R × Cells R × Unit → PMF (Two (fun _ => Out) Post.Reply x × Board R × Cells R × Unit) :=
  under (both Table.law (byG g)) (boardHost (lockBoard (R := R) C C'))
/-- What answers the calls of the translator. -/
def above (key : Key) := both (Table.law (R := R)) (ideal' g C C' Q key)
abbrev Left (R : Rings p) := State R × Board R × Cells R × Unit
abbrev Right (R : Rings p) := (Desk R × Notes R) × Cells R × Book p × Vault p
def hostL (key : Key) : (x : Bytes ⊕ Move R) → Left R → PMF (Two (fun _ => Out) Move.Reply x × Left R) :=
  under (below (R := R) g C C') (outerHost C C' Q key)
def hostR (key : Key) : (x : Bytes ⊕ Move R) → Right R → PMF (Two (fun _ => Out) Move.Reply x × Right R) :=
  under (above (R := R) g C C' Q key) (relayHost C C' Q)
/-- The last test. -/
def won (key : Key) (a : Bytes × Sig) (B : Book p) : P Prop := do pure ((← accepts call 55 key.pub.pk a.1 a.2) ∧ B.key ≠ none ∧ a.1 ∉ B.signed)
def last (key : Key) (a : Bytes × Sig) (B : Book p) : ℝ≥0∞ := fixed (V := fun _ => Out) g (won key a B) True

theorem below_hash (z : Bytes) (t) : below (R := R) g C C' (.inl z) t = .pure (g z, t) := by
  simp only [below, under, boardHost, lawWith_map, lawWith_call, both, byG, PMF.pure_map]
theorem lawWith_onHash {α : Type} (c : P α) (t) :
    lawWith (below (R := R) g C C') (c.via fun z => post (.inl z)) t = (fixed (V := fun _ => Out) g c).map (·, t) := by
  induction c using Prog.induction_do with
  | hp a => simp only [via_pure, lawWith_pure, fixed_pure, PMF.pure_map]
  | hs β l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, fixed_bind, fixed_sample, PMF.map_bind, ih]
  | hc z k ih => simp only [via_bind, via_call, post, lawWith_call_seq, below_hash, PMF.pure_bind, fixed_bind, fixed_call]; exact ih _

theorem left (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (run (lockBoard C C') (outer C C' Q A)) True =
    mean (ideal Stock.key) fun key => mean (lawWith (hostL g C C' Q key) A ({}, {}, fun _ => none, ())) fun r => last g key r.1 r.2.1.desk.book := by
  have e : run (lockBoard C C') (outer C C' Q A) =
      Prod.fst <$> aside Table.law ((outer C C' Q A).serve (boardHost (lockBoard C C')) {}) := by
    unfold run; congr 3
  have o : outer C C' Q A = (do
      let key ← sample (ideal Stock.key); let r ← A.serve (outerHost C C' Q key) {}
      (won key r.1 r.2.desk.book).via fun z => post (.inl z)) := by
    unfold outer
    refine congrArg _ (funext fun key => congrArg _ (funext fun r => ?_))
    simp only [won, via_bind, via_pure, via_accepts', via_call]
  rw [fixed_true, e, mean_lawWith_map, mean_aside, mean_lawWith_serve, o, mean_lawWith_sample_seq]
  refine mean_congr _ fun key _ => ?_
  rw [mean_lawWith_seq]
  refine (mean_lawWith_serve (below g C C') (outerHost C C' Q key) A _ _ _).trans (mean_congr _ fun r _ => ?_)
  refine (congrArg (mean · _) (lawWith_onHash g C C' _ _)).trans ?_
  rw [mean_map, last, ← mean_ind_true]

theorem keeper_eq (key : Key) : (fun x s => fixed (V := fun _ => Out) g (keeper (p := p) key x s)) = beside g (Vault.answer key) := by
  funext x s
  rcases x with x | x
  · simp only [keeper, fixed_map, fixed_call, PMF.pure_map, beside]
  · exact fixed_sample _ _
theorem right (A : Player R (Bytes × Sig)) : fixed (V := fun _ => Out) g (MoulinTables.game C C' Q (translate C C' Q A)) True =
    mean (ideal Stock.key) fun key => mean (lawWith (hostR g C C' Q key) A (({}, {}), fun _ => none, {}, {})) fun r =>
      last g key r.1 r.2.2.2.1 := by
  have e : translate C C' Q A = Prod.fst <$> aside Table.law (A.serve (relayHost C C' Q) ({}, {})) := by
    unfold translate; congr 3
  have w (B : Adversary p (Bytes × Sig)) : MoulinTables.game C C' Q B = (do
      let key ← sample (ideal Stock.key); let r ← (around C C' Q B).serve (keeper key) {}; won key r.1.1 r.1.2) := rfl
  rw [w]
  simp only [fixed_bind, fixed_sample, bind_true]
  refine mean_congr _ fun key _ => ?_
  rw [fixed_lawWith, keeper_eq, around, mean_lawWith_serve]
  have h : under (beside g (Vault.answer key)) (fun (x : Bytes ⊕ Call p) B => match x, B with
      | .inl x, B => (·, B) <$> MoulinTables.hash x | .inr x, B => Book.step C C' Q x B) = ideal' g C C' Q key := by
    funext x u
    rcases x with x | x
    · simp only [under, MoulinTables.hash, lawWith_map, lawWith_call, beside, PMF.pure_map, ideal']
    · rfl
  refine (congrArg (fun h => mean (lawWith h _ _) _) h).trans ?_
  rw [e, mean_lawWith_map, mean_aside, mean_lawWith_serve]
  rfl

/-- A relation between the states of the two hosts that each move keeps gives the step. -/
theorem of_coupled (A : Player R (Bytes × Sig)) (Rel : (Bytes → Out) → Key → Left R → Right R → Prop)
    (first : ∀ g key, Rel g key ({}, {}, fun _ => none, ()) (({}, {}), fun _ => none, {}, {}))
    (step : ∀ g key x s t, Rel g key s t →
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel g key r.2 r'.2) 1 0 (hostL (R := R) g C C' Q key x s) (hostR g C C' Q key x t))
    (ends : ∀ g key s t, Rel g key s t → s.1.desk.book.key = t.2.2.1.key ∧ s.1.desk.book.signed = t.2.2.1.signed) :
    Pr (run (lockBoard C C') (outer C C' Q A)) ≤ Pr (MoulinTables.game C C' Q (translate C C' Q A)) := by
  have := MoulinCores.Profiles.lift_sum (ι := Unit) (run (lockBoard C C') (outer C C' Q A)) (fun _ => MoulinTables.game C C' Q (translate C C' Q A)) fun g => by
    simp only [Fintype.sum_unique, left, right]
    refine mean_mono _ fun key _ => ?_
    have c := Coupled.run (Inv := fun _ => Rel g key) (c := fun _ => 0) (κ := 1) (δ := 0) le_rfl
      (fun x s t n _ r => (step g key x s t r).mono (fun _ _ e => e) (by simp) (by simp)) (p := A) (n := 0) (spent_zero A) (first g key)
    have := c (fun r => last g key r.1 r.2.1.desk.book) (fun r => last g key r.1 r.2.2.2.1) (fun _ => PMF.coe_le_one _ _)
      fun r r' ⟨e, _, i⟩ => by simp only [last, won, e, (ends g key _ _ i).1, (ends g key _ _ i).2, le_refl]
    rwa [pow_zero, one_mul, mul_zero, add_zero] at this
  simpa using this

end MoulinTables.Wire.Ends.Relay
