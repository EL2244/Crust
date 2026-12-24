import Glaze.Game.Quantum.Databases.Proof.Follows
import Glaze.Game.Proof.Pool.SimFrameTill
import Glaze.Game.Proof.Pool.LayeredRules
import Quantum.Extract.Proof.ExactMixed
/-! # Two fronts under two hosts, with one database -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Classical Common Matrix Function _root_.Quantum.Extract
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open Databases.Proof (outcome law_measuring)
open Hybrid (coupled_of_left Coupled.bind')
open Hybrid.Lay (Host)
open scoped ENNReal
variable {P Q Q' C T Y B α β β' γ σ σ' τ : Type} {RP : P → Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}

/-- What answers queries and extractions. -/
structure Store (C T Y τ : Type) where
  (look : C → τ → PMF (Y × τ)) (pick : T → τ → PMF (Option C × τ))
/-- Two extractions may change places. -/
def Store.Swaps (D : Store C T Y τ) : Prop := ∀ t t' d,
  ((D.pick t d).bind fun r => (D.pick t' r.2).map fun r' => (r.1, r'.1, r'.2)) =
    (D.pick t' d).bind fun r' => (D.pick t r'.2).map fun r => (r.1, r'.1, r.2)
/-- A store beside a host of the other calls. -/
def joint (D : Store C T Y τ) (h : Host Q R σ) : Host (Call C T Q) (Call.Reply Y R) (τ × σ)
  | .hash c, u => (D.look c u.1).map fun r => (r.1, r.2, u.2)
  | .extract t, u => (D.pick t u.1).map fun r => (r.1, r.2, u.2)
  | .other x, u => (h x u.2).map fun r => (r.1, u.1, r.2)
theorem law_lifted (D : Store C T Y τ) (h : Host Q R σ) (p : Prog Q R α) (d : τ) (s : σ) :
    lawWith (joint D h) (lift p) (d, s) = (lawWith h p s).map fun r => (r.1, d, r.2) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (fun r : α × σ => (r.1, d, r.2)) (a, s)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show ((h x s).map _).bind _ = ((h x s).bind _).map _
    rw [PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)

theorem mean_outcome [Fintype B] [Nonempty B] {op : B → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) (φ : S.Basis → ℂ)
    (G : B → ℝ≥0∞) : mean (outcome op φ) G * .ofReal (mass φ) = ∑ b, .ofReal (mass (op b *ᵥ φ)) * G b := by
  unfold outcome
  dsimp only
  generalize (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := B))).symm).symm = e
  have h' : ∑ i, (op (e i))ᴴ * op (e i) = 1 := (Equiv.sum_comp e fun b => (op b)ᴴ * op b).trans h
  rw [mean_map, mean, tsum_fintype, Finset.sum_mul, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_right_comm, born_mul_mass h']
theorem outcome_zero [Fintype B] [Nonempty B] : ∃ b : B, ∀ op : B → Matrix S.Basis S.Basis ℂ, outcome op 0 = .pure b :=
  ⟨_, fun op => by unfold outcome; dsimp only; rw [born_zero, PMF.pure_map]⟩
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T)
/-- The vector and the cells read classically. -/
abbrev Vault' (S : Regs) (C Y : Type) [Fintype C] [LinearOrder C] [Fintype Y] := ((regs S C Y).Basis → ℂ) × Finset C
/-- The compressed oracle as a store. -/
def store (S : Regs) : Store C T Y (Vault' S C Y) where
  look c u := (outcome (look u.2 c) u.1).map fun v => (v.elim id id, look u.2 c v *ᵥ u.1, insert c u.2)
  pick t u := (outcome (fun v : Option C => onDB (part (first mark t · = v))) u.1).map fun v => (v, onDB (part (first mark t · = v)) *ᵥ u.1, u.2)
theorem store_swaps : (store mark S).Swaps := by
  intro t t' ⟨φ, L⟩
  simp only [store, PMF.bind_map, PMF.map_comp, comp_def]
  by_cases z : φ = 0
  · obtain ⟨b, e⟩ := outcome_zero (B := Option C) (S := regs S C Y)
    subst z
    simp only [e, PMF.pure_bind, mulVec_zero, PMF.pure_map]
  have k (t : T) (φ G) := mean_outcome (S := regs S C Y) (op := fun v : Option C => onDB (part (first mark t · = v)))
    (by convert find_keeps (S := S) (first mark t)) φ G
  refine ext_mean fun G => ?_
  refine (ENNReal.mul_left_inj (c := .ofReal (mass φ)) (by simpa using mass_pos.2 z) ENNReal.ofReal_ne_top).1 ?_
  simp only [mean_bind, mean_map]
  rw [k t, k t']
  simp only [mul_comm (ENNReal.ofReal _), k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [mulVec_mulVec, onDB_mul, part_mul, and_comm]
variable (h : Host Q R σ)
/-- The law of the simulated game from a given state. -/
def staged (t : Player S C T Y R α) (u : Vault' S C Y × σ) : PMF (α × σ) := lawWith h ((compress mark t u.1.2).shadow u.1.1) u.2
theorem staged_after (p : Extract.Code C T Y R γ) (k : γ → Player S C T Y R α) (u : Vault' S C Y × σ) :
    staged mark h (after p k) u = (lawWith (joint (store mark S) h) p u).bind fun r => staged mark h (k r.1) r.2 := by
  induction p generalizing u with
  | ret b => exact (PMF.pure_bind (b, u) fun r => staged mark h (k r.1) r.2).symm
  | draw p f ih => exact (congrArg p.bind (funext fun b => ih b u)).trans (PMF.bind_bind ..).symm
  | ask x f ih =>
    rw [lawWith, PMF.bind_bind]
    cases x with
    | hash c =>
      rw [joint, store, PMF.map_comp, PMF.bind_map]
      exact (law_measuring h _ _ _ _).trans (congrArg _ (funext fun v => ih _ ((_, _), _)))
    | extract τ =>
      rw [joint, store, PMF.map_comp, PMF.bind_map]
      exact (law_measuring h _ _ _ _).trans (congrArg _ (funext fun v => ih v ((onDB (part (first mark τ · = v)) *ᵥ u.1.1, u.1.2), u.2)))
    | other x =>
      rw [joint, PMF.bind_map]
      exact congrArg (h x u.2).bind (funext fun r => ih r.1 (u.1, r.2))
theorem staged_act (m op) (k : _ → Player S C T Y R α) (d : Vault' S C Y) (s : σ) : staged mark h (.act m op k) (d, s) =
    (born (S := regs S C Y) (fun i => onOwn (op i)) d.1).bind fun i => staged mark h (k i) ((onOwn (op i) *ᵥ d.1, d.2), s) := rfl
theorem staged_layer (l f) (k : Player S C T Y R α) (d : Vault' S C Y) (s : σ) : staged mark h (.layer l f k) (d, s) =
    (lawWith h (every (S := regs S C Y) fun x => rest (f x)) s).bind fun r =>
      staged mark h k ((shift (S := regs S C Y) l r.1 (query d.2 l f *ᵥ d.1), d.2), r.2) :=
  (PMF.bind_const _ _).trans (lawWith_bind _ _ _)
/-- Two routines that make one query, or that give one value on the other calls and keep the states of their hosts. -/
def Twin (h : Host Q R σ) (s : σ) (h' : Host Q' R' σ') (s' : σ') (f : Extract.Code C T Y R γ) (f' : Extract.Code C T Y R' γ) : Prop :=
  (∃ c, ∃ e : Y → γ, f = .ask (.hash c) (fun y => .ret (e y)) ∧ f' = .ask (.hash c) fun y => .ret (e y)) ∨
    ∃ g g' v, f = lift g ∧ f' = lift g' ∧ lawWith h g s = .pure (v, s) ∧ lawWith h' g' s' = .pure (v, s')
variable {h} {h' : Host Q' R' σ'} {s : σ} {s' : σ'}
omit [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] in
theorem Twin.map {f : Extract.Code C T Y R γ} {f' : Extract.Code C T Y R' γ} (t : Twin h s h' s' f f') (e : γ → β) : Twin h s h' s' (e <$> f) (e <$> f') := by
  rcases t with ⟨c, k, rfl, rfl⟩ | ⟨g, g', v, rfl, rfl, a, a'⟩
  · exact .inl ⟨c, e ∘ k, rfl, rfl⟩
  · refine .inr ⟨e <$> g, e <$> g', e v, (lift_bind g fun a => .ret (e a)).symm, (lift_bind g' fun a => .ret (e a)).symm, ?_, ?_⟩
    · rw [lawWith_map, a, PMF.pure_map]
    · rw [lawWith_map, a', PMF.pure_map]
omit [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] in
theorem Twin.law {f : Extract.Code C T Y R γ} {f' : Extract.Code C T Y R' γ} (t : Twin h s h' s' f f') (D : Store C T Y τ) (d : τ) :
    ∃ μ : PMF (γ × τ), lawWith (joint D h) f (d, s) = μ.map (fun r => (r.1, r.2, s)) ∧
      lawWith (joint D h') f' (d, s') = μ.map fun r => (r.1, r.2, s') := by
  rcases t with ⟨c, k, rfl, rfl⟩ | ⟨g, g', v, rfl, rfl, a, a'⟩
  · refine ⟨(D.look c d).map fun r => (k r.1, r.2), ?_, ?_⟩ <;>
      simp only [lawWith, joint, PMF.bind_map, PMF.map_comp, comp_def] <;> rfl
  · exact ⟨.pure (v, d), by rw [law_lifted, a, PMF.pure_map, PMF.pure_map], by rw [law_lifted, a', PMF.pure_map, PMF.pure_map]⟩
theorem twin_layer {f : S.X → Extract.Code C T Y R S.V} {f' : S.X → Extract.Code C T Y R' S.V} (t : ∀ x, Twin h s h' s' (f x) (f' x)) (L l) :
    query L l f = query L l f' ∧ ∃ v, lawWith h (every (S := regs S C Y) fun x => rest (f x)) s = .pure (v, s) ∧
      lawWith h' (every (S := regs S C Y) fun x => rest (f' x)) s' = .pure (v, s') := by
  have a (x) : (∀ D : DB C Y, hashed (f x) D = hashed (f' x) D) ∧ ∃ v, lawWith h (rest (S := regs S C Y) (f x)) s = .pure (v, s) ∧
      lawWith h' (rest (S := regs S C Y) (f' x)) s' = .pure (v, s') := by
    rcases t x with ⟨c, k, e, e'⟩ | ⟨g, g', v, e, e', a, a'⟩ <;> rw [e, e']
    · exact ⟨fun _ => rfl, 0, rfl, rfl⟩
    · exact ⟨fun _ => by rw [hashed_lift, hashed_lift], v, by rwa [rest_lift (S := regs S C Y)], by rwa [rest_lift (S := regs S C Y)]⟩
  choose a v b b' using a
  refine ⟨?_, v, ?_, ?_⟩
  · unfold query; congr 2; funext z z'; simp only [adds, a]
  · exact Form.law_every (S := regs S C Y) _ _ _ b
  · exact Form.law_every (S := regs S C Y) _ _ _ b'
variable {F : Front RP α C T Y R β} {F' : Front RP α C T Y R' β'} {a : P → Bool}
/-- From a state that the front never leaves, no result meets `E`. -/
theorem staged_lost {Lost : F.σ → Prop} {E : β → Prop} (keep : ∀ x s, Lost s → Leaves (Lost ·.2) (F.host x s))
    (fin : ∀ r s, Lost s → Leaves (¬ E ·) (F.last r s)) (t : Tree S P RP α) {w} (hw : Lost w) (u : Vault' S C Y × σ) :
    ∀ r ∈ (staged mark h (t.serve F.host F.last w) u).support, ¬ E r.1 := by
  induction t generalizing w u with
  | ret a =>
    intro r hr
    rw [Tree.serve, staged_after] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact lawWith_leaves (fin a w hw) u y hy
  | draw p k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b hw u r hr
  | ask x k ih =>
    intro r hr
    rw [Tree.serve, staged_after] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih _ (lawWith_leaves (keep x w hw) u y hy) _ r hr
  | act m op k ih =>
    intro r hr
    rw [Tree.serve, staged_act] at hr
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih _ hw _ r hr
  | layer l f k ih =>
    intro r hr
    rw [Tree.serve, staged_layer] at hr
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih hw _ r hr
/-- **Two fronts under two hosts.** Oracle calls have twin routines, and messages are coupled until the first front is lost. -/
theorem staged_le {Rel : F.σ → σ → F'.σ → σ' → Prop} {Lost : F.σ → Prop} {E : β → Prop} {ψ : β' × σ' → ℝ≥0∞}
    (same : ∀ x w s w' s', a x → Rel w s w' s' → ∃ f f', Twin h s h' s' f f' ∧ F.host x w = (·, w) <$> f ∧ F'.host x w' = (·, w') <$> f')
    (link : ∀ x w s w' s' d, ¬ a x → Rel w s w' s' → Coupled (fun r r' => Lost r.1.2 ∨ r.1.1 = r'.1.1 ∧ r.2.1 = r'.2.1 ∧
      Rel r.1.2 r.2.2 r'.1.2 r'.2.2) 1 0 (lawWith (joint (store mark S) h) (F.host x w) (d, s)) (lawWith (joint (store mark S) h') (F'.host x w') (d, s')))
    (last : ∀ r w s w' s' d, Rel w s w' s' → mean (lawWith (joint (store mark S) h) (F.last r w) (d, s)) (fun y => ind (E y.1)) ≤
      mean (lawWith (joint (store mark S) h') (F'.last r w') (d, s')) fun y => ψ (y.1, y.2.2))
    (keep : ∀ x s, Lost s → Leaves (Lost ·.2) (F.host x s)) (fin : ∀ r s, Lost s → Leaves (¬ E ·) (F.last r s))
    (t : Tree S P RP α) {q n m : ℕ} (c : t.Caps a (Law.Plain a · 1) q n m) {w s w' s'} (rel : Rel w s w' s') (d) :
    mean (staged mark h (t.serve F.host F.last w) (d, s)) (fun r => ind (E r.1)) ≤
      mean (staged mark h' (t.serve F'.host F'.last w') (d, s')) ψ := by
  induction t generalizing q n m w s w' s' d with
  | ret b =>
    simp only [Tree.serve, staged_after, mean_bind]
    simpa only [staged, compress, Tree.shadow, lawWith, mean_pure] using last b w s w' s' d rel
  | draw p k ih =>
    refine ((mean_bind p _ _).trans_le ?_).trans (mean_bind p _ _).ge
    exact mean_mono _ fun b hb => ih b (c b hb) rel d
  | ask x k ih =>
    simp only [Tree.serve, staged_after, mean_bind]
    by_cases e : a x
    · obtain ⟨f, f', t, e₁, e₂⟩ := same x w s w' s' e rel
      obtain ⟨μ, m₁, m₂⟩ := t.law (store mark S) d
      rw [e₁, e₂, mean_lawWith_map, mean_lawWith_map, m₁, m₂, mean_map, mean_map]
      exact mean_mono _ fun r _ => ih r.1 (c.2 _) rel r.2
    · simpa using link x w s w' s' d e rel
        (fun r => mean (staged mark h ((k r.1.1).serve F.host F.last r.1.2) r.2) fun r => ind (E r.1))
        (fun r => mean (staged mark h' ((k r.1.1).serve F'.host F'.last r.1.2) r.2) ψ)
        (fun _ => mean_ind_le_one _ _) fun r r' x => by
          rcases x with x | ⟨x₁, x₂, x₃⟩
          · rw [(mean_ind_eq_zero _ _).2 (staged_lost mark keep fin _ x _)]; exact zero_le
          · obtain ⟨⟨y, w⟩, d, s⟩ := r; obtain ⟨⟨y', w'⟩, d', s'⟩ := r'
            obtain rfl : y = y' := x₁
            obtain rfl : d = d' := x₂
            exact ih _ (c.2 _) x₃ _
  | act m op k ih =>
    simp only [Tree.serve, staged_act, mean_bind]
    exact mean_mono _ fun r _ => ih r (c.2 _) rel _
  | layer l f k ih =>
    have t (x) : Twin h s h' s' (Prod.fst <$> (f x).serve F.host w) (Prod.fst <$> (f x).serve F'.host w') := by
      have hf := c.1 x
      generalize f x = g at hf
      cases g with
      | ret v => exact .inr ⟨.ret v, .ret v, v, rfl, rfl, rfl, rfl⟩
      | draw p k => exact hf.elim
      | ask y n =>
        obtain ⟨g, g', t, e₁, e₂⟩ := same y w s w' s' hf.1 rel
        have : ∀ r, ∃ v, n r = .ret v := fun r => by
          have := hf.2.2 r
          cases e : n r with
          | ret v => exact ⟨v, rfl⟩
          | draw p k => rw [e] at this; exact this.elim
          | ask y m => rw [e] at this; exact absurd this.2.1 (by simp)
        choose v hv using this
        obtain rfl : n = fun r => .ret (v r) := funext hv
        have := t.map v
        rw [Prog.serve, Prog.serve, e₁, e₂, Law.map_bind, Law.map_bind]
        simpa only [Prog.serve, Law.map_eq, Law.bind_assoc, Prog.bind] using this
    obtain ⟨e, v, e₁, e₂⟩ := twin_layer t d.2 l
    simp only [Tree.serve, staged_layer, e, e₁, e₂, PMF.pure_bind]
    exact ih c.2.2.2 rel _

/-! ## Tables drawn at the start -/
theorem random_le (ν : (x : Q) → PMF (R x)) {p p' : Prog Q R Prop}
    (le : ∀ g, mean (lawWith (Env.fixed g).answer p ()) (fun r => ind r.1) ≤ mean (lawWith (Env.fixed g).answer p' ()) fun r => ind r.1) :
    mean (lawWith (ro ν) p fun _ => none) (fun r => ind r.1) ≤ mean (lawWith (ro ν) p' fun _ => none) fun r => ind r.1 := by
  obtain ⟨Ω, m, μ, one, val, -, law⟩ := Hiding.tables Q R ν
  have e (p : Prog Q R Prop) : mean (lawWith (ro ν) p fun _ => none) (fun r => ind r.1) =
      ∫⁻ ω, mean (lawWith (Env.fixed (val ω)).answer p ()) (fun r => ind r.1) ∂μ := by
    have := (law Prop p ind).2
    simp only [lazy_eq_lawWith, Common.fixed_eq_lawWith] at this
    simp only [← mean_map _ Prod.fst ind]; exact this
  rw [e, e]; exact MeasureTheory.lintegral_mono fun ω => le _
/-- Private oracles beside a host. -/
theorem law_both {Z : Type} {V : Z → Type} (ν : (x : Q) → PMF (R x)) (μ : (z : Z) → PMF (V z)) (ν' : (x : Q ⊕ Z) → PMF (Two R V x))
    (l : ∀ x, ν' (.inl x) = ν x) (r : ∀ z, ν' (.inr z) = μ z) (p : Prog (Q ⊕ Z) (Two R V) α) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro ν') p fun _ => none) (fun r => φ r.1) = mean (lawWith (ro ν) (aside μ p) fun _ => none) fun r => φ r.1 := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve]
  have := lawWith_abs (h := ro ν') (h' := under (ro ν) (keeps μ)) (fun T => (fun z => T (.inr z), fun x => T (.inl x))) (fun x T => ?_) p fun _ => none
  · rw [← this, mean_map]
  rcases x with x | z
  · simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp, Hybrid.ro_peek, l, comp_def]
    congr 1; funext v
    rw [update_comp_eq_of_injective' T Sum.inl_injective, update_comp_eq_of_forall_ne' T _ fun _ => Sum.inr_ne_inl]
  · simp only [under, keeps, Hybrid.ro_peek, r, PMF.map_comp, comp_def, update_comp_eq_of_injective' T Sum.inr_injective,
      update_comp_eq_of_forall_ne' T _ fun _ => Sum.inl_ne_inr]
    rcases e : T (.inr z) with _ | v
    · simp only [Hybrid.peek, Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp, comp_def]
    · simp only [Hybrid.peek, Option.elim_some, lawWith_pure, PMF.pure_map]
      rw [← e, update_eq_self]
end Glaze.Game.Quantum.Pool
