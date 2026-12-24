import Graupel.Moves.Proof.NatVault
import Graupel.Moves.Quantum.Proof.LowerPlan
/-! # Across resharing: layers in three stages over any routine that serves the requests on attempts

The classical layer and the layer with calls that keep the state differ only in this routine. -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After (rate staged blank)
open Graupel.Proof.Up (Fix beside)
open Graupel.Proof.Whole (sided)
open Graupel.Tamper (above any)
open scoped ENNReal
variable {Q Q' Z Z' σ σ' μ μ' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {E : Evaluator} {L : Line}

/-- A routine that serves the requests on attempts. -/
abbrev Server (V : Z → Type) (E : Evaluator) (L : Line) (σ : Type) :=
  Setting E → Dealt L → (x : Call E L) → Memory E L × σ → Prog Z V (x.Reply × Memory E L × σ)
/-- The classical rules as such a routine. -/
abbrev ruled (code : Setting E → Dealt L → Code V E L σ) : Server V E L σ := fun P κ => (code P κ).serve P
/-- The rules with calls that keep the state as such a routine. -/
abbrev Steady.ruled (code : Setting E → Dealt L → Code V E L σ) (extra : Setting E → Steady.Extra V E L σ) : Server V E L σ :=
  fun P κ => Steady.serve P (code P κ) (extra P)
namespace Served
/-- The answers of Wide.answering by the routine code. -/
def answering (F : Primitives E) (cell : (z : Deal.Cell L) → Prog Z V z.Ans) (code : Server V E L σ) :
    (x : Both E L) → Floor E L σ → Prog Z V (x.Reply × Floor E L σ)
  | .inl x, (κ, ρ, s) => (fun r => (r.1, κ, (marking ρ.1 x r.1, ρ.2), r.2)) <$> code (setting F κ) (κ, ρ.2.share) x s
  | .inr y, (κ, ρ, m, s) => (fun r => (r.1, κ, r.2, m.stored y r.1, s)) <$> Deal.serve (.above κ.table) cell none y ρ
variable (L) in
/-- The layer Wide.vault with these answers. -/
def vault (S : Source) (F : Primitives E) (rel : Bool) (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
    (cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans) (code : Server (Two R V) E L σ) (s₀ : σ) (ok : σ → Prop) :
    Layer (Public engine) (Asked E L S) Output Unit R Bool :=
  staged ν (answering F cell code) (fun o s => (· && decide (¬ s.2.2.1.bad ∧ (∀ c, ¬ (s.2.2.1.book c).bad) ∧ ok s.2.2.2)) <$>
      Up.forges s.1.table up o (if rel then s.2.2.1.freed else s.2.2.1.mus)) false
    (fun _ => do
      let κ ← (Two.Up.start engine).via up; let a ← sample (unif (Fin (L.t 0 - 1) → RQ))
      pure (blank κ.table.toPublic, ((κ, (.start, .start (ringElement κ.x') a), .start, s₀) : Floor E L σ)))
    (fun x s => if x.isEarly then answering F cell code x s else pure (any x, s))
    (fun c s => (fun y => (y.1, After.put s.1 y, s.2)) <$> sample (S.draw c (above s.1)))
    fun d s => pure (d.1.passes s.1, d.1.low s.1, (s.2.1.1.dealt, s.2.1.2.changed d.1.shares), s.2.2.1.dealt d.2, s.2.2.2)
variable (S : Source) (F : Primitives E) (rel : Bool)
theorem answering_ruled (cell : (z : Deal.Cell L) → Prog Z V z.Ans) (code : Setting E → Dealt L → Code V E L σ) :
    Wide.answering F cell code = answering F cell (ruled code) := by
  funext x s; cases x <;> rfl
theorem answering_steady (cell : (z : Deal.Cell L) → Prog Z V z.Ans) (code : Setting E → Dealt L → Code V E L σ) (extra) :
    Steady.answering F cell code extra = answering F cell (Steady.ruled code extra) := by
  funext x s; cases x <;> rfl
section
variable (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
  (cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans) (code : Setting E → Dealt L → Code (Two R V) E L σ)
/-- The classical layer is such a layer. -/
theorem vault_ruled (s₀ ok) : Wide.vault L S F rel ν up cell code s₀ ok = vault L S F rel ν up cell (ruled code) s₀ ok := by
  unfold Wide.vault vault; rw [answering_ruled]
/-- So is the layer with calls that keep the state. -/
theorem vault_steady (extra s₀ ok) :
    Steady.vault L S F rel ν up cell code extra s₀ ok = vault L S F rel ν up cell (Steady.ruled code extra) s₀ ok := by
  unfold Steady.vault vault; rw [answering_steady]
end

/-! ## Two layers -/
section
variable (j : Judge (Two R V) (Two R' V'))
  (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)) (cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans)
  (code : Server (Two R V) E L σ) (ok : σ → Prop)
  (up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)) (cell' : (z : Deal.Cell L) → Prog (Q' ⊕ Z') (Two R' V') z.Ans)
  (code' : Server (Two R' V') E L σ') (ok' : σ' → Prop)
  (Rel : ℕ → Bool → Up.Keys engine → Dealing L → Memory E L → σ → σ' → j.W → Prop) (Lost : Memory E L → σ → j.W → Prop)
  (post : Bool → Bool → j.W → Prop) (u : ℕ) (price : Call E L → ℕ)
/-- The steps of two layers keep a graded relation, unless the left state has lost. Both layers hold the same keys, values of
resharing and memory. The relation reads these, and whether the change has come. An oracle below costs u. -/
structure Steps : Prop where
  less : ∀ k k' b κ ρ m s s' w, k ≤ k' → Rel k' b κ ρ m s s' w → Rel k b κ ρ m s s' w
  up : ∀ κ ρ m s s' z, j.Still (Rel · true κ ρ m s s') u (up z) (up' z)
  cell : ∀ κ ρ m s s' z, j.Still (Rel · true κ ρ m s s') 0 (cell z) (cell' z)
  serve : ∀ (x : Call E L) k (b : Bool) κ ρ m s s' w, b ∨ Both.isEarly (.inl x) → ¬ Lost m s w → Rel (k + price x) b κ ρ m s s' w →
    j.J w (code (setting F κ) (κ, ρ.2.share) x (m, s)) (code' (setting F κ) (κ, ρ.2.share) x (m, s'))
      fun a a' w => Lost a.2.1 a.2.2 w ∨ a.1 = a'.1 ∧ a.2.1 = a'.2.1 ∧ Rel k b κ (marking ρ.1 x a.1, ρ.2) a.2.1 a.2.2 a'.2.2 w
  stored : ∀ y r k κ ρ m s s' w, Deal.Gives y ρ r → Rel k true κ ρ m s s' w → Rel k true κ r.2 (m.stored y r.1) s s' w
  put : ∀ y k κ ρ m s s' w, Rel k false κ ρ m s s' w → Rel k false (After.put κ y) ρ m s s' w
  change : ∀ (d : After.Change) name k κ ρ m s s' w, Rel k false κ ρ m s s' w →
    Rel k true (d.low κ) (ρ.1.dealt, ρ.2.changed d.shares) (m.dealt name) s s' w
  fin : ∀ (o : Bool) b κ ρ m s s' w, Rel 0 b κ ρ m s s' w → post (o && decide (m.Clean ∧ ok s)) (o && decide (m.Clean ∧ ok' s')) w
variable {F j up cell code ok up' cell' code' ok' Rel Lost post u price} {ν : (z : Z) → PMF (V z)} {s₀ : σ} {ν' : (z : Z') → PMF (V' z)} {s₀' : σ'}
theorem Steps.answers (h : Steps F j up cell code ok up' cell' code' ok' Rel Lost post u price) (x : Both E L) (k) (b : Bool) (κ ρ m s s' w)
    (e : b ∨ x.isEarly) (d : ¬ Lost m s w) (r : Rel (k + priced price x) b κ ρ m s s' w) :
    j.J w (answering F cell code x (κ, ρ, m, s)) (answering F cell' code' x (κ, ρ, m, s')) fun a a' w =>
      Lost a.2.2.2.1 a.2.2.2.2 w ∨ a.1 = a'.1 ∧ ∃ ρ m s s', a.2 = (κ, ρ, m, s) ∧ a'.2 = (κ, ρ, m, s') ∧ Rel k b κ ρ m s s' w := by
  rcases x with x | y
  · refine j.map (h.serve x k b κ ρ m s s' w e d r) ?_
    rintro ⟨a, m, s⟩ ⟨a', m', s'⟩ w (d | ⟨rfl, rfl, r⟩)
    exacts [.inl d, .inr ⟨rfl, _, _, _, _, rfl, rfl, r⟩]
  · obtain rfl : b = true := e.resolve_right nofun
    refine j.map (Deal.serve_judge _ (h.cell κ ρ m s s') y ρ k w r) ?_
    rintro a _ w ⟨rfl, g, r⟩
    exact .inr ⟨rfl, _, _, _, _, rfl, rfl, h.stored y a k κ ρ m s s' w g r⟩
attribute [local irreducible] Tamper.Change.passes in
/-- **From steps to layers.** The whole runs of the two layers meet post, from worlds that I grades. -/
theorem vault_run (h : Steps F j up cell code ok up' cell' code' ok' Rel Lost post u price) {I : ℕ → j.W → Prop}
    (less : ∀ k k' w, k ≤ k' → I k' w → I k w) (ups : ∀ z, j.Still I u (up z) (up' z))
    (start : ∀ k w κ a, I k w → Rel k false κ (.start, .start (ringElement κ.x') a) .start s₀ s₀' w) :
    let A := vault L S F rel ν up cell code s₀ ok; let A' := vault L S F rel ν' up' cell' code' s₀' ok'
    (∀ p p' a a' w, Lost (floor a).2.2.1 (floor a).2.2.2 w → j.J w (onward A.host A.last p a) (onward A'.host A'.last p' a') post) →
    ∀ (B : Asker L S E) K w, (∀ i, Whole.Costs (rate (priced price) 0) (B i) K) → I (11 * u + K) w →
      j.J w (play (A.first ()) A.host A.last B) (play (A'.first ()) A'.host A'.last B) post := by
  intro A A' lost B K w hB r
  let Same (k : ℕ) (b : Bool) (a : Floor E L σ) (a' : Floor E L σ') (w : j.W) : Prop :=
    ∃ κ ρ m s s', a = (κ, ρ, m, s) ∧ a' = (κ, ρ, m, s') ∧ Rel k b κ ρ m s s' w
  have down (b) : ∀ k k' a a' w, k ≤ k' → Same k' b a a' w → Same k b a a' w :=
    fun _ _ _ _ _ l ⟨κ, ρ, m, s, s', e, e', r⟩ => ⟨κ, ρ, m, s, s', e, e', h.less _ _ _ _ _ _ _ _ _ l r⟩
  let Pre (k : ℕ) (_ : Bool) := Same k false
  let Post (k : ℕ) (a : Bool × Floor E L σ) (a' : Bool × Floor E L σ') (w : j.W) : Prop := a.1 = a'.1 ∧ Same k true a.2 a'.2 w
  have l₁ : ∀ k k' b t t' w, k ≤ k' → Pre k' b t t' w → Pre k b t t' w := fun _ _ _ => down false _ _
  have l₂ : ∀ k k' s s' w, k ≤ k' → Post k' s s' w → Post k s s' w := fun _ _ _ _ _ l r => ⟨r.1, down true _ _ _ _ _ l r.2⟩
  have first : j.J w (A.first ()) (A'.first ()) fun a a' w => a.1 = a'.1 ∧ Staging Pre Post (8 * u + K) a.2 a'.2 w := by
    refine j.map (j.bind (Judge.Still.start less ups (8 * u + K) w (less _ _ _ (by omega) r))
      (post := fun a a' w => a.1 = a'.1 ∧ Same (8 * u + K) false a.2 a'.2 w) ?_) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    rintro κ _ w ⟨rfl, r⟩
    exact j.draw _ fun a _ => j.ret ⟨rfl, _, _, _, _, _, rfl, rfl, start _ _ κ a r⟩
  refine j.bind first ?_
  rintro ⟨i, a⟩ ⟨_, a'⟩ w ⟨rfl, r⟩
  refine judge_onward (Dead := fun a w => Lost (floor a).2.2.1 (floor a).2.2.2 w) (staging_less l₁ l₂) lost
    (staged_step l₁ l₂ ?_ ?_ ?_ ?_) ?_ (B i) K a a' w (hB i) r
  · rintro x k b _ _ w d ⟨κ, ρ, m, s, s', rfl, rfl, r⟩
    split_ifs with e
    · exact j.mono (h.answers x k false κ ρ m s s' w (.inr e) d r) fun _ _ _ e => e.imp_right fun ⟨e, ρ, r⟩ => ⟨e, κ, ρ, r⟩
    · exact j.ret (.inr ⟨rfl, down _ _ _ _ _ _ (Nat.le_add_right ..) ⟨κ, ρ, m, s, s', rfl, rfl, r⟩⟩)
  · rintro y k _ _ w d ⟨κ, ρ, m, s, s', rfl, rfl, r⟩
    exact j.draw _ fun z _ => j.ret (.inr ⟨rfl, _, ρ, m, s, s', rfl, rfl, h.put z _ _ _ _ _ _ _ r⟩)
  · rintro y k _ _ w d ⟨κ, ρ, m, s, s', rfl, rfl, r⟩
    exact j.ret (.inr ⟨rfl, _, _, _, s, s', rfl, rfl, h.change y.1 y.2 _ _ _ _ _ _ _ r⟩)
  · rintro x k b _ _ _ w d ⟨rfl, κ, ρ, m, s, s', rfl, rfl, r⟩
    exact j.mono (h.answers x k true κ ρ m s s' w (.inl rfl) d r) fun _ _ _ e => e.imp_right fun ⟨e, ρ, r⟩ => ⟨e, rfl, κ, ρ, r⟩
  · rintro o (⟨b, _⟩ | ⟨b, _⟩) (⟨_, _⟩ | ⟨_, _⟩) w - r
    · obtain ⟨-, κ, ρ, m, s, s', rfl, rfl, r⟩ := r
      exact j.ret (h.fin false _ κ ρ m s s' w (h.less _ _ _ _ _ _ _ _ _ (Nat.zero_le _) r))
    · exact r.elim
    · exact r.elim
    obtain ⟨rfl, κ, ρ, m, s, s', rfl, rfl, r⟩ := r
    cases b
    · exact j.ret (h.fin false _ κ ρ m s s' w (h.less _ _ _ _ _ _ _ _ _ (Nat.zero_le _) r))
    refine j.map (Judge.Still.forges (T := (Rel · true κ ρ m s s')) (fun _ _ _ => h.less _ _ _ _ _ _ _ _ _) (h.up κ ρ m s s') κ.table o _ 0 w (by simpa using r)) ?_
    rintro b _ w ⟨rfl, r⟩
    simpa only [Memory.Clean, and_assoc] using h.fin b _ κ ρ m s s' w r

/-! ## Simulations -/
variable {H : (y : Q ⊕ Z) → μ → PMF (Two R V y × μ)} {H' : (y : Q' ⊕ Z') → μ' → PMF (Two R' V' y × μ')} {fin : Bool → μ → ℝ≥0∞}
  {fin' : Bool → μ' → ℝ≥0∞}
/-- A state that has lost: the steps keep it so, it does not read the names of the shares, and it ends with the value 0. -/
structure Loses (F : Primitives E) (H : (y : Q ⊕ Z) → μ → PMF (Two R V y × μ)) (fin : Bool → μ → ℝ≥0∞)
    (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)) (cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans)
    (code : Server (Two R V) E L σ) (ok : σ → Prop) (Lost : Memory E L → σ → μ → Prop) : Prop where
  serve : ∀ (κ : Dealt L) x m s t, Lost m s t →
    ∀ r ∈ (lawWith H (code (setting F κ.1) κ x (m, s)) t).support, Lost r.1.2.1 r.1.2.2 r.2
  up : ∀ z m s t, Lost m s t → ∀ r ∈ (lawWith H (up z) t).support, Lost m s r.2
  cell : ∀ z m s t, Lost m s t → ∀ r ∈ (lawWith H (cell z) t).support, Lost m s r.2
  held : ∀ m s t h, Lost m s t → Lost { m with held := h } s t
  zero : ∀ (o : Bool) m s t, Lost m s t → fin (o && decide (m.Clean ∧ ok s)) t = 0
theorem Loses.never : Loses F H fin up cell code ok fun _ _ _ => False := ⟨nofun, nofun, nofun, nofun, nofun⟩
theorem Loses.lost {Lost : Memory E L → σ → μ → Prop} (h : Loses F H fin up cell code ok Lost) (p) (q : Prog _ (Two R' V') Bool) (a w)
    (d : Lost (floor a).2.2.1 (floor a).2.2.2 w.1) : let A := vault L S F rel ν up cell code s₀ ok
    (simJudge H H').J w (onward A.host A.last p a) q (Ordered fin fin') := by
  have mapped {α β : Type} {p : Prog _ (Two R V) α} {f : α → β} {t r} (m : r ∈ (lawWith H (f <$> p) t).support) :
      ∃ a ∈ (lawWith H p t).support, (f a.1, a.2) = r := by rw [lawWith_map] at m; exact (PMF.mem_support_map_iff ..).1 m
  have fixed {α : Type} {a : α} {t r} (m : r ∈ (lawWith H (pure a) t).support) : r = (a, t) := (PMF.mem_support_pure_iff ..).1 m
  have answers (x κ ρ m s t) (d : Lost m s t) : ∀ r ∈ (lawWith H (answering F cell code x (κ, ρ, m, s)) t).support,
      Lost r.1.2.2.2.1 r.1.2.2.2.2 r.2 := fun r e => by
    rcases x with x | y <;> obtain ⟨a, c, rfl⟩ := mapped e
    · exact h.serve (κ, ρ.2.share) x m s t d a c
    · obtain ⟨g, e'⟩ := stored_held m y a.1.1
      refine e' ▸ h.held _ _ _ g (stays_via (fun z t => h.cell z m s t) (Deal.serve (.above κ.table) call none y ρ) t d a ?_)
      simpa only [Deal.serve_route, via_call, Option.map_none] using c
  refine sim_lost (Dead := fun a t => Lost (floor a).2.2.1 (floor a).2.2.2 t) ?_ ?_ p q a w d
  · rintro ((x | y) | y) (⟨b, κ, ρ, m, s⟩ | ⟨b, κ, ρ, m, s⟩) t d r e
    · obtain ⟨a, c, rfl⟩ := mapped e
      dsimp only at c; split_ifs at c
      exacts [answers x κ ρ m s t d a c, fixed c ▸ d]
    · obtain ⟨a, c, rfl⟩ := mapped e; exact answers x κ ρ m s t d a c
    · cases b <;> obtain rfl := fixed e
      exacts [d, h.held _ _ _ _ d]
    · exact fixed e ▸ d
    · cases b
      · obtain ⟨a, c, rfl⟩ := mapped e; obtain ⟨a, c', rfl⟩ := mapped c
        rw [lawWith_sample] at c'; obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 c'
        exact d
      · exact fixed e ▸ d
    · exact fixed e ▸ d
  · rintro o (⟨b, κ, ρ, m, s⟩ | ⟨_ | _, κ, ρ, m, s⟩) t d r e
    iterate 2 obtain rfl := fixed e; exact h.zero false m s t d
    obtain ⟨a, c, rfl⟩ := mapped e
    have := stays_via (fun z t => h.up z m s t) (Up.forges κ.table call o _) t d a (by simpa only [Falls.Wide.via_forges, via_call] using c)
    simpa only [Memory.Clean, and_assoc] using h.zero a.1 m s a.2 this
/-- The values of the two whole runs, under any two hosts below. -/
theorem vault_sim {Rel : Bool → Up.Keys engine → Dealing L → Memory E L → σ → σ' → μ × μ' → Prop} {Lost : Memory E L → σ → μ → Prop}
    (h : Steps F (simJudge H H') up cell code ok up' cell' code' ok' (fun _ => Rel) (fun m s w => Lost m s w.1) (Ordered fin fin') 0 fun _ => 0)
    (lost : Loses F H fin up cell code ok Lost) {I : μ × μ' → Prop} (ups : ∀ z, (simJudge H H').Still (fun _ => I) 0 (up z) (up' z))
    (start : ∀ w κ a, I w → Rel false κ (.start, .start (ringElement κ.x') a) .start s₀ s₀' w) (B : Asker L S E) {t t'} (r : I (t, t')) :
    let A := vault L S F rel ν up cell code s₀ ok; let A' := vault L S F rel ν' up' cell' code' s₀' ok'
    val H fin (play (A.first ()) A.host A.last B) t ≤ val H' fin' (play (A'.first ()) A'.host A'.last B) t' :=
  val_le_of (vault_run S rel h (I := fun _ => I) (fun _ _ _ _ => id) ups (fun _ => start) (fun p _ a _ w d => lost.lost S rel p _ a w d) B 0 _
    (fun _ => (costs_zero _).weaken (by rintro ((x | _) | _); cases x; all_goals rfl) le_rfl) r)
variable (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z) {t₀ : M.σ} {t₀' : M'.σ}
  (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀'))
include e e'
/-- The same over two boxes at fixed tables. -/
theorem vault_worth {Rel : Bool → Up.Keys engine → Dealing L → Memory E L → σ → σ' → M.σ × M'.σ → Prop} {Lost : Memory E L → σ → M.σ → Prop}
    (h : Steps F (simJudge (beside g M.host) (beside g' M'.host)) up cell code ok up' cell' code' ok' (fun _ => Rel)
      (fun m s w => Lost m s w.1) (Ordered M.fin M'.fin) 0 fun _ => 0)
    (lost : Loses F (beside g M.host) M.fin up cell code ok Lost) {I : M.σ × M'.σ → Prop}
    (ups : ∀ z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => I) 0 (up z) (up' z))
    (start : ∀ w κ a, I w → Rel false κ (.start, .start (ringElement κ.x') a) .start s₀ s₀' w) (r : I (t₀, t₀')) (B) :
    (M.under (vault L S F rel ν up cell code s₀ ok) g).worth B ≤ (M'.under (vault L S F rel ν' up' cell' code' s₀' ok') g').worth B := by
  refine (worth_play M (vault L S F rel ν up cell code s₀ ok) g B).trans_le
    (le_of_le_of_eq ?_ (worth_play M' (vault L S F rel ν' up' cell' code' s₀' ok') g' B).symm)
  rw [e, e', avg_pure, avg_pure]
  exact vault_sim S rel h lost ups start B r
omit e e'

/-! ## Counts -/
/-- The weight of the calls below such a layer. Rel k b κ ρ m s s' n says that n pays for k more. -/
theorem vault_costs {w : Q → ℕ} {Rel : ℕ → Bool → Up.Keys engine → Dealing L → Memory E L → σ → σ → ℕ → Prop}
    (h : Steps F (countJudge (sided w 0)) up cell code ok up cell code ok Rel (fun _ _ _ => False) (fun _ _ _ => True) u price)
    {I : ℕ → ℕ → Prop} (less : ∀ k k' n, k ≤ k' → I k' n → I k n) (ups : ∀ z, (countJudge (sided w 0)).Still I u (up z) (up z))
    (start : ∀ k n κ a, I k n → Rel k false κ (.start, .start (ringElement κ.x') a) .start s₀ s₀ n) (paid : ∀ k, I k k)
    {B : Asker L S E} {K : ℕ} (hB : ∀ i, Whole.Costs (rate (priced price) 0) (B i) K) :
    Whole.Costs w ((vault L S F rel ν up cell code s₀ ok).run B ()) (11 * u + K) :=
  costs_play _ (vault_run S rel (ν' := ν) (s₀' := s₀) h less ups start nofun B K _ hB (paid _))
end

/-! ## Routes -/
section
variable (r : (y : Q ⊕ Z) → Prog (Q' ⊕ Z') (Two R' V') (Two R V y)) {ν : (z : Z) → PMF (V z)} (ν' : (z : Z') → PMF (V' z))
  {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans}
  {code : Server (Two R V) E L σ} {s₀ : σ} {ok : σ → Prop}
theorem answering_via (x s) : (answering F cell code x s).via r =
    answering F (fun z => (cell z).via r) (fun P κ x s => (code P κ x s).via r) x s := by
  rcases x with x | y
  exacts [Common.via_map .., (Common.via_map ..).trans (congrArg _ (Deal.serve_route ..))]
/-- The layer commutes with a route, step by step. -/
theorem vault_via : let A := vault L S F rel ν up cell code s₀ ok
    let A' := vault L S F rel ν' (fun z => (up z).via r) (fun z => (cell z).via r) (fun P κ x s => (code P κ x s).via r) s₀ ok
    (A.first ()).via r = A'.first () ∧ (∀ x s, (A.host x s).via r = A'.host x s) ∧ ∀ o s, (A.last o s).via r = A'.last o s := by
  refine ⟨(Common.via_map ..).trans (congrArg _ ?_), ?_, ?_⟩
  · simp only [Common.via_bind, via_via, via_sample, Common.via_pure]
  · rintro ((x | y) | y) (⟨b, s⟩ | ⟨b, s⟩)
    · exact (Common.via_map ..).trans (congrArg _ (by simp only [via_ite, answering_via, Common.via_pure]))
    · exact (Common.via_map ..).trans (congrArg _ (answering_via ..))
    all_goals first | rfl | cases b <;> rfl
  · rintro o (_ | ⟨_ | _, s⟩)
    exacts [rfl, rfl, (Common.via_map ..).trans (congrArg _ (Falls.Wide.via_forges ..))]
end
end Served
end Graupel.Reshare.Moves.Wide
