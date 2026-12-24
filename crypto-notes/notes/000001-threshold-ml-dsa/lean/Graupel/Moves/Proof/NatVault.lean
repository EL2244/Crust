import Graupel.Moves.Proof.NatCode
import Graupel.Moves.Proof.NatStages
/-! # Across resharing: from the steps of two codes to two layers in three stages -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After (rate)
open Graupel.Proof.Up (Fix beside)
open Graupel.Proof.Whole (sided)
open scoped ENNReal
variable {Q Q' Q₂ Z Z' Z₂ σ σ' μ μ' : Type} {R : Q → Type} {R' : Q' → Type} {R₂ : Q₂ → Type} {V : Z → Type} {V' : Z' → Type}
  {V₂ : Z₂ → Type} {E : Evaluator} {L : Line}

/-! ## The requests of resharing -/
namespace Deal
/-- The machine that keeps a share after this reply, and the name of the share. -/
def Call.kept : (y : Call L) → y.Reply → Option (Seat L × Digest) | .keep _ _ name, some i => some (i, name) | _, _ => none
/-- A request on a run corrupts nobody. It changes a share only where an honest machine that held none keeps one. -/
def Gives (y : Call L) (ρ : Record L × Stock L) (r : y.Reply × Record L × Stock L) : Prop :=
  r.2.1.fallen = ρ.1.fallen ∧ match y.kept r.1 with
    | none => r.2.1.held = ρ.1.held ∧ r.2.2.share = ρ.2.share
    | some u => ¬ ρ.1.held u.1 ∧ u.1.2 ∉ ρ.1.fallen u.1.1 ∧ r.2.1.held = update ρ.1.held u.1 true ∧ ∃ v, r.2.2.share = update ρ.2.share u.1 v
variable (T : Table)
attribute [local irreducible] each in
theorem serve_route (r : (x : Q) → Prog Q' R' (R x)) (cell : (z : Cell L) → Prog Q R z.Ans) (flood y ρ) :
    (serve T cell flood y ρ).via r = serve T (fun z => (cell z).via r) (flood.map fun f w => (f w).via r) y ρ := by
  obtain ⟨u, s⟩ := ρ
  cases flood <;> cases y <;> simp only [serve, Option.map]
  case' some.list rid _ _ => cases s.lists rid <;> dsimp only
  all_goals
    repeat' split
    all_goals try simp only [Common.via_map, Common.via_bind, via_ite, Common.via_pure, Falls.Wide.via_elim, via_each, via_sample, Stock.stream]
    all_goals first | rfl | contradiction
theorem serve_gives (cell : (z : Cell L) → Prog Q R z.Ans) (flood y ρ) : Leaves (Gives y ρ) (serve T cell flood y ρ) := by
  obtain ⟨r, s⟩ := ρ
  cases y <;> simp only [serve]
  case join => exact ⟨by dsimp only; split_ifs <;> rfl, by dsimp only; split_ifs <;> rfl, rfl⟩
  case keep =>
    split; swap; · exact ⟨rfl, rfl, rfl⟩
    split_ifs with e
    exacts [⟨rfl, e.2, (mem_sdiff.1 e.1).2, rfl, _, rfl⟩, ⟨rfl, rfl, rfl⟩]
  all_goals
    repeat' split
    all_goals first
      | exact ⟨rfl, rfl, rfl⟩
      | exact leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩
      | exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl, rfl⟩
/-- The real steps of resharing over two routines for the tables. -/
theorem serve_judge {j : Judge R R'} {I : ℕ → j.W → Prop} {cell : (z : Cell L) → Prog Q R z.Ans}
    {cell' : (z : Cell L) → Prog Q' R' z.Ans} (h : ∀ z, j.Still I 0 (cell z) (cell' z)) (y ρ k w) (u : I k w) :
    j.J w (serve T cell none y ρ) (serve T cell' none y ρ) fun a a' w => a = a' ∧ Gives y ρ a ∧ I k w := by
  simpa only [serve_route, via_call, Option.map_none] using judge_via h (serve_gives T call none y ρ) k w u
end Deal

namespace Wide
theorem stored_eq (m : Memory E L) (y r) :
    m.stored y r = (Deal.Call.kept y r).elim m fun u => { m with held := update m.held u.1 (some u.2) } := by
  cases y <;> first | rfl | (cases r <;> rfl)
theorem stored_held (m : Memory E L) (y r) : ∃ h, m.stored y r = { m with held := h } := by
  rw [stored_eq]; cases Deal.Call.kept y r <;> exact ⟨_, rfl⟩
/-- No flag of the memory is set. -/
def Memory.Clean (m : Memory E L) : Prop := ¬ m.bad ∧ ∀ c, ¬ (m.book c).bad
/-- The values of resharing. -/
abbrev Dealing (L : Line) := Deal.Record L × Deal.Stock L
/-- The state below the stage. -/
def floor : Bool × Floor E L σ ⊕ Bool × Floor E L σ → Floor E L σ := Sum.elim (·.2) (·.2)
variable (S : Source) (F : Primitives E) (rel : Bool)
/-- The setting for the keys κ. -/
abbrev setting (κ : Up.Keys engine) : Setting E := ⟨F, .above κ.table⟩

/-! ## Two layers -/
section
variable (j : Judge (Two R V) (Two R' V'))
  (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)) (cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans)
  (code : Setting E → Dealt L → Code (Two R V) E L σ) (ok : σ → Prop)
  (up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)) (cell' : (z : Deal.Cell L) → Prog (Q' ⊕ Z') (Two R' V') z.Ans)
  (code' : Setting E → Dealt L → Code (Two R' V') E L σ') (ok' : σ' → Prop)
  (Rel : ℕ → Bool → Up.Keys engine → Dealing L → Memory E L → σ → σ' → j.W → Prop) (Lost : Memory E L → σ → j.W → Prop)
  (post : Bool → Bool → j.W → Prop) (u : ℕ) (price : Call E L → ℕ)
/-- The steps of two layers keep a graded relation, unless the left state has lost. Both layers hold the same keys, values of
resharing and memory. The relation reads these, and whether the change has come. An oracle below costs u. -/
structure Steps : Prop where
  less : ∀ k k' b κ ρ m s s' w, k ≤ k' → Rel k' b κ ρ m s s' w → Rel k b κ ρ m s s' w
  up : ∀ κ ρ m s s' z, j.Still (Rel · true κ ρ m s s') u (up z) (up' z)
  cell : ∀ κ ρ m s s' z, j.Still (Rel · true κ ρ m s s') 0 (cell z) (cell' z)
  serve : ∀ (x : Call E L) k (b : Bool) κ ρ m s s' w, b ∨ Both.isEarly (.inl x) → ¬ Lost m s w → Rel (k + price x) b κ ρ m s s' w →
    j.J w ((code (setting F κ) (κ, ρ.2.share)).serve (setting F κ) x (m, s)) ((code' (setting F κ) (κ, ρ.2.share)).serve (setting F κ) x (m, s'))
      fun a a' w => Lost a.2.1 a.2.2 w ∨ a.1 = a'.1 ∧ a.2.1 = a'.2.1 ∧ Rel k b κ (marking ρ.1 x a.1, ρ.2) a.2.1 a.2.2 a'.2.2 w
  stored : ∀ y r k κ ρ m s s' w, Deal.Gives y ρ r → Rel k true κ ρ m s s' w → Rel k true κ r.2 (m.stored y r.1) s s' w
  put : ∀ y k κ ρ m s s' w, Rel k false κ ρ m s s' w → Rel k false (After.put κ y) ρ m s s' w
  change : ∀ (d : After.Change) name k κ ρ m s s' w, Rel k false κ ρ m s s' w →
    Rel k true (d.low κ) (ρ.1.dealt, ρ.2.changed d.shares) (m.dealt name) s s' w
  fin : ∀ (o : Bool) b κ ρ m s s' w, Rel 0 b κ ρ m s s' w → post (o && decide (m.Clean ∧ ok s)) (o && decide (m.Clean ∧ ok' s')) w
/-- The weight of a request: none for a request on a run of resharing. -/
def priced : Both E L → ℕ | .inl x => price x | .inr _ => 0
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
/-- Two codes that follow each other give such steps, and no state has lost. -/
theorem Steps.of {Rel : ℕ → View L → σ → σ' → j.W → Prop} {ρ : Rates} (ups : ∀ v s s' z, j.Still (Rel · v s s') ρ.u (up z) (up' z))
    (cells : ∀ v s s' z, j.Still (Rel · v s s') 0 (cell z) (cell' z))
    (follows : ∀ κ : Dealt L, Follows j (code (setting F κ.1) κ) (code' (setting F κ.1) κ) Rel ρ)
    (fin : ∀ (o : Bool) (p : Prop) v s s' w, Rel 0 v s s' w → post (o && decide (p ∧ ok s)) (o && decide (p ∧ ok' s')) w) :
    Steps F j up cell code ok up' cell' code' ok' (fun k _ _ _ m => Rel k m.listed) (fun _ _ _ => False) post ρ.u ρ.of where
  less _ _ _ κ _ _ := (follows (κ, 0)).less _ _ _
  up _ _ _ := ups _
  cell _ _ _ := cells _
  serve x k _ κ y m s s' w _ _ r := j.mono ((follows (κ, y.2.share)).serve x m k s s' w r) fun _ _ _ e => .inr e
  stored y r _ _ _ m _ _ _ _ e := by obtain ⟨_, e'⟩ := stored_held m y r.1; rw [e']; exact e
  put _ _ _ _ _ _ _ _ := id
  change _ _ _ _ _ _ _ _ _ := id
  fin o _ _ _ _ _ _ _ r := by convert fin o _ _ _ _ _ r

/-! ## Simulations -/
variable {H : (y : Q ⊕ Z) → μ → PMF (Two R V y × μ)} {H' : (y : Q' ⊕ Z') → μ' → PMF (Two R' V' y × μ')} {fin : Bool → μ → ℝ≥0∞}
  {fin' : Bool → μ' → ℝ≥0∞}
theorem stays_via {Q₀ α : Type} {R₀ : Q₀ → Type} {r : (x : Q₀) → Prog (Q ⊕ Z) (Two R V) (R₀ x)} {D : μ → Prop}
    (h : ∀ x t, D t → ∀ a ∈ (lawWith H (r x) t).support, D a.2) (p : Prog Q₀ R₀ α) :
    ∀ t, D t → ∀ a ∈ (lawWith H (p.via r) t).support, D a.2 := by
  induction p with
  | ret b => intro t d a m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact d
  | draw e f ih =>
    intro t d a m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih b t d a m
  | ask x f ih =>
    intro t d a m
    obtain ⟨b, v, m⟩ := (PMF.mem_support_bind_iff ..).1 ((lawWith_seq (p := r x) ..).symm ▸ m)
    exact ih b.1 b.2 (h x t d b v) a m
/-- A state that has lost: the steps keep it so, it does not read the names of the shares, and it ends with the value 0. -/
structure Loses (F : Primitives E) (H : (y : Q ⊕ Z) → μ → PMF (Two R V y × μ)) (fin : Bool → μ → ℝ≥0∞)
    (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)) (cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans)
    (code : Setting E → Dealt L → Code (Two R V) E L σ) (ok : σ → Prop) (Lost : Memory E L → σ → μ → Prop) : Prop where
  serve : ∀ (κ : Dealt L) x m s t, Lost m s t →
    ∀ r ∈ (lawWith H ((code (setting F κ.1) κ).serve (setting F κ.1) x (m, s)) t).support, Lost r.1.2.1 r.1.2.2 r.2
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
/-- No price is read in a simulation. -/
abbrev Rates.zero : Rates := ⟨0, 0, 0, 0, 0, 0, 0⟩
variable (F) in
/-- Two layers over two boxes at fixed tables, where the codes follow each other along Rel. -/
theorem vault_le (Rel : View L → σ → σ' → M.σ × M'.σ → Prop)
    (ups : ∀ v s s' z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel v s s') 0 (up z) (up' z))
    (cells : ∀ v s s' z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel v s s') 0 (cell z) (cell' z))
    (fin : ∀ v s s' t t' (b : Bool) (p : Prop), Rel v s s' (t, t') → M.fin (b && decide (p ∧ ok s)) t ≤ M'.fin (b && decide (p ∧ ok' s')) t')
    (follows : ∀ κ : Dealt L, Follows (simJudge (beside g M.host) (beside g' M'.host)) (code (setting F κ.1) κ) (code' (setting F κ.1) κ)
      (fun _ => Rel) .zero) (start : Rel [] s₀ s₀' (t₀, t₀')) (B) :
    (M.under (vault L S F rel ν up cell code s₀ ok) g).worth B ≤ (M'.under (vault L S F rel ν' up' cell' code' s₀' ok') g').worth B := by
  have h := Steps.of (j := simJudge (beside g M.host) (beside g' M'.host)) (ok := ok) (ok' := ok') (post := Ordered M.fin M'.fin) (Rel := fun _ => Rel) (ρ := .zero)
    ups cells follows fun o p v s s' ⟨t, t'⟩ => fin v s s' t t' o p
  refine vault_worth S rel M M' g g' e e' (Rel := fun _ _ _ m => Rel m.listed) ?_ .never (I := Rel [] s₀ s₀') (ups _ _ _) (fun _ _ _ r => r) start B
  exact { h with serve := fun x k b κ ρ m s s' w c d r => h.serve x k b κ ρ m s s' w c d r }
omit e e'

/-! ## Counts -/
variable (F) in
/-- The weight of the calls below such a layer. Rel k v s s' n says that n pays for k more. -/
theorem vault_costs {w : Q → ℕ} (ρ : Rates) (Rel : ℕ → View L → σ → σ → ℕ → Prop)
    (ups : ∀ v s s' z, (countJudge (sided w 0)).Still (Rel · v s s') ρ.u (up z) (up z))
    (cells : ∀ v s s' z, (countJudge (sided w 0)).Still (Rel · v s s') 0 (cell z) (cell z))
    (follows : ∀ κ : Dealt L, Follows (countJudge (sided w 0)) (code (setting F κ.1) κ) (code (setting F κ.1) κ) Rel ρ)
    (start : ∀ k, Rel k [] s₀ s₀ k) {B : Asker L S E} {K : ℕ} (hB : ∀ i, Whole.Costs (rate (priced ρ.of) 0) (B i) K) :
    Whole.Costs w ((vault L S F rel ν up cell code s₀ ok).run B ()) (11 * ρ.u + K) := by
  obtain ⟨κ⟩ : Nonempty (Dealt L) := ⟨((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0)⟩
  exact costs_play _ (vault_run S rel (ν' := ν) (s₀' := s₀) (Steps.of (post := fun _ _ _ => True) (ok' := ok) ups cells follows
    fun _ _ _ _ _ _ _ => trivial) (I := (Rel · [] s₀ s₀)) (fun _ _ _ => (follows κ).less _ _ _ _ _ _) (ups _ _ _) (fun _ _ _ _ r => r) nofun
    B K _ hB (start _))
/-- The weight of a caller, from its two counts. -/
theorem priced_le {B : Asker L S E} {q m a b : ℕ} {ρ : Rates} (h : ∀ i, Law.Calls (isOra S) (B i) q) (h' : Sends (isOra S) B m)
    (o : ρ.o ≤ a) (l : 128 * ρ.t + ρ.b + ρ.f + ρ.c + 32 * ρ.u + ρ.g ≤ b) (i) : Whole.Costs (rate (priced ρ.of) 0) (B i) (a * q + b * m) :=
  (costs_of_two (h i) (h' i)).weaken (by
    rintro (((x | _) | _) | _)
    · show ρ.of x ≤ if Both.isOra (.inl x) then a else b
      unfold Rates.of; split_ifs; exacts [o, l]
    all_goals exact Nat.zero_le _) le_rfl
end

/-! ## Routes -/
section
variable (r : (y : Q ⊕ Z) → Prog (Q' ⊕ Z') (Two R' V') (Two R V y)) {ν : (z : Z) → PMF (V z)} (ν' : (z : Z') → PMF (V' z))
  {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans}
  {code : Setting E → Dealt L → Code (Two R V) E L σ} {s₀ : σ} {ok : σ → Prop}
theorem answering_via (x s) : (answering F cell code x s).via r =
    answering F (fun z => (cell z).via r) (fun P κ => (code P κ).via r) x s := by
  rcases x with x | y
  exacts [(Common.via_map ..).trans (congrArg _ (Code.serve_via ..)), (Common.via_map ..).trans (congrArg _ (Deal.serve_route ..))]
/-- The layer commutes with a route, step by step. -/
theorem vault_via : let A := vault L S F rel ν up cell code s₀ ok
    let A' := vault L S F rel ν' (fun z => (up z).via r) (fun z => (cell z).via r) (fun P κ => (code P κ).via r) s₀ ok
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
end Wide
end Graupel.Reshare.Moves
