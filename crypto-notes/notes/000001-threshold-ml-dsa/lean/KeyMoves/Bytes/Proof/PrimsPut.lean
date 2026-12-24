import KeyMoves.Bytes.Proof.PrimsDefs

/-! # A new term in the book of the namer -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {b : Book F} {σ τ : Term T} {l : List (KeyMoves.Key (On T) × Cell (On T))} {S : Term T → Prop} {u u' : Store F}
variable (X b σ l) in
def put : Book F := { got := update b.got σ (some (X.raw σ)), sealed := b.sealed ++ l }
theorem has_put : (X.put b σ l).Has τ ↔ τ = σ ∨ b.Has τ := by
  by_cases h : τ = σ <;> simp [put, Book.Has, h]
theorem le_put (f : X.Fit b) : b ≤ X.put b σ l := (True'.put f.got σ l).2
theorem Fit.put (f : X.Fit b) (new : ¬ b.Has σ) (sh : X.Shaped (X.put b σ l) σ) (pad : ∀ k i x, σ = .pad k i → ¬ b.Has (.cover k i x))
    (cov : ∀ k i x x', σ = .cover k i x → ¬ b.Has (.cover k i x')) (cell : ∀ y ∈ l, ¬ b.Has (.cell y.1 y.2) ∧ σ = .seal y.1 ∧ ∀ y' ∈ l, y' = y) :
    X.Fit (X.put b σ l) where
  got := (True'.put f.got σ l).1
  shape τ h₀ := by
    rcases has_put.1 h₀ with rfl | h
    · exact sh
    have s := f.shape τ h
    cases τ <;> try exact s
    case cell k c => exact ⟨s.1, fun m => (List.mem_append.1 m).elim s.2 fun m => (cell _ m).1 h⟩
    case cover k i x =>
      refine ⟨s.1, fun m => (has_put.1 m).elim (fun e => pad k i x e.symm h) s.2.1, fun x' m => (has_put.1 m).elim (fun e => ?_) (s.2.2.1 x'), s.2.2.2.1,
        s.2.2.2.2.1, fun m => has_put.2 (.inr (s.2.2.2.2.2 m))⟩
      exact (cov k i x' x e.symm h).elim
    case cap k => exact ⟨s.1, fun e => has_put.2 (.inr (s.2 e))⟩
  sealed y m := by
    rcases List.mem_append.1 m with m | m
    · refine ⟨has_put.2 (.inr (f.sealed y m).1), fun y' m' e => (List.mem_append.1 m').elim (fun m' => (f.sealed y m).2 y' m' e) fun m' => (new ?_).elim⟩
      rw [(cell y' m').2.1, e]; exact (f.sealed y m).1
    · refine ⟨has_put.2 (.inl (cell y m).2.1.symm), fun y' m' e => (List.mem_append.1 m').elim (fun m' => (new ?_).elim) ((cell y m).2.2 y')⟩
      rw [(cell y m).2.1, ← e]; exact (f.sealed y' m').1

variable (X) in
/-- The term was named by a call. -/
def Called (u : Store F) (σ : Term T) : Prop := match σ with
  | .cap k => (∃ p K j n, k = .kept p (X.G.com K) j n ∧ (u.coins (p, K, j, n)).isSome) ∨ ∃ x, u.links x = some ((X.G.capsule k (X.raw σ)).1, (X.raw (.sec k)).secret)
      ∧ ∃ K j, k = .kept x.1 K j x.2.1 ∧ X.G.host K j = some x.host.val
  | .sec k => u.book.Has (.cap k)
  | .priv z => (u.vals z).isSome
  | σ => ∃ o, (u.strs o).isSome ∧ X.Stays u.book (·.term X.G o) σ
theorem Wf.called (w : X.Wf u) (h : u.book.Has σ) : X.Called u σ := by have := w.terms σ h; cases σ <;> exact this
/-- The tables of the namer only grow. -/
structure More (u u' : Store F) : Prop where
  le : u.book ≤ u'.book
  strs : ∀ o, (u.strs o).isSome → (u'.strs o).isSome
  vals : ∀ o, (u.vals o).isSome → (u'.vals o).isSome
  coins : ∀ o, (u.coins o).isSome → (u'.coins o).isSome
  links : ∀ o a, u.links o = some a → u'.links o = some a
theorem Called.up (h : X.Called u σ) (m : More u u') : X.Called u' σ := by
  cases σ
  case cap k => exact h.imp (fun ⟨p, K, j, n, e, c⟩ => ⟨p, K, j, n, e, m.coins _ c⟩) fun ⟨x, e, c⟩ => ⟨x, m.links _ _ e, c⟩
  case sec k => exact Book.Has.up h m.le
  case priv z => exact m.vals z h
  all_goals exact let ⟨o, a, c⟩ := h; ⟨o, m.strs o a, c.up m.le⟩
theorem isSome_update {α β : Type} {_ : DecidableEq α} {f : α → Option β} {a c : α} {v : β} (h : (f c).isSome) : (update f a (some v) c).isSome := by
  by_cases e : c = a <;> simp [e, h]
theorem of_update {α β : Type} {_ : DecidableEq α} {f : α → Option β} {a c : α} {v w : β} (h : update f a (some v) c = some w) : f c = some w ∨ c = a ∧ w = v := by
  by_cases e : c = a
  · subst e; simp at h; exact .inr ⟨rfl, h.symm⟩
  · exact .inl (by simpa [e] using h)
def offset (X : Case F) : Term T → ℕ | .cover _ _ x => X.bits x | _ => 0
theorem Wf.str (w : X.Wf u) {o a} (h : u.strs o = some a) : ∃ σ, X.Stays u.book (·.term X.G o) σ ∧ u.book.Has σ ∧ a = flip (X.raw σ).str (X.offset σ) := by
  obtain ⟨σ, h⟩ := w.strs o a h
  exact ⟨σ, by cases σ <;> exact h⟩
/-- The store stays in order if all that is new is in order. -/
theorem Wf.extend (w : X.Wf u) (m : More u u') (fit : X.Fit u'.book) (named : ∀ σ, u'.book.Has σ ↔ σ ∈ u'.named)
    (terms : ∀ σ, u'.book.Has σ → u.book.Has σ ∨ X.Called u' σ)
    (strs : ∀ o a, u'.strs o = some a → u.strs o = some a ∨ ∃ σ, X.Stays u'.book (·.term X.G o) σ ∧ u'.book.Has σ ∧ a = flip (X.raw σ).str (X.offset σ))
    (vals : ∀ z a, u'.vals z = some a → u.vals z = some a ∨ ∃ y, X.Stays u'.book (·.spot X.G z) y ∧ a = X.value y ∧ ∀ σ, y = .inr σ → u'.book.Has σ)
    (seen : ∀ y ∈ u'.seen, y ∈ u.seen ∨ ∃ z, (u'.vals z).isSome ∧ X.Stays u'.book (·.spot X.G z) (.inl y))
    (coins : ∀ p K j n a, u'.coins (p, K, j, n) = some a → u.coins (p, K, j, n) = some a ∨ let k := KeyMoves.Key.kept p (X.G.com K) j n
      u'.book.Has (.cap k) ∧ a = (X.raw (.cap k)).coins ∧ ¬ X.G.IsSlot k)
    (links : ∀ x a, u'.links x = some a → u.links x = some a ∨ ∃ K j, let k := KeyMoves.Key.kept x.1 K j x.2.1
      X.G.host K j = some x.host.val ∧ u'.book.Has (.cap k) ∧ a = ((X.G.capsule k (X.raw (.cap k))).1, (X.raw (.sec k)).secret)) : X.Wf u' where
  fit := fit
  named := named
  strs o a h := by
    obtain ⟨σ, h⟩ := (strs o a h).elim (fun h => let ⟨σ, c, d, e⟩ := w.str h; ⟨σ, c.up m.le, d.up m.le, e⟩) id
    exact ⟨σ, by cases σ <;> exact h⟩
  terms σ h := by have := (terms σ h).elim (fun h => (w.called h).up m) id; cases σ <;> exact this
  vals z a h := (vals z a h).elim (fun h => let ⟨y, c, d⟩ := w.vals z a h; ⟨y, c.up m.le, d.1, fun σ e => (d.2 σ e).up m.le⟩) id
  seen y h := (seen y h).elim (fun h => let ⟨z, c, d⟩ := w.seen y h; ⟨z, m.vals z c, d.up m.le⟩) id
  coins p K j n a h := (coins p K j n a h).elim (fun h => let ⟨c, d⟩ := w.coins p K j n a h; ⟨c.up m.le, d⟩) id
  links x a h := (links x a h).elim (fun h => let ⟨K, j, c, d, e⟩ := w.links x a h; ⟨K, j, c, d.up m.le, e⟩) id
theorem named_put (w : X.Wf u) (τ) : (X.put u.book σ l).Has τ ↔ τ ∈ σ :: u.named := by rw [has_put, w.named, List.mem_cons]
/-- One call. -/
theorem gives_ask {c : Call F} {a : c.Ans} {Q : Book F → Prop} (h : X.Wf u → X.Fine u.book → ∃ v, X.once c u = (a, v) ∧
    (X.Good v.book → X.Wf v ∧ X.Grows S u v ∧ v.signed = u.signed ∧ Q v.book)) : X.Gives S u (ask c) a Q := .intro fun w f => by
  obtain ⟨v, e, h⟩ := h w f
  intro _ g
  rw [run_ask, e] at g ⊢
  obtain ⟨a, b, c, d⟩ := h g
  exact ⟨a, b, c, rfl, d⟩
theorem flip_zero (a : Fin (2 ^ F.bits)) : flip a 0 = a := Fin.ext (by simp [flip])
theorem flip_val (a : Fin (2 ^ F.bits)) {n : ℕ} (h : n < 2 ^ F.bits) : (flip a n).val = a.val ^^^ n := by simp [flip, Nat.mod_eq_of_lt h]
end Case

end KeyMoves.Bytes
