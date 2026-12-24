import RobustTables.Proof.Blame.OrdersMake

/-! # Blame with accounts as messages: rounds and notices -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Ordering
variable {C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns Y C} {u u' u'' : Sim Y C} {v : Ideal X} {α β γ δ : Type} {D : ℤ}
  {Z : Y.Cheats C} {b : Keys Y} {N : Y.Net Z.σ} {N' : X.Net (cheats C' Z (extras g) b).σ}

/-- Code of honest parties makes no move that is gone, and names nothing. -/
abbrev Open' (c : X.Player α) : Prop := Safely Passed (fun _ => True) c
theorem open_play {x : X.Move} (h : ¬ Gone x) (h' : ∀ y m n, x ≠ .name y m n := by intro _ _ _ e; cases e) : Open' (Firm.play x) := Safely.call ⟨h, h'⟩
theorem open_map {c : X.Player α} {f : α → β} (h : Open' c) : Open' (f <$> c) := h.map fun _ _ => trivial
theorem open_seq {c : X.Player α} {f : α → X.Player β} (h : Open' c) (h' : ∀ a, Open' (f a)) : Open' (c >>= f) := h.bind fun a _ => h' a
theorem open_round (j : p.Party) {r : X.Round} (hr : ∀ d ψ o, r ≠ .sign d ψ o) : Open' (r.honest j) := by
  cases r with
  | sign d ψ o => exact (hr d ψ o rfl).elim
  | lock | single | lanes | places => exact open_play id
  | list | step | dispute => exact open_map (open_play id)
  | sums => exact open_map (Safely.mapM fun _ _ => open_map (open_play id))
  | opens =>
    exact open_seq (open_play id) fun _ => open_seq (Safely.mapM fun _ _ => open_seq (open_play id) fun _ => open_map (open_play id)) fun _ =>
      open_seq (Safely.mapM fun _ _ => open_map (open_play id)) fun _ => trivial
theorem open_notice (j : p.Party) (x : X.Notice) : Open' (x.honest j) := by
  cases x with
  | ready => exact open_seq (open_play id) fun _ => Safely.forM fun y _ => by cases y; exacts [trivial, open_play id, open_play id]
  | _ => exact open_map (open_play id)
theorem Mid.honest (k : Kit Y C C' ε) {c : X.Player (Option α)} (h : Open' c) (m : Mid key D N u N' v) :
    Pair C' Q key g (Option.join <$> passed c) c u v fun a u' a' v' => a = a' ∧ Mid key D N u' N' v' ∧ Grows u u' :=
  Pair.left ((m.outer k h).mono fun _ _ _ _ e => ⟨by rw [e.1]; rfl, e.2⟩)

/-- A round, with a fact on each honest answer. -/
theorem Mid.round (k : Kit Y C C' ε) {S : Finset p.Party} {r : X.Round} (hr : ∀ d ψ o, r ≠ .sign d ψ o) {P : p.Party → Option r.Answer → Sim Y C → Prop}
    (stays : ∀ j a u u', P j a u → Grows u u' → P j a u') (m : Mid key D N u N' v)
    (h : ∀ j ∈ S \ C, ∀ u₁ a u', Upheld C' key g u₁ → Grows u u₁ → Upheld C' key g u' → Acts C' Q key g (Option.join <$> passed (r.honest j)) u₁ a u' → P j a u') :
    Pair C' Q key g (Ledger.network Z (.inr (.round S r)) N) (Firm.network C (cheats C' Z (extras g) b) (.inr (.round S r)) N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' ∧ ∀ j ∈ S \ C, P j (a.1 j) u' := by
  have e : Ledger.network Z (.inr (.round S r)) N = (do
      let a ← each p.N fun j => if j ∈ S \ C then Option.join <$> passed (r.honest j) else pure none
      let y ← Ledger.tell Z (.word (.round S r a)) N
      pure (fun j => if j ∈ S ∩ C then y.1 j else a j, noted r (fun j => if j ∈ S ∩ C then y.1 j else a j) y.2)) := by
    cases r <;> first | exact (hr _ _ _ rfl).elim | simp only [Ledger.network, gather, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rw [e]
  refine (Pair.each k (I := fun u₁ v₁ => Mid key D N u₁ N' v₁ ∧ Grows u u₁) (P := fun j a u' => j ∈ S \ C → P j a u')
    (fun j a u u' e l hj => stays j a u u' (e hj) l) (fun j u₁ v₁ ⟨m₁, l₁⟩ => ?_) ⟨m, .refl _⟩).bind k ?_
  · by_cases hj : j ∈ S \ C
    · simp only [if_pos hj]
      exact (m₁.honest k (open_round j hr)).path.mono fun a u' _ _ ⟨⟨e, m₂, l₂⟩, s⟩ =>
        ⟨e, ⟨m₂, grows_trans l₁ l₂⟩, l₂, fun _ => h j hj u₁ a u' m₁.inv l₁ m₂.inv s⟩
    · simp only [if_neg hj]
      exact .pure ⟨rfl, ⟨m₁, l₁⟩, .refl _, fun c => (hj c).elim⟩
  rintro a u₁ _ v₁ ⟨rfl, ⟨m₁, l₁⟩, -, facts⟩
  refine (m₁.clerk k (w := .round S r a) (f := fun y => (fun j => if j ∈ S ∩ C then y.1 j else a j, noted r (fun j => if j ∈ S ∩ C then y.1 j else a j) y.2))
    (by cases r <;> first | exact (hr _ _ _ rfl).elim | rfl) (k.tells p X Y C Z (.word (.round S r a)) N u₁.state _)).bind k ?_
  rintro ⟨c, M⟩ u₂ ⟨c', M'⟩ v₂ ⟨⟨o, T, rfl⟩, rfl, e₂, e₃, i, n, l, f⟩
  refine .pure ⟨funext fun j => ?_, ?_, grows_trans l₁ l, fun j hj => ?_⟩
  · dsimp only
    by_cases c : j ∈ C
    · rw [if_pos c]
    · rw [if_neg c, if_neg fun x => c (mem_inter.1 x).2]
  · cases r <;> exact ⟨i, n, e₂, e₃.trans m₁.fixed, f ▸ m₁.front, f ▸ m₁.named, m₁.off⟩
  · dsimp only
    rw [if_neg fun x => (mem_sdiff.1 hj).2 (mem_inter.1 x).2]
    exact stays _ _ _ _ (facts j hj) l
theorem Mid.notice (k : Kit Y C C' ε) (S : Finset p.Party) (x : X.Notice) (m : Mid key D N u N' v) :
    Pair C' Q key g (Ledger.network Z (.inr (.notice S x)) N) (Firm.network C (cheats C' Z (extras g) b) (.inr (.notice S x)) N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' := by
  refine (Pair.forM k (I := fun u₁ v₁ => Mid key D N u₁ N' v₁) (fun j u₁ v₁ m₁ => Pair.left ((m₁.outer k (open_notice j x)).mono fun _ _ _ _ e => e.2)) m).bind k ?_
  rintro _ u₁ _ v₁ ⟨m₁, l₁⟩
  exact (m₁.tell k (w := .notice S x) rfl).mono fun _ _ _ _ e => ⟨e.1, e.2.1, grows_trans l₁ e.2.2⟩
theorem Mid.settle (k : Kit Y C C' ε) (n : Name) (K) (m : Mid key D N u N' v) :
    Pair C' Q key g (Ledger.network Z (.inr (.settle n K)) N) (Firm.network C (cheats C' Z (extras g) b) (.inr (.settle n K)) N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' := by
  refine (m.tell k (w := .settle n K) rfl).bind k ?_
  rintro ⟨r, M⟩ u₁ ⟨_, M'⟩ v₁ ⟨rfl, m₁, l₁⟩
  dsimp only
  split
  · exact (m₁.move k (x := .spoil n) ⟨id, fun _ _ _ e => by cases e⟩).bind k fun _ _ _ _ e => .pure ⟨rfl, e.2.1, grows_trans l₁ e.2.2.1⟩
  · exact .pure ⟨rfl, m₁, l₁⟩
/-- All orders that need no more than the relation. -/
theorem Mid.easy (k : Kit Y C C' ε) {x : Bytes ⊕ X.Order} (hx : Easy x) (keyed : u.state.2.1.desk.book.key ≠ none) (m : Mid key D N u N' v) :
    Pair C' Q key g (Ledger.network Z x N) (Firm.network C (cheats C' Z (extras g) b) x N') u v fun a u' a' v' =>
      a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' := by
  have one {y : X.Move} (h : Passed (.inr y)) {β : Type} (d : y.Reply) : Pair C' Q key g ((fun r : Option y.Reply => (r.getD d, N)) <$> Ledger.does (.move y))
      ((·, N') <$> Firm.play y) u v fun a u' a' v' => a.1 = a'.1 ∧ Mid key D a.2 u' a'.2 v' ∧ Grows u u' :=
    .map ((m.move k h).mono fun _ _ _ _ e => ⟨by rw [e.1]; rfl, e.2.1, e.2.2.1⟩)
  rcases x with z | x
  · have e : Ledger.network Z (.inl z) N = (fun r : Option Out => (r.getD 0, N)) <$>
        passed (call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (.inl z)) := rfl
    rw [e]
    exact .map ((m.outer k (c := call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (.inl z)) ⟨trivial, fun _ => trivial⟩).mono fun _ _ _ _ e => ⟨by rw [e.1]; rfl, e.2⟩)
  cases x with
  | key | account | pair | pads => exact hx.elim
  | plus κ l i => exact .map ((m.signers k _).mono fun _ _ _ _ e => ⟨e.1, e.2.1, e.2.2.1⟩)
  | early z => exact one (y := .ask z) ⟨id, fun _ _ _ e => by cases e⟩ (β := Unit) _
  | late z => exact one (y := .late (.ask z)) ⟨by cases z <;> first | exact id | exact hx.elim, fun _ _ _ e => by cases e⟩ (β := Unit) _
  | hash z => exact one (y := .late (.hash z)) ⟨id, fun _ _ _ e => by cases e⟩ (β := Unit) _
  | make n => exact m.make k n keyed
  | settle n K => exact m.settle k n K
  | notice S x => exact m.notice k S x
  | round S r =>
    exact (m.round k (P := fun _ _ _ => True) (by rintro _ _ _ rfl; exact hx) (fun _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ _ _ _ => trivial).mono
      fun _ _ _ _ e => ⟨e.1, e.2.1, e.2.2.1⟩

end Ordering
end RobustTables.Blame
