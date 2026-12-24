import Graupel.Adaptive.Quantum.Proof.After.Plan
import Graupel.Adaptive.Quantum.Proof.CountAll
/-! # Profiles and weights of layers in three stages -/
noncomputable section
namespace Graupel.Adaptive.After.Steady.Count
open Classical Function Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Proof.Whole (sided)
variable {I I' Q Q' α α' β C D D' Z σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {o : Q → Bool} {o' : Q' → Bool}

theorem weigh_via {Q'' Z' : Type} {R'' : Q'' → Type} {V' : Z' → Type} {o'' : Q'' → Bool} {k n : ℕ}
    {r : (y : Q' ⊕ Z) → Prog (Q'' ⊕ Z') (Two R'' V') (Two R' V y)}
    (below : ∀ x, o' x → ∃ (y : Q'') (f : R'' y → R' x), o'' y ∧ r (.inl x) = .ask (.inl y) fun v => .ret (f v))
    (cell : ∀ z, ∃ (y : Z') (f : V' y → V z), r (.inr z) = .ask (.inr y) fun v => .ret (f v)) {p : Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh o' k p n) :
    Weigh o'' k (p.via r) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask y f ih =>
    show Weigh o'' k ((r y).bind fun v => (f v).via r) n
    rcases y with x | z
    · obtain ⟨y, g, m, e⟩ := below x h.1
      rw [e]; exact ⟨m, h.2.1, fun v => ih _ (h.2.2 _)⟩
    · obtain ⟨y, g, e⟩ := cell z
      rw [e]; exact ⟨h.1, fun v => ih _ (h.2 _)⟩
theorem weigh_unmap {k n : ℕ} {f : α → β} {p : Prog (Q' ⊕ Z) (Two R' V) α} (h : Weigh o' k (f <$> p) n) : Weigh o' k p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q g ih => exact h.elim
  | ask y g ih => rcases y with x | z; exacts [⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩, ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem weigh_widen {k n : ℕ} {p : Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh o' k p n) :
    Weigh (onBelow (onBelow o')) k (p.via (widen (D' := D') (C := C))) n :=
  weigh_via (fun x u => ⟨.inl (.inl x), id, u, rfl⟩) (fun z => ⟨z, id, rfl⟩) h
theorem spent_wider {w : Q' → ℕ} {g e n : ℕ} {p : Prog (Q' ⊕ Z) (Two R' V) β} {P} (u : Spent (sided w e) p n P) :
    Spent (sided (rate (D := D') (C := C) w g) e) (p.via widen) n P :=
  spent_via (fun | .inl _, _, l => ⟨l, fun _ => rfl⟩ | .inr _, _, l => ⟨l, fun _ => rfl⟩) u
section
variable {ν : (z : Z) → PMF (V z)} {host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α'}
  {lost : α'} {first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)} {early : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)}
  {choose : C → τ → Prog (Q' ⊕ Z) (Two R' V) (Bodies × τ)} {move : D → τ → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ)} {c : ℕ → ℕ}
/-- The host answers each marked call by a routine of weight c, and keeps its state. -/
def Keeps (o : Q → Bool) (o' : Q' → Bool) (c : ℕ → ℕ) (host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)) : Prop :=
  ∀ x s, o x → ∃ f, host x s = (·, s) <$> f ∧ ∀ k, Weigh o' k f (c k)
theorem profile_staged (h : Keeps o o' c host) (h' : Keeps o o' c early) :
    (staged ν host last lost first early choose move).Profile (onBelow (onBelow o)) o' c := by
  rintro ((x | _) | _) (s | s) hx <;> try cases hx
  · obtain ⟨f, e, w⟩ := h' x s.2 hx
    exact ⟨f, (congrArg _ e).trans (Functor.map_map ..), w⟩
  · obtain ⟨f, e, w⟩ := h x s.2 hx
    exact ⟨f, (congrArg _ e).trans (Functor.map_map ..), w⟩
theorem Keeps.widen (h : Keeps o o' c host) :
    Keeps o (onBelow (onBelow o')) c fun x s => (host x s).via (After.widen (D' := D') (C := C)) := fun x s hx =>
  let ⟨f, e, w⟩ := h x s hx
  ⟨f.via After.widen, (congrArg (Prog.via After.widen) e).trans (Common.via_map ..), fun k => weigh_widen (w k)⟩
theorem profile_through {out : α → α'} {store : Bodies → τ → τ} {down : D → D'} {move : D → τ → σ} (h : Keeps o o' c host)
    (h' : Keeps o o' c early) :
    (through (C := C) ν host out lost first early store down move).Profile (onBelow (onBelow o)) (onBelow (onBelow o')) c :=
  profile_staged h.widen h'.widen
variable {w : Q → ℕ} {a b k : ℕ} {Inv : σ → Prop} {φ : σ → ℕ} {φ₀ : τ → ℕ}
/-- Each stage sets aside what later steps need, and the choice and the change cost k. -/
theorem funded_staged {w' : Q' ⊕ Z → ℕ} (h0 : ∀ i j, Spent w' (first i) (a + j) fun y m => φ₀ y.2 + j ≤ m)
    (h1 : ∀ x s j n, Inv s → φ s + j + w x ≤ n → Spent w' (host x s) n fun r m => Inv r.2 ∧ φ r.2 + j ≤ m)
    (h2 : ∀ x t j n, φ₀ t + j + w x ≤ n → Spent w' (early x t) n fun r m => φ₀ r.2 + j ≤ m)
    (h3 : ∀ y t j n, φ₀ t + j + k ≤ n → Spent w' (choose y t) n fun r m => φ₀ r.2 + j ≤ m)
    (h4 : ∀ d t j n, φ₀ t + j + k ≤ n → Spent w' (move d t) n fun r m => Inv r.2 ∧ φ r.2 + j ≤ m)
    (h5 : ∀ y s, Inv s → Whole.Costs w' (last y s) b) :
    Funded (staged ν host last lost first early choose move) (rate w k) w' (Sum.elim (fun _ => True) fun s => Inv s.2)
      (Sum.elim (fun t => φ₀ t.2) fun s => φ s.2) a b := by
  refine ⟨fun i j => Spent.map ((h0 i j).mono fun _ _ u => ⟨trivial, u⟩), ?_, ?_⟩
  · rintro ((x | d) | y) (⟨_ | _, t⟩ | s) j n v l
    exacts [Spent.map ((h2 x t j n l).mono fun _ _ u => ⟨trivial, u⟩), Spent.map ((h2 x t j n l).mono fun _ _ u => ⟨trivial, u⟩),
      Spent.map (h1 x s.2 j n v l), ⟨trivial, (Nat.le_add_right ..).trans l⟩, Spent.map (h4 d t j n l), ⟨v, (Nat.le_add_right ..).trans l⟩,
      Spent.map ((h3 y t j n l).mono fun _ _ u => ⟨trivial, u⟩), ⟨trivial, (Nat.le_add_right ..).trans l⟩, ⟨v, (Nat.le_add_right ..).trans l⟩]
  · rintro y (_ | ⟨_ | _, s⟩) v
    exacts [trivial, trivial, h5 y s v]
theorem funded_through {w' : Q' → ℕ} {e g : ℕ} {out : α → α'} {store : Bodies → τ → τ} {down : D → D'} {move : D → τ → σ} (l : g ≤ k)
    (h0 : ∀ i j, Spent (sided w' e) (first i) (a + j) fun y m => φ₀ y.2 + j ≤ m)
    (h1 : ∀ x s j n, φ s + j + w x ≤ n → Spent (sided w' e) (host x s) n fun r m => φ r.2 + j ≤ m)
    (h2 : ∀ x t j n, φ₀ t + j + w x ≤ n → Spent (sided w' e) (early x t) n fun r m => φ₀ r.2 + j ≤ m)
    (h3 : ∀ y t, φ₀ (store y t) ≤ φ₀ t) (h4 : ∀ d t, φ (move d t) ≤ φ₀ t) :
    ∃ Inv ψ, Funded (through (C := C) ν host out lost first early store down move) (rate w k) (sided (rate w' g) e) Inv ψ a 0 :=
  ⟨_, _, funded_staged (Inv := fun _ => True) (φ := φ) (φ₀ := φ₀) (fun i j => spent_wider (h0 i j))
    (fun x s j n _ u => spent_wider ((h1 x s j n u).mono fun _ _ v => ⟨trivial, v⟩)) (fun x t j n u => spent_wider (h2 x t j n u))
    (fun y t j n u => ⟨show g ≤ n by omega, fun r => show φ₀ (store _ t) + j ≤ n - g by have := h3 (Option.getD r 0) t; omega⟩)
    (fun d t j n u => ⟨show g ≤ n by omega, fun _ => ⟨trivial, show φ (move d t) + j ≤ n - g by have := h4 d t; omega⟩⟩)
    fun _ _ _ => trivial⟩
end
/-- A layer whose state moves at the change, by draws alone. -/
theorem funded_late {L : Layer I R α I' R' α'} {w : Q → ℕ} {w' : Q' ⊕ L.Z → ℕ} {Inv : L.σ → Prop} {a b g : ℕ} {no lost}
    {move : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (Bool × L.σ)} (h : Funded L w w' Inv (fun _ => 0) a b)
    (moved : ∀ d s n, Inv s → Spent w' (move d s) n fun r m => Inv r.2 ∧ n ≤ m) :
    Funded (Tamper.late L o no lost move) (Sum.elim w fun _ => g) w' (fun s => Inv s.2) (fun _ => 0) a b := by
  refine ⟨fun i j => Spent.map (h.first i j), fun x s j n v l => ?_, fun y s v => ?_⟩
  · have stay : 0 + j ≤ n := (Nat.le_add_right ..).trans l
    rcases x with x | d <;> simp only [Tamper.late] <;> split_ifs
    exacts [Spent.map (h.host x s.2 j n v l), ⟨v, stay⟩, ⟨v, stay⟩, Spent.map ((moved d s.2 n v).mono fun _ _ u => ⟨u.1, stay.trans u.2⟩)]
  · obtain ⟨_ | p, s⟩ := s
    exacts [trivial, Whole.costs_map (h.last y s v)]
end Graupel.Adaptive.After.Steady.Count
