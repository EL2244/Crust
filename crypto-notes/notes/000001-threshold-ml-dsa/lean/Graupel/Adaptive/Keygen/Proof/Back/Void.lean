import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Plan
/-! # The way back: no stack of layers accepts the signature with an empty commitment hash -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer)
open Common.Hop (leaves_bind leaves_true leaves_map)
variable {I Q α I' Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- No output, or the signature that no key accepts. -/
def Blank (o : Sign.Output) : Prop := o = none ∨ ∃ m, o = some (m, ⟨[], 0, fun _ => false⟩)
/-- The verdict on such an output is 0. -/
def Void (G : Floor R Sign.Output) : Prop := ∀ o u, (o = none ∨ ∃ m, o = some (m, ⟨[], 0, fun _ => false⟩)) → G.fin o u = 0
theorem bear_zero {G : Floor R' Sign.Output} (v : Void G) (L : Layer I R α I' R' Sign.Output) {a} {s : (G.bear L).σ}
    (l : Leaves Blank (L.last a s.1)) : (G.bear L).fin a s = 0 :=
  le_antisymm (mean_le _ fun w m => (v _ _ (lawWith_leaves l _ w m)).le) zero_le
theorem Void.bear {G : Floor R' Sign.Output} (v : Void G) (L : Layer I R Sign.Output I' R' Sign.Output)
    (l : ∀ o s, Blank o → Leaves Blank (L.last o s)) : Void (G.bear L) := fun o s e => bear_zero v L (l o s.1 e)
theorem lazy_false (ν : (z : Z) → PMF (V z)) {p : Prog Z V Bool} (l : Leaves (· = false) p) (t) : lazy ν p t true = 0 := by
  rw [lazy_eq_lawWith, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨r, m, e⟩
  exact nomatch e.symm.trans (lawWith_leaves l _ r m)
theorem forges_blank {β γ ρ σ : Type} (c : Sign.Code R V β γ ρ σ) (pk) {o} (e : Blank o) (s) : Leaves (· = false) (c.forges pk o s) := by
  obtain rfl | ⟨m, rfl⟩ := e
  · rfl
  refine leaves_bind (P := Not) (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun y _ u => ?_)
    fun _ n => leaves_bind (leaves_true _) fun _ _ => decide_eq_false fun u => n u.1
  have := congrArg List.length u.2
  rw [take, List.length_take, List.length_ofFn] at this
  exact absurd (show 0 = min 48 256 from this) (by decide)
/-- A layer that takes a change passes such an output on. -/
theorem late_blank {D : Type} (L : Layer I R Sign.Output I' R' Sign.Output) (o no move) (l : ∀ a s, Blank a → Leaves Blank (L.last a s))
    (a s) (e : Blank a) : Leaves Blank ((Tamper.late (D := D) L o no none move).last a s) := by
  obtain ⟨_ | b, s⟩ := s
  · exact .inl rfl
  · exact Shown.leaves_under (l a s e) fun y u => by cases b; exacts [.inl rfl, u]
theorem staged_blank {C D σ τ : Type} {ν : (z : Z) → PMF (V z)} {host} {last : α → σ → Prog (Q' ⊕ Z) (Two R' V) Sign.Output} {first early choose move}
    {a} (l : ∀ s, Leaves Blank (last a s)) (s) :
    Leaves Blank ((After.staged (I := I) (I' := I') (R := R) (C := C) (D := D) (τ := τ) ν host last none first early choose move).last a s) := by
  rcases s with s | ⟨_ | _, s⟩
  exacts [.inl rfl, .inl rfl, l s]
theorem void_judge (rel : Bool) : Void (Floor.ofGame (judge rel)) := fun o u e => by
  refine lazy_false _ (Shown.leaves_through _ ?_) _
  obtain ⟨⟨_ | b, s⟩, t⟩ := u
  · rfl
  · exact Shown.leaves_under (Shown.leaves_through _ (forges_blank _ _ e _)) fun y u => by cases b; exacts [rfl, u]
theorem void_base (rel : Bool) : Void (((Floor.ofGame (judge rel)).bear (After.toStatic exactly)).bear (After.toInner exactly)) :=
  ((void_judge rel).bear _ (late_blank _ _ _ _ fun _ _ e => by exact e)).bear _ (late_blank _ _ _ _ fun _ _ e => by exact e)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ}
theorem stack_spoilt {x} {G : Floor (After.Signing After.ideal) Sign.Output} (v : Void G) (f : Forgery types) (u) :
    (stack F T N x G).fin { f with sig := ⟨[], 0, fun _ => false⟩ } u = 0 := by
  refine bear_zero ((v.bear (toSign E T x) fun _ s e => staged_blank (fun _ => by exact e) s).bear (After.imitate After.ideal F T N)
    fun _ s e => staged_blank (fun _ => by exact e) s) _ (staged_blank (fun _ => ?_) _)
  show Blank (if _ then _ else _)
  split_ifs
  exacts [.inr ⟨_, rfl⟩, .inl rfl]
end Graupel.Adaptive.Keygen.Back
