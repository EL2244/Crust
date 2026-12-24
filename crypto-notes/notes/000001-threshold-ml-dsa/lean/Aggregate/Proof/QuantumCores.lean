import Aggregate.Statement.QuantumTables
import Aggregate.Proof.QuantumBuilt
import Aggregate.Proof.QuantumSteps
import Aggregate.Proof.Lazy
import Quantum.Main
import Quantum.Proof.BuiltSame
import Quantum.Proof.Side
import Quantum.Lift.Proof.Layers
import Quantum.Lift.Proof.Prf
/-! # Readers with fixed tables, and the machines as quantum programs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common Function _root_.Quantum Form Matrix
open _root_.Quantum.Extract (DB empty Thin Ends onOwn measuring)
open Aggregate.Lazy.Proof (via_ret via_draw via_each)

/-! ## A layer of known values is one operation -/
section Adding
variable {S : Regs} {Q α : Type} {A : Q → Type} (l : Finset (Fin S.K)) (v : S.X → S.V)
theorem adding_mulVec (ψ : S.Basis → ℂ) : adding l v *ᵥ ψ = shift l v ψ := by
  funext z
  simp only [mulVec, dotProduct, adding, shift, Pi.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp
theorem adding_keeps : (adding l v)ᴴ * adding l v = 1 := by
  let e : S.Basis → S.Basis := fun z => (z.1, fun i => if i ∈ l then z.2.1 i - v (z.1 i) else z.2.1 i, z.2.2)
  have he : Bijective e := Finite.injective_iff_bijective.1 fun ⟨x, y, w⟩ ⟨x', y', w'⟩ h => by
    obtain ⟨rfl, h2, rfl⟩ : x = x' ∧ _ ∧ w = w' := by simpa [e] using h
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    have := congrFun h2 i
    by_cases hi : i ∈ l <;> simpa [hi] using this
  ext z z'
  have : ∀ w y, adding l v w y = if e w = y then 1 else 0 := fun w y => by simp only [adding, shift, Pi.single_apply]; rfl
  simp only [mul_apply, conjTranspose_apply, this]
  refine ((Equiv.ofBijective e he).sum_comp fun y => star (if y = z then (1 : ℂ) else 0) * if y = z' then 1 else 0).trans ?_
  by_cases h : z = z' <;> simp [h, one_apply, Finset.sum_ite_eq, eq_comm]
theorem every_ret : every (S := S) (Q := Q) (R := A) (fun x => .ret (v x)) = .ret v := by
  have (n : ℕ) (c : Fin n → S.V) : (each n fun i => (.ret (c i) : Prog Q A S.V)) = .ret c := by
    induction n with
    | zero => exact congrArg Prog.ret (Subsingleton.elim _ _)
    | succ n ih =>
      simp only [each, bind_eq, pure_eq, ih, ret_bind]
      exact congrArg Prog.ret (Fin.cons_self_tail c)
  simp only [every, this, map_eq, ret_bind, Equiv.symm_apply_apply]
theorem same_one (M : Matrix S.Basis S.Basis ℂ) (k : Tree S Q A α) (ψ) :
    Same ((Tree.act 0 (fun _ => M) fun _ => k).shadow ψ) (k.shadow (M *ᵥ ψ)) := Same.drop _ fun _ _ => .refl _
end Adding

section Programs
variable {C V W : Type} [Fintype C] [LinearOrder C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ} {Q Z α β γ : Type}
  {A : Q → Type} {E : Z → Type} (X : (z : Z) → E z)
/-- Reads are answered from the tables, and other calls pass on. -/
def fix : (c : (Q ⊕ Z) ⊕ C) → Prog (Q ⊕ C) (Two A fun _ => V) (Two (Two A E) (fun _ => V) c)
  | .inl (.inl c) => call (Sum.inl c) | .inl (.inr z) => pure (X z) | .inr x => call (Sum.inr x)
theorem routine {f : Prog ((Q ⊕ Z) ⊕ C) (Two (Two A E) fun _ => V) V} {j} (h : Law.Plain Sum.isRight (others f) j)
    (h0 : f.Calls (·.isRight) 0) : f.via (fix X) = .ret (valueAt X f) ∧ fixSide X (others f) = .ret (valueAt X f) := by
  induction f generalizing j with
  | ret a => exact ⟨rfl, rfl⟩
  | draw p k ih => exact h.elim
  | ask x k ih =>
    rcases x with (x | z) | c
    · exact absurd h.1 (by simp)
    · exact ih (X z) (h.2.2 _) (h0.2 _)
    · exact absurd h0.1 (by simp)
variable {p : Program C V W K (Q ⊕ Z) (Two A E) α} {q d n t e j : ℕ}

theorem counts_given {ok} (hp : Spends ok p q d n t e) : Counts (given X p) q d n := by
  have plain (p : Program C V W K (Q ⊕ Z) (Two A E) α) : Plain (given X p) := by
    induction p with
    | ret a => trivial
    | draw μ k ih => exact ih
    | ask x k ih => rcases x with (x | z) | c; exacts [ih, ih _, ih]
    | act m op k ih => exact ih
    | layer l f k ih => rw [given]; split_ifs; exacts [⟨fun _ => rfl, ih⟩, fun _ => ih]
  refine ⟨plain p, ?_⟩
  induction p generalizing q d n t e with
  | ret a => trivial
  | draw μ k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih =>
    rcases x with (x | z) | c
    exacts [⟨hp.1, fun r => ih r (hp.2 r)⟩, ih _ (hp.2 _), ⟨hp.1, fun r => ih r (hp.2 r)⟩]
  | act m op k ih => exact ⟨hp.1.trans (Extract.one_eq _ _), fun i => ih i (hp.2 i)⟩
  | layer l f k ih =>
    rw [given]; rw [Spends] at hp
    split_ifs at hp ⊢
    · exact ⟨fun _ => trivial, hp.1, hp.2.1, ih hp.2.2⟩
    · exact ⟨(Fin.sum_univ_one _).trans (adding_keeps _ _), fun _ => ih hp.2.2.2⟩

theorem shadow_given (hp : Spends (Law.Plain Sum.isRight · j) p q d n t e) (ψ) :
    Same ((given X p).shadow ψ) ((p.shadow ψ).via (fix X)) := by
  induction p generalizing q d n t e ψ with
  | ret a => exact .refl _
  | draw μ k ih => exact .draw _ fun b hb => ih b (hp b hb) ψ
  | ask x k ih =>
    rcases x with (x | z) | c
    exacts [.ask _ fun r => ih r (hp.2 r) ψ, ih _ (hp.2 _) ψ, .ask _ fun r => ih r (hp.2 r) ψ]
  | act m op k ih => exact .draw _ fun i _ => ih i (hp.2 i) _
  | layer l f k ih =>
    rw [given]; rw [Spends] at hp
    split_ifs at hp ⊢ with hf
    · subst hf
      have (n : ℕ) (c : Fin n → C) : (each n fun i => query (c i)).via (fix (A := A) (V := V) X) = each n fun i => query (c i) := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [each, bind_eq, pure_eq, via_bind, ih, via_ret]; rfl
      simp only [Tree.shadow, every, bind_eq, map_eq, via_bind, this, via_ret]
      exact (Same.refl _).bind fun v => ih hp.2.2 _
    · refine (same_one _ _ _).trans ?_
      simp only [Tree.shadow, every, bind_eq, map_eq, via_bind, via_ret, adding_mulVec,
        via_each _ _ _ fun i => (routine X (hp.1 _).1 (hp.1 _).2).1, ret_bind, Equiv.symm_apply_apply]
      exact ih hp.2.2.2 _

theorem hashed_given (g : C → V) (out : α → β) (hp : Spends (Law.Plain Sum.isRight · j) p q d n t e) (ψ) :
    Same (((hashed g out p).fixSide X).shadow ψ) ((hashed g out (given X p)).shadow ψ) := by
  induction p generalizing q d n t e ψ with
  | ret a => exact .refl _
  | draw μ k ih => exact .draw _ fun b hb => ih b (hp b hb) ψ
  | ask x k ih =>
    rcases x with (x | z) | c
    exacts [.ask _ fun r => ih r (hp.2 r) ψ, ih _ (hp.2 _) ψ, ih _ (hp.2 _) ψ]
  | act m op k ih => exact .draw _ fun i _ => ih i (hp.2 i) _
  | layer l f k ih =>
    rw [given, hashed]; rw [Spends] at hp
    split_ifs at hp ⊢ with hf
    · rw [hashed, if_pos rfl]
      exact .draw _ fun i _ => ih hp.2.2 _
    · refine .trans ?_ (same_one _ _ _).symm
      simp only [Tree.fixSide, Tree.shadow, fun x => (routine X (hp.1 x).1 (hp.1 x).2).2, every_ret, bind_eq, ret_bind,
        adding_mulVec]
      exact ih hp.2.2.2 _

theorem named_given (out : α → (C → Option V) → DB C V → β)
    (hp : Spends (Law.Plain Sum.isRight · j) p q d n t e) (R L φ) :
    Same (((named out p R L).fixSide X).shadow φ) ((named out (given X p) R L).shadow φ) := by
  induction p generalizing q d n t e R L φ with
  | ret a => exact .refl _
  | draw μ k ih => exact .draw _ fun b hb => ih b (hp b hb) _ _ _
  | ask x k ih =>
    rcases x with (x | z) | c
    exacts [.ask _ fun r => ih r (hp.2 r) _ _ _, ih _ (hp.2 _) _ _ _, .draw _ fun i _ => ih _ (hp.2 _) _ _ _]
  | act m op k ih => exact .draw _ fun i _ => ih i (hp.2 i) _ _ _
  | layer l f k ih =>
    rw [given, named]; rw [Spends] at hp
    split_ifs at hp ⊢ with hf
    · rw [named, if_pos rfl]
      exact .draw _ fun i _ => ih hp.2.2 _ _ _
    · refine .trans ?_ (same_one _ _ _).symm
      have e (v : C → V) : onOwn (adding (S := regs C V W K) l v) *ᵥ φ = shift (S := dbRegs C V W K) l v φ :=
        funext fun z => by rw [Extract.onOwn_vec, adding_mulVec]; rfl
      simp only [Tree.fixSide, Tree.shadow, fun x => (routine X (hp.1 x).1 (hp.1 x).2).2, every_ret, bind_eq, ret_bind, e]
      exact ih hp.2.2.2 _ _ _

/-- On plain layers, the hashed program is the program with its hash fixed. -/
theorem hashed_plain (g : C → V) (out : α → β) {p : Program C V W K Q A α} (hp : Plain p) (ψ) :
    Same ((hashed g out p).shadow ψ) (out <$> fixSide (V := fun _ : C => V) g (p.shadow ψ)) := by
  induction p generalizing ψ with
  | ret a => exact .refl _
  | draw μ k ih => exact .draw _ fun b _ => ih b (hp b) ψ
  | ask x k ih => rcases x with x | c; exacts [.ask _ fun r => ih r (hp r) ψ, ih _ (hp _) ψ]
  | act m op k ih => exact .draw _ fun i _ => ih i (hp i) _
  | layer l f k ih =>
    obtain rfl : f = query := funext hp.1
    rw [hashed, if_pos rfl]
    refine (same_one _ _ _).trans ?_
    have : ∀ x, fixSide (V := fun _ : C => V) g (query (Q := Q) (A := A) x) = .ret (g x) := fun _ => rfl
    have e := (fixSide_every (S := regs C V W K) (V := fun _ : C => V) g (query (Q := Q) (A := A))).trans
      ((congrArg every (funext this)).trans (every_ret (S := regs C V W K) g))
    simp only [Tree.shadow, bind_eq, fixSide_bind, e, ret_bind, adding_mulVec]
    exact ih hp.2 _

/-! ## Classical code after the program -/
theorem given_after (r : Prog ((Q ⊕ Z) ⊕ C) (Two (Two A E) fun _ => V) β) (k : β → Program C V W K (Q ⊕ Z) (Two A E) α) :
    given X (after r k) = after (r.via (fix X)) fun b => given X (k b) := by
  induction r with
  | ret b => rfl
  | draw μ f ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask x f ih =>
    rcases x with (x | z) | c
    exacts [congrArg (Tree.ask _) (funext ih), ih _, congrArg (Tree.ask _) (funext ih)]
theorem given_closing (fin : α → Prog ((Q ⊕ Z) ⊕ C) (Two (Two A E) fun _ => V) β) (p : Program C V W K (Q ⊕ Z) (Two A E) α) :
    given X (closing fin p) = closing (fun a => (fin a).via (fix X)) (given X p) := by
  induction p with
  | ret a => exact given_after X _ _
  | draw μ k ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask x k ih =>
    rcases x with (x | z) | c
    exacts [congrArg (Tree.ask _) (funext ih), ih _, congrArg (Tree.ask _) (funext ih)]
  | act m op k ih => exact congrArg (Tree.act m op) (funext ih)
  | layer l f k ih => simp only [closing, given]; split_ifs <;> simp only [closing, ih]
/-- The tree with its results read by φ. -/
def relabel {S : Regs} (φ : α → β) : Tree S Q A α → Tree S Q A β
  | .ret a => .ret (φ a)
  | .draw μ k => .draw μ fun b => relabel φ (k b)
  | .ask x k => .ask x fun r => relabel φ (k r)
  | .act m op k => .act m op fun i => relabel φ (k i)
  | .layer l f k => .layer l f (relabel φ k)
theorem closing_eq (fin : α → Prog C (fun _ => V) β) (φ : α × β → γ) (p : Program C V W K Q A α) :
    closing (fun a => ((fin a).via query).bind fun b => .ret (φ (a, b))) p = relabel φ (andThen fin p) := by
  induction p with
  | ret a =>
    simp only [closing, andThen]
    generalize (fin a).via (query (Q := Q) (A := A)) = r
    induction r with
    | ret b => rfl
    | draw μ f ih => exact congrArg (Tree.draw μ) (funext ih)
    | ask x f ih => exact congrArg (Tree.ask x) (funext ih)
  | draw μ k ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Tree.ask x) (funext ih)
  | act m op k ih => exact congrArg (Tree.act m op) (funext ih)
  | layer l f k ih => exact congrArg (Tree.layer l f) ih
theorem named_relabel {δ : Type} (out : β → (C → Option V) → DB C V → δ) (φ : α → β) (p : Program C V W K Q A α) (R L) :
    named out (relabel φ p) R L = named (fun a => out (φ a)) p R L := by
  induction p generalizing R L with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Tree.draw μ) (funext fun b => ih b R L)
  | ask x k ih => rcases x with x | c <;> simp only [relabel, named, ih]
  | act m op k ih => simp only [relabel, named, ih]
  | layer l f k ih => simp only [relabel, named, ih]
theorem hashed_relabel {δ : Type} (g : C → V) (out : β → δ) (φ : α → β) (p : Program C V W K Q A α) :
    hashed g out (relabel φ p) = hashed g (fun a => out (φ a)) p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Tree.draw μ) (funext ih)
  | ask x k ih => rcases x with x | c <;> simp only [relabel, hashed, ih]
  | act m op k ih => simp only [relabel, hashed, ih]
  | layer l f k ih => simp only [relabel, hashed, ih]

variable {ok : Prog Q A V → Prop} {p : Program C V W K Q A α}
theorem spends_mono (hp : Spends ok p q d n t e) {n'} (h : n ≤ n') : Spends ok p q d n' t e := by
  induction p generalizing q d n t e n' with
  | ret a => trivial
  | draw μ k ih => exact fun b hb => ih b (hp b hb) h
  | ask x k ih => exact ⟨hp.1.trans h, fun r => ih r (hp.2 r) (by omega)⟩
  | act m op k ih => exact ⟨hp.1, fun i => ih i (hp.2 i) h⟩
  | layer l f k ih =>
    rw [Spends] at hp ⊢
    split_ifs at hp ⊢
    exacts [⟨hp.1, hp.2.1, ih hp.2.2 h⟩, ⟨hp.1, hp.2.1, hp.2.2.1, ih hp.2.2.2 h⟩]
theorem spends_closing {fin : α → Prog (Q ⊕ C) (Two A fun _ => V) β} {c} (hf : ∀ a, (fin a).Calls (·.isRight) c)
    (hp : Spends ok p q d n t e) : Spends ok (closing fin p) q d (n + c) t e := by
  induction p generalizing q d n t e with
  | ret a =>
    have (r : Prog (Q ⊕ C) (Two A fun _ => V) β) (c) (h : r.Calls (·.isRight) c) :
        Spends ok (after r .ret : Program C V W K Q A β) q d c t e := by
      induction r generalizing c with
      | ret b => trivial
      | draw μ f ih => exact fun b _ => ih b c (h b)
      | ask x f ih => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
    exact spends_mono (this _ _ (hf a)) (by omega)
  | draw μ k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact ⟨hp.1.trans (by omega), fun r => spends_mono (ih r (hp.2 r)) (by have := hp.1; omega)⟩
  | act m op k ih => exact ⟨hp.1, fun i => ih i (hp.2 i)⟩
  | layer l f k ih =>
    rw [closing]; rw [Spends] at hp ⊢
    split_ifs at hp ⊢
    exacts [⟨hp.1, hp.2.1, ih hp.2.2⟩, ⟨hp.1, hp.2.1, hp.2.2.1, ih hp.2.2.2⟩]
theorem law_mono {R : Q → Type} {o : Q → Bool} {r : Prog Q R α} {a b : ℕ} (h : Law.Calls o r a) (hab : a ≤ b) :
    Law.Calls o r b := by
  induction r generalizing a b with
  | ret _ => trivial
  | draw μ k ih => exact fun x hx => ih x (h x hx) hab
  | ask x k ih => exact ⟨h.1.trans hab, fun y => ih y (h.2 y) (by omega)⟩
theorem calls_closing {o : Q ⊕ C → Bool} {P : α → Prop} {fin : α → Prog (Q ⊕ C) (Two A fun _ => V) β} {m L}
    (hf : ∀ a, P a → Law.Calls o (fin a) L) (hp : Law.Calls o p.skel m) (hP : Ends P p) :
    Law.Calls o (closing fin p).skel (m + L) := by
  induction p generalizing m with
  | ret a =>
    rw [closing, skel_after]
    exact (bind_ret (fin a)).symm ▸ law_mono (hf a hP) (by omega)
  | draw μ k ih => exact fun b hb => ih b (hp b hb) (hP b hb)
  | ask x k ih => exact ⟨hp.1.trans (by omega), fun r => law_mono (ih r (hp.2 r) (hP r)) (by have := hp.1; omega)⟩
  | act m op k ih => exact fun i hi => ih i (hp i hi) (hP i)
  | layer l f k ih => exact ih hp hP
theorem ends_closing {P : α → Prop} {P' : β → Prop} {fin : α → Prog (Q ⊕ C) (Two A fun _ => V) β}
    (hf : ∀ a, P a → Leaves P' (fin a)) (hP : Ends P p) : Ends P' (closing fin p) := by
  induction p with
  | ret a =>
    have (r : Prog (Q ⊕ C) (Two A fun _ => V) β) (h : Leaves P' r) : Ends P' (after r .ret : Program C V W K Q A β) := by
      induction r with
      | ret b => exact h
      | draw μ f ih => exact fun b _ => ih b (h b)
      | ask x f ih => exact fun r => ih r (h r)
    exact this _ (hf a hP)
  | draw μ k ih => exact fun b hb => ih b (hP b hb)
  | ask x k ih => exact fun r => ih r (hP r)
  | act m op k ih => exact fun i => ih i (hP i)
  | layer l f k ih => exact ih hP
theorem ends_named {P : α → Prop} {P' : β → Prop} {out : α → (C → Option V) → DB C V → β}
    (h : ∀ a R M, P a → P' (out a R M)) (hP : Ends P p) (R L) : Ends P' (named out p R L) := by
  induction p generalizing R L with
  | ret a => exact fun _ => h _ _ _ hP
  | draw μ k ih => exact fun b hb => ih b (hP b hb) R L
  | ask x k ih => rcases x with x | c; exacts [fun r => ih r (hP r) R L, fun _ => ih _ (hP _) _ _]
  | act m op k ih => exact fun i => ih i (hP i) R L
  | layer l f k ih => rw [named]; split_ifs; exacts [fun _ => ih hP R L, ih hP R L]
theorem ends_stepped {P : α → Prop} {P' : β → Prop} {out : α → (C → Option V) → DB C V → β}
    (h : ∀ a R M, P a → P' (out a R M)) (hP : Ends P p) (R L) : Ends P' (Steps.stepped out p R L) := by
  induction p generalizing R L with
  | ret a => exact fun _ => h _ _ _ hP
  | draw μ k ih => exact fun b hb => ih b (hP b hb) R L
  | ask x k ih => rcases x with x | c; exacts [fun r => ih r (hP r) R L, fun _ => ih _ (hP _) _ _]
  | act m op k ih => exact fun i => ih i (hP i) R L
  | layer l f k ih =>
    rw [Steps.stepped]
    split_ifs
    · exact fun _ _ _ => ih hP R L
    · exact ih hP R L
theorem ends_hashed {P : α → Prop} {P' : β → Prop} (g : C → V) {out : α → β} (h : ∀ a, P a → P' (out a)) (hP : Ends P p) :
    Ends P' (hashed g out p) := by
  induction p with
  | ret a => exact h _ hP
  | draw μ k ih => exact fun b hb => ih b (hP b hb)
  | ask x k ih => rcases x with x | c; exacts [fun r => ih r (hP r), ih _ (hP _)]
  | act m op k ih => exact fun i => ih i (hP i)
  | layer l f k ih => rw [hashed]; split_ifs; exacts [fun _ => ih hP, ih hP]
theorem caps_hashed (g : C → V) (out : α → β) {o : Q → Bool} {m} (hp : Spends ok p q d n t e)
    (hc : Law.Calls (Sum.elim o fun _ => false) p.skel m) : (hashed g out p).Caps o ok t e m := by
  induction p generalizing q d n t e m with
  | ret a => trivial
  | draw μ k ih => exact fun b hb => ih b (hp b hb) (hc b hb)
  | ask x k ih => rcases x with x | c; exacts [⟨hc.1, fun r => ih r (hp.2 r) (hc.2 r)⟩, ih _ (hp.2 _) (hc.2 _)]
  | act m op k ih =>
    exact ⟨hp.1.trans (Extract.one_eq _ _), fun i => ih i (hp.2 i) (hc i (PMF.mem_support_uniformOfFintype i))⟩
  | layer l f k ih =>
    rw [hashed]; rw [Spends] at hp
    split_ifs at hp ⊢
    · exact ⟨(Fin.sum_univ_one _).trans (adding_keeps _ _), fun _ => ih hp.2.2 hc⟩
    · exact ⟨fun x => (hp.1 x).1, hp.2.1, hp.2.2.1, ih hp.2.2.2 hc⟩

/-! ## Reads of listed places -/
variable [∀ z, Nonempty (E z)]
/-- The tables at the listed places. -/
def only : List Z → (z : Z) → E z
  | [] => fun _ => choice inferInstance
  | z :: l => update (only l) z (X z)
theorem only_eq {l : List Z} {z : Z} (h : z ∈ l) : only X l z = X z := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    by_cases e : z = y
    · subst e; simp [only]
    · rw [only, update_of_ne e, ih ((List.mem_cons.1 h).resolve_left e)]
theorem look_fix (l : List Z) : (look (fun z => call (Sum.inl (Sum.inr z))) l).via (fix (A := A) (C := C) (V := V) X) =
    .ret (only X l) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [look, bind_eq, pure_eq, via_bind, Lazy.Proof.via_call, fix, ret_bind, ih, via_ret, only]
theorem calls_look {Q' : Type} {A' : Q' → Type} {o : Q' → Bool} {read : (z : Z) → Prog Q' A' (E z)} {c : ℕ}
    (h : ∀ z, (read z).Calls o c) (l : List Z) : (look read l).Calls o (c * l.length) := by
  induction l with
  | nil => trivial
  | cons y l ih =>
    exact calls_mono (calls_bind (h y) fun _ => calls_bind (b := 0) ih fun _ => trivial) (by simp [mul_add, add_comm])
end Programs

section Short
variable {C Y Q α : Type} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] {S : Regs} {A : Q → Type} (s : ℕ)
theorem ends_shorten {P : α → Prop} {t : Tree (Extract.regs S C Y) Q A α} (h : Ends P t) : Ends P (shorten s t) := by
  induction t with
  | ret a => exact h
  | draw μ k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
  | act m op k ih => exact fun i => Fin.cases (ih 0 (h 0)) (fun i => ih i (h i)) i
  | layer l f k ih => exact ih h
end Short

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Y : Layout F}
  [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out] {W : Type} [Fintype W]
  {K : ℕ} (B : Reader U Y W K) (b : Budget)

theorem given_claim : B.Given b := fun h =>
  ⟨⟨h.1, fun pk _ _ => counts_given _ (h.2.2 pk).1⟩, fun pk T s => (shadow_given _ (h.2.2 pk).1 _).trans
    (.of_eq (congrArg (Prog.via · _) (funext fun x => by rcases x with (_ | _) | _ <;> rfl)))⟩

theorem given_checked (hL : Y.Local) (pk T s) : given (Y.both T s) (B.checked pk) =
    relabel (fun r => (r.1, F.stmt T s r.1.1, r.2))
      (andThen (fun y => F.proof.verify (F.stmt T s y.1) y.2) (B.whole.tree pk T s)) := by
  rw [Reader.checked, given_closing, ← closing_eq]
  refine congrArg (closing · _) (funext fun y => ?_)
  have e : F.stmt (Layout.Both.table (only (Y.both T s) (Y.names y.1))) (Layout.Both.salt (only (Y.both T s) (Y.names y.1))) y.1 =
      F.stmt T s y.1 := (hL _ (Y.both T s) _ fun z hz => only_eq _ hz).1.trans
    (congrArg (F.stmt T · y.1) (Y.split.symm_apply_apply s))
  simp only [bind_eq, pure_eq, via_bind, look_fix, ret_bind, Lazy.Proof.via_via, via_ret, e]
  rfl

variable {B b}
theorem last_calls (h : B.Meets b) (o : (F.Call U ⊕ Place ⊕ Y.J) ⊕ F.proof.In → Bool) (u v : ℕ)
    (hu : ∀ z, (o (.inl (.inr z))).toNat ≤ u) (hv : ∀ x, (o (.inr x)).toNat ≤ v) (y : F.Sub × F.proof.Pf) :
    Prog.Calls (R := Two (Two Call.Answer Y.Value) fun _ => F.proof.Out) o (do
      let X : Y.Both ← look (fun z => call (Sum.inl (Sum.inr z))) (Y.names y.1)
      let x := F.stmt X.table X.salt y.1
      pure (y, x, ← (F.proof.verify x y.2).via query)) (u * (Y.names y.1).length + (v * b.c + 0)) := by
  refine calls_bind (calls_look (fun z => ?_) _) fun _ => calls_bind (Lazy.Proof.calls_via (fun x => ?_) (h.2.1 _ _))
    fun _ => trivial
  · exact ⟨hu z, fun _ => trivial⟩
  · exact ⟨by simpa using hv x, fun _ => trivial⟩
theorem checked_spends (h : B.Meets b) (pk) :
    Spends (Law.Plain Sum.isRight · 1) (B.checked pk) b.q b.d (b.n + b.c) b.t b.e :=
  spends_closing (fun y => calls_mono (last_calls h _ 0 1 (fun _ => le_rfl) (fun _ => le_rfl) y) (by simp)) (h.2.2 pk).1
theorem checked_calls (h : B.Meets b) (pk) :
    Law.Calls (Sum.elim Sum.isRight fun _ => false) (B.checked pk).skel (b.m + b.L) := by
  refine calls_closing (fun y hy => Prog.Calls.law (calls_mono (last_calls h _ 1 0 (fun _ => le_rfl) (fun _ => le_rfl) y)
    (by simpa using hy))) ?_ (h.2.2 pk).2.2
  convert (h.2.2 pk).2.1 using 2 with x
  rcases x with (_ | _) | _ <;> rfl
theorem checked_ends (h : B.Meets b) (pk) : Ends (fun r => (Y.names r.1.1).length ≤ b.L) (B.checked pk) :=
  ends_closing (fun _ hy => Lazy.Proof.leaves_bind _ fun _ => Lazy.Proof.leaves_bind _ fun _ => hy) (h.2.2 pk).2.2

theorem plain_caps {C V W Q α : Type} [Fintype C] [Fintype V] [Nonempty V] [AddCommGroup V] [Fintype W] {K : ℕ}
    {A : Q → Type} {p : Program C V W K Q A α} {q d n} (h : Counts p q d n) :
    p.Caps (fun _ => false) (Law.Plain (Sum.elim (fun _ => false) fun _ => true) · 1) q d 0 := by
  induction p generalizing q d n with
  | ret a => trivial
  | draw μ k ih => exact fun x hx => ih x ⟨h.1 x, h.2 x hx⟩
  | ask x k ih => exact ⟨le_rfl, fun r => ih r ⟨h.1 r, h.2.2 r⟩⟩
  | act m op k ih => exact ⟨h.2.1, fun i => ih i ⟨h.1 i, h.2.2 i⟩⟩
  | layer l f k ih =>
    exact ⟨fun x => h.1.1 x ▸ ⟨rfl, one_pos, fun _ => trivial⟩, h.2.2.1, h.2.2.2.1, ih ⟨h.1.2, h.2.2.2.2⟩⟩

variable (B b) in
theorem cores_claim : B.Cores b := by
  intro hL h
  have hc pk T s := ((given_claim B b h).1.2 pk T s).andThen (fin := fun y => F.proof.verify (F.stmt T s y.1) y.2)
    fun _ => h.2.1 _ _
  refine ⟨fun ext => ⟨fun pk T s => ?_, ⟨((mass_widen (within_empty _) (Nat.zero_le _)).trans (Extract.mass_empty _)).trans h.1, fun pk => caps_shorten
    (caps_of_skel (Steps.caps_stepped _ (checked_spends h pk) _ _) (Steps.calls_stepped _ (checked_calls h pk) _ _))⟩,
    fun pk => ends_shorten _ (ends_stepped (by exact fun _ _ _ u => u) (checked_ends h pk) _ _)⟩,
    fun k w₀ hk => ⟨⟨⟨h.1, fun pk κ _ => caps_hashed (V := F.proof.Out) _ _ (checked_spends h pk) (checked_calls h pk)⟩,
      fun pk κ _ => ends_hashed (V := F.proof.Out) _ (by exact fun _ u => u) (checked_ends h pk)⟩, fun pk T s => ?_⟩⟩
  · have run := Steps.runs (fun (r : (F.Sub × F.proof.Pf) × F.Stmt × Prop) R M => (r.1.1, r.2.2, ext R M r.2.1 r.1.2)) _
      B.start _ _ _ _ _ _ (checked_spends h pk)
    refine .trans ?_ (Lifting.Prf.same_fix _ (run.2.1.trans run.2.2.2.2.2.2.2))
    rw [← shadow_fixSide]
    refine .trans ?_ (named_given _ _ (checked_spends h pk) _ _ _).symm
    rw [given_checked B hL, named_relabel]
    have u := ((named_claim _ _ W K _ _ _ (fun (a : (F.Sub × F.proof.Pf) × Prop) R M =>
      (a.1.1, a.2, ext R M (F.stmt T s a.1.1) a.1.2)) _ _ _ _ _ h.1).1 (hc pk T s)).1
    exact u
  · let p := andThen (fun y => F.proof.verify (F.stmt T s y.1) y.2) (B.whole.tree pk T s)
    let out (r : (F.Sub × F.proof.Pf) × Prop) := (r.1.1, r.2, w₀)
    refine .trans (p' := .draw k.ω fun κ => out <$> fixSide (k.tab κ) (p.shadow B.start)) ?_ (.draw k.ω fun κ _ => ?_)
    · have e : (fun r => (r.1, r.2.1, w₀)) <$> B.whole.shadow.machine pk T s =
          out <$> aside (fun _ => unif F.proof.Out) (p.shadow B.start) := by
        simp only [p, out, Form.Adversary.machine, Adversary.shadow, aside, shadow_andThen, bind_eq, pure_eq, map_eq,
          serve_bind, serve_query, serve_ret, bind_assoc', ret_bind]
        rfl
      refine (Same.of_eq e).trans ?_
      exact Same.map (p' := .draw k.ω fun κ => fixSide (k.tab κ) (p.shadow B.start)) (fun σ host x =>
        independent.1 _ _ _ _ σ _ _ _ p B.start (fun _ => false) (·.isRight) 1 _ _ _ k.ω k.tab host x h.1
          (plain_caps (hc pk T s)) (fun _ => rfl) (Lifting.live_of_caps (hc pk T s).2 _) hk fun _ _ u => nomatch u) out
    · refine .trans ?_ (.of_eq (shadow_fixSide _ _ _))
      refine .trans ?_ (hashed_given _ _ _ (checked_spends h pk) _).symm
      rw [given_checked B hL, hashed_relabel]
      exact (hashed_plain _ _ (hc pk T s).1 _).symm
end Aggregate.Quantum.Tables
