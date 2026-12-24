import Stateless.Steps.Proof.Adder.Order
/-! # Rules for the builder of a circuit

The builder only appends wires and openings. So what it makes at any step stands in the final circuit `C`, and the values of a run
on `C` meet its equations. `Spec P m Q` says that under `P` the result of `m` has the property `Q`, once the state after `m` is a
prefix of `C` and each dealt product of masks has the value of that product. -/
namespace Stateless.Steps.Output
open Nunatak.Adder (Bit bit)

/-- The result and the state after a step of the builder. -/
def go {α : Type} (m : StateM Build α) (s : Build) : α × Build := m s
/-- One state is a prefix of another. -/
def Le (s s' : Build) : Prop := s.gates <+: s'.gates ∧ s.opens <+: s'.opens
/-- The state is a prefix of the circuit. -/
def Fits (C : Circuit) (s : Build) : Prop := s.gates <+: C.gates ∧ s.opens <+: C.opens
/-- Each dealt product of masks has the value of that product. -/
def Good (v : ℕ → Bit) (s : Build) : Prop := ∀ p ∈ s.prods, v p.2 = (p.1.map v).prod

theorem Le.refl (s : Build) : Le s s := ⟨List.prefix_rfl, List.prefix_rfl⟩
theorem Le.trans {a b c : Build} (h : Le a b) (h' : Le b c) : Le a c := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem Le.fits {C : Circuit} {a b : Build} (h : Le a b) (h' : Fits C b) : Fits C a := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

variable (C : Circuit) (v : ℕ → Bit) {α β ι : Type}
/-- The rule with a property of the result and of the last state. -/
def Ends (P : Prop) (m : StateM Build α) (Q : α → Build → Prop) : Prop :=
  ∀ s, Le s (go m s).2 ∧ (P → Fits C (go m s).2 → Good v s → Good v (go m s).2 ∧ Q (go m s).1 (go m s).2)
/-- The rule with a property of the result. -/
abbrev Spec (P : Prop) (m : StateM Build α) (Q : α → Prop) : Prop := Ends C v P m fun a _ => Q a

variable {C v} {P P' : Prop}
theorem go_pure (a : α) (s : Build) : go (pure a : StateM Build α) s = (a, s) := rfl
theorem go_bind (m : StateM Build α) (f : α → StateM Build β) (s : Build) :
    go (m >>= f) s = go (f (go m s).1) (go m s).2 := rfl

theorem Spec.pure {a : α} {Q : α → Prop} (h : P → Q a) : Spec C v P (pure a) Q :=
  fun s => ⟨Le.refl s, fun hP _ hg => ⟨hg, h hP⟩⟩

theorem Ends.bind {m : StateM Build α} {f : α → StateM Build β} {Q : α → Prop} {R : β → Build → Prop}
    (hm : Spec C v P m Q) (hf : ∀ a, Ends C v (P ∧ Q a) (f a) R) : Ends C v P (m >>= f) R := fun s => by
  rw [go_bind]
  have h2 := hf (go m s).1 (go m s).2
  refine ⟨(hm s).1.trans h2.1, fun hP hF hg => ?_⟩
  have h1 := (hm s).2 hP (h2.1.fits hF) hg
  exact h2.2 ⟨hP, h1.2⟩ hF h1.1

theorem Ends.mono {m : StateM Build α} {Q Q' : α → Build → Prop} (h : Ends C v P' m Q') (hP : P → P')
    (hQ : ∀ a s, P → Q' a s → Q a s) : Ends C v P m Q := fun s =>
  ⟨(h s).1, fun p hF hg => ⟨((h s).2 (hP p) hF hg).1, hQ _ _ p ((h s).2 (hP p) hF hg).2⟩⟩

theorem Spec.mono {m : StateM Build α} {Q Q' : α → Prop} (h : Spec C v P' m Q') (hP : P → P')
    (hQ : ∀ a, P → Q' a → Q a) : Spec C v P m Q := Ends.mono h hP fun a _ => hQ a

theorem Spec.map {m : StateM Build α} {f : α → β} {Q : α → Prop} {R : β → Prop} (h : Spec C v P m Q)
    (hR : ∀ a, P → Q a → R (f a)) : Spec C v P (f <$> m) R := by
  rw [← bind_pure_comp]
  exact Ends.bind h fun a => Spec.pure fun p => hR a p.1 p.2

theorem Spec.foldlM {f : β → ι → StateM Build β} (I : List ι → β → Prop) (l : List ι) (b : β)
    (h : ∀ pre x b, pre ++ [x] <+: l → Spec C v (P ∧ I pre b) (f b x) (I (pre ++ [x]))) (h0 : P → I [] b) :
    Spec C v P (l.foldlM f b) (I l) := by
  suffices H : ∀ (rest pre : List ι) (b : β), pre ++ rest = l → Spec C v (P ∧ I pre b) (rest.foldlM f b) (I l) from
    (H l [] b rfl).mono (fun p => ⟨p, h0 p⟩) fun _ _ q => q
  intro rest
  induction rest with
  | nil => intro pre b e; rw [List.append_nil] at e; subst e; exact Spec.pure fun p => p.2
  | cons x rest ih =>
    intro pre b e
    rw [List.foldlM_cons]
    refine Ends.bind (h pre x b ⟨rest, by simpa using e⟩) fun b' => ?_
    exact (ih (pre ++ [x]) b' (by simpa using e)).mono (fun p => ⟨p.1.1, p.2⟩) fun _ _ q => q

theorem Spec.foldRange {f : β → ℕ → StateM Build β} (I : ℕ → β → Prop) (a n : ℕ) (b : β) (han : a ≤ n)
    (h : ∀ i b, a ≤ i → i < n → Spec C v (P ∧ I i b) (f b i) (I (i + 1))) (h0 : P → I a b) :
    Spec C v P (((List.range n).drop a).foldlM f b) (I n) := by
  have hl : ((List.range n).drop a).length = n - a := by simp
  refine (Spec.foldlM (fun pre => I (a + pre.length)) _ b (fun pre x b hp => ?_) h0).mono id fun b _ q => ?_
  · obtain ⟨rest, e⟩ := hp
    have hx : x = a + pre.length := by
      have h1 := congrArg (·[pre.length]?) e
      have h2 := congrArg List.length e
      simp only [List.length_append, List.length_singleton, hl] at h2
      simp only [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self, List.singleton_append,
        List.getElem?_cons_zero, List.getElem?_drop] at h1
      rw [List.getElem?_range (by omega)] at h1
      exact Option.some.inj h1
    have h2 := congrArg List.length e
    simp only [List.length_append, List.length_singleton, hl] at h2
    subst hx
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc]
    exact h _ b (by omega) (by omega)
  · rwa [hl, Nat.add_sub_cancel' han] at q

theorem Spec.mapM {f : ι → StateM Build β} (Q : ι → β → Prop) (l : List ι) (h : ∀ x ∈ l, Spec C v P (f x) (Q x)) :
    Spec C v P (l.mapM f) (List.Forall₂ Q l) := by
  induction l with
  | nil => exact Spec.pure fun _ => .nil
  | cons x l ih =>
    rw [List.mapM_cons]
    refine Ends.bind (h x (by simp)) fun b => Ends.bind ((ih fun y hy => h y (by simp [hy])).mono (·.1) fun _ _ q => q)
      fun bs => Spec.pure fun p => .cons p.1.2 p.2

theorem prefix_last {γ : Type} {l L : List γ} {x : γ} (h : l ++ [x] <+: L) : L[l.length]? = some x := by
  obtain ⟨t, rfl⟩ := h; simp

theorem Spec.wire (n : ℕ) (g : Gate) : Spec C v P (wire n g) fun x => C.gates[x]? = some (n, g) := fun _ =>
  ⟨⟨List.prefix_append _ _, List.prefix_rfl⟩, fun _ hF hg => ⟨hg, prefix_last hF.1⟩⟩

theorem go_openUp (n : ℕ) (L : Lin) (s : Build) : go (openUp n L) s = ((s.opens.length, s.gates.length),
    { s with gates := s.gates ++ [(n, .mask)], opens := s.opens ++ [⟨n, L, s.gates.length⟩] }) := rfl

theorem Spec.openUp (n : ℕ) (L : Lin) : Spec C v P (openUp n L) fun p => C.opens[p.1]? = some ⟨n, L, p.2⟩ := fun _ =>
  ⟨⟨List.prefix_append _ _, List.prefix_append _ _⟩, fun _ hF hg => ⟨hg, prefix_last hF.2⟩⟩

theorem Spec.get : Spec C v P (get : StateM Build Build) (Good v) := fun s => ⟨Le.refl s, fun _ _ hg => ⟨hg, hg⟩⟩

theorem Spec.note {key : List ℕ} {x : ℕ} (h : P → v x = (key.map v).prod) :
    Spec C v P (modify fun s : Build => { s with prods := (key, x) :: s.prods }) fun _ => True := fun s =>
  ⟨Le.refl s, fun p _ hg => ⟨List.forall_mem_cons.2 ⟨h p, hg⟩, trivial⟩⟩

/-- The openings that a list of steps adds, each with a mask. -/
theorem go_opens (n : ℕ) (f : ι → Lin) (l : List ι) (s : Build) : ∃ ms : List ℕ, ms.length = l.length ∧
    (go (l.mapM fun i => Steps.openUp n (f i)) s).2.opens = s.opens ++ (l.zip ms).map fun p => ⟨n, f p.1, p.2⟩ := by
  induction l generalizing s with
  | nil => exact ⟨[], rfl, by simp [go_pure]⟩
  | cons x l ih =>
    obtain ⟨ms, h1, h2⟩ := ih (go (Steps.openUp n (f x)) s).2
    refine ⟨s.gates.length :: ms, by simp [h1], ?_⟩
    rw [List.mapM_cons, go_bind, go_bind, go_pure, h2, go_openUp]
    simp

theorem forall₂_getD {γ δ : Type} {R : γ → δ → Prop} {l : List γ} {l' : List δ} (h : List.Forall₂ R l l') {c : ℕ}
    (hc : c < l'.length) (d : γ) (d' : δ) : R (l.getD c d) (l'.getD c d') := by
  induction h generalizing c with
  | nil => simp at hc
  | cons hab _ ih => cases c with
    | zero => exact hab
    | succ c => exact ih (by simpa using hc)
end Stateless.Steps.Output
