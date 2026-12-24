import Sylvanite.Spec.Lemmas.Traced.SeqLogic
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.TCB.Model.Select
import Sylvanite.Spec.Traced.Pair
import Sylvanite.Gen.T.Transcript
/-! One program over two hash layers that give the same answers: the first run follows the second. -/
open Aeneas Aeneas.Std Result sylvanite_core

namespace Sylvanite.Leak
open Cost Final

/-- If `m'` returns and hashes only strings in `A`, then `m` returns a related value, and the
traces have the same events in `φ`. -/
def Tw (φ : Ev → Bool) (A : Bytes → Prop) {α α' : Type} (R : α → α' → Prop) (m : Result α) (t : Trace)
    (m' : Result α') (t' : Trace) : Prop :=
  ∀ a', m' = ok a' → (∀ b ∈ asked t', A b) → ∃ a, m = ok a ∧ R a a' ∧ t.filter φ = t'.filter φ

def HProd {α α' β β' : Type} (R : α → α' → Prop) (S : β → β' → Prop) (x : α × β) (y : α' × β') : Prop :=
  R x.1 y.1 ∧ S x.2 y.2
def HCF {α α' β β' : Type} (R : α → α' → Prop) (S : β → β' → Prop) :
    ControlFlow α β → ControlFlow α' β' → Prop
  | .cont a, .cont b => R a b
  | .done a, .done b => S a b
  | _, _ => False
/-- The rate parts of four states are equal. -/
def Rate (a b : Array (Array U64 4#usize) 25#usize) : Prop := ∀ i < 17, a.val[i]? = b.val[i]?

structure Twin where
  φ : Ev → Bool
  A : Bytes → Prop
  (left right : Hasher)
  d : HashTr left.toHashState
  d' : HashTr right.toHashState
  RS : left.State → right.State → Prop
  RR : left.Reader → right.Reader → Prop
  new : Tw φ A RS left.new d.1 right.new d'.1
  absorb : ∀ h h' x, RS h h' → Tw φ A RS (left.absorb h x) (d.2.1 h x) (right.absorb h' x) (d'.2.1 h' x)
  absorb_word : ∀ h h' x, RS h h' →
    Tw φ A RS (left.absorb_word h x) (d.2.2.1 h x) (right.absorb_word h' x) (d'.2.2.1 h' x)
  finish : ∀ h h', RS h h' → Tw φ A RR (left.finish h) (d.2.2.2.1 h) (right.finish h') (d'.2.2.2.1 h')
  block : ∀ h h', RS h h' → Tw φ A Eq (left.block h) (d.2.2.2.2.1 h) (right.block h') (d'.2.2.2.2.1 h')
  squeeze : ∀ h h' x, RR h h' → Tw φ A (HProd RR Eq) (left.squeeze h x) (d.2.2.2.2.2.1 h x)
    (right.squeeze h' x) (d'.2.2.2.2.2.1 h' x)
  hash_block : ∀ t a b, Tw φ A Eq (left.hash_block t a b) (d.2.2.2.2.2.2.1 t a b)
    (right.hash_block t a b) (d'.2.2.2.2.2.2.1 t a b)
  hash4 : ∀ t a, Tw φ A Eq (left.hash4 t a) (d.2.2.2.2.2.2.2.1 t a) (right.hash4 t a) (d'.2.2.2.2.2.2.2.1 t a)
  block4 : ∀ t a b c, Tw φ A Rate (left.block4 t a b c) (d.2.2.2.2.2.2.2.2.1 t a b c)
    (right.block4 t a b c) (d'.2.2.2.2.2.2.2.2.1 t a b c)

def Twin.RT (p : Twin) (a : @transcript.Transcript p.left.toHashState)
    (b : @transcript.Transcript p.right.toHashState) : Prop :=
  p.RS (@transcript.Transcript.h p.left.toHashState a) (@transcript.Transcript.h p.right.toHashState b)

namespace Tw
variable {φ : Ev → Bool} {A : Bytes → Prop} {α α' β β' : Type} {R : α → α' → Prop} {S : β → β' → Prop}

theorem refl (m : Result α) (t : Trace) : Tw φ A Eq m t m t := fun a e _ => ⟨a, e, rfl, rfl⟩
theorem ok {a : α} {a' : α'} (t : Trace) (h : R a a') : Tw φ A R (.ok a) t (.ok a') t :=
  fun _ e _ => ⟨a, rfl, Result.ok_injective e ▸ h, rfl⟩
theorem fail (m : Result α) (t t' : Trace) (e) : Tw φ A R m t (.fail e) t' := fun _ h => absurd h fail_not_ok
theorem introEq {P : α → α → Prop} (h : ∀ a, P a a) : ∀ a a', a = a' → P a a' := fun a _ e => e ▸ h a
theorem introProd {P : α × β → α' × β' → Prop} (h : ∀ a a', R a a' → ∀ b b', S b b' → P (a, b) (a', b')) :
    ∀ x y, HProd R S x y → P x y := fun _ _ r => h _ _ r.1 _ _ r.2
theorem mono {R' : α → α' → Prop} {m t m' t'} (h : ∀ a b, R a b → R' a b) (j : Tw φ A R m t m' t') :
    Tw φ A R' m t m' t' := fun a e f => (j a e f).imp fun _ x => ⟨x.1, h _ _ x.2.1, x.2.2⟩
theorem pre (p) {m t m' t'} (j : Tw φ A R m t m' t') : Tw φ A R m (Tr.pre p t) m' (Tr.pre p t') :=
  fun a e f => (j a e fun b hb => f b (by simp [Tr.pre, Seq.asked_append, hb])).imp fun _ x =>
    ⟨x.1, x.2.1, by simp [Tr.pre, x.2.2]⟩
theorem arm (i : ℕ) {m t m' t'} (j : Tw φ A R m t m' t') : Tw φ A R m (Tr.arm i t) m' (Tr.arm i t') :=
  pre [.arm i] j
theorem call {m t m' t'} (j : Tw φ A R m t m' t') : Tw φ A R m (Tr.call t) m' (Tr.call t') :=
  fun a e f => (pre [.call] j a e fun b hb => f b (by
    rw [Tr.call, Seq.asked_append]; exact List.mem_append_left _ hb)).imp fun _ x =>
      ⟨x.1, x.2.1, by rw [Tr.call, Tr.call, List.filter_append, List.filter_append]; exact congrArg (· ++ _) x.2.2⟩
theorem bind {m t m' t'} {k : α → Result β} {k' : α' → Result β'} {u u'} (j : Tw φ A R m t m' t')
    (h : ∀ a a', R a a' → Tw φ A S (k a) (u a) (k' a') (u' a')) :
    Tw φ A S (m >>= k) (Tr.seq t m u) (m' >>= k') (Tr.seq t' m' u') := by
  intro b e f
  obtain ⟨a', ha', hk⟩ := bind_eq_ok e
  simp only [Tr.seq, ha', Tr.after_ok, Seq.asked_append, List.mem_append] at f ⊢
  obtain ⟨a, ha, r, e1⟩ := j a' ha' fun x hx => f x (.inl hx)
  obtain ⟨c, hc, s, e2⟩ := h a a' r b hk fun x hx => f x (.inr hx)
  exact ⟨c, by simp [ha, hc], s, by simp [ha, e1, e2]⟩
theorem bindEq {m m' : Result α} {t t'} {k : α → Result β} {k' : α → Result β'} {u u'}
    (j : Tw φ A Eq m t m' t') (h : ∀ a, Tw φ A S (k a) (u a) (k' a) (u' a)) :
    Tw φ A S (m >>= k) (Tr.seq t m u) (m' >>= k') (Tr.seq t' m' u') := j.bind fun a _ e => e ▸ h a
theorem ite {c : Prop} [inst : Decidable c] {a b a' b' ta tb ta' tb'} (ja : Tw φ A R a ta a' ta')
    (jb : Tw φ A R b tb b' tb') : Tw φ A R (ite c a b) (ite c ta tb) (ite c a' b') (ite c ta' tb') := by
  by_cases hc : c <;> simp only [hc, if_true, if_false] <;> assumption
theorem loop {body : α → Result (ControlFlow α β)} {body' : α' → Result (ControlFlow α' β')} {bt bt' x x'}
    (h : ∀ a a', R a a' → Tw φ A (HCF R S) (body a) (bt a) (body' a') (bt' a')) (r : R x x') :
    Tw φ A S (Std.loop body x) (Tr.loop body bt x) (Std.loop body' x') (Tr.loop body' bt' x') := by
  intro y' e f
  obtain ⟨xs', i'⟩ := Iter.of_ok e
  rw [i'.tr] at f ⊢
  suffices ∃ xs y, Iter body x xs y ∧ S y y' ∧ (xs.flatMap bt).filter φ = (xs'.flatMap bt').filter φ from
    have ⟨_, y, i, s, e⟩ := this; ⟨y, i.loop, s, i.tr bt ▸ e⟩
  clear e
  induction i' generalizing x with
  | done hb =>
    obtain ⟨c, hc, rc, e⟩ := h _ _ r _ hb (by simpa using f)
    cases c with
    | cont => exact rc.elim
    | done z => exact ⟨_, z, .done hc, rc, by simpa using e⟩
  | cont hb _ ih =>
    simp only [List.flatMap_cons, Seq.asked_append, List.mem_append] at f
    obtain ⟨c, hc, rc, e⟩ := h _ _ r _ hb fun b x => f b (.inl x)
    cases c with
    | done => exact rc.elim
    | cont z =>
      obtain ⟨xs, y, i, s, e'⟩ := ih rc fun b x => f b (.inr x)
      exact ⟨_, y, .cont hc i, s, by simp only [List.flatMap_cons, List.filter_append, e, e']⟩
theorem loopEq {body body' : α → Result (ControlFlow α β)} {bt bt'} (x)
    (h : ∀ a, Tw φ A Eq (body a) (bt a) (body' a) (bt' a)) :
    Tw φ A Eq (Std.loop body x) (Tr.loop body bt x) (Std.loop body' x) (Tr.loop body' bt' x) :=
  loop (R := Eq) (fun a _ e => e ▸ (h a).mono fun c _ e => by cases e; cases c <;> rfl) rfl
end Tw

end Sylvanite.Leak
