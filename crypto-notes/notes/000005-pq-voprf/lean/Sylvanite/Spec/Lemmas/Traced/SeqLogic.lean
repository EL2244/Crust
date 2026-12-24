import Sylvanite.Spec.Lemmas.Traced.LogicMore
import Sylvanite.Spec.Cost.Code
import Sylvanite.Spec.Lemmas.Eqns.Spec.Cost.Code
/-! Runs under two oracles agree until a string gets different answers. -/
open Aeneas Aeneas.Std Result sylvanite_core

namespace Sylvanite.Leak.Seq
open Cost Final Impl Hash

variable {O O' : Bytes → Block} {α β : Type}

def Part (O O' : Bytes → Block) (t t' : Trace) : Prop :=
  ∃ p b s s', asked t = p ++ b :: s ∧ asked t' = p ++ b :: s' ∧ O b ≠ O' b

def K (O O' : Bytes → Block) {α : Type} (m : Result α) (t : Trace) (m' : Result α) (t' : Trace) : Prop :=
  ∀ a a', m = ok a → m' = ok a' → Part O O' t t' ∨ (t = t' ∧ a = a')

theorem asked_append (t u : Trace) : asked (t ++ u) = asked t ++ asked u := List.filterMap_append

theorem Part.append {t t'} (h : Part O O' t t') (s s' : Trace) : Part O O' (t ++ s) (t' ++ s') := by
  obtain ⟨p, b, r, r', e, e', hb⟩ := h
  exact ⟨p, b, r ++ asked s, r' ++ asked s', by simp [asked_append, e], by simp [asked_append, e'], hb⟩

theorem Part.prepend {t t'} (h : Part O O' t t') (s : Trace) : Part O O' (s ++ t) (s ++ t') := by
  obtain ⟨p, b, r, r', e, e', hb⟩ := h
  exact ⟨asked s ++ p, b, r, r', by simp [asked_append, e], by simp [asked_append, e'], hb⟩

theorem K.seq {m : (Bytes → Block) → Result α} {t} (h : ∀ O O', K O O' (m O) (t O) (m O') (t O')) :
    (code m t).Seq := by
  intro O O' h1 h2
  have ex : ∀ {r : Result α}, (Option.ofResult r).isSome → ∃ a, r = ok a := fun {r} h => by
    cases r <;> simp_all [Option.ofResult]
  obtain ⟨a, e⟩ := ex h1
  obtain ⟨a', e'⟩ := ex h2
  refine (h O O' a a' e e').symm.imp (fun ⟨h1, h2⟩ => ?_) id
  simp only [code, e, e', h1, h2]

theorem K.refl (m : Result α) (t : Trace) : K O O' m t m t :=
  fun _ _ e e' => .inr ⟨rfl, Result.ok_injective (e.symm.trans e')⟩
theorem K.pre (p) {m : Result α} {t m' t'} (j : K O O' m t m' t') : K O O' m (Tr.pre p t) m' (Tr.pre p t') :=
  fun a a' e e' => (j a a' e e').imp (·.prepend p) (And.imp (congrArg _) id)
theorem K.arm (i : ℕ) {m : Result α} {t m' t'} (j : K O O' m t m' t') : K O O' m (Tr.arm i t) m' (Tr.arm i t') :=
  K.pre [.arm i] j
theorem K.call {m : Result α} {t m' t'} (j : K O O' m t m' t') : K O O' m (Tr.call t) m' (Tr.call t') :=
  fun a a' e e' => (j a a' e e').imp (fun d => (d.prepend [.call]).append _ _) (And.imp (congrArg _) id)
theorem K.bind {m : Result α} {t m' t'} {k k' : α → Result β} {u u' : α → Trace} (j : K O O' m t m' t')
    (h : ∀ a, K O O' (k a) (u a) (k' a) (u' a)) :
    K O O' (m >>= k) (Tr.seq t m u) (m' >>= k') (Tr.seq t' m' u') := by
  intro b b' e e'
  obtain ⟨a, ha, hk⟩ := bind_eq_ok e
  obtain ⟨a', ha', hk'⟩ := bind_eq_ok e'
  simp only [Tr.seq, ha, ha', Tr.after_ok]
  rcases j a a' ha ha' with d | ⟨rfl, rfl⟩
  · exact .inl (d.append _ _)
  · exact (h a b b' hk hk').imp (·.prepend t) (And.imp (congrArg _) id)
theorem K.ite {c : Prop} [Decidable c] {a b a' b' : Result α} {ta tb ta' tb' : Trace}
    (ja : K O O' a ta a' ta') (jb : K O O' b tb b' tb') :
    K O O' (ite c a b) (ite c ta tb) (ite c a' b') (ite c ta' tb') := by
  by_cases hc : c <;> simp only [hc, if_true, if_false] <;> assumption
theorem K.loop {body body' : α → Result (ControlFlow α β)} {bt bt' : α → Trace} (x : α)
    (h : ∀ a, K O O' (body a) (bt a) (body' a) (bt' a)) :
    K O O' (loop body x) (Tr.loop body bt x) (loop body' x) (Tr.loop body' bt' x) := by
  intro y y' e e'
  obtain ⟨xs, i⟩ := Iter.of_ok e
  obtain ⟨xs', i'⟩ := Iter.of_ok e'
  rw [i.tr, i'.tr]
  clear e e'
  induction i generalizing xs' with
  | done hb =>
    cases i' with
    | done hb' => exact (h _ _ _ hb hb').imp (by simp) fun ⟨e, e'⟩ => ⟨by simp [e], by cases e'; rfl⟩
    | cont hb' _ =>
      rcases h _ _ _ hb hb' with d | ⟨-, e⟩
      · exact .inl (by simpa using d.append [] _)
      · cases e
  | cont hb _ ih =>
    cases i' with
    | done hb' =>
      rcases h _ _ _ hb hb' with d | ⟨-, e⟩
      · exact .inl (by simpa using d.append _ [])
      · cases e
    | cont hb' i' =>
      simp only [List.flatMap_cons]
      rcases h _ _ _ hb hb' with d | ⟨e, e'⟩
      · exact .inl (d.append _ _)
      · cases e'; rw [e]
        exact (ih _ i').imp (·.prepend _) (And.imp (congrArg _) id)

/-- A call whose result depends on the answers to the strings in its trace only. -/
theorem K.hash {m m' : Result α} {t} (h : (∀ b ∈ asked t, O b = O' b) → m = m') : K O O' m t m' t := by
  intro a a' e e'
  by_cases hb : ∀ b ∈ asked t, O b = O' b
  · exact .inr ⟨rfl, Result.ok_injective (e.symm.trans ((h hb).trans e'))⟩
  · push Not at hb
    obtain ⟨b, hb, ne⟩ := hb
    obtain ⟨p, s, e⟩ := List.append_of_mem hb
    exact .inl ⟨p, b, s, s, e, e, ne⟩

@[simp] theorem asked_ask (n m) : asked (ask n m) = [m] := by
  have : ∀ n, asked (Prim.ops n) = [] := fun n => by simp [asked, Prim.ops]
  rw [ask, asked_append, this]
  exact congrArg (m :: ·) (this 17)

theorem asked4 (n) (f : ℕ → Bytes) :
    asked ((List.range 4).flatMap fun l => ask n (f l)) = [f 0, f 1, f 2, f 3] := by
  simp [List.range_succ, asked_append]

/-! The methods of the oracle. -/
namespace H
theorem new : K O O' (Hasher.oracle O).new oracleTr.1 (Hasher.oracle O').new oracleTr.1 := K.refl _ _
theorem absorb (h d) : K O O' ((Hasher.oracle O).absorb h d) (oracleTr.2.1 h d)
    ((Hasher.oracle O').absorb h d) (oracleTr.2.1 h d) := K.refl _ _
theorem absorb_word (h d) : K O O' ((Hasher.oracle O).absorb_word h d) (oracleTr.2.2.1 h d)
    ((Hasher.oracle O').absorb_word h d) (oracleTr.2.2.1 h d) := K.refl _ _
theorem finish (h) : K O O' ((Hasher.oracle O).finish h) (oracleTr.2.2.2.1 h)
    ((Hasher.oracle O').finish h) (oracleTr.2.2.2.1 h) :=
  K.hash fun e => by
    have : O h = O' h := e h (by simp [oracleTr])
    simp only [Hasher.finish, this]
theorem block (h) : K O O' ((Hasher.oracle O).block h) (oracleTr.2.2.2.2.1 h)
    ((Hasher.oracle O').block h) (oracleTr.2.2.2.2.1 h) :=
  K.hash fun e => by
    have : O h = O' h := e h (by simp [oracleTr])
    simp only [Hasher.block, this]
theorem squeeze (h d) : K O O' ((Hasher.oracle O).squeeze h d) (oracleTr.2.2.2.2.2.1 h d)
    ((Hasher.oracle O').squeeze h d) (oracleTr.2.2.2.2.2.1 h d) := K.refl _ _
theorem hash_block (g a b) : K O O' ((Hasher.oracle O).hash_block g a b) (oracleTr.2.2.2.2.2.2.1 g a b)
    ((Hasher.oracle O').hash_block g a b) (oracleTr.2.2.2.2.2.2.1 g a b) :=
  K.hash fun e => by
    have := e (hashIn g.bv (wordsV a.val ++ wordsV b.val)) (by simp [oracleTr])
    simp only [Hasher.hash_block, this]
theorem hash4 (g m) : K O O' ((Hasher.oracle O).hash4 g m) (oracleTr.2.2.2.2.2.2.2.1 g m)
    ((Hasher.oracle O').hash4 g m) (oracleTr.2.2.2.2.2.2.2.1 g m) :=
  K.hash fun e => by
    simp only [oracleTr, asked4] at e
    simp only [Hasher.hash4, Hash.hash]
    congr 2; funext l; congr 1; funext i
    rw [e]
    have : l.val < 4 := l.2
    interval_cases l.val <;> simp
theorem block4 (g s i c) : K O O' ((Hasher.oracle O).block4 g s i c) (oracleTr.2.2.2.2.2.2.2.2.1 g s i c)
    ((Hasher.oracle O').block4 g s i c) (oracleTr.2.2.2.2.2.2.2.2.1 g s i c) :=
  K.hash fun e => by
    simp only [oracleTr, asked4] at e
    simp only [Hasher.block4]
    congr 2; funext j; congr 1; funext l
    rw [e]
    have : l.val < 4 := l.2
    interval_cases l.val <;> simp
end H
end Sylvanite.Leak.Seq
