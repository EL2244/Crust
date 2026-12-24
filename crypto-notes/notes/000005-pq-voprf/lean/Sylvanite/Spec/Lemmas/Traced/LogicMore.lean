import Sylvanite.Spec.Traced.Logic
import Sylvanite.TCB.Model.Public
/-!
Rules for the judgment `J` over bind, branches, loops and calls, and lemmas that slice, array and vector indexing,
update, push and clone keep related inputs related.
-/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace Sylvanite.Leak

/-- Related results, whatever the traces. -/
def V {α : Type} (R : Rel α) (m m' : Result α) : Prop := ∀ a a', m = ok a → m' = ok a' → R a a'

def RCF {α β : Type} (R : Rel α) (S : Rel β) : Rel (ControlFlow α β)
  | .cont a, .cont b => R a b
  | .done a, .done b => S a b
  | _, _ => False
def RFlow {α β : Type} (R : Rel α) (S : Rel β) : Rel (core.ops.control_flow.ControlFlow α β)
  | .Continue a, .Continue b => S a b
  | .Break a, .Break b => R a b
  | _, _ => False
def RId {α : Type} (R : Rel α) : Rel α := R
def RSlice2 {α : Type} (R : Rel α) : Rel (Slice α × Slice α) := RProd (RSlice R) (RSlice R)
/-- The functions that end a mutable borrow from a sequence whose entries are related by `R`. -/
def Back {α β γ : Type} (F : Rel α → Rel β) (G : Rel α → Rel γ) (R : Rel α) (f g : β → γ) : Prop :=
  ∀ S : Rel α, (∀ a b, R a b → S a b) → ∀ y y', F S y y' → G S (f y) (g y')

theorem Div.append {t t'} (h : Div t t') (s s' : Trace) : Div (t ++ s) (t' ++ s') := by
  obtain ⟨p, v, v', r, r', hv, rfl, rfl⟩ := h
  exact ⟨p, v, v', r ++ s, r' ++ s', hv, by simp, by simp⟩

theorem Div.prepend {t t'} (h : Div t t') (s : Trace) : Div (s ++ t) (s ++ t') := by
  obtain ⟨p, v, v', r, r', hv, rfl, rfl⟩ := h
  exact ⟨s ++ p, v, v', r, r', hv, by simp, by simp⟩

theorem Div.ne_pubs {t t'} (h : Div t t') : pubs t ≠ pubs t' := by
  obtain ⟨p, v, v', r, r', hv, rfl, rfl⟩ := h
  simp [pubs, hv]

theorem Div.irrefl (t : Trace) : ¬ Div t t := fun h => h.ne_pubs rfl

section rules
variable {α β : Type} {R : Rel α} {S : Rel β}
theorem J.sameTrace {m t m' t'} (h : J R m t m' t') : SameTrace m t m' t' := fun a a' e e' p => (h a a' e e').elim (fun d => absurd p d.ne_pubs) And.left
theorem J.refl (m : Result α) (t : Trace) : J Eq m t m t := fun _ _ e e' => .inr ⟨rfl, Result.ok_injective (e.symm.trans e')⟩
theorem J.mono {R' : Rel α} {m t m' t'} (h : ∀ a b, R a b → R' a b) (j : J R m t m' t') :
    J R' m t m' t' := fun a a' e e' => (j a a' e e').imp id (And.imp id (h _ _))
theorem J.castR {m t m' t' m'' t''} (hm : m' = m'') (ht : t' = t'') (j : J R m t m' t') :
    J R m t m'' t'' := hm ▸ ht ▸ j
theorem J.top {t t'} (m m' : Result α) (h : t = t') : J Top m t m' t' := fun _ _ _ _ => .inr ⟨h, trivial⟩
theorem J.ofV {m t m' t'} (h : t = t') (v : V R m m') : J R m t m' t' := fun a a' e e' => .inr ⟨h, v a a' e e'⟩
theorem J.ok {a a' t t'} (h : t = t') (r : R a a') : J R (ok a) t (ok a') t' := fun _ _ e e' => .inr ⟨h, Result.ok_injective e ▸ Result.ok_injective e' ▸ r⟩
theorem J.lift {a a' t t'} (h : t = t') (r : R a a') : J R (lift a) t (lift a') t' := J.ok h r
theorem J.fail (e : Error) (t m' t') : J (Bot : Rel α) (fail e) t m' t' := fun _ _ h _ => absurd h fail_not_ok
theorem J.pre {p p' m t m' t'} (h : p = p') (j : J R m t m' t') :
    J R m (Tr.pre p t) m' (Tr.pre p' t') := fun a a' e e' => by
  subst h
  exact (j a a' e e').imp (·.prepend p) (And.imp (congrArg _) id)
theorem J.arm (i : ℕ) {m t m' t'} (j : J R m t m' t') : J R m (Tr.arm i t) m' (Tr.arm i t') := J.pre (p := [.arm i]) rfl j
theorem J.call {m t m' t'} (j : J R m t m' t') : J R m (Tr.call t) m' (Tr.call t') := fun a a' e e' =>
  (j a a' e e').imp (fun d => (d.prepend [.call]).append _ _) (And.imp (congrArg _) id)
theorem J.bind {m t m' t'} {k k' : α → Result β} {u u' : α → Trace} (j : J R m t m' t')
    (h : ∀ a a', R a a' → J S (k a) (u a) (k' a') (u' a')) :
    J S (m >>= k) (Tr.seq t m u) (m' >>= k') (Tr.seq t' m' u') := by
  intro b b' e e'
  obtain ⟨a, ha, hk⟩ := bind_eq_ok e
  obtain ⟨a', ha', hk'⟩ := bind_eq_ok e'
  simp only [Tr.seq]
  rcases j a a' ha ha' with d | ⟨rfl, r⟩
  · exact .inl (d.append _ _)
  · rw [ha, ha', Tr.after_ok, Tr.after_ok]
    exact (h a a' r b b' hk hk').imp (·.prepend t) (And.imp (congrArg _) id)
theorem J.bindLift {v v' : α} {t t'} {k k' : α → Result β} {u u' : α → Trace} (e : t = t')
    (h : J S (k v) (u v) (k' v') (u' v')) :
    J S (Std.lift v >>= k) (Tr.seq t (Std.lift v) u) (Std.lift v' >>= k') (Tr.seq t' (Std.lift v') u') := J.bind (R := fun a a' => a = v ∧ a' = v') (J.lift e ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h
theorem J.ite {c c' : Prop} [Decidable c] [Decidable c'] {a b a' b' : Result α} {ta tb ta' tb' : Trace}
    (h : c = c') (ja : J R a ta a' ta') (jb : J R b tb b' tb') :
    J R (ite c a b) (ite c ta tb) (ite c' a' b') (ite c' ta' tb') := by
  subst h
  by_cases hc : c <;> simp only [hc, if_true, if_false] <;> assumption
theorem J.loop {body body' : α → Result (ControlFlow α β)} {bt bt' : α → Trace} {x x' : α}
    (h : ∀ a a', R a a' → J (RCF R S) (body a) (bt a) (body' a') (bt' a')) (r : R x x') :
    J S (loop body x) (Tr.loop body bt x) (loop body' x') (Tr.loop body' bt' x') := by
  intro y y' e e'
  obtain ⟨xs, i⟩ := Iter.of_ok e
  obtain ⟨xs', i'⟩ := Iter.of_ok e'
  rw [i.tr, i'.tr]
  clear e e'
  induction i generalizing x' xs' with
  | done b =>
    cases i' with
    | done b' => simpa [RCF] using h _ _ r _ _ b b'
    | cont b' _ =>
      rcases h _ _ r _ _ b b' with d | ⟨-, f⟩
      · exact .inl (d.append _ _)
      · exact f.elim
  | cont b _ ih =>
    cases i' with
    | done b' =>
      rcases h _ _ r _ _ b b' with d | ⟨-, f⟩
      · exact .inl (d.append _ _)
      · exact f.elim
    | cont b' i' =>
      simp only [List.flatMap_cons]
      rcases h _ _ r _ _ b b' with d | ⟨q, f⟩
      · exact .inl (d.append _ _)
      · rw [q]; exact (ih f _ i').imp (·.prepend _) (And.imp (congrArg _) id)

theorem introProd {P : α × β → α × β → Prop}
    (h : ∀ a a', R a a' → ∀ b b', S b b' → P (a, b) (a', b')) : ∀ p p', RProd R S p p' → P p p' := fun p p' r => h p.1 p'.1 r.1 p.2 p'.2 r.2

theorem J.bindEq {m t m' t'} {k k' : α → Result β} {u u' : α → Trace}
    (j : J Eq m t m' t') (h : ∀ a, J S (k a) (u a) (k' a) (u' a)) :
    J S (m >>= k) (Tr.seq t m u) (m' >>= k') (Tr.seq t' m' u') := J.bind j (introEq h)

/-! Weakening -/
variable {R' : Rel α}
theorem RVec.mono (h : ∀ a b, R a b → R' a b) : ∀ a b, RVec R a b → RVec R' a b := fun _ _ r => List.Forall₂.imp h r
theorem RSlice.mono (h : ∀ a b, R a b → R' a b) : ∀ a b, RSlice R a b → RSlice R' a b := fun _ _ r => List.Forall₂.imp h r
theorem RArr.mono {n} (h : ∀ a b, R a b → R' a b) : ∀ a b : Array α n, RArr R a b → RArr R' a b := fun _ _ r => List.Forall₂.imp h r
end rules

section lists
variable {α : Type} {R : Rel α} {a b : List α}
theorem F2.get (h : List.Forall₂ R a b) (i : ℕ) {x y} (hx : a[i]? = some x) (hy : b[i]? = some y) : R x y := by
  induction h generalizing i with
  | nil => simp at hx
  | cons r _ ih => cases i with
    | zero => simp at hx hy; subst hx hy; exact r
    | succ i => exact ih i (by simpa using hx) (by simpa using hy)
theorem F2.set (h : List.Forall₂ R a b) (i : ℕ) {x y} (r : R x y) : List.Forall₂ R (a.set i x) (b.set i y) := by
  induction h generalizing i with
  | nil => simp
  | cons r' t ih => cases i with
    | zero => exact .cons r t
    | succ i => exact .cons r' (ih i)
theorem F2.slice (h : List.Forall₂ R a b) (i j : ℕ) : List.Forall₂ R (a.slice i j) (b.slice i j) :=
  List.forall₂_take _ (List.forall₂_drop _ h)
theorem F2.setSlice (h : List.Forall₂ R a b) (i : ℕ) {s t} (r : List.Forall₂ R s t) :
    List.Forall₂ R (a.setSlice! i s) (b.setSlice! i t) := by
  simp only [List.setSlice!, h.length_eq, r.length_eq]
  exact List.rel_append (List.rel_append (List.forall₂_take _ h) (List.forall₂_take _ r)) (List.forall₂_drop _ h)
theorem F2.replicate (n : ℕ) {x y} (r : R x y) : List.Forall₂ R (List.replicate n x) (List.replicate n y) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons r ih
end lists

/-! Library functions without effects. -/
namespace PR
variable {α : Type} {R : Rel α}
theorem Slice.len {a b : Slice α} (h : RSlice R a b) : a.len = b.len := UScalar.eq_of_val_eq (by simpa using h.length_eq)
theorem alloc.vec.Vec.len {a b : alloc.vec.Vec α} (h : RVec R a b) : a.len = b.len := UScalar.eq_of_val_eq (by simpa using h.length_eq)
theorem List.length.slice {a b : Slice α} (h : RSlice R a b) : a.val.length = b.val.length := h.length_eq
theorem List.length.vec {a b : alloc.vec.Vec α} (h : RVec R a b) : a.val.length = b.val.length := h.length_eq
theorem alloc.vec.Vec.deref {a b : alloc.vec.Vec α} (h : RVec R a b) : RSlice R a.deref b.deref := by simpa [RSlice, RVec, Std.alloc.vec.Vec.deref] using h
theorem alloc.vec.Vec.deref_mut {a b : alloc.vec.Vec α} (h : RVec R a b) :
    RProd (RSlice R) (Back RSlice RVec (Bot : Rel α)) a.deref_mut b.deref_mut := ⟨h, fun _ _ _ _ r => r⟩
theorem Array.to_slice {n} {a b : Array α n} (h : RArr R a b) : RSlice R a.to_slice b.to_slice := by simpa [RSlice, RArr, Std.Array.to_slice] using h
theorem Array.to_slice_mut {n} {a b : Array α n} (h : RArr R a b) :
    RProd (RSlice R) (Back RSlice RArr R) a.to_slice_mut b.to_slice_mut := by
  refine ⟨Array.to_slice h, fun S hS y y' r => ?_⟩
  simp only [Std.Array.to_slice_mut, Std.Array.from_slice, RArr, r.length_eq]
  split
  · simpa [RSlice] using r
  · exact h.imp hS
theorem Array.repeat {n} {x y : α} (h : R x y) : RArr R (Std.Array.repeat n x) (Std.Array.repeat n y) := by simpa [RArr] using F2.replicate _ h
theorem alloc.vec.Vec.with_capacity {n m : Usize} :
    RVec (Bot : Rel α) (Std.alloc.vec.Vec.with_capacity α n) (Std.alloc.vec.Vec.with_capacity α m) := by simp [RVec, Std.alloc.vec.Vec.with_capacity]
theorem alloc.vec.Vec.new : RVec (Bot : Rel α) (Std.alloc.vec.Vec.new α) (Std.alloc.vec.Vec.new α) := by simp [RVec]
end PR

/-! Library functions in `Result`. -/
namespace NI
variable {α : Type} {R : Rel α}
open core.slice.index core.ops.range

theorem sylvanite_ct.public_slice [Word α] (x y : Slice α) : J (fun _ _ => x = y) (_root_.sylvanite_ct.public_slice x)
    (Prim.sylvanite_ct.public_slice x) (_root_.sylvanite_ct.public_slice y) (Prim.sylvanite_ct.public_slice y) := by
  intro a b _ _
  by_cases e : x = y
  · exact .inr ⟨by rw [e], e⟩
  · exact .inl ⟨[], _, _, [], [], fun h => e (Std.Slice.ext _ _ (List.map_injective_iff.2 Word.inj h)), rfl, rfl⟩

theorem Slice.index_usize {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    V R (a.index_usize i) (b.index_usize j) := by
  subst e; intro x y hx hy
  simp only [Std.Slice.index_usize] at hx hy
  split at hx <;> split at hy <;> simp at hx hy
  subst hx hy; exact F2.get h _ ‹_› ‹_›
theorem Slice.index_mut_usize {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    V (RProd R (Back RId RSlice R)) (a.index_mut_usize i) (b.index_mut_usize j) := by
  intro p q hp hq
  obtain ⟨x, h1, h2⟩ := bind_eq_ok hp
  obtain ⟨y, h3, h4⟩ := bind_eq_ok hq
  obtain rfl := Result.ok_injective h2
  obtain rfl := Result.ok_injective h4
  refine ⟨Slice.index_usize h e _ _ h1 h3, fun S hS u v huv => ?_⟩
  subst e; simpa [RSlice, Std.Slice.set, Std.Slice.setAtNat] using F2.set (h.imp hS) _ huv
theorem Slice.update {a b : Slice α} {i j x y} (h : RSlice R a b) (e : i = j) (r : R x y) :
    V (RSlice R) (a.update i x) (b.update j y) := by
  subst e; intro p q hp hq
  simp only [Std.Slice.update] at hp hq
  split at hp <;> split at hq <;> simp at hp hq
  subst hp hq; simpa [RSlice] using F2.set h _ r
theorem Array.index_usize {n} {a b : Array α n} {i j} (h : RArr R a b) (e : i = j) :
    V R (a.index_usize i) (b.index_usize j) := by
  subst e; intro x y hx hy
  simp only [Std.Array.index_usize] at hx hy
  split at hx <;> split at hy <;> simp at hx hy
  subst hx hy; exact F2.get h _ ‹_› ‹_›
theorem Array.index_mut_usize {n} {a b : Array α n} {i j} (h : RArr R a b) (e : i = j) :
    V (RProd R (Back RId RArr R)) (a.index_mut_usize i) (b.index_mut_usize j) := by
  intro p q hp hq
  obtain ⟨x, h1, h2⟩ := bind_eq_ok hp
  obtain ⟨y, h3, h4⟩ := bind_eq_ok hq
  obtain rfl := Result.ok_injective h2
  obtain rfl := Result.ok_injective h4
  refine ⟨Array.index_usize h e _ _ h1 h3, fun S hS u v huv => ?_⟩
  subst e; simpa [RArr, Std.Array.set] using F2.set (h.imp hS) _ huv
theorem Array.update {n} {a b : Array α n} {i j x y} (h : RArr R a b) (e : i = j) (r : R x y) :
    V (RArr R) (a.update i x) (b.update j y) := by
  subst e; intro p q hp hq
  simp only [Std.Array.update] at hp hq
  split at hp <;> split at hq <;> simp at hp hq
  subst hp hq; simpa [RArr] using F2.set h _ r
theorem core.slice.Slice.split_at_mut {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    V (RProd (RProd (RSlice R) (RSlice R)) (Back RSlice2 RSlice R))
      (Std.core.slice.Slice.split_at_mut a i) (Std.core.slice.Slice.split_at_mut b j) := by
  subst e; intro p q hp hq
  simp only [Std.core.slice.Slice.split_at_mut] at hp hq
  split at hp <;> split at hq <;> simp only [Result.ok.injEq, fail_not_ok] at hp hq
  subst hp hq
  refine ⟨⟨by simpa [RSlice] using List.forall₂_take _ h, by simpa [RSlice] using List.forall₂_drop _ h⟩,
    fun S hS u v ⟨r1, r2⟩ => ?_⟩
  have l := h.length_eq; have l1 := r1.length_eq; have l2 := r2.length_eq
  dsimp only
  split <;> split
  · simpa [RSlice] using List.rel_append r1 r2
  · exfalso; simp_all; omega
  · exfalso; simp_all
  · exact h.imp hS
theorem core.slice.Slice.copy_from_slice {c} {a b s s' : Slice α} (h : RSlice R s s') :
    V (RSlice R) (Std.core.slice.Slice.copy_from_slice c a s) (Std.core.slice.Slice.copy_from_slice c b s') := by
  intro p q hp hq
  simp only [Std.core.slice.Slice.copy_from_slice] at hp hq
  split at hp <;> split at hq <;> simp only [Result.ok.injEq, fail_not_ok] at hp hq
  subst hp hq; exact h
theorem alloc.vec.Vec.push {a b : alloc.vec.Vec α} {x y} (h : RVec R a b) (r : R x y) :
    V (RVec R) (a.push x) (b.push y) := by
  intro p q hp hq
  simp only [Std.alloc.vec.Vec.push] at hp hq
  split at hp <;> split at hq <;> simp only [Result.ok.injEq, fail_not_ok] at hp hq
  subst hp hq
  simpa [RVec] using List.rel_append h (.cons r .nil)

/-- A mutable borrow from a vector is the borrow from its slice. -/
theorem vec_index_mut {I O : Type} {inst : SliceIndex I (Slice α) O} {F : Rel α → Rel O} {P : Rel O}
    {a b : alloc.vec.Vec α} {i j : I}
    (h : V (RProd P (Back F RSlice R)) (inst.index_mut i a.slice) (inst.index_mut j b.slice)) :
    V (RProd P (Back F RVec R)) (Std.alloc.vec.Vec.index_mut inst a i) (Std.alloc.vec.Vec.index_mut inst b j) := by
  intro p q hp hq
  obtain ⟨⟨o, f⟩, h1, h2⟩ := bind_eq_ok hp
  obtain ⟨⟨o', f'⟩, h3, h4⟩ := bind_eq_ok hq
  obtain ⟨r1, r2⟩ := h _ _ h1 h3
  obtain rfl := Result.ok_injective h2
  obtain rfl := Result.ok_injective h4
  exact ⟨r1, fun S hS y y' hy => r2 S hS y y' hy⟩

theorem core.slice.index.Slice.index.usize {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    V R (Std.core.slice.index.Slice.index (SliceIndexUsizeSlice α) a i) (Std.core.slice.index.Slice.index (SliceIndexUsizeSlice α) b j) := Slice.index_usize h e
theorem core.slice.index.Slice.index_mut.usize {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    V (RProd R (Back RId RSlice R))
      (Std.core.slice.index.Slice.index_mut (SliceIndexUsizeSlice α) a i) (Std.core.slice.index.Slice.index_mut (SliceIndexUsizeSlice α) b j) := Slice.index_mut_usize h e
theorem alloc.vec.Vec.index.usize {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    V R (Std.alloc.vec.Vec.index (SliceIndexUsizeSlice α) a i) (Std.alloc.vec.Vec.index (SliceIndexUsizeSlice α) b j) := core.slice.index.Slice.index.usize (a := a.slice) (b := b.slice) h e
theorem alloc.vec.Vec.index_mut.usize {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    V (RProd R (Back RId RVec R))
      (Std.alloc.vec.Vec.index_mut (SliceIndexUsizeSlice α) a i) (Std.alloc.vec.Vec.index_mut (SliceIndexUsizeSlice α) b j) := vec_index_mut (core.slice.index.Slice.index_mut.usize (a := a.slice) (b := b.slice) h e)
theorem core.slice.index.Slice.index.range {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    V (RSlice R) (Std.core.slice.index.Slice.index (SliceIndexRangeUsizeSlice α) a i) (Std.core.slice.index.Slice.index (SliceIndexRangeUsizeSlice α) b j) := by
  subst e; intro p q hp hq
  simp only [Std.core.slice.index.Slice.index, SliceIndexRangeUsizeSlice.index] at hp hq
  split at hp <;> split at hq <;> simp at hp hq
  subst hp hq; simpa [RSlice] using F2.slice h _ _
theorem core.slice.index.Slice.index_mut.range {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    V (RProd (RSlice R) (Back RSlice RSlice R))
      (Std.core.slice.index.Slice.index_mut (SliceIndexRangeUsizeSlice α) a i) (Std.core.slice.index.Slice.index_mut (SliceIndexRangeUsizeSlice α) b j) := by
  subst e; intro p q hp hq
  simp only [Std.core.slice.index.Slice.index_mut, SliceIndexRangeUsizeSlice.index_mut] at hp hq
  split at hp <;> split at hq <;> simp only [Result.ok.injEq, fail_not_ok] at hp hq
  subst hp hq
  refine ⟨by simpa [RSlice] using F2.slice h _ _, fun S hS u v huv => ?_⟩
  simpa [RSlice] using F2.setSlice (h.imp hS) _ huv
theorem alloc.vec.Vec.index.range {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    V (RSlice R) (Std.alloc.vec.Vec.index (SliceIndexRangeUsizeSlice α) a i) (Std.alloc.vec.Vec.index (SliceIndexRangeUsizeSlice α) b j) := core.slice.index.Slice.index.range (a := a.slice) (b := b.slice) h e
theorem alloc.vec.Vec.index_mut.range {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    V (RProd (RSlice R) (Back RSlice RVec R))
      (Std.alloc.vec.Vec.index_mut (SliceIndexRangeUsizeSlice α) a i) (Std.alloc.vec.Vec.index_mut (SliceIndexRangeUsizeSlice α) b j) := vec_index_mut (core.slice.index.Slice.index_mut.range (a := a.slice) (b := b.slice) h e)
theorem core.array.Array.index.range {n} {a b : Array α n} {i j} (h : RArr R a b) (e : i = j) :
    V (RSlice R) (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeUsizeSlice α)) a i)
      (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeUsizeSlice α)) b j) := core.slice.index.Slice.index.range (PR.Array.to_slice h) e

theorem core.slice.index.Slice.index.rangeTo {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    V (RSlice R) (Std.core.slice.index.Slice.index (SliceIndexRangeToUsizeSlice α) a i) (Std.core.slice.index.Slice.index (SliceIndexRangeToUsizeSlice α) b j) := by
  subst e; intro p q hp hq
  simp only [Std.core.slice.index.Slice.index, SliceIndexRangeToUsizeSlice.index] at hp hq
  split at hp <;> split at hq <;> simp at hp hq
  subst hp hq; simpa [RSlice] using List.forall₂_take _ h
theorem core.slice.index.Slice.index_mut.rangeTo {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    V (RProd (RSlice R) (Back RSlice RSlice R))
      (Std.core.slice.index.Slice.index_mut (SliceIndexRangeToUsizeSlice α) a i) (Std.core.slice.index.Slice.index_mut (SliceIndexRangeToUsizeSlice α) b j) := by
  subst e; intro p q hp hq
  simp only [Std.core.slice.index.Slice.index_mut, SliceIndexRangeToUsizeSlice.index_mut] at hp hq
  split at hp <;> split at hq <;> simp only [Result.ok.injEq, fail_not_ok] at hp hq
  subst hp hq
  refine ⟨by simpa [RSlice] using List.forall₂_take _ h, fun S hS u v huv => ?_⟩
  simpa [RSlice] using F2.setSlice (h.imp hS) _ huv
theorem alloc.vec.Vec.index.rangeTo {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    V (RSlice R) (Std.alloc.vec.Vec.index (SliceIndexRangeToUsizeSlice α) a i) (Std.alloc.vec.Vec.index (SliceIndexRangeToUsizeSlice α) b j) := core.slice.index.Slice.index.rangeTo (a := a.slice) (b := b.slice) h e
theorem core.array.Array.index.rangeTo {n} {a b : Array α n} {i j} (h : RArr R a b) (e : i = j) :
    V (RSlice R) (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeToUsizeSlice α)) a i)
      (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeToUsizeSlice α)) b j) := core.slice.index.Slice.index.rangeTo (PR.Array.to_slice h) e

theorem core.slice.index.Slice.index.rangeFrom {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    V (RSlice R) (Std.core.slice.index.Slice.index (SliceIndexRangeFromUsizeSlice α) a i) (Std.core.slice.index.Slice.index (SliceIndexRangeFromUsizeSlice α) b j) := by
  subst e; intro p q hp hq
  simp only [Std.core.slice.index.Slice.index, SliceIndexRangeFromUsizeSlice.index] at hp hq
  split at hp <;> split at hq <;> simp at hp hq
  subst hp hq; simpa [RSlice] using List.forall₂_drop _ h
theorem list_clone {f : α → Result α} {cl : α → Trace}
    (hc : ∀ a b, R a b → J R (f a) (cl a) (f b) (cl b)) {l l' : List α} (h : List.Forall₂ R l l') :
    ∀ {o o'}, List.clone f l = ok o → List.clone f l' = ok o' →
      Div (l.flatMap cl) (l'.flatMap cl) ∨ (l.flatMap cl = l'.flatMap cl ∧ List.Forall₂ R o.val o'.val) := by
  induction h with
  | nil =>
    rintro ⟨o, ho⟩ ⟨o', ho'⟩ - -
    obtain rfl := List.eq_nil_of_length_eq_zero ho
    obtain rfl := List.eq_nil_of_length_eq_zero ho'
    exact .inr ⟨rfl, .nil⟩
  | cons r _ ih =>
    intro o o' e e'
    simp only [List.clone, List.mapM_with_length] at e e'
    obtain ⟨⟨t, ht⟩, e1, e2⟩ := bind_eq_ok e
    obtain ⟨x, e3, e4⟩ := bind_eq_ok e2
    obtain ⟨⟨t', ht'⟩, e1', e2'⟩ := bind_eq_ok e'
    obtain ⟨x', e3', e4'⟩ := bind_eq_ok e2'
    obtain rfl := Result.ok_injective e4
    obtain rfl := Result.ok_injective e4'
    simp only [List.flatMap_cons]
    rcases hc _ _ r _ _ e3 e3' with d | ⟨q, rx⟩
    · exact .inl (d.append _ _)
    rw [q]
    rcases ih e1 e1' with d | ⟨q', rt⟩
    · exact .inl (d.prepend _)
    · exact .inr ⟨by rw [q'], .cons rx rt⟩

theorem slice_clone {f : α → Result α} {cl : α → Trace}
    (hc : ∀ a b, R a b → J R (f a) (cl a) (f b) (cl b)) {s s' : Slice α} (h : RSlice R s s') :
    J (RSlice R) (Slice.clone f s) (s.val.flatMap cl) (Slice.clone f s') (s'.val.flatMap cl) := by
  intro o o' e e'
  obtain ⟨t, e1, e2⟩ := bind_eq_ok e
  obtain ⟨t', e1', e2'⟩ := bind_eq_ok e'
  obtain rfl := Result.ok_injective e2
  obtain rfl := Result.ok_injective e2'
  simpa [RSlice] using list_clone hc h e1 e1'

theorem J.cons {β : Type} {S : Rel β} {m m' t t'} {x y : Ev} (e : x = y) (j : J S m t m' t') :
    J S m (x :: t) m' (y :: t') := J.pre (p := [x]) (p' := [y]) (by rw [e]) j

section clone
variable {c : core.clone.Clone α} {cl : α → Trace} {sz : ℕ}
  (hc : ∀ a b, R a b → J R (c.clone a) (cl a) (c.clone b) (cl b))
include hc
theorem core.array.CloneArray.clone {n} {a b : Array α n} (h : RArr R a b) :
    J (RArr R) (Std.core.array.CloneArray.clone c a) (Prim.core.array.CloneArray.clone c cl a)
      (Std.core.array.CloneArray.clone c b) (Prim.core.array.CloneArray.clone c cl b) := by
  intro o o' e e'
  obtain ⟨t, e1, e2⟩ := bind_eq_ok e
  obtain ⟨t', e1', e2'⟩ := bind_eq_ok e'
  obtain rfl := Result.ok_injective e2
  obtain rfl := Result.ok_injective e2'
  simpa [RArr, Prim.core.array.CloneArray.clone] using list_clone hc h e1 e1'
theorem alloc.vec.Vec.extend_from_slice {a b : alloc.vec.Vec α} {s s'} (h : RVec R a b) (r : RSlice R s s') :
    J (RVec R) (Std.alloc.vec.Vec.extend_from_slice c a s) (Prim.alloc.vec.Vec.extend_from_slice sz c cl a s)
      (Std.alloc.vec.Vec.extend_from_slice c b s') (Prim.alloc.vec.Vec.extend_from_slice sz c cl b s') := by
  refine J.cons (by rw [h.length_eq, r.length_eq]) fun o o' e e' => ?_
  simp only [Std.alloc.vec.Vec.extend_from_slice] at e e'
  split at e <;> split at e' <;> try simp only [fail_not_ok] at e e'
  split at e <;> split at e' <;> simp only [Result.ok.injEq, vis_not_ok, div_not_ok] at e e'
  subst e e'
  rename_i t ht t' ht'
  refine (slice_clone hc r t t' (by simpa using ht) (by simpa using ht')).imp id (And.imp id fun q => ?_)
  simpa [RVec] using List.rel_append h q
theorem alloc.slice.Slice.to_vec {s s' : Slice α} (r : RSlice R s s') :
    J (RVec R) (Std.alloc.slice.Slice.to_vec c s) (Prim.alloc.slice.Slice.to_vec sz c cl s)
      (Std.alloc.slice.Slice.to_vec c s') (Prim.alloc.slice.Slice.to_vec sz c cl s') := by
  refine J.cons (by rw [r.length_eq]) fun o o' e e' => ?_
  obtain ⟨t, e1, e2⟩ := bind_eq_ok e
  obtain ⟨t', e1', e2'⟩ := bind_eq_ok e'
  obtain rfl := Result.ok_injective e2
  obtain rfl := Result.ok_injective e2'
  exact slice_clone hc r _ _ e1 e1'
theorem alloc.vec.CloneVec.clone {a b : alloc.vec.Vec α} (h : RVec R a b) :
    J (RVec R) (Std.alloc.vec.CloneVec.clone c a) (Prim.alloc.vec.CloneVec.clone sz c cl a)
      (Std.alloc.vec.CloneVec.clone c b) (Prim.alloc.vec.CloneVec.clone sz c cl b) := alloc.slice.Slice.to_vec hc (s := a.slice) (s' := b.slice) h
theorem alloc.vec.Vec.resize {a b : alloc.vec.Vec α} {n m x y} (h : RVec R a b) (e : n = m) (r : R x y) :
    J (RVec R) (Std.alloc.vec.Vec.resize c a n x) (Prim.alloc.vec.Vec.resize sz c cl a n x)
      (Std.alloc.vec.Vec.resize c b m y) (Prim.alloc.vec.Vec.resize sz c cl b m y) := by
  subst e
  refine J.cons (by rw [h.length_eq]) <| J.cons rfl fun o o' e e' => ?_
  have key : ∀ z w, (n.val - b.val.length = 0 ∨ R z w) → List.Forall₂ R (a.val.resize n z) (b.val.resize n w) := fun z w rz => by
    simp only [List.resize, ge_iff_le, Nat.zero_le, if_true, h.length_eq]
    refine List.rel_append (List.forall₂_take _ h) ?_
    rcases rz with rz | rz
    · rw [rz]; exact .nil
    · exact F2.replicate _ rz
  have l : a.length = b.length := h.length_eq
  simp only [Std.alloc.vec.Vec.resize, l] at e e'
  rw [h.length_eq]
  split at e
  · rename_i hl
    rw [if_pos hl] at e'
    obtain rfl := Result.ok_injective e
    obtain rfl := Result.ok_injective e'
    have z : n.val - b.val.length = 0 := Nat.sub_eq_zero_of_le hl.le
    exact .inr ⟨by rw [z]; rfl, by simpa [RVec] using key x y (.inr r)⟩
  · rw [if_neg ‹_›] at e'
    obtain ⟨z, e1, e2⟩ := bind_eq_ok e
    obtain ⟨z', e1', e2'⟩ := bind_eq_ok e'
    obtain rfl := Result.ok_injective e2
    obtain rfl := Result.ok_injective e2'
    rcases hc _ _ r _ _ e1 e1' with d | ⟨d, rz⟩
    · cases k : n.val - b.val.length with
      | zero => exact .inr ⟨rfl, by simpa [RVec] using key z z' (.inl k)⟩
      | succ k => exact .inl (by simpa only [List.replicate_succ, List.flatMap_cons] using d.append _ _)
    · exact .inr ⟨by simp only [List.flatMap_replicate, d], by simpa [RVec] using key z z' (.inr rz)⟩
end clone
end NI

end Sylvanite.Leak
