import Sylvanite.Spec.Traced.Fwd
/-!
Composition rules for `F` and `Total`, and, in the namespace `OK`, that the library's slice, array and vector
operations that return on one input also return on a related one (`Ok`).
-/
open Aeneas Aeneas.Std Result sylvanite_core
set_option linter.dupNamespace false

namespace Sylvanite.Leak

section
variable {α β : Type} {R : Rel α} {S : Rel β}
theorem Simulates.of {X V : Type} {view : X → V} {f : X → Result α} {t : X → Trace} {s : X → Sim α}
    (h : ∀ x y, view x = view y → F Top (f x) (t x) (s y)) : Simulates view f t s := fun x y a e h' => by
  obtain ⟨b, hb, -⟩ := h x y e a [] h'
  exact ⟨b, by simpa using hb⟩
theorem Ok.ofEq {m m' : Result α} (h : m = m') : Ok m m' := fun a e => ⟨a, h ▸ e⟩
theorem Ok.ofTotal (m : Result α) {m' : Result α} (h : Total m') : Ok m m' := fun _ _ => h
theorem Total.ok (a : α) : Total (ok a) := ⟨a, rfl⟩
theorem Total.bind {m : Result α} {k : α → Result β} (h : Total m) (hk : ∀ a, Total (k a)) : Total (m >>= k) := by
  obtain ⟨a, rfl⟩ := h
  simpa using hk a
theorem Ok.bind {m m' : Result α} {k k' : α → Result β} (h : Ok m m') (hk : ∀ a, Total (k' a)) :
    Ok (m >>= k) (m' >>= k') := fun _ e => by
  obtain ⟨a, ha, -⟩ := bind_eq_ok e
  exact Total.bind (h a ha) hk
theorem Total.mapM {f : α → Result β} (h : ∀ a, Total (f a)) (l : List α) : Total (List.mapM_with_length f l) := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons a l ih => exact Total.bind ih fun _ => Total.bind (h a) fun _ => ⟨_, rfl⟩
theorem Total.slice {f : α → Result α} (h : ∀ a, Total (f a)) (s : Slice α) : Total (Slice.clone f s) :=
  Total.bind (Total.mapM h _) fun _ => Total.ok _
theorem F.onTrace {m t s} (j : F R m t s) (f : Trace → Trace) (h : pubs (f t) = pubs t) :
    F R m (f t) (Sim.onTrace f s) := fun a p e => by
  obtain ⟨b, hb, r⟩ := j a p e
  exact ⟨b, by simp [Sim.onTrace, h, hb], r⟩
theorem Total.vec {c : core.clone.Clone α} (h : ∀ a, Total (c.clone a)) (v) : Total (alloc.vec.CloneVec.clone c v) := Total.bind (Total.slice h _) fun _ => Total.ok _
theorem Total.array {c : core.clone.Clone α} {n} (h : ∀ a, Total (c.clone a)) (v : Array α n) :
    Total (core.array.CloneArray.clone c v) := Total.bind (Total.mapM h _) fun _ => Total.ok _
theorem F.mono {R' : Rel α} {m t s} (h : ∀ a b, R a b → R' a b) (j : F R m t s) : F R' m t s := fun a p e => (j a p e).imp fun _ => And.imp id (h _ _)
theorem F.castR {m t s s'} (h : s = s') (j : F R m t s) : F R m t s' := h ▸ j
theorem F.prim {m t m' t'} (j : J R m t m' t') (q : pubs t = []) (o : Ok m m') : F R m t (Sim.prim m' t') := fun a p e => by
  obtain ⟨b, hb⟩ := o a e
  obtain ⟨rfl, r⟩ := (j a b e hb).resolve_left (Div.loud q)
  exact ⟨b, by simp [Sim.prim, hb, q], r⟩
theorem F.arith [Inhabited α] {m t m' t'} (j : J R m t m' t') (q : pubs t = []) (o : Ok m m') :
    F R m t (Sim.arith m' t') := fun a p e => by
  obtain ⟨b, hb⟩ := o a e
  obtain ⟨rfl, r⟩ := (j a b e hb).resolve_left (Div.loud q)
  exact ⟨b, by simp [Sim.arith, hb, q, Option.ofResult], r⟩
theorem F.arithTop [Inhabited α] (m m' : Result α) {t t'} (e : t = t') (q : pubs t = []) :
    F Top m t (Sim.arith m' t') := fun a p _ => ⟨_, by subst e; simp only [Sim.arith, q, List.nil_append]; rfl, trivial⟩
theorem F.fail (e : Error) (t) (s : Sim α) : F Bot (fail e) t s := fun _ _ h => absurd h fail_not_ok
theorem F.pre {p p' m t s} (h : p = p') (q : pubs p = []) (j : F R m t s) : F R m (Tr.pre p t) (Sim.pre p' s) := by
  subst h
  exact j.onTrace _ (by simp [Tr.pre, q])
theorem F.arm (i : ℕ) {m t s} (j : F R m t s) : F R m (Tr.arm i t) (Sim.arm i s) := j.onTrace _ rfl
theorem F.call {m t s} (j : F R m t s) : F R m (Tr.call t) (Sim.call s) := j.onTrace _ (by simp [Tr.call, pubs])
theorem F.bind {m t s} {k : α → Result β} {u : α → Trace} {k' : α → Sim β} (j : F R m t s)
    (h : ∀ a b, R a b → F S (k a) (u a) (k' b)) : F S (m >>= k) (Tr.seq t m u) (Sim.bind s k') := fun c p e => by
  obtain ⟨a, ha, hk⟩ := bind_eq_ok e
  obtain ⟨b, hb, r⟩ := j a (pubs (u a) ++ p) ha
  obtain ⟨d, hd, r'⟩ := h a b r c p hk
  exact ⟨d, by simp [Tr.seq, ha, Sim.bind, hb, hd], r'⟩
theorem F.bindEq {m t s} {k : α → Result β} {u : α → Trace} {k' : α → Sim β} (j : F Eq m t s)
    (h : ∀ a, F S (k a) (u a) (k' a)) : F S (m >>= k) (Tr.seq t m u) (Sim.bind s k') := j.bind fun a _ e => e ▸ h a
theorem F.bindLift {v v' : α} {k : α → Result β} {u : α → Trace} {k' : α → Sim β} (h : F S (k v) (u v) (k' v')) :
    F S (lift v >>= k) (Tr.seq [.op] (lift v) u) (Sim.bind (Sim.prim (lift v') [.op]) k') := fun c p e => by
  obtain ⟨a, ha, hk⟩ := bind_eq_ok e
  obtain rfl := Result.ok_injective ha
  obtain ⟨d, hd, r'⟩ := h c p hk
  refine ⟨d, ?_, r'⟩
  have : pubs (Ev.op :: u v) = pubs (u v) := rfl
  simp [Tr.seq, lift, Sim.bind, Sim.prim, this, hd]
theorem F.ite {c c' : Prop} [Decidable c] [Decidable c'] {a b : Result α} {ta tb : Trace} {sa sb : Sim α}
    (h : c = c') (ja : F R a ta sa) (jb : F R b tb sb) : F R (ite c a b) (ite c ta tb) (ite c' sa sb) := by
  subst h
  by_cases hc : c <;> simp only [hc, if_true, if_false] <;> assumption
theorem F.loop {body : α → Result (ControlFlow α β)} {bt : α → Trace} {bs : α → Sim (ControlFlow α β)} {x x' : α}
    (h : ∀ a b, R a b → F (RCF R S) (body a) (bt a) (bs b)) (r : R x x') :
    F S (loop body x) (Tr.loop body bt x) (Sim.loop bs x') := fun y p e => by
  obtain ⟨xs, hi⟩ := Iter.of_ok e
  rw [hi.tr]
  suffices ∀ x' t, R x x' → ∃ b, Std.loop (fun s : α × Trace × Tape => bs s.1 s.2.2 >>= fun
      | (.cont y, t, p) => ok (.cont (y, s.2.1 ++ t, p))
      | (.done y, t, p) => ok (.done (y, s.2.1 ++ t, p))) (x', t, pubs (xs.flatMap bt) ++ p) =
      ok (b, t ++ xs.flatMap bt, p) ∧ S y b from this x' [] r
  clear r e
  induction hi with
  | @done x y hb =>
    intro x' t r
    obtain ⟨c, hc, rc⟩ := h x x' r _ p hb
    cases c with
    | cont _ => exact rc.elim
    | done z => exact ⟨z, by rw [Std.loop.eq_def]; simp [hc], rc⟩
  | @cont x x1 xs y hb _ ih =>
    intro x' t r
    obtain ⟨c, hc, rc⟩ := h x x' r _ (pubs (xs.flatMap bt) ++ p) hb
    cases c with
    | done _ => exact rc.elim
    | cont z =>
      obtain ⟨b, e, rb⟩ := ih z (t ++ bt x) rc
      refine ⟨b, ?_, rb⟩
      rw [Std.loop.eq_def]
      simp only [List.flatMap_cons, pubs_append, List.append_assoc, hc, bind_tc_ok, bind_ok]
      simpa using e
theorem F.public64 (x : U64) : F Eq (sylvanite_ct.public64 x) (Prim.sylvanite_ct.public64 x) Sim.public64 := fun a p e => by
  obtain rfl := Result.ok_injective e
  exact ⟨_, by simp [Prim.sylvanite_ct.public64, pubs, Sim.public64, Sim.next, word_val], rfl⟩
theorem F.public_bool (x : Bool) :
    F Eq (sylvanite_ct.public_bool x) (Prim.sylvanite_ct.public_bool x) Sim.public_bool := fun a p e => by
  obtain rfl := Result.ok_injective e
  exact ⟨_, by cases x <;> simp [Prim.sylvanite_ct.public_bool, pubs, Sim.public_bool, Sim.next], rfl⟩
theorem F.public_slice {ty} {x : Slice (UScalar ty)} {k : Unit → Result β} {u : Unit → Trace}
    {k' : Slice (UScalar ty) → Sim β} (h : F S (k ()) (u ()) (k' x)) :
    F S (sylvanite_ct.public_slice x >>= k) (Tr.seq (Prim.sylvanite_ct.public_slice x) (sylvanite_ct.public_slice x) u)
      (Sim.bind (Sim.public_slice ty) k') := fun c p e => by
  obtain ⟨d, hd, r⟩ := h c p (by simpa [sylvanite_ct.public_slice] using e)
  refine ⟨d, ?_, r⟩
  have hx : (x.val.map Word.word).map Sim.word = x.val := by
    simp [Word.word, Function.comp_def, word_val]
  have hp : pubs (Ev.pub (x.val.map Word.word) :: u ()) = x.val.map Word.word :: pubs (u ()) := rfl
  simp [Tr.seq, sylvanite_ct.public_slice, Prim.sylvanite_ct.public_slice, hp, Sim.bind, Sim.public_slice,
    Sim.next, hx, hd]
theorem F.given {m : Result α} {b} (t) (h : ∀ a, m = ok a → R a b) : F R m t (Sim.given b t) :=
  fun a p e => ⟨b, by simp [Sim.given], h a e⟩
theorem SimulatesTo.of {X V W : Type} {view : X → V} {out : α → W} {f : X → Result α} {t : X → Trace} {s : X → Sim α}
    (h : ∀ x y, view x = view y → F (fun a b => out a = out b) (f x) (t x) (s y)) : SimulatesTo view out f t s :=
  fun x y a e ha => by simpa using h x y e a [] ha
end

/-! A library function that returns in the first run returns in the second. -/
namespace OK
variable {α : Type} {R : Rel α}
open core.slice.index
theorem Slice.index_usize {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) : Ok (a.index_usize i) (b.index_usize j) := by
  subst e
  intro o ho
  have := h.length_eq
  unfold Std.Slice.index_usize at *
  split at ho <;> split <;> simp_all
theorem Slice.index_mut_usize {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) : Ok (a.index_mut_usize i) (b.index_mut_usize j) := Ok.bind (Slice.index_usize h e) fun _ => Total.ok _
theorem Slice.update {a b : Slice α} {i j x y} (h : RSlice R a b) (e : i = j) : Ok (a.update i x) (b.update j y) := by
  subst e
  intro o ho
  have := h.length_eq
  unfold Std.Slice.update at *
  split at ho <;> split <;> simp_all
theorem Array.index_usize {n} {a b : Array α n} {i j} (e : i = j) : Ok (a.index_usize i) (b.index_usize j) := by
  subst e
  intro o ho
  have := a.property.trans b.property.symm
  unfold Std.Array.index_usize at *
  split at ho <;> split <;> simp_all
theorem Array.index_mut_usize {n} {a b : Array α n} {i j} (e : i = j) : Ok (a.index_mut_usize i) (b.index_mut_usize j) := Ok.bind (Array.index_usize e) fun _ => Total.ok _
theorem Array.update {n} {a b : Array α n} {i j x y} (e : i = j) : Ok (a.update i x) (b.update j y) := by
  subst e
  intro o ho
  have := a.property.trans b.property.symm
  unfold Std.Array.update at *
  split at ho <;> split <;> simp_all
theorem core.slice.Slice.split_at {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    Ok (Std.core.slice.Slice.split_at a i) (Std.core.slice.Slice.split_at b j) := by
  subst e
  intro o ho
  have := h.length_eq
  unfold Std.core.slice.Slice.split_at at *
  split at ho
  · rename_i hl
    rw [dif_pos (show i.val ≤ b.val.length from this ▸ hl)]; exact ⟨_, rfl⟩
  · simp at ho
theorem core.slice.Slice.split_at_mut {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    Ok (Std.core.slice.Slice.split_at_mut a i) (Std.core.slice.Slice.split_at_mut b j) := by
  subst e
  intro o ho
  have := h.length_eq
  unfold Std.core.slice.Slice.split_at_mut at *
  split at ho
  · rename_i hl
    rw [dif_pos (show i.val ≤ b.val.length from this ▸ hl)]; exact ⟨_, rfl⟩
  · simp at ho
theorem core.slice.Slice.copy_from_slice {c} {a b s s' : Slice α} (h : RSlice R a b) (h' : RSlice R s s') :
    Ok (Std.core.slice.Slice.copy_from_slice c a s) (Std.core.slice.Slice.copy_from_slice c b s') := by
  intro o ho
  unfold Std.core.slice.Slice.copy_from_slice at *
  rw [PR.Slice.len h, PR.Slice.len h'] at ho
  split at ho <;> simp_all
theorem alloc.vec.Vec.push {a b : alloc.vec.Vec α} {x y} (h : RVec R a b) : Ok (a.push x) (b.push y) := by
  intro o ho
  have := h.length_eq
  unfold Std.alloc.vec.Vec.push at *
  dsimp only at ho ⊢
  split at ho
  · rw [dif_pos (by rwa [← this])]; exact ⟨_, rfl⟩
  · simp at ho
theorem core.slice.index.Slice.index.usize {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    Ok (Std.core.slice.index.Slice.index (SliceIndexUsizeSlice α) a i) (Std.core.slice.index.Slice.index (SliceIndexUsizeSlice α) b j) := Slice.index_usize h e
theorem alloc.vec.Vec.index.usize {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    Ok (Std.alloc.vec.Vec.index (SliceIndexUsizeSlice α) a i) (Std.alloc.vec.Vec.index (SliceIndexUsizeSlice α) b j) := core.slice.index.Slice.index.usize (a := a.slice) (b := b.slice) h e
theorem core.array.Array.index.usize {n} {a b : Array α n} {i j} (e : i = j) :
    Ok (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexUsizeSlice α)) a i)
      (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexUsizeSlice α)) b j) := core.slice.index.Slice.index.usize (PR.Array.to_slice (RArr.ofTop a b trivial)) e
theorem core.slice.index.Slice.index_mut.usize {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    Ok (Std.core.slice.index.Slice.index_mut (SliceIndexUsizeSlice α) a i) (Std.core.slice.index.Slice.index_mut (SliceIndexUsizeSlice α) b j) := Slice.index_mut_usize h e
theorem alloc.vec.Vec.index_mut.usize {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    Ok (Std.alloc.vec.Vec.index_mut (SliceIndexUsizeSlice α) a i) (Std.alloc.vec.Vec.index_mut (SliceIndexUsizeSlice α) b j) := Ok.bind (core.slice.index.Slice.index_mut.usize (a := a.slice) (b := b.slice) h e) fun _ => Total.ok _
theorem core.array.Array.index_mut.usize {n} {a b : Array α n} {i j} (e : i = j) :
    Ok (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice (SliceIndexUsizeSlice α)) a i)
      (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice (SliceIndexUsizeSlice α)) b j) := Ok.bind (core.slice.index.Slice.index_mut.usize (PR.Array.to_slice (RArr.ofTop a b trivial)) e) fun _ => Total.ok _
theorem core.slice.index.Slice.index.range {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    Ok (Std.core.slice.index.Slice.index (SliceIndexRangeUsizeSlice α) a i) (Std.core.slice.index.Slice.index (SliceIndexRangeUsizeSlice α) b j) := by
  subst e
  intro o ho
  have := h.length_eq
  simp only [Std.core.slice.index.Slice.index, SliceIndexRangeUsizeSlice.index] at *
  split at ho <;> simp_all
theorem alloc.vec.Vec.index.range {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    Ok (Std.alloc.vec.Vec.index (SliceIndexRangeUsizeSlice α) a i) (Std.alloc.vec.Vec.index (SliceIndexRangeUsizeSlice α) b j) := core.slice.index.Slice.index.range (a := a.slice) (b := b.slice) h e
theorem core.array.Array.index.range {n} {a b : Array α n} {i j} (e : i = j) :
    Ok (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeUsizeSlice α)) a i)
      (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeUsizeSlice α)) b j) := core.slice.index.Slice.index.range (PR.Array.to_slice (RArr.ofTop a b trivial)) e
theorem core.slice.index.Slice.index_mut.range {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    Ok (Std.core.slice.index.Slice.index_mut (SliceIndexRangeUsizeSlice α) a i) (Std.core.slice.index.Slice.index_mut (SliceIndexRangeUsizeSlice α) b j) := by
  subst e
  intro o ho
  have := h.length_eq
  simp only [Std.core.slice.index.Slice.index_mut, SliceIndexRangeUsizeSlice.index_mut] at *
  split at ho <;> simp_all
theorem alloc.vec.Vec.index_mut.range {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    Ok (Std.alloc.vec.Vec.index_mut (SliceIndexRangeUsizeSlice α) a i) (Std.alloc.vec.Vec.index_mut (SliceIndexRangeUsizeSlice α) b j) := Ok.bind (core.slice.index.Slice.index_mut.range (a := a.slice) (b := b.slice) h e) fun _ => Total.ok _
theorem core.array.Array.index_mut.range {n} {a b : Array α n} {i j} (e : i = j) :
    Ok (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice (SliceIndexRangeUsizeSlice α)) a i)
      (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice (SliceIndexRangeUsizeSlice α)) b j) := Ok.bind (core.slice.index.Slice.index_mut.range (PR.Array.to_slice (RArr.ofTop a b trivial)) e) fun _ => Total.ok _
theorem core.slice.index.Slice.index.rangeTo {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    Ok (Std.core.slice.index.Slice.index (SliceIndexRangeToUsizeSlice α) a i) (Std.core.slice.index.Slice.index (SliceIndexRangeToUsizeSlice α) b j) := by
  subst e
  intro o ho
  have := h.length_eq
  simp only [Std.core.slice.index.Slice.index, SliceIndexRangeToUsizeSlice.index] at *
  split at ho <;> simp_all
theorem alloc.vec.Vec.index.rangeTo {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    Ok (Std.alloc.vec.Vec.index (SliceIndexRangeToUsizeSlice α) a i) (Std.alloc.vec.Vec.index (SliceIndexRangeToUsizeSlice α) b j) := core.slice.index.Slice.index.rangeTo (a := a.slice) (b := b.slice) h e
theorem core.array.Array.index.rangeTo {n} {a b : Array α n} {i j} (e : i = j) :
    Ok (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeToUsizeSlice α)) a i)
      (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeToUsizeSlice α)) b j) := core.slice.index.Slice.index.rangeTo (PR.Array.to_slice (RArr.ofTop a b trivial)) e
theorem core.slice.index.Slice.index_mut.rangeTo {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    Ok (Std.core.slice.index.Slice.index_mut (SliceIndexRangeToUsizeSlice α) a i) (Std.core.slice.index.Slice.index_mut (SliceIndexRangeToUsizeSlice α) b j) := by
  subst e
  intro o ho
  have := h.length_eq
  simp only [Std.core.slice.index.Slice.index_mut, SliceIndexRangeToUsizeSlice.index_mut] at *
  split at ho <;> simp_all
theorem alloc.vec.Vec.index_mut.rangeTo {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    Ok (Std.alloc.vec.Vec.index_mut (SliceIndexRangeToUsizeSlice α) a i) (Std.alloc.vec.Vec.index_mut (SliceIndexRangeToUsizeSlice α) b j) := Ok.bind (core.slice.index.Slice.index_mut.rangeTo (a := a.slice) (b := b.slice) h e) fun _ => Total.ok _
theorem core.array.Array.index_mut.rangeTo {n} {a b : Array α n} {i j} (e : i = j) :
    Ok (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice (SliceIndexRangeToUsizeSlice α)) a i)
      (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice (SliceIndexRangeToUsizeSlice α)) b j) := Ok.bind (core.slice.index.Slice.index_mut.rangeTo (PR.Array.to_slice (RArr.ofTop a b trivial)) e) fun _ => Total.ok _
theorem core.slice.index.Slice.index.rangeFrom {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    Ok (Std.core.slice.index.Slice.index (SliceIndexRangeFromUsizeSlice α) a i) (Std.core.slice.index.Slice.index (SliceIndexRangeFromUsizeSlice α) b j) := by
  subst e
  intro o ho
  have := h.length_eq
  simp only [Std.core.slice.index.Slice.index, SliceIndexRangeFromUsizeSlice.index] at *
  split at ho <;> simp_all
theorem alloc.vec.Vec.index.rangeFrom {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    Ok (Std.alloc.vec.Vec.index (SliceIndexRangeFromUsizeSlice α) a i) (Std.alloc.vec.Vec.index (SliceIndexRangeFromUsizeSlice α) b j) := core.slice.index.Slice.index.rangeFrom (a := a.slice) (b := b.slice) h e
theorem core.array.Array.index.rangeFrom {n} {a b : Array α n} {i j} (e : i = j) :
    Ok (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeFromUsizeSlice α)) a i)
      (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeFromUsizeSlice α)) b j) := core.slice.index.Slice.index.rangeFrom (PR.Array.to_slice (RArr.ofTop a b trivial)) e
theorem core.slice.index.Slice.index_mut.rangeFrom {a b : Slice α} {i j} (h : RSlice R a b) (e : i = j) :
    Ok (Std.core.slice.index.Slice.index_mut (SliceIndexRangeFromUsizeSlice α) a i) (Std.core.slice.index.Slice.index_mut (SliceIndexRangeFromUsizeSlice α) b j) := by
  subst e
  intro o ho
  have := h.length_eq
  simp only [Std.core.slice.index.Slice.index_mut, SliceIndexRangeFromUsizeSlice.index_mut] at *
  split at ho <;> simp_all
theorem alloc.vec.Vec.index_mut.rangeFrom {a b : alloc.vec.Vec α} {i j} (h : RVec R a b) (e : i = j) :
    Ok (Std.alloc.vec.Vec.index_mut (SliceIndexRangeFromUsizeSlice α) a i) (Std.alloc.vec.Vec.index_mut (SliceIndexRangeFromUsizeSlice α) b j) := Ok.bind (core.slice.index.Slice.index_mut.rangeFrom (a := a.slice) (b := b.slice) h e) fun _ => Total.ok _
theorem core.array.Array.index_mut.rangeFrom {n} {a b : Array α n} {i j} (e : i = j) :
    Ok (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice (SliceIndexRangeFromUsizeSlice α)) a i)
      (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice (SliceIndexRangeFromUsizeSlice α)) b j) := Ok.bind (core.slice.index.Slice.index_mut.rangeFrom (PR.Array.to_slice (RArr.ofTop a b trivial)) e) fun _ => Total.ok _
section
variable {c : core.clone.Clone α} (hc : ∀ a, Total (c.clone a))
include hc
theorem core.array.CloneArray.clone {n} {a b : Array α n} :
    Ok (Std.core.array.CloneArray.clone c a) (Std.core.array.CloneArray.clone c b) := Ok.ofTotal _ (Total.array hc _)
theorem alloc.vec.CloneVec.clone {a b} : Ok (Std.alloc.vec.CloneVec.clone c a) (Std.alloc.vec.CloneVec.clone c b) := Ok.ofTotal _ (Total.vec hc _)
theorem alloc.slice.Slice.to_vec {a b} : Ok (Std.alloc.slice.Slice.to_vec c a) (Std.alloc.slice.Slice.to_vec c b) := Ok.ofTotal _ (Total.bind (Total.slice hc _) fun _ => Total.ok _)
theorem alloc.vec.from_elem {x y n m} : Ok (Std.alloc.vec.from_elem c x n) (Std.alloc.vec.from_elem c y m) := Ok.ofTotal _ (Total.bind (Total.mapM hc _) fun _ => Total.ok _)
theorem alloc.vec.Vec.resize {a b n m x y} : Ok (Std.alloc.vec.Vec.resize c a n x) (Std.alloc.vec.Vec.resize c b m y) := Ok.ofTotal _ (by
  unfold Std.alloc.vec.Vec.resize
  split
  · exact Total.ok _
  · exact Total.bind (hc _) fun _ => Total.ok _)
theorem core.slice.Slice.fill {a b x y} : Ok (Std.core.slice.Slice.fill c a x) (Std.core.slice.Slice.fill c b y) := Ok.ofTotal _ (Total.bind (Total.mapM (fun _ => hc _) _) fun _ => Total.ok _)
theorem alloc.vec.Vec.extend_from_slice {a b s s'} (h : RVec R a b) (r : RSlice R s s') :
    Ok (Std.alloc.vec.Vec.extend_from_slice c a s) (Std.alloc.vec.Vec.extend_from_slice c b s') := by
  intro o ho
  have h1 := h.length_eq
  have h2 := r.length_eq
  obtain ⟨w, hw⟩ := Total.slice hc s'
  unfold Std.alloc.vec.Vec.extend_from_slice at *
  split at ho
  · rename_i hl
    rw [dif_pos (show b.val.length + s'.val.length ≤ _ from h1 ▸ h2 ▸ hl)]
    split <;> simp_all
  · simp at ho
end
theorem core.result.Result.Insts.CoreOpsTry.branch {α ε : Type} {a b : core.result.Result α ε} :
    Ok (Std.core.result.Result.Insts.CoreOpsTry.branch a) (Std.core.result.Result.Insts.CoreOpsTry.branch b) :=
  Ok.ofTotal _ (by cases b <;> exact Total.ok _)
theorem core.result.Result.is_ok {α ε : Type} {a b : core.result.Result α ε} :
    Ok (Std.core.result.Result.is_ok a) (Std.core.result.Result.is_ok b) :=
  Ok.ofTotal _ (by cases b <;> exact Total.ok _)
end OK

theorem PairF.f_new (p : PairF) : 
    F p.RS (p.o.new ) (p.d.1 ) (p.sd.1 ) :=
  F.prim (p.new  ) (p.q_new ) (p.ok_new  )
theorem PairF.f_absorb (p : PairF) : ∀ h h' x x', p.RS h h' → RSlice Top x x' → 
    F p.RS (p.o.absorb h x) (p.d.2.1 h x) (p.sd.2.1 h' x') :=
  fun h h' x x' h1_ h2_ => F.prim (p.absorb h h' x x' h1_ h2_) (p.q_absorb h x) (p.ok_absorb h h' x x' h1_ h2_)
theorem PairF.f_absorb_word (p : PairF) : ∀ h h' x x', p.RS h h' → 
    F p.RS (p.o.absorb_word h x) (p.d.2.2.1 h x) (p.sd.2.2.1 h' x') :=
  fun h h' x x' h1_ => F.prim (p.absorb_word h h' x x' h1_) (p.q_absorb_word h x) (p.ok_absorb_word h h' x x' h1_)
theorem PairF.f_finish (p : PairF) : ∀ h h', p.RS h h' → 
    F p.RR (p.o.finish h) (p.d.2.2.2.1 h) (p.sd.2.2.2.1 h') :=
  fun h h' h1_ => F.prim (p.finish h h' h1_) (p.q_finish h) (p.ok_finish h h' h1_)
theorem PairF.f_block (p : PairF) : ∀ h h', p.RS h h' → 
    F Top (p.o.block h) (p.d.2.2.2.2.1 h) (p.sd.2.2.2.2.1 h') :=
  fun h h' h1_ => F.prim (p.block h h' h1_) (p.q_block h) (p.ok_block h h' h1_)
theorem PairF.f_squeeze (p : PairF) : ∀ h h' x x', p.RR h h' → RSlice Top x x' → 
    F (RProd p.RR (RSlice Top)) (p.o.squeeze h x) (p.d.2.2.2.2.2.1 h x) (p.sd.2.2.2.2.2.1 h' x') :=
  fun h h' x x' h1_ h2_ => F.prim (p.squeeze h h' x x' h1_ h2_) (p.q_squeeze h x) (p.ok_squeeze h h' x x' h1_ h2_)
theorem PairF.f_hash_block (p : PairF) : ∀ t t' a a' b b', RSlice Top a a' → RSlice Top b b' → 
    F Top (p.o.hash_block t a b) (p.d.2.2.2.2.2.2.1 t a b) (p.sd.2.2.2.2.2.2.1 t' a' b') :=
  fun t t' a a' b b' h1_ h2_ => F.prim (p.hash_block t t' a a' b b' h1_ h2_) (p.q_hash_block t a b) (p.ok_hash_block t t' a a' b b' h1_ h2_)
theorem PairF.f_hash4 (p : PairF) : ∀ t t' a a', RSlice Top a a' → 
    F Top (p.o.hash4 t a) (p.d.2.2.2.2.2.2.2.1 t a) (p.sd.2.2.2.2.2.2.2.1 t' a') :=
  fun t t' a a' h1_ => F.prim (p.hash4 t t' a a' h1_) (p.q_hash4 t a) (p.ok_hash4 t t' a a' h1_)
theorem PairF.f_block4 (p : PairF) : ∀ t t' a a' b b' c c', 
    F Top (p.o.block4 t a b c) (p.d.2.2.2.2.2.2.2.2.1 t a b c) (p.sd.2.2.2.2.2.2.2.2.1 t' a' b' c') :=
  fun t t' a a' b b' c c'  => F.prim (p.block4 t t' a a' b b' c c' ) (p.q_block4 t a b c) (p.ok_block4 t t' a a' b b' c c' )

end Sylvanite.Leak
