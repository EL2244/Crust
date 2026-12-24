import Refine.GyreHelped.Statement.Store
import Refine.GyreHelped.Proof.Base
/-! # Strings of equal parts, and the loops that write and read them -/
noncomputable section
namespace Refine.GyreHelped.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Classical
open gyre_helped

/-- n bytes from the place a. -/
def cut (b : Bytes) (a n : ℕ) : Bytes := (b.drop a).take n
theorem cut_add (b : Bytes) (a m n : ℕ) : cut b a (m + n) = cut b a m ++ cut b (a + m) n := by
  simp only [cut]; rw [List.take_add, List.drop_drop]
theorem cut_length {b : Bytes} {a n : ℕ} (h : a + n ≤ b.length) : (cut b a n).length = n := by
  rw [cut, List.length_take, List.length_drop]; omega
theorem cut_one {x : List U8} {a : ℕ} (h : a < x.length) : cut (bytes x) a 1 = [byte x[a]] := by
  rw [cut, ← bytes_drop, ← bytes_take, List.drop_eq_getElem_cons h]; rfl
theorem cut_slice (x : List U8) (a b : ℕ) : bytes (x.slice a b) = cut (bytes x) a (b - a) := by
  rw [List.slice, bytes_take, bytes_drop]; rfl
theorem flat_cut {T : Type} [Inhabited T] {f : T → Bytes} {b : Bytes} {a w : ℕ} : ∀ {n} {l : List T}, l.length = n →
    (∀ j < n, f l[j]! = cut b (a + w * j) w) → l.flatMap f = cut b a (w * n) := by
  intro n l hl h
  subst hl
  induction l using List.reverseRecOn with
  | nil => simp [cut]
  | append_singleton l v ih =>
    have last := h l.length (by simp)
    rw [getElem!_pos _ _ (by simp), List.getElem_concat_length rfl] at last
    rw [List.flatMap_append, List.flatMap_singleton, last, List.length_append, List.length_singleton, Nat.mul_succ, cut_add, ih fun j hj => ?_]
    rw [← h j (by simp; omega), getElem!_pos l j hj, getElem!_pos (l ++ [v]) j (by simp; omega), List.getElem_append_left hj]
theorem flat_length {T : Type} {f : T → Bytes} {w : ℕ} : ∀ {l : List T}, (∀ a ∈ l, (f a).length = w) → (l.flatMap f).length = w * l.length
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a (by simp), flat_length fun b m => h b (by simp [m]), List.length_cons]; ring
theorem flat_inj {T : Type} {f : T → Bytes} {w : ℕ} {G : T → Prop} (len : ∀ a, G a → (f a).length = w)
    (inj : ∀ a b, G a → G b → f a = f b → a = b) : ∀ {l l' : List T}, l.length = l'.length → (∀ a ∈ l, G a) → (∀ a ∈ l', G a) →
    l.flatMap f = l'.flatMap f → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: l, b :: l', h, g, g', e => by
    obtain ⟨e1, e2⟩ := List.append_inj e ((len a (g a (by simp))).trans (len b (g' b (by simp))).symm)
    rw [inj a b (g a (by simp)) (g' b (by simp)) e1,
      flat_inj len inj (by simpa using h) (fun c m => g c (by simp [m])) (fun c m => g' c (by simp [m])) e2]
theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (e : le n a = le n b) : a = b := by
  have := congrArg number e
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- Values under 2 ^ 24. -/
def Low (l : List U32) : Prop := ∀ v ∈ l, v.val < 256 ^ 3
/-- n elements with such values. -/
def Row (n : ℕ) (l : List (extension.Ext 11#usize)) : Prop := l.length = n ∧ ∀ a ∈ l, Low a.val
theorem triples_length (l : List U32) : (triples l).length = 3 * l.length := flat_length fun _ _ => le_length ..
theorem elements_length (l : List (extension.Ext 11#usize)) : (elements l).length = 33 * l.length :=
  flat_length fun a _ => by rw [triples_length]; simp
theorem lists_length {n l} (h : ∀ v ∈ l, Row n v.val) : (lists l).length = 33 * n * l.length :=
  flat_length fun v m => by rw [elements_length, (h v m).1]
theorem strings_length (l : List (Array U8 32#usize)) : (strings l).length = 32 * l.length := flat_length fun a _ => by simp
theorem triples_inj {l l'} (h : l.length = l'.length) (g : Low l) (g' : Low l') (e : triples l = triples l') : l = l' :=
  flat_inj (w := 3) (fun _ _ => le_length ..) (fun _ _ a b e => UScalar.eq_of_val_eq (le_inj a b e)) h g g' e
theorem elements_inj {n l l'} (g : Row n l) (g' : Row n l') (e : elements l = elements l') : l = l' :=
  flat_inj (w := 33) (G := fun a => Low a.val) (fun a _ => by rw [triples_length]; simp)
    (fun a b x y e => Aeneas.Std.Array.ext a b (triples_inj (by simp) x y e)) (g.1.trans g'.1.symm) g.2 g'.2 e
theorem lists_inj {n l l'} (h : l.length = l'.length) (g : ∀ v ∈ l, Row n v.val) (g' : ∀ v ∈ l', Row n v.val) (e : lists l = lists l') : l = l' :=
  flat_inj (w := 33 * n) (G := fun v => Row n v.val) (fun v x => by rw [elements_length, x.1])
    (fun a b x y e => alloc.vec.Vec.ext a b (elements_inj x y e)) h g g' e
theorem strings_inj {l l'} (h : l.length = l'.length) (e : strings l = strings l') : l = l' :=
  flat_inj (w := 32) (G := fun _ => True) (fun a _ => by simp) (fun a b _ _ e => Aeneas.Std.Array.ext a b (bytes_injective e)) h
    (fun _ _ => trivial) (fun _ _ => trivial) e

theorem put_loop {T : Type} (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (f : T → Bytes) (x : List T) (n : Usize) (hn : n.val = x.length) (out : alloc.vec.Vec U8)
    (h : out.val.length + (x.flatMap f).length ≤ Usize.max)
    (turn : ∀ (i : Usize) it it' (o : alloc.vec.Vec U8) (hi : i.val < x.length), nextOf it = ok (some i, it') →
      o.val.length + (f x[i.val]).length ≤ Usize.max → body (it, o) ⦃ r => ∃ o', r = cont (it', o') ∧ bytes o'.val = bytes o.val ++ f x[i.val] ⦄)
    (stop : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = done o ⦄) :
    loop body (⟨0#usize, n⟩, out) ⦃ o => bytes o.val = bytes out.val ++ x.flatMap f ⦄ := by
  refine index_loop body (fun k o => bytes o.val = bytes out.val ++ (x.take k).flatMap f) _ _ n out (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < x.length := hn ▸ hi
    have step : (x.take (i.val + 1)).flatMap f = (x.take i.val).flatMap f ++ f x[i.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.flatMap_append, List.flatMap_singleton]
    have le : ((x.take (i.val + 1)).flatMap f).length ≤ (x.flatMap f).length := by
      conv_rhs => rw [← List.take_append_drop (i.val + 1) x, List.flatMap_append, List.length_append]
      omega
    have lo := congrArg List.length ho
    rw [step, List.length_append] at le
    rw [List.length_append, bytes_length, bytes_length] at lo
    exact spec_mono (turn i it it' o hi e (by omega)) fun r ⟨o', e1, e2⟩ => ⟨o', e1, by rw [e2, ho, step, List.append_assoc]⟩
  · intro it it' o e ho
    exact spec_mono (stop it it' o e) fun r hr => ⟨o, hr, by rwa [hn, List.take_length] at ho⟩
theorem fill_loop {T : Type} [Inhabited T] {N : Usize} (body : Span × Array T N → Result (ControlFlow (Span × Array T N) (Array T N)))
    (P : ℕ → T → Prop) (s : Array T N)
    (turn : ∀ (i : Usize) it it' (x : Array T N), i.val < N.val → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ v x', P i.val v ∧ x'.val = x.val.set i.val v ∧ r = .cont (it', x') ⦄)
    (stop : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, N⟩, s) ⦃ r => ∀ j < N.val, P j r.val[j]! ⦄ := by
  refine index_loop body (fun k x => ∀ j < k, P j x.val[j]!) _ _ N s (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    refine spec_mono (turn i it it' x hi e) fun r ⟨v, x', a, b, c⟩ => ⟨x', c, fun j hj => ?_⟩
    rw [b, get_set (by simpa using hi)]
    split
    · subst_vars; exact a
    · exact hx j (by omega)
  · exact fun it it' x e hx => spec_mono (stop it it' x e) fun r hr => ⟨x, hr, hx⟩
theorem mem_get {T : Type} [Inhabited T] {l : List T} {G : T → Prop} (h : ∀ j < l.length, G l[j]!) : ∀ a ∈ l, G a := fun a m => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
  exact getElem!_pos l j hj ▸ h j hj
end Refine.GyreHelped.Store
