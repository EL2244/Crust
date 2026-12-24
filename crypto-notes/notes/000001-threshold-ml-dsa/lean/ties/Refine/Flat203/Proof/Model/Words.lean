import Refine.Flat203.Proof.Tape
import Aggregate.Outer.Statement.WordReading
/-! # Messages and draws, word by word -/
noncomputable section
namespace Refine.Flat203
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Flat3 Refine.Flat

namespace Soft
variable {σ A B : Type}
/-- Refuses. -/
def fail : Soft σ A := fun _ => none
theorem fail_bind (k : A → Soft σ B) : (fail >>= k) = fail := rfl
theorem bind_fail (a : Soft σ A) : (a >>= fun _ => (fail : Soft σ B)) = fail := funext fun s => by
  rw [Flat.Soft.bind_apply]; cases a s <;> rfl
theorem need_ite (p : Prop) (k : Unit → Soft σ A) : (Flat.Soft.need p >>= k) = if p then k () else fail := funext fun s => by
  rw [Flat.Soft.need_bind]; split <;> rfl
/-- A test may wait for any step that does not bear on it. -/
theorem need_comm (p : Prop) (a : Soft σ A) (k : A → Soft σ B) :
    (Flat.Soft.need p >>= fun _ => a >>= k) = a >>= fun x => Flat.Soft.need p >>= fun _ => k x := by
  simp only [need_ite]
  split
  · rfl
  · exact (bind_fail a).symm
theorem need_last (p : Prop) (a : Soft σ Unit) : (Flat.Soft.need p >>= fun _ => a) = a >>= fun _ => Flat.Soft.need p := by
  have := need_comm p a fun _ => pure ()
  simpa only [bind_pure_unit, bind_pure] using this
theorem need_and (p q : Prop) : (Flat.Soft.need p >>= fun _ => Flat.Soft.need q : Soft σ Unit) = Flat.Soft.need (p ∧ q) := by
  rw [need_ite]
  split
  · simp [*]
  · exact funext fun s => (Flat.Soft.need_neg (fun h => ‹¬ p› h.1) s).symm
theorem need_and_bind (p q : Prop) (k : Unit → Soft σ A) :
    (Flat.Soft.need p >>= fun _ => Flat.Soft.need q >>= k) = Flat.Soft.need (p ∧ q) >>= k := by
  rw [← need_and, bind_assoc]
theorem need_congr_bind {p q : Prop} {k k' : Unit → Soft σ A} (h : p ↔ q) (hk : p → k () = k' ()) :
    (Flat.Soft.need p >>= k) = Flat.Soft.need q >>= k' := by
  rw [need_ite, need_ite]
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp), hk hp]
  · rw [if_neg hp, if_neg (mt h.2 hp)]
end Soft

/-- A source of words: runs add up, and a run of n has n words. -/
structure Source {σ : Type} (s : ℕ → Soft σ (List Word)) : Prop where
  zero : s 0 = pure []
  add : ∀ a b, s (a + b) = s a >>= fun x => s b >>= fun y => pure (x ++ y)
  congr : ∀ (n : ℕ) {B : Type} {k k' : List Word → Soft σ B}, (∀ w, w.length = n → k w = k' w) → (s n >>= k) = s n >>= k'

/-- What d reads from the words f. -/
def rd {C : Type} (d : Decode C) (f : ℕ → Word) : C := d.run fun i => f i
/-- A run of words of the source, read by d. -/
def via {σ C : Type} (s : ℕ → Soft σ (List Word)) (d : Decode C) : Soft σ C :=
  s d.w >>= fun w => pure (rd d fun i => w.getD i 0)

section
variable {σ A B : Type} {s : ℕ → Soft σ (List Word)}
theorem rd_congr (d : Decode A) {f f' : ℕ → Word} (h : ∀ i < d.w, f i = f' i) : rd d f = rd d f' :=
  congrArg d.run (funext fun i => h i i.2)
theorem rd_pair (a : Decode A) (b : Decode B) (f) : rd (a.pair b) f = (rd a f, rd b fun i => f (a.w + i)) := rfl
theorem rd_pi (m : ℕ) (a : Decode A) (f) (i : Fin m) : rd (Decode.pi m a) f i = rd a fun j => f (i * a.w + j) := rfl
theorem via_pair (hs : Source s) (a : Decode A) (b : Decode B) :
    via s (a.pair b) = via s a >>= fun x => via s b >>= fun y => pure (x, y) := by
  simp only [via, bind_assoc, pure_bind]
  rw [show (a.pair b).w = a.w + b.w from rfl, hs.add, bind_assoc]
  refine hs.congr _ fun x hx => ?_
  rw [bind_assoc]
  refine hs.congr _ fun y _ => ?_
  rw [pure_bind, rd_pair]
  congr 2
  · exact rd_congr _ fun i hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hx ▸ hi)]
  · exact rd_congr _ fun i _ => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hx]
theorem via_map (a : Decode A) (h : A → B) : via s (WordReading.map a h) = via s a >>= fun x => pure (h x) := by
  simp only [via, bind_assoc, pure_bind]; rfl
theorem via_word : via s Decode.word = s 1 >>= fun w => pure (w.getD 0 0) := rfl
theorem point_succ [Zero A] {m : ℕ} (v : Fin (m + 1) → A) :
    Inner.point v = Function.update (Inner.point fun i : Fin m => v i.castSucc) m (v (Fin.last m)) := by
  funext k
  by_cases h : k = m
  · subst h; simp [Inner.point, Fin.last]
  · rw [Function.update_of_ne h]
    unfold Inner.point
    by_cases h' : k < m
    · rw [dif_pos h', dif_pos (by omega)]; rfl
    · rw [dif_neg h', dif_neg (by omega)]
/-- A run of m readings gives the point of their values. -/
theorem via_pi [Zero A] (hs : Source s) (a : Decode A) : ∀ (m : ℕ) {k : (Fin m → A) → Soft σ B} {k' : (ℕ → A) → Soft σ B},
    (∀ v, k v = k' (Inner.point v)) → (via s (Decode.pi m a) >>= k) = many (via s a) m >>= k'
  | 0, k, k', h => by
    rw [via, show (Decode.pi 0 a).w = 0 from Nat.zero_mul _, hs.zero, pure_bind, pure_bind, many, pure_bind, h]
    rfl
  | m + 1, k, k', h => by
    rw [many, bind_assoc, ← via_pi hs a m (k := fun p => via s a >>= fun x => k' (Function.update (Inner.point p) m x))
      fun v => by simp only [bind_assoc, pure_bind]]
    simp only [via, bind_assoc, pure_bind]
    rw [show (Decode.pi (m + 1) a).w = m * a.w + a.w from Nat.succ_mul _ _, hs.add, bind_assoc]
    refine hs.congr _ fun x hx => ?_
    replace hx : x.length = m * a.w := hx
    rw [bind_assoc]
    refine hs.congr _ fun y _ => ?_
    rw [pure_bind, h, point_succ]
    congr 2
    · congr 1
      funext i
      rw [rd_pi, rd_pi, Fin.val_castSucc]
      refine rd_congr _ fun j hj => ?_
      have : i.val * a.w + j < x.length := by
        rw [hx]; calc i.val * a.w + j < (i.val + 1) * a.w := by rw [Nat.succ_mul]; omega
          _ ≤ m * a.w := Nat.mul_le_mul_right _ i.2
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left this]
    · rw [rd_pi, Fin.val_last]
      exact rd_congr _ fun j _ => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hx]
end

variable [F : Frame]
theorem hint_apply (n : ℕ) (s : St) : hint n s =
    if n ≤ s.rest.length then some (s.rest.take n, { s with rest := s.rest.drop n }, False) else none := rfl
theorem hint_bind {B : Type} (n : ℕ) (k : List Word → Soft St B) (s : St) : (hint n >>= k) s =
    if n ≤ s.rest.length then k (s.rest.take n) { s with rest := s.rest.drop n } else none := by
  rw [Flat.Soft.bind_apply, hint_apply]
  split
  · show Option.map _ _ = _
    cases k (s.rest.take n) { s with rest := s.rest.drop n } <;> simp
  · rfl
theorem absorb_bind {B : Type} (w : List Word) (k : Unit → Soft St B) (s : St) :
    (absorb w >>= k) s = k () { s with link.msg := s.link.msg ++ w } := by
  rw [Flat.Soft.bind_apply]
  show Option.map _ _ = _
  cases k () { s with link.msg := s.link.msg ++ w } <;> simp
theorem words_bind {B : Type} (n : ℕ) (k : List Word → Soft St B) (s : St) : (words n >>= k) s =
    if n ≤ s.rest.length then k (s.rest.take n) { s with rest := s.rest.drop n, link.msg := s.link.msg ++ s.rest.take n }
    else none := by
  rw [words, bind_assoc, hint_bind]
  split
  · rw [bind_assoc, absorb_bind, pure_bind]
  · rfl
theorem source_hint : Source hint where
  zero := funext fun s => by simp [hint_apply, Flat.Soft.pure_apply]
  add a b := funext fun s => by
    rw [hint_bind, hint_apply]
    by_cases ha : a ≤ s.rest.length
    · rw [if_pos ha, hint_bind]
      by_cases hb : a + b ≤ s.rest.length
      · rw [if_pos hb, if_pos (by simp; omega), Flat.Soft.pure_apply]
        simp [List.take_add]
      · rw [if_neg hb, if_neg (by simp; omega)]
    · rw [if_neg ha, if_neg (by omega)]
  congr n _ k k' h := funext fun s => by
    rw [hint_bind, hint_bind]
    split
    · rw [h _ (by simp; omega)]
    · rfl
theorem source_words : Source words where
  zero := funext fun s => by
    rw [← bind_pure (words 0), words_bind]; simp
  add a b := funext fun s => by
    rw [← bind_pure (words (a + b)), words_bind, words_bind]
    by_cases ha : a ≤ s.rest.length
    · rw [if_pos ha, words_bind]
      by_cases hb : a + b ≤ s.rest.length
      · rw [if_pos hb, if_pos (by simp; omega)]
        simp [List.take_add]
      · rw [if_neg hb, if_neg (by simp; omega)]
    · rw [if_neg ha, if_neg (by omega)]
  congr n _ k k' h := funext fun s => by
    rw [words_bind, words_bind]
    split
    · rw [h _ (by simp; omega)]
    · rfl
theorem absorb_add (a b : List Word) : (absorb a >>= fun _ => absorb b) = absorb (a ++ b) := funext fun s => by
  rw [absorb_bind]; simp [absorb]

variable (g : Cell Srt → Val)
theorem source_bare : Source (bare g) where
  zero := rfl
  add a b := by
    induction b with
    | zero => simp [bare]
    | succ b ih => rw [← Nat.add_assoc, bare, ih]; simp [bare, List.append_assoc]
  congr n := by
    induction n with
    | zero => intro _ k k' h; rw [bare, pure_bind, pure_bind, h _ rfl]
    | succ n ih =>
      intro _ k k' h
      simp only [bare, bind_assoc, pure_bind]
      exact ih fun w hw => bind_congr fun x => h _ (by simp [hw])
theorem bare_one : bare g 1 = word g >>= fun w => pure [w] := by simp [bare]

end Refine.Flat203
