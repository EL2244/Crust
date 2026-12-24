import Refine.Pingo.Proof.Steps.Facts
/-! # Requests that a step reads to the end -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Witness
variable {β δ ι : Type}

/-- p reads the bytes m and gives v, whatever follows. -/
def Eats (p : P β) (m : Bytes) (v : β) : Prop := ∀ s, (p (m ++ s)).run = some (.ok (v, s))
/-- p gives v on the bytes m. -/
def Ends (p : P β) (m : Bytes) (v : β) : Prop := ∃ s, (p m).run = some (.ok (v, s))

theorem Eats.pure (v : β) : Eats (pure v) [] v := fun _ => rfl
theorem Eats.bind {p : P β} {f : β → P δ} {m m' v w} (h : Eats p m v) (h' : Eats (f v) m' w) : Eats (p >>= f) (m ++ m') w := fun s => by
  rw [run_bind, List.append_assoc, h]; exact h' s
theorem Eats.bind0 {p : P β} {f : β → P δ} {m v w} (h : Eats p [] v) (h' : Eats (f v) m w) : Eats (p >>= f) m w := h.bind h'
theorem Eats.bind1 {p : P β} {f : β → P δ} {m v w} (h : Eats p m v) (h' : Eats (f v) [] w) : Eats (p >>= f) m w := by
  simpa using h.bind h'
theorem Eats.last {p : P β} {f : β → δ} {m v} (h : Eats p m v) : Eats (p >>= fun x => Pure.pure (f x)) m (f v) := by
  simpa using h.bind (f := fun x => Pure.pure (f x)) (.pure (f v))
theorem Eats.take {n : ℕ} {m : Bytes} (h : m.length = n) : Eats (take n) m m := fun s => by
  rw [run_take, if_pos (by simp [h]), ← h]; simp
theorem Eats.need {c : Prop} {e} (h : c) : Eats (need c e) [] () := fun s => by rw [run_need, if_pos h]; rfl
theorem Eats.orElse {e} {x : Option β} {v} (h : x = some v) : Eats (orElse e x) [] v := fun s => by rw [run_orElse, h]; rfl
theorem Eats.ends {x : Option β} {v} (h : x = some v) : Eats (ends x) [] v := fun s => by rw [run_ends, h]; rfl
theorem Eats.within {p : P β} {m v} (h : Eats p m v) : Eats (within m p) [] v := fun s => by
  have := h []
  rw [List.append_nil] at this
  rw [run_within, this]; rfl
theorem Eats.mapM {f : ι → P β} (l : List ι) (m : ι → Bytes) (v : ι → β) (h : ∀ i ∈ l, Eats (f i) (m i) (v i)) :
    Eats (l.mapM f) (l.flatMap m) (l.map v) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    rw [List.mapM_cons, List.flatMap_cons]
    exact (h a (by simp)).bind (ih fun i hi => h i (by simp [hi])).last
theorem Eats.mapM0 {f : ι → P β} (l : List ι) (v : ι → β) (h : ∀ i ∈ l, Eats (f i) [] (v i)) : Eats (l.mapM f) [] (l.map v) := by
  have := Eats.mapM l (fun _ => []) v h
  rwa [show l.flatMap (fun _ => ([] : Bytes)) = [] by simp] at this
theorem Eats.many {p : P β} (n : ℕ) (m : ℕ → Bytes) (v : ℕ → β) (h : ∀ i, Eats p (m i) (v i)) :
    Eats (many n p) ((List.range n).flatMap m) ((List.range n).map v) := .mapM _ m v fun i _ => h i
theorem Eats.num {n : ℕ} (h : n < 2 ^ 16) : Eats num (two n) n := fun s => by
  rw [run_num, if_pos (by simp [two_length]), List.take_left' (two_length n), List.drop_left' (two_length n), two, number_le,
    Nat.mod_eq_of_lt (by omega)]
theorem Eats.score {n : ℕ} (h : n < 2 ^ 13) : Eats score' (two n) n :=
  (Eats.num (n := n) (by omega)).bind1 ((Eats.need h).bind0 (.pure n))
theorem putF_length (x : F) : (putF x).length = 32 := le_length ..
theorem Eats.element (x : F) : Eats element' (putF x) x :=
  (Eats.take (putF_length x)).bind1 (.orElse (((oneForm [] _).2.2 x (putF_length x)).2 rfl))
theorem Eats.signed (w : List ℕ) (h : ∀ n ∈ w, 1 ≤ n) : Eats (signed w) (putSigned w (.replicate w.length 0)) (.replicate w.length 0) :=
  (Eats.take (putSigned_length w (.replicate w.length 0))).bind1
    (.orElse ((getSigned_iff w _ _ h).2 ⟨by simp, fun i hi => by
      rw [getElem!_pos (List.replicate _ _) _ (by simpa using hi), List.getElem_replicate]
      exact ⟨by simp, by positivity⟩, rfl⟩))

theorem Eats.ends' {p : P β} {m v} (h : Eats p m v) : Ends p m v := ⟨[], by simpa using h []⟩
theorem Eats.then {p : P β} {f : β → P δ} {m m' v w} (h : Eats p m v) (h' : Ends (f v) m' w) : Ends (p >>= f) (m ++ m') w := by
  obtain ⟨s, e⟩ := h'
  exact ⟨s, by rw [run_bind, h]; exact e⟩
theorem Eats.then0 {p : P β} {f : β → P δ} {m v w} (h : Eats p [] v) (h' : Ends (f v) m w) : Ends (p >>= f) m w := h.then h'
theorem Ends.done {f : Unit → P δ} {w} (h : Ends (f ()) [] w) : Ends (done >>= f) [] w := by
  obtain ⟨s, e⟩ := h
  exact ⟨s, by rw [run_bind, run_done, if_pos rfl]; exact e⟩
theorem Eats.done {p : P β} {f : β → Unit → P δ} {m v w} (h : Eats p m v) (h' : Ends (f v ()) [] w) :
    Ends (p >>= fun x => Pingo.done >>= f x) m w := by simpa using h.then (f := fun x => Pingo.done >>= f x) h'.done
theorem Ends.get {f : Bytes → P δ} {m w} (h : Ends (f m) m w) : Ends (get >>= f) m w := by
  obtain ⟨s, e⟩ := h
  exact ⟨s, by rw [run_bind, run_get]; exact e⟩
theorem Ends.pure (v : β) (m) : Ends (pure v) m v := ⟨m, rfl⟩
/-- p gives some value that meets Q. -/
def EndsIn (p : P β) (m : Bytes) (Q : β → Prop) : Prop := ∃ v, Ends p m v ∧ Q v
theorem Eats.some0 {p : P β} {f : β → P δ} {v} (h : Eats p [] v) (h' : ∃ w, Eats (f v) [] w) : ∃ w, Eats (p >>= f) [] w :=
  h'.imp fun _ => h.bind0
theorem Eats.thenIn {p : P β} {f : β → P δ} {m m' v Q} (h : Eats p m v) (h' : EndsIn (f v) m' Q) : EndsIn (p >>= f) (m ++ m') Q :=
  h'.imp fun _ e => ⟨h.then e.1, e.2⟩
theorem Eats.then0In {p : P β} {f : β → P δ} {m v Q} (h : Eats p [] v) (h' : EndsIn (f v) m Q) : EndsIn (p >>= f) m Q := h.thenIn h'
theorem Eats.doneIn {p : P β} {f : β → Unit → P δ} {m v Q} (h : Eats p m v) (h' : EndsIn (f v ()) [] Q) :
    EndsIn (p >>= fun x => Pingo.done >>= f x) m Q := h'.imp fun _ e => ⟨h.done e.1, e.2⟩
theorem EndsIn.get {f : Bytes → P δ} {m Q} (h : EndsIn (f m) m Q) : EndsIn (get >>= f) m Q := h.imp fun _ e => ⟨e.1.get, e.2⟩
theorem EndsIn.pure {v : β} {m} {Q : β → Prop} (h : Q v) : EndsIn (pure v) m Q := ⟨v, .pure v m, h⟩
theorem Ends.pooling {f : Stage → P (Bytes × Stage)} {s m y} (h : Ends (f s) m y) : Signer.pooling f m s = some (.ok y.1, y.2) := by
  obtain ⟨t, e⟩ := h
  rw [Signer.pooling, e]; rfl
theorem Ends.blocking {f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block)} {x tr r u m y} (hx : x.blocks = [u])
    (h : Ends (f x tr r 0 u) m y) : blocking f (two 0 ++ m) (.ready x tr r) = some (.ok y.1, .ready { x with blocks := [y.2] } tr r) := by
  obtain ⟨t, e⟩ := h
  have n : number ((two 0 ++ m).take 2) = 0 := by rw [List.take_left' (two_length 0), two, number_le]; rfl
  simp only [Pingo.blocking, n, hx, List.drop_left' (two_length 0)]
  rw [if_neg (by simp [two_length]; omega), if_neg (by simp)]
  show Option.map _ (f x tr r 0 u m).run = _
  rw [e]; rfl
end Witness

end Refine.Pingo
