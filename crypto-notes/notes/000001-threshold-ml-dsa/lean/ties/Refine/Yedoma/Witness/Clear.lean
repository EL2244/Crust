import Refine.Yedoma.Statement.Gates
/-! # A program that computes its vectors in the clear

Its state lists the vectors so far with their lanes and values, and any list may start it. Each state agrees with its own values, so
the claims on values are not empty. -/
noncomputable section
namespace Refine.Yedoma.Witness
open _root_.ExactSeeds.Lines (Bit)

/-- The vectors and public vectors so far, and the results of keepTop. -/
structure Plain where (vectors : List (ℕ × (ℕ → Bit))) (tops : List ℕ)
namespace Plain
variable (s : Plain)
def count (w : ℕ) : ℕ := s.vectors[w]?.elim 0 (·.1)
def val (w : ℕ) : ℕ → Bit := s.vectors[w]?.elim 0 (·.2)
def Has (w n : ℕ) : Prop := w < s.vectors.length ∧ s.count w = n ∧ n < lanes
/-- A new vector, which is a result of keepTop if top is set. -/
def make (n : Plain → ℕ) (f : Plain → ℕ → Bit) (top := false) : Does Plain ℕ := fun s =>
  some (s.vectors.length, ⟨s.vectors ++ [(n s, f s)], s.tops ++ if top then [s.vectors.length] else []⟩)
def gates : Gates Plain ℕ ℕ where
  count w s := some (s.count w)
  ready _ _ := some 0
  xor a b := make (·.count a) fun s => s.val a + s.val b
  not a := make (·.count a) fun s => 1 + s.val a
  and a p := make (·.count a) fun s => s.val a * s.val p
  zeros n := make (fun _ => n) 0
  concat l := make (fun _ => (l.map (·.2.2)).sum) fun s => joined s.val l
  keep l a := make (·.count l.head!.1) fun s => formAt s.val l a
  keepTop l a := make (·.count l.head!.1) (fun s => formAt s.val l a) true
  dot a b z := make (fun _ => z.rows * z.cols * z.outer) fun s => dotAt s.val a b z (s.count a.wire) (s.count b.wire)
  «open» a _ := make (·.count a) (·.val a)
/-- The reading under the values v. -/
def reading (v : ℕ → ℕ → Bit) : Reading Plain ℕ ℕ where
  World := Plain
  Holds := Eq
  Has := Has
  Shows := Has
  room _ := 2 ^ 30
  Agrees u := ∀ w < u.vectors.length, v w = u.val w
  val := v
  shown := v
  Keeps _ _ := True
  Tops _ _ := True
  tops := (·.tops)

variable {s} {v : ℕ → ℕ → Bit}
theorem made {n f top k m} {g : ℕ → Bit} (hn : n s = m) (hm : m < lanes) (hg : (reading v).Agrees s → f s = g) :
    (reading v).Gives k s (make n f top) (fun w u => (reading v).Is u w m g) fun w => if top then [w] else [] := by
  rintro s rfl _
  have old (w) (h : w < s.vectors.length) : (s.vectors ++ [(n s, f s)])[w]? = s.vectors[w]? := List.getElem?_append_left h
  have back (h : (reading v).Agrees ⟨s.vectors ++ [(n s, f s)], s.tops ++ if top then [s.vectors.length] else []⟩) : (reading v).Agrees s :=
    fun w hw => by rw [h w (by simp; omega)]; simp only [val, old w hw]
  have keeps (w k) (h : s.Has w k) : Has ⟨s.vectors ++ [(n s, f s)], s.tops ++ if top then [s.vectors.length] else []⟩ w k :=
    ⟨by simp; have := h.1; omega, by rw [← h.2.1]; simp only [count, old w h.1], h.2.2⟩
  refine ⟨_, _, _, rfl, rfl, ⟨Nat.le_add_right _ _, rfl, trivial, back, keeps, keeps, fun _ _ => trivial⟩, ⟨by simp, by simp [count, hn], hm⟩,
    fun h l _ => ?_⟩
  rw [← hg (back h)]
  exact congrFun ((h s.vectors.length (by simp)).trans (by simp [val])) l
theorem joined_eq (h : (reading v).Agrees s) (l : List (Run ℕ)) (hl : ∀ x ∈ l, x.1 < s.vectors.length) : joined s.val l = joined v l := by
  induction l with
  | nil => rfl
  | cons x l ih => funext i; simp only [joined, ih fun y m => hl y (.tail _ m), h _ (hl x (.head _))]
theorem formAt_eq (h : (reading v).Agrees s) {l a n} (hf : (reading v).Formed s l a n) : formAt s.val l a = formAt v l a := by
  funext i
  have e : (l.map fun p => s.val p.1 i * s.val p.2 i) = l.map fun p => v p.1 i * v p.2 i :=
    List.map_congr_left fun p m => by rw [h _ (hf.2.2.1 p m).1.1, h _ (hf.2.2.1 p m).2.1]
  cases a with
  | none => simp only [formAt, e, Option.elim]
  | some a => simp only [formAt, e, Option.elim, h _ (hf.2.2.2 a rfl).1]
theorem head_count {l a n} (hf : (reading v).Formed s l a n) : s.count l.head!.1 = n ∧ n < lanes := by
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hf.1
  exact (hf.2.2.1 x (.head _)).1.2

theorem clear (v) : Clear gates (reading v) where
  refl _ := trivial
  trans _ _ _ _ _ := trivial
  count := by rintro s _ w n rfl h; exact ⟨congrArg some h.2.1, h.2.2, nofun⟩
  xor _ _ _ _ a b := made a.2.1 a.2.2 fun h => by rw [← h _ a.1, ← h _ b.1]; rfl
  not _ _ _ a := made a.2.1 a.2.2 fun h => by rw [← h _ a.1]; rfl
  and _ _ _ _ a b := made a.2.1 a.2.2 fun h => by rw [← h _ a.1, ← h _ b.1]; rfl
  zeros _ _ h := made rfl h fun _ => rfl
  concat _ l _ h x := made rfl h fun g => joined_eq g l fun y m => (x y m).elim fun _ z => z.1.1
  keep _ _ _ _ f := made (head_count f).1 (head_count f).2 (formAt_eq · f)
  keepTop _ _ _ _ f _ _ := made (top := true) (head_count f).1 (head_count f).2 (formAt_eq · f)
  dot _ _ _ _ _ _ a b _ _ z _ := made rfl z.2.1 fun h => by
    funext i; simp only [dotAt, Side.at, a.2.1, b.2.1, ← h _ a.1, ← h _ b.1]; rfl
  «open» _ _ _ a := made a.2.1 a.2.2 fun h => (h _ a.1).symm
end Plain

open Plain in
/-- **The values can agree, on all inputs.** The program is clear under all values. A step that gives post under all values returns from
any state s, its last state agrees with its own values, these extend those of s, and post holds of them. -/
theorem agrees_met : (∀ v, Clear gates (reading v)) ∧ ∀ (α : Type) (s : Plain) k (x : Does Plain α) (post : _ → α → Plain → Prop) t,
    k ≤ 2 ^ 30 → (∀ v, (reading v).Gives k s x (post v) t) →
    ∃ a s', x s = some (a, s') ∧ (reading s'.val).Agrees s' ∧ (∀ w < s.vectors.length, s'.val w = s.val w) ∧ post s'.val a s' := by
  refine ⟨clear, fun α s k x post t hk h => ?_⟩
  obtain ⟨a, s', _, e, -⟩ := h 0 s rfl hk
  obtain ⟨_, _, _, e', rfl, later, p⟩ := h s'.val s rfl hk
  cases e.symm.trans e'
  exact ⟨a, s', e, fun _ _ => rfl, later.2.2.2.1 fun _ _ => rfl, p⟩

end Refine.Yedoma.Witness
