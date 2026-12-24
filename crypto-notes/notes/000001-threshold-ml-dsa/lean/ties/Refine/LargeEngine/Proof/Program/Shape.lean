import Refine.LargeEngine.Proof.Program.Grow
/-! # Calls that add one vector keep the rules -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {P Q : Plan} {c : Program}

theorem shaped_of (hs : Shaped P) (g : Grows P Q) (hv : Q.values = P.values) (p : Pooled Q)
    (hn : ∀ i, P.nodes.val.length ≤ i → i < Q.nodes.val.length → NodeOk Q i)
    (ht : ∀ i, P.steps.val.length ≤ i → i < Q.steps.val.length → StepOk Q i) : Shaped Q :=
  ⟨g.terms ▸ hs.terms, hs.last.trans g.last,
    fun i hi => if h : i < P.nodes.val.length then g.nodeOk h (hs.nodes i h) else hn i (not_lt.1 h) hi,
    fun i hi => if h : i < P.steps.val.length then g.stepOk hv h (hs.steps i h) else ht i (not_lt.1 h) hi, p.apart, p.each⟩
/-- The shapes that vectors of a ring have. -/
def Fits (P : Plan) (ρ : Ring) (s : Shape) : Prop := Admits P.terms.slots.val ρ s ∨ s = .Level ∧ ρ ≠ .Bit ∧ ρ ≠ .Q
theorem fits_has (hs : Shaped P) {w ρ k s} (h : Has P w ρ k s) : Fits P ρ s := by
  obtain ⟨a, rfl, -, rfl⟩ := h; exact (hs.nodes _ a).2.2.1
def Known (P : Plan) (w : Wire) : Prop := w.val < P.nodes.val.length
theorem count_pos (hs : Shaped P) {w : Wire} (h : Known P w) : 1 ≤ countAt P w := (hs.nodes _ h).1
theorem not_huge {ρ s} (h : Fits P ρ s) (hl : Laned' s ∨ Single s) : ρ ≠ .Huge := by
  rintro rfl
  rcases h with h | h
  · obtain rfl : s = .Whole := by simpa [Admits] using h
    simp [Laned', Single] at hl
  · simp [Laned', Single, h.1] at hl
theorem fits_laned {ρ s} (h : ρ ≠ .Huge) (hl : Laned' s) : Fits P ρ s := by
  rcases hl with rfl | rfl <;> exact Or.inl (by simp [Admits, h])
theorem ready_last (hs : Shaped P) : ∀ n ∈ P.nodes.val, n.ready.val ≤ P.last.val := fun n hn => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
  rw [← nodeAt_lt hi]; exact (hs.nodes i hi).2.1
theorem le_readyOf {l : List Wire} {w : Wire} (h : w ∈ l) : (nodeAt P w.val).ready.val ≤ readyOf P l :=
  le_most (List.mem_map_of_mem (f := fun w : Wire => (nodeAt P w.val).ready.val) h)
theorem head_has {l : List Wire} (h : l ≠ []) : ∃ w ∈ l, firstOf P l = nodeAt P w.val := by
  obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil h
  exact ⟨x, by simp, rfl⟩

variable [W : Fact Words64] (h : mass P < 2 ^ 48)
include h
theorem nodes_node (n : Node) : (withNode P n).nodes.val.length = P.nodes.val.length + 1 := by rw [withNode_nodes n (by omega)]; simp
theorem steps_step (s : Step) (r : ℕ) : (withStep P s r).steps.val.length = P.steps.val.length + 1 := by rw [withStep_steps r s (by omega)]; simp
theorem len_val : (word P.nodes.val.length).val = P.nodes.val.length := word_val (by have := nodes_le P; omega)
theorem shaped_node (hs : Shaped P) (n : Node) (hn : ∀ x, n.op ≠ .Drawn x) (ok : NodeOk (withNode P n) P.nodes.val.length) :
    Shaped (withNode P n) :=
  shaped_of hs (grows_node (by omega) n hn) rfl (pooled_node (by omega) n hn (pooled_of hs))
    (fun i a b => by rw [nodes_node h] at b; obtain rfl : i = _ := le_antisymm (by omega) a; exact ok) fun i a b => absurd b (not_lt.2 a)
theorem before_new (n : Node) (hn : ∀ x, n.op ≠ .Drawn x) {w : Wire} (hw : Known P w) (hr : (nodeAt P w.val).ready.val ≤ n.ready.val) :
    Before (withNode P n) w P.nodes.val.length :=
  ⟨hw, by rw [withNode_new n (by omega), (grows_node (by omega) n hn).node hw]; exact hr⟩

theorem shaped_given (hs : Shaped P) {ρ s k} (hk : k < 2 ^ 48) (h0 : 0 < k) (a : Admits P.terms.slots.val ρ s) (b : ρ ≠ .Huge) :
    Shaped (withNode P ⟨ρ, word k, s, .Given, word 0⟩) := by
  refine shaped_node h hs _ (by simp) ?_
  unfold NodeOk
  rw [withNode_new _ (by omega)]
  refine ⟨by rw [word_val (by omega)]; omega, by simp, Or.inl a, by simp, b, ?_⟩
  rintro rfl; simp [Admits, b] at a
theorem shaped_chosen (hs : Shaped P) {ρ s k} {r : Usize} (hk : k < 2 ^ 48) (h0 : 0 < k)
    (a : Laned' s ∧ 0 < r.val ∧ 1 < P.terms.slots.val ∧ ρ ≠ .Huge) : Shaped (withNode P ⟨ρ, word k, s, .Chosen r, word 1⟩) := by
  refine shaped_node h hs _ (by simp) ?_
  unfold NodeOk
  rw [withNode_new _ (by omega)]
  have := hs.last
  exact ⟨by rw [word_val (by omega)]; omega, by simp; omega, fits_laned a.2.2.2 a.1, by simp, a.2.2.2, a.1, a.2.1, a.2.2.1⟩
theorem ready_val (hs : Shaped P) (l : List Wire) : (word (readyOf P l)).val = readyOf P l ∧ readyOf P l ≤ P.last.val := by
  have := readyOf_le (ready_last hs) l; have := last_le P
  exact ⟨word_val (by omega), by omega⟩
theorem shaped_sum (hs : Shaped P) {l : List (Wire × U64)} {a : U64} (hl : l.length < 2 ^ 60) {n : Node} (r : l ≠ [] ∧ Factor n.ring a ∧
    ∀ x ∈ l, Factor n.ring x.2 ∧ ∃ s, Laned' s ∧ Has P x.1 n.ring n.count.val s) : Shaped (withNode P ⟨n.ring, word n.count.val,
      if ∀ x ∈ l, (nodeAt P x.1.val).shape = .Equal then .Equal else .Lanes, .Sum (vec l) a, word (readyOf P (l.map (·.1)))⟩) := by
  refine shaped_node h hs _ (by simp) ?_
  obtain ⟨v1, v2⟩ := ready_val h hs (l.map (·.1))
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ r.1
  obtain ⟨-, s, s1, s2⟩ := r.2.2 x hx
  have la : Laned' (if ∀ x ∈ l, (nodeAt P x.1.val).shape = .Equal then .Equal else .Lanes) := by split <;> simp [Laned']
  unfold NodeOk
  rw [withNode_new _ (by omega)]
  refine ⟨by rw [word_of_val, ← s2.2.2.1]; exact count_pos hs s2.1, v1.le.trans v2, fits_laned (not_huge (fits_has hs s2) (Or.inl s1)) la, ?_⟩
  dsimp only
  rw [vec_val (by omega), word_of_val]
  refine ⟨r.1, la, r.2.1, fun y hy => ?_⟩
  obtain ⟨y1, t, y2, y3⟩ := r.2.2 y hy
  refine ⟨before_new h _ (by simp) y3.1 ((le_readyOf (List.mem_map_of_mem hy)).trans v1.ge), y1, t, y2, fun e => ?_, (grows_node (by omega) _ (by simp)).has y3⟩
  split at e
  · rename_i c; rw [← y3.2.2.2]; exact c y hy
  · cases e
theorem shaped_part (hs : Shaped P) {w a : Usize} {k : ℕ} (h0 : 0 < k) (r : Known P w ∧ a.val + k ≤ (nodeAt P w.val).count.val) :
    Shaped (withNode P ⟨(nodeAt P w.val).ring, word k, (nodeAt P w.val).shape, .Part w a, word (nodeAt P w.val).ready.val⟩) := by
  refine shaped_node h hs _ (by simp) ?_
  have := count_le P w.val
  have v := word_val (n := k) (by omega)
  have g := grows_node (P := P) (by omega) ⟨(nodeAt P w.val).ring, word k, (nodeAt P w.val).shape, .Part w a, word (nodeAt P w.val).ready.val⟩ (by simp)
  unfold NodeOk
  rw [withNode_new _ (by omega)]
  refine ⟨by rw [v]; omega, by rw [word_of_val]; exact ready_le (ready_last hs) _, (hs.nodes _ r.1).2.2.1, before_new h _ (by simp) r.1 (by simp), ?_,
    g.has' ⟨r.1, rfl, rfl, rfl⟩⟩
  rw [g.count r.1, v]; exact r.2
theorem shaped_join (hs : Shaped P) {l : List Wire} {n : Node} (hl : l.length < 2 ^ 60) (hk : (l.map (countAt P)).sum < 2 ^ 60)
    (h0 : 0 < (l.map (countAt P)).sum) (r : l ≠ [] ∧ ∀ w ∈ l, Has P w n.ring (countAt P w) n.shape) :
    Shaped (withNode P ⟨n.ring, word (l.map (countAt P)).sum, n.shape, .Join (vec l), word (readyOf P l)⟩) := by
  refine shaped_node h hs _ (by simp) ?_
  obtain ⟨v1, v2⟩ := ready_val h hs l
  have v := word_val (n := (l.map (countAt P)).sum) (by omega)
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ r.1
  have g := grows_node (P := P) (by omega) ⟨n.ring, word (l.map (countAt P)).sum, n.shape, .Join (vec l), word (readyOf P l)⟩ (by simp)
  unfold NodeOk
  rw [withNode_new _ (by omega)]
  refine ⟨by rw [v]; omega, v1.le.trans v2, fits_has hs (r.2 x hx), ?_⟩
  dsimp only
  rw [vec_val (by omega), v]
  exact ⟨r.1, congrArg _ (List.map_congr_left fun w hw => (g.count (r.2 w hw).1).symm), fun w hw =>
    ⟨before_new h _ (by simp) (r.2 w hw).1 ((le_readyOf hw).trans v1.ge), g.has' (r.2 w hw)⟩⟩
theorem shaped_pick (hs : Shaped P) {w : Wire} {l : alloc.vec.Vec (Usize × Bool)} (hl : l.val.length < 2 ^ 60) (h0 : 0 < l.val.length)
    (r : Known P w ∧ Laned' (nodeAt P w.val).shape ∧ ∀ x ∈ l.val, x.1.val < (nodeAt P w.val).count.val) :
    Shaped (withNode P ⟨(nodeAt P w.val).ring, word l.val.length, (nodeAt P w.val).shape, .Pick w l, word (nodeAt P w.val).ready.val⟩) := by
  refine shaped_node h hs _ (by simp) ?_
  have v := word_val (n := l.val.length) (by omega)
  have g := grows_node (P := P) (by omega)
    ⟨(nodeAt P w.val).ring, word l.val.length, (nodeAt P w.val).shape, .Pick w l, word (nodeAt P w.val).ready.val⟩ (by simp)
  unfold NodeOk
  rw [withNode_new _ (by omega)]
  refine ⟨by rw [v]; omega, by rw [word_of_val]; exact ready_le (ready_last hs) _, (hs.nodes _ r.1).2.2.1, before_new h _ (by simp) r.1 (by simp),
    r.2.1, g.has' ⟨r.1, rfl, rfl, rfl⟩, v.symm, ?_⟩
  rw [g.count r.1]; exact r.2.2
/-- The vector of a cast. -/
def castOf (P : Plan) (w : Wire) : Node := ⟨if (nodeAt P w.val).ring = .Huge then .Wide else .Small, word (nodeAt P w.val).count.val,
  (nodeAt P w.val).shape, .Cast w, word (nodeAt P w.val).ready.val⟩
theorem cast_ok {w : Wire} (h0 : 0 < (nodeAt P w.val).count.val) (r : Known P w ∧ ((nodeAt P w.val).ring = .Wide ∨ (nodeAt P w.val).ring = .Huge) ∧
    ((nodeAt P w.val).shape = .Whole ∨ (nodeAt P w.val).shape = .Level)) (g : Grows (withNode P (castOf P w)) Q)
    (hr : (nodeAt P w.val).ready.val ≤ Q.last.val) : NodeOk Q P.nodes.val.length := by
  have g0 := grows_node (P := P) (by omega) (castOf P w) (by simp [castOf])
  have e : nodeAt Q P.nodes.val.length = castOf P w := by rw [g.node (by rw [nodes_node h]; omega), withNode_new _ (by omega)]
  have b := g.before (by rw [nodes_node h]; omega) (before_new h (castOf P w) (by simp [castOf]) r.1 (by simp [castOf]))
  unfold NodeOk
  rw [e]
  simp only [castOf, word_of_val]
  refine ⟨h0, hr, ?_, b, r.2.2, _, ?_, (g0.trans g).has ⟨r.1, rfl, rfl, rfl⟩⟩
  · rcases r.2.2 with s | s <;> rw [s] <;> split <;> simp [Admits]
  · rcases r.2.1 with s | s <;> simp [s, wider]
theorem shaped_cast (hs : Shaped P) {w : Wire} (r : Known P w ∧ ((nodeAt P w.val).ring = .Wide ∨ (nodeAt P w.val).ring = .Huge) ∧
    ((nodeAt P w.val).shape = .Whole ∨ (nodeAt P w.val).shape = .Level)) : Shaped (withNode P (castOf P w)) :=
  shaped_node h hs _ (by simp [castOf]) (cast_ok h (count_pos hs r.1) r (.refl _) (ready_le (ready_last hs) _))
/-- The vector that draws new words, in a longer plan. -/
theorem drawn_new (code ρ k s) (hk : k < 2 ^ 48) (g : Grows (withDrawn P code ρ k s) Q) : P.nodes.val.length < Q.nodes.val.length ∧
    nodeAt Q P.nodes.val.length = ⟨ρ, word k, s, .Drawn (wordsOf P code), word 1⟩ ∧ Lies Q (wordsOf P code) code k := by
  have := mass_withWords (P := P) code k (by omega) (by omega)
  have l : (withDrawn P code ρ k s).nodes.val.length = P.nodes.val.length + 1 := by rw [withDrawn, withNode_nodes _ (by omega)]; simp
  have := g.nodes.length_le
  exact ⟨by omega, by rw [g.node (by omega)]; exact withNode_new (P := withWords P code k) _ (by omega),
    g.lies (lies_words (by omega) code k (by omega))⟩
theorem shaped_source (hs : Shaped P) {ρ s k} (hk : k < 2 ^ 48) (h0 : 0 < k) (a : Admits P.terms.slots.val ρ s) :
    Shaped (withDrawn P (.Source ρ s) ρ k s) := by
  have := mass_withWords (P := P) (.Source ρ s) k (by omega) (by omega)
  refine shaped_of hs (grows_drawn (by omega) _ _ _ _ (by omega) h) rfl
    (pooled_drawn (by omega) (pooled_of hs) _ _ _ _ (by omega) h h0 (Or.inl a)) (fun i b d => ?_) fun i a b => absurd b (not_lt.2 a)
  obtain ⟨-, e, l⟩ := drawn_new h (.Source ρ s) ρ k s hk (.refl _)
  rw [withDrawn, withNode_nodes _ (by omega)] at d
  obtain rfl : i = P.nodes.val.length := by simp at d; omega
  have := hs.last
  unfold NodeOk
  rw [e]
  refine ⟨by rw [word_val (by omega)]; omega, by simp [withDrawn]; omega, Or.inl a, by simp, ?_, Or.inl (by rwa [word_val (by omega)])⟩
  rintro rfl; unfold Admits at a; split at a <;> simp at a

end Refine.LargeEngine.Build
