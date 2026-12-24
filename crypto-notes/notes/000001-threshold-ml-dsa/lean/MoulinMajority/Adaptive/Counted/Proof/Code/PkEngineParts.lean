-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkEngineParts`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheckFold
import MoulinMajority.Adaptive.Counted.Proof.Code.PkEngineWeigh
open Cost Moulin MoulinMajority.Check MoulinMajority.Adaptive.Code.Early MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Engine
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinMajority.Adaptive.Code.Early MoulinMajority.Adaptive.Code.PkDeal MoulinMajority.Run MoulinMajority.Adaptive.Run
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g c₁ c₂ c₃ c₄ : Code} {a b j k m m' m'' n s N m₁ m₂ m₃ m₄ β : ℕ}
variable {x : Ctx G} {l : ℕ → ℕ} {y : ℕ → Broadcast G} {r σ : Kp}

theorem first_xy (L : List SlotRelation) : xy (packedPart x.t (hv x) (G.point x.i) r σ L) = fun e => (Early.flat r (seenOf (linesOf x L)) ++
    (-target r (seenOf (linesOf x L)), 1) :: (List.range (polysPerUnit x.t)).map (extraAt x r σ)).getD e 0 := by
  have e₀ : (L.map fun z => ((z.pairs, z.l), (0 : Fp))).map (evalShown (hv x)) = seenOf (linesOf x L) := by
    simp only [linesOf, seenOf, List.map_map]; rfl
  have e₁ := weighed_xy (hv x) r (L.map fun z => ((z.pairs, z.l), 0))
  have e₂ := weighed_z (hv x) r (L.map fun z => ((z.pairs, z.l), 0))
  have e₃ : (Early.flat r (seenOf (linesOf x L))).length = (L.map (·.pairs.length)).sum := by
    simp [flat_length, seenOf, linesOf, lineOf, Function.comp_def]
  rw [e₀] at e₁ e₂
  funext e
  simp only [xy, packedPart, ← e₃]
  split_ifs with h h' h''
  · rw [List.getD_append _ _ _ _ h, ← congrFun e₁ e]; rfl
  · rw [h', List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, e₂]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, e = (Early.flat r (seenOf (linesOf x L))).length + (j + 1) := ⟨e - (Early.flat r (seenOf (linesOf x L))).length - 1, by omega⟩
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getD_cons_succ,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, extraAt]
    refine Prod.ext (congrArg Neg.neg (sum_congr rfl fun u _ => ?_)) (by simp)
    rw [hv_mixed]; congr 2; omega
  · rw [List.getD_eq_default _ _ (by simp; omega)]; rfl
theorem first_long (F : Facts x.t) : (Early.flat r (seenOf (linesOf x (checked x.t y)))).length + polysPerUnit x.t + 1 ≤ 3750033 := by
  have := checked_pairs F coins_prof y; have := F.B_le; have := F.T_le; have := F.c_le
  have e₃ : (Early.flat r (seenOf (linesOf x (checked x.t y)))).length = ((checked x.t y).map (·.pairs.length)).sum := by
    simp [flat_length, seenOf, linesOf, lineOf, Function.comp_def]
  omega
theorem first_stops (F : Facts x.t) (R : Fold) : Stops R (packedPart x.t (hv x) (G.point x.i) r σ (checked x.t y)) 3750033 :=
  fun k e _ => by have := first_long (r := r) (y := y) F; rw [first_xy]; exact List.getD_eq_default _ _ (by simp at this ⊢; omega)
theorem first_made : Made (2 ^ 19 + 100000) fun g => ∀ (G : Setup) E (x : Ctx G) y (r σ : Kp) u₁ u₂ u₃ u₄, pk x u₁ → ready x u₂ → four r u₃ → four σ u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (packedPart x.t (hv x) (G.point x.i) r σ (checked x.t y)) pairing g (81 * 2 ^ 36) := by
  apply Exists.intro; refine ⟨fun G E x y r σ u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ => ?_, ?_⟩
  · have hl := first_long (r := r) (y := y) h₁.ok.facts
    let V := pair (pair (pair u₁ u₂) u₃) u₄
    have a₃ : Ev E V r four (.comp .snd .fst) 3 := ev_at' _ _ h₃
    have h1 := (lines_made.spec G E x u₁ u₂ h₁ h₂).inRound.inRound (s := u₄) (u := pair (pair u₁ u₂) u₃)
    rw [← checked_eq (y := y)] at h1
    have h2 := use2 a₃ h1 fun _ _ p p' => flat_made.spec E r _ _ _ ⟨p⟩ ⟨p'⟩ (by omega)
    have h3 := use3 (ev_at' (v := V) (E := E) (.comp .fst (.comp .fst .fst)) 5 h₁) a₃ (ev_snd h₄) fun _ _ _ p p' p'' =>
      extra_made.spec G E x r σ _ _ _ ⟨p⟩ ⟨p'⟩ ⟨p''⟩
    have h4 := fun (z : Held (_root_.Cost.both (_root_.Cost.both (many (_root_.Cost.both four four) (2 ^ 22)) four) (many (_root_.Cost.both four four) 128) :
        _root_.Cost.Rep ((List (Kp × Kp) × Kp) × List (Kp × Kp)))) =>
      (seek E z.w z.a.1.1).revAppend (seekAs E z.w ((-z.a.1.2, 1) :: z.a.2) (many (_root_.Cost.both four four) 129))
    have h5 := ((ev_pair h2 h3).comp fun u p => (h4 ⟨_, u, p⟩).as (r' := many (_root_.Cost.both four four) (2 ^ 22)) (e' := Early.flat r (seenOf (linesOf x (checked x.t y))) ++
      (-target r (seenOf (linesOf x (checked x.t y))), 1) :: (List.range (polysPerUnit x.t)).map (extraAt x r σ)) fun _ q => by
        rw [List.reverse_reverse] at q; exact q.le (by simp at hl ⊢; omega)).comp fun u p => tabulate_made.spec _ E _ 0 _ u p
    exact (ev_pairing (first_xy _ ▸ h5) (Ev.blank (x := (0 : Kp)))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

def rights (x : Ctx G) (r σ : Kp) (L : List SlotRelation) (o : ℕ) : Kp :=
  ((L.zipIdx o).map fun z => ∑ s ∈ range x.t.slots, hv x (z.1.z s) • (r ^ (z.2 + 1) * σ ^ (s + 1))).sum
theorem rights_append (L L' : List SlotRelation) (o : ℕ) : rights x r σ (L ++ L') o = rights x r σ L o + rights x r σ L' (o + L.length) := by
  simp [rights, List.zipIdx_append]
theorem rights_none {L : List SlotRelation} (h : ∀ z ∈ L, z.z = 0) (o : ℕ) : rights x r σ L o = 0 :=
  List.sum_eq_zero fun _ g => by
    obtain ⟨z, g', rfl⟩ := List.mem_map.1 g
    exact sum_eq_zero fun s _ => by rw [h _ (List.fst_mem_of_mem_zipIdx g')]; exact zero_smul ..
theorem rights_sum {f : ℕ → ℕ → Fp} : ∀ {L : List SlotRelation} (o : ℕ), (∀ j (h : j < L.length) s, hv x (L[j].z s) = f j s) →
    rights x r σ L o = r ^ o * ∑ j ∈ range L.length, (∑ s ∈ range x.t.slots, f j s • σ ^ (s + 1)) * r ^ (j + 1) := fun {L} o h => by
  induction L using List.reverseRecOn with
  | nil => simp [rights]
  | append_singleton L z ih =>
    rw [rights_append, ih fun j g s => by rw [← h j (by simp; omega) s, List.getElem_append_left g], List.length_append, List.length_singleton,
      sum_range_succ, mul_add, sum_mul, mul_sum (range x.t.slots)]
    simp only [rights, List.zipIdx_singleton, List.map_singleton, List.sum_singleton]
    refine congrArg _ (sum_congr rfl fun s _ => ?_)
    rw [← h L.length (by simp) s, List.getElem_concat_length rfl, smul_mul_assoc, mul_smul_comm]; congr 1; ring
theorem checked_rights (F : Facts x.t) : (checked x.t y).length = 49 * polysPerVector x.t + 3701 * attemptGroups x.t ∧
    rights x r σ (checked x.t y) 0 = r ^ (48 * polysPerVector x.t + 2612 * attemptGroups x.t) * ∑ j ∈ range (polysPerVector x.t),
      (∑ s ∈ range x.t.slots, vNx x (candidateOf x.t (y 3)) j s • σ ^ (s + 1)) * r ^ (j + 1) + r ^ (49 * polysPerVector x.t + 3457 * attemptGroups x.t) *
      ∑ j ∈ range (244 * attemptGroups x.t), (∑ s ∈ range x.t.slots, (clear x (candidateOf x.t (y 3)) (y 11).word s j).2 • σ ^ (s + 1)) * r ^ (j + 1) := by
  have len (n) (h : n ∈ Icc 4 11) := checked_len F coins_prof y h
  have l3 := checked_len3 (t := x.t) y
  have zero (n) (h : n < 11) (h' : n ≠ 6) (o) : rights x r σ (checkedAt x.t y n) o = 0 := rights_none (fun z g => by
    unfold checkedAt at g; split_ifs at g
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at g; obtain ⟨_, -, rfl | rfl⟩ := g <;> rfl
    · simp only [less, leading, Packed.ahead, List.mem_append, List.mem_map] at g
      obtain ⟨_, g, rfl⟩ | ⟨_, -, rfl⟩ := g
      · split_ifs at g ⊢ <;> first | rfl | omega | simp at g
      · rfl) o
  have six (o) : rights x r σ (checkedAt x.t y 6) o = r ^ o * ∑ j ∈ range (polysPerVector x.t),
      (∑ s ∈ range x.t.slots, vNx x (candidateOf x.t (y 3)) j s • σ ^ (s + 1)) * r ^ (j + 1) := by
    rw [checkedAt, if_neg (by omega), if_pos (by omega), less, rights_append, rights_none (L := List.map ..) (fun z g => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 g; rfl), add_zero, rights_sum (f := vNx x (candidateOf x.t (y 3))) o fun j g s => by simp [leading, hv_nx],
      leading_len]
    rfl
  have last (o) : rights x r σ (checkedAt x.t y 11) o = r ^ o * ∑ j ∈ range (244 * attemptGroups x.t),
      (∑ s ∈ range x.t.slots, (clear x (candidateOf x.t (y 3)) (y 11).word s j).2 • σ ^ (s + 1)) * r ^ (j + 1) := by
    have := len 11 (by simp); have := F.T_le
    rw [rights_sum (f := fun j s => (clear x (candidateOf x.t (y 3)) (y 11).word s j).2) o fun j g s => by
      rw [clear, if_pos (by simp at *; omega), ← hv_got]; simp [checkedAt], len 11 (by simp), shown_11]
  simp only [checked, List.range', List.flatMap_cons, List.flatMap_nil, List.append_nil, rights_append, List.length_append, Nat.reduceAdd, six, last,
    zero 3 (by omega) (by omega), zero 4 (by omega) (by omega), zero 5 (by omega) (by omega), zero 7 (by omega) (by omega), zero 8 (by omega) (by omega),
    zero 9 (by omega) (by omega), zero 10 (by omega) (by omega), l3, len 4 (by simp), len 5 (by simp), len 6 (by simp), len 7 (by simp), len 8 (by simp),
    len 9 (by simp), len 10 (by simp), len 11 (by simp), Packed.roots, shown_4, shown_5, shown_6, shown_7, shown_8,
    shown_9, shown_10, shown_11, zero_add]
  exact ⟨by ring, by congr 3 <;> ring⟩
theorem rights_made : Made 31000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : ℕ → Broadcast G) (r σ : Kp) u₁ u₂ u₃ u₄, pk x u₁ → lives (candidateOf x.t (y 3)) u₂ →
    vals (y 11).word u₃ → _root_.Cost.both four four (r, σ) u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (rights x r σ (checked x.t y) 0) four g (78 * 2 ^ 32) := by
  apply Exists.intro; refine ⟨fun G E x y r σ u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ => ?_, ?_⟩
  · have F := h₁.ok.facts
    have hT := F.T_le
    rw [(checked_rights F).2]
    generalize candidateOf x.t (y 3) = l at h₂
    generalize (y 11).word = U at h₃
    have : Has pk x u₁ := ⟨h₁⟩
    have : Has lives l u₂ := ⟨h₂⟩
    have : Has vals U u₃ := ⟨h₃⟩
    let V := pair (pair (pair u₁ u₂) u₃) u₄
    have a₁ : Ev E V r four (.comp .fst .snd) 3 := ev_at' _ _ h₄.1
    have a₂ : Ev E V σ four (.comp .snd .snd) 3 := ev_at' _ _ h₄.2
    have h0 := ev_lower (N := 64) (f := fun s => σ ^ (s + 1)) (r := four) (ev_upto (E := E) (v := V) (by decide)) fun i _ =>
      have := a₂.inRound (s := i.w); Ev.want
    have h1 := fun z : Held (lower 64 four) => ev_series (f := fun j => ∑ s ∈ range x.t.slots, vNx x l j s • z.a s)
      (seek E (pair V z.w) (polysPerVector x.t)) (by norm_num) a₁.inRound fun _ _ => Ev.want
    have h2 := fun z : Held (lower 64 four) => ev_series (f := fun j => ∑ s ∈ range x.t.slots, (clear x l U s j).2 • z.a s)
      ((seek E (pair V z.w) (244 * attemptGroups x.t)).upto (N := 3904) (by omega)) (by norm_num) a₁.inRound fun j _ =>
        (seekAs E _ (∑ s ∈ range x.t.slots, ((if j.a < 2 * attemptGroups x.t then 0 else vTie x l 11 j.a s) + (U (x.t.slots * j.a + s)).1) • z.a s) four).as fun _ p => by
          simpa only [clear, if_pos (show j.a < 4096 by have := j.ok.2; omega)] using p
    have h3 := fun z : Held (lower 64 four) =>
      have := a₁.inRound (s := z.w); have := h1 z; have := h2 z
      seekAs E (pair V z.w) (r ^ (48 * polysPerVector x.t + 2612 * attemptGroups x.t) * ∑ j ∈ range (polysPerVector x.t), (∑ s ∈ range x.t.slots, vNx x l j s • z.a s) * r ^ (j + 1) +
        r ^ (49 * polysPerVector x.t + 3457 * attemptGroups x.t) * ∑ j ∈ range (244 * attemptGroups x.t), (∑ s ∈ range x.t.slots, (clear x l U s j).2 • z.a s) * r ^ (j + 1)) four
    exact (h0.keep fun u p => h3 ⟨_, u, p⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def spentV (x : Ctx G) (l : ℕ → ℕ) (U : Vals) : List Early.Seen := (usV x l).zipIdx.map fun z => (z.1, (U z.2).1)
theorem spent_eq : (spent x.t y).map (evalShown (hv x)) = spentV x (candidateOf x.t (y 3)) (y 7).sum := by
  rw [spentV, ← us_eq, List.zipIdx_map, List.map_map, spent, List.map_map]; rfl
theorem second_xy (L : List SlotRelation) : xy (plainPart x.t (hv x) r σ L (spent x.t y)) = fun e =>
    ((Early.flat r (spentV x (candidateOf x.t (y 3)) (y 7).sum)).map fun z => (r ^ L.length * z.1, z.2)).getD e 0 := by
  funext e
  have := congrFun (weighed_xy (hv x) r (spent x.t y)) e
  rw [spent_eq] at this
  simp only [xy, plainPart, List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
  revert this; cases (Early.flat r (spentV x (candidateOf x.t (y 3)) (y 7).sum))[e]? <;> simp +contextual [Prod.ext_iff]
theorem second_long (h : x.t.attempts ≤ 32) : (Early.flat r (spentV x (candidateOf x.t (y 3)) (y 7).sum)).length ≤ 90112 := by
  have := spent_pairs (t := x.t) y
  rw [← spent_eq, flat_length]; simp only [products, List.map_map, evalShown, Function.comp_def, List.length_map] at this ⊢; omega
theorem second_stops (h : x.t.attempts ≤ 32) (R : Fold) (L) : Stops R (plainPart x.t (hv x) r σ L (spent x.t y)) 90112 :=
  fun k e _ => by have := second_long (r := r) (y := y) h; rw [second_xy]; exact List.getD_eq_default _ _ (by simp; omega)
theorem second_made : Made 160000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : ℕ → Broadcast G) (r σ : Kp) u₁ u₂ u₃ u₄, pk x u₁ → lives (candidateOf x.t (y 3)) u₂ →
    _root_.Cost.both vals vals ((y 7).sum, (y 11).word) u₃ → _root_.Cost.both four four (r, σ) u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄)
      (plainPart x.t (hv x) r σ (checked x.t y) (spent x.t y)) pairing g (102 * 2 ^ 35) := by
  apply Exists.intro; refine ⟨fun G E x y r σ u₁ u₂ u₃ u₄ h₁ h₂ h₃ h₄ => ?_, ?_⟩
  · have F := h₁.ok.facts
    have hl := second_long (r := r) (y := y) F.K32
    have : Has pk x u₁ := ⟨h₁⟩
    let V := pair (pair (pair u₁ u₂) u₃) u₄
    have a₁ : Ev E V r four (.comp .fst .snd) 3 := ev_at' _ _ h₄.1
    have a₂ : Ev E V (candidateOf x.t (y 3)) lives (.comp .snd (.comp .fst .fst)) 5 := ev_at' _ _ h₂
    have h1 := ev_turn (ev_places (f := fun z j => (z, ((y 7).sum j).1)) (q := seen) (use2 (seek E V x) a₂ fun _ _ p p' =>
      us_made.spec G E x _ _ _ ⟨p⟩ ⟨p'⟩) fun z =>
        have : Ev E (pair V z.w) (y 7).sum vals (.comp .fst (.comp .snd (.comp .fst .fst))) 7 := ev_at' _ _ h₃.1
        seekAs E _ _ _)
    have h2 := use2 a₁ (h1.as (r' := many seen (2 ^ 22)) fun _ p => p.le (p.1.trans (by norm_num))) fun _ _ p p' =>
      flat_made.spec E r (spentV x (candidateOf x.t (y 3)) (y 7).sum) _ _ ⟨p⟩ ⟨p'⟩ (by omega)
    have h3 := use4 (seek E V x) a₂ (ev_at' (.comp .snd (.comp .snd .fst)) 5 h₃.2) (ev_snd h₄) fun _ _ _ _ p₁ p₂ p₃ p₄ =>
      rights_made.spec G E x y r σ _ _ _ _ p₁ p₂ p₃ p₄
    have h4 := seekAs E V (r ^ (49 * polysPerVector x.t + 3701 * attemptGroups x.t)) four
    rw [← (checked_rights (y := y) (r := r) (σ := σ) F).1] at h4
    have h5 := fun z : Held (_root_.Cost.both (_root_.Cost.both (many (_root_.Cost.both four four) 90112) four) (_root_.Cost.both four four) : _root_.Cost.Rep ((List (Kp × Kp) × Kp) × Kp × Kp)) =>
      ev_pair (((seek E z.w z.a.1.1).revMap (f := fun a => (z.a.2.1 * a.1, a.2)) (s := _root_.Cost.both four four) fun _ => Ev.want).comp fun u p =>
        tabulate_made.spec _ E _ 0 _ u (p.le (p.1.trans (by norm_num)))) (seekAs E z.w (z.a.2.1 * z.a.1.2 + z.a.2.2) four)
    exact ((ev_pair (h2.as (r' := _root_.Cost.both (many (_root_.Cost.both four four) 90112) four) fun _ p => ⟨p.1.le (by simpa using hl), p.2⟩) (ev_pair h4 h3)).comp
      fun u p => (h5 ⟨_, u, p⟩).as (r' := pairing) fun _ q => ⟨by rw [second_xy]; simpa only [List.map_reverse, List.reverse_reverse] using q.1,
        by have := q.2; dsimp only at this; rw [← spent_eq, ← weighed_z] at this; exact this⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Engine
