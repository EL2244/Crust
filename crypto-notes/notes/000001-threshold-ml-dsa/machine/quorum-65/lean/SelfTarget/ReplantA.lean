import SelfTarget.PlantDef
/-! The backward loop undoes the forward loop. -/
namespace Threshold.Target.Rep
open Skel Sig

theorem count_eq (c : Nat → Int) (n : Nat) :
    sumTo n (fun k => (iv (c k ≠ 0) : Int)) = (((List.range n).filter (c · ≠ 0)).length : Nat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, ih, List.range_succ, List.filter_append, List.length_append]
    by_cases h : c n = 0 <;> simp [iv, h]
theorem places_len {c : Nat → Int} {i : Nat} (h : SibInv c i) : (places c).length = i - 207 := by
  have a := h.count
  have b := h.lo
  rw [count_eq] at a
  unfold places
  omega
theorem mem_places {c : Nat → Int} {j : Nat} : j ∈ places c ↔ j < 256 ∧ c j ≠ 0 := by
  simp [places]
theorem places_nodup (c : Nat → Int) : (places c).Nodup := List.nodup_range.filter _
/-- The place in d with the rank of j in c. -/
def move (c d : Nat → Int) (j : Nat) : Nat := (places d).getD ((places c).idxOf j) 0
theorem move_spec {c d : Nat → Int} (e : (places c).length = (places d).length) {j : Nat} (h : j ∈ places c) :
    move c d j ∈ places d ∧ move d c (move c d j) = j := by
  have a : (places c).idxOf j < (places c).length := List.idxOf_lt_length_of_mem h
  have b : (places c).idxOf j < (places d).length := e ▸ a
  have x : move c d j = (places d)[(places c).idxOf j] := by
    unfold move; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b]; rfl
  refine ⟨x ▸ List.getElem_mem b, ?_⟩
  rw [x]
  unfold move
  rw [(places_nodup d).idxOf_getElem _ b, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a]
  exact List.getElem_idxOf a

def undo (d : Nat → Int) (i k : Nat) : Nat → Int := fun n => if n = i then 0 else if n = k then d i else d n
theorem step_at (c : Nat → Int) (i j : Nat) (h : Bool) : sibStep c i j h j ≠ 0 ∧ decide (sibStep c i j h j = -1) = h := by
  cases h <;> simp [sibStep]
theorem undo_step {c : Nat → Int} {i : Nat} (z : c i = 0) (j : Nat) (h : Bool) : undo (sibStep c i j h) i j = c := by
  funext n
  unfold undo sibStep
  by_cases a : n = i
  · rw [if_pos a, a, z]
  · by_cases b : n = j
    · subst b; simp [a, Ne.symm a]
    · simp [a, b]
theorem step_undo {d : Nat → Int} {i k : Nat} (t : d k = -1 ∨ d k = 0 ∨ d k = 1) (z : d k ≠ 0) :
    sibStep (undo d i k) i k (decide (d k = -1)) = d := by
  funext n
  unfold undo sibStep
  by_cases b : n = k
  · subst b
    rcases t with t | t | t
    · simp [t]
    · exact absurd t z
    · simp [t]
  · by_cases a : n = i
    · subst a; simp [b, Ne.symm b]
    · simp [a, b]
theorem count_step {c : Nat → Int} {i j : Nat} (hz : c i = 0) (hi : i < 256) (hj : j < 256) (b : Bool) :
    sumTo 256 (fun k => (iv (sibStep c i j b k ≠ 0) : Int)) = sumTo 256 (fun k => (iv (c k ≠ 0) : Int)) + 1 := by
  have e : ∀ k, k < 256 → (iv (sibStep c i j b k ≠ 0) : Int)
      = iv (c k ≠ 0) + ((if k = j then 1 - iv (c j ≠ 0) else 0) + (if k = i then iv (c j ≠ 0) else 0)) := by
    intro k _
    unfold sibStep iv
    by_cases h1 : k = j
    · subst h1
      by_cases h2 : k = i
      · subst h2; cases b <;> simp [hz]
      · cases b <;> simp [h2] <;> split <;> omega
    · by_cases h2 : k = i
      · subst h2; simp [h1, hz]
      · simp [h1, h2]
  rw [sumTo_congr e, sumTo_add, sumTo_add, sumTo_single 256 j _ hj (fun k _ hk => if_neg hk),
    sumTo_single 256 i _ hi (fun k _ hk => if_neg hk), if_pos rfl, if_pos rfl]
  omega
theorem undo_inv {d : Nat → Int} {i k : Nat} (h : SibInv d (i + 1)) (lo : 207 ≤ i) (hk : k ∈ places d) :
    k ≤ i ∧ SibInv (undo d i k) i := by
  have m := mem_places.1 hk
  have le : k ≤ i := Nat.le_of_not_lt fun x => m.2 (h.zero k x)
  have hi := h.hi
  refine ⟨le, lo, by omega, fun n => ?_, fun n hn => ?_, ?_⟩
  · unfold undo
    split
    · exact .inr (.inl rfl)
    · split <;> exact h.tern _
  · unfold undo
    split
    · rfl
    · rw [if_neg (by omega)]; exact h.zero n (by omega)
  · have a := count_step (c := undo d i k) (i := i) (j := k) (if_pos rfl) (by omega) m.1 (decide (d k = -1))
    rw [step_undo (h.tern k) m.2, h.count] at a
    omega

theorem off (i a b : Nat) (h : b ≤ i + a) (t : Nat) : i + 1 + a - b ≤ t ↔ i + a - b ≤ t ∧ t ≠ i + a - b := by omega
theorem loop_done (sg : Nat → Bool) (l : List Nat) (d : Nat → Int) : sibLoop sg l 256 d = (d, 256) := by
  cases l <;> simp [sibLoop]
theorem rerun_done (sg : Nat → Bool) (d c : Nat → Int) (l : List Nat) : rerun sg d l 256 c = (l, sg, d) := by
  cases l <;> simp [rerun]
theorem rerun_skip (sg : Nat → Bool) (d c : Nat → Int) (l : List Nat) {i j : Nat} (hi : i < 256) (hj : i < j) :
    rerun sg d (j :: l) i c = (j :: (rerun sg d l i c).1, (rerun sg d l i c).2) := by
  rw [rerun, if_neg (by omega), if_pos hj]
theorem rerun_take (sg : Nat → Bool) (d c : Nat → Int) (l : List Nat) {i j : Nat} (hi : i < 256) (hj : j ≤ i) {c' r k}
    (e1 : c' = sibStep c i j (sg (i + 49 - 256))) (e2 : r = rerun sg d l (i + 1) c') (e3 : k = move c' r.2.2 j) :
    rerun sg d (j :: l) i c = (k :: r.1, setAt r.2.1 (i + 49 - 256) (decide (r.2.2 k = -1)), undo r.2.2 i k) := by
  subst e1 e2 e3
  rw [rerun, if_neg (by omega), if_neg (by omega)]
  rfl

/-- What the two loops have in common from place i on. -/
structure Spec (sign : Nat → Bool) (d : Nat → Int) (l : List Nat) (i : Nat) (c : Nat → Int)
    (r : List Nat × (Nat → Bool) × (Nat → Int)) : Prop where
  inv : SibInv r.2.2 i
  len : r.1.length = l.length
  lt : (∀ x ∈ l, x < 256) → ∀ x ∈ r.1, x < 256
  rest : ∀ t, 49 ≤ t → r.2.1 t = sign t
  ends : ∀ sg : Nat → Bool, (∀ t, i + 49 - 256 ≤ t → t < 49 → sg t = r.2.1 t) → sibLoop sg r.1 i r.2.2 = (d, 256)
  again : ∀ sg : Nat → Bool, (∀ t, i + 49 - 256 ≤ t → t < 49 → sg t = r.2.1 t) →
    ∀ r', r' = rerun sg (sibLoop sign l i c).1 r.1 i r.2.2 →
      r'.1 = l ∧ r'.2.2 = c ∧ ∀ t, i + 49 - 256 ≤ t → t < 49 → r'.2.1 t = sign t
theorem spec_done (sign : Nat → Bool) {d : Nat → Int} (hd : SibInv d 256) (l : List Nat) (c : Nat → Int) :
    Spec sign d l 256 c (rerun sign d l 256 c) := by
  rw [rerun_done]
  refine ⟨hd, rfl, id, fun _ _ => rfl, fun sg _ => loop_done .., fun sg _ r' e => ?_⟩
  rw [loop_done, rerun_done] at e
  subst e
  exact ⟨rfl, rfl, fun t a b => by omega⟩
theorem rerun_spec (sign : Nat → Bool) {d : Nat → Int} (hd : SibInv d 256) (l : List Nat) : ∀ i c, SibInv c i →
    256 ≤ (sibLoop sign l i c).2 → Spec sign d l i c (rerun sign d l i c) := by
  induction l with
  | nil =>
    intro i c h f
    obtain rfl : i = 256 := Nat.le_antisymm h.hi f
    exact spec_done sign hd _ c
  | cons j l ih =>
    intro i c h f
    by_cases a : 256 ≤ i
    · obtain rfl : i = 256 := Nat.le_antisymm h.hi a
      exact spec_done sign hd _ c
    have hi : i < 256 := by omega
    by_cases b : i < j
    · have e : sibLoop sign (j :: l) i c = sibLoop sign l i c := by rw [Sig.sibLoop_cons, if_neg a, if_pos b]
      rw [e] at f
      have s := ih i c h f
      rw [rerun_skip _ _ _ _ hi b]
      refine ⟨s.inv, congrArg (· + 1) s.len, fun x y m => ?_, s.rest, fun sg g => ?_, fun sg g r' e' => ?_⟩
      · exact (List.mem_cons.1 m).elim (fun z => z ▸ x j List.mem_cons_self)
          (s.lt (fun w m => x w (List.mem_cons_of_mem _ m)) y)
      · exact (by rw [Sig.sibLoop_cons, if_neg a, if_pos b] : sibLoop sg (j :: _) i _ = _).trans (s.ends sg g)
      · rw [e, rerun_skip _ _ _ _ hi b] at e'
        have x := s.again sg g _ rfl
        subst e'
        exact ⟨congrArg (j :: ·) x.1, x.2⟩
    · have hj : j ≤ i := by omega
      have lo := h.lo
      generalize hc : sibStep c i j (sign (i + 49 - 256)) = c'
      have e : sibLoop sign (j :: l) i c = sibLoop sign l (i + 1) c' := by rw [Sig.sibLoop_cons, if_neg a, if_neg b, hc]
      have h' : SibInv c' (i + 1) := hc ▸ h.step hi hj _
      rw [e] at f
      have s := ih (i + 1) c' h' f
      generalize hr : rerun sign d l (i + 1) c' = r at s
      have sj := step_at c i j (sign (i + 49 - 256))
      rw [hc] at sj
      have mv := move_spec ((places_len h').trans (places_len s.inv).symm) (mem_places.2 ⟨by omega, sj.1⟩)
      generalize hk : move c' r.2.2 j = k at mv
      have u := undo_inv s.inv lo mv.1
      have mk := mem_places.1 mv.1
      have su := step_undo (i := i) (s.inv.tern k) mk.2
      rw [rerun_take _ _ _ _ hi hj hc.symm hr.symm hk.symm]
      have o := off i 49 256 (by omega)
      have up : ∀ sg : Nat → Bool, (∀ t, i + 49 - 256 ≤ t → t < 49 → sg t = setAt r.2.1 (i + 49 - 256) (decide (r.2.2 k = -1)) t) →
          sg (i + 49 - 256) = decide (r.2.2 k = -1) ∧ ∀ t, i + 1 + 49 - 256 ≤ t → t < 49 → sg t = r.2.1 t := fun sg g =>
        ⟨(g _ (Nat.le_refl _) (by omega)).trans (setAt_self ..),
          fun t x y => (g t ((o t).1 x).1 y).trans (setAt_ne _ _ ((o t).1 x).2)⟩
      refine ⟨u.2, congrArg (· + 1) s.len, fun x y m => ?_, fun t x => (setAt_ne _ _ (by omega)).trans (s.rest t x),
        fun sg g => ?_, fun sg g r' e' => ?_⟩
      · exact (List.mem_cons.1 m).elim (fun z => z ▸ mk.1) (s.lt (fun w m => x w (List.mem_cons_of_mem _ m)) y)
      · have x := up sg g
        refine (by rw [Sig.sibLoop_cons, if_neg a, if_neg (by omega), x.1, su] : sibLoop sg (k :: _) i _ = _).trans (s.ends sg x.2)
      · have x := up sg g
        have y := s.again sg x.2 _ rfl
        rw [e, rerun_take _ _ _ _ hi u.1 (c' := r.2.2) (by rw [x.1, su]) rfl (k := j) (by rw [y.2.1, mv.2])] at e'
        subst e'
        refine ⟨congrArg (j :: ·) y.1, ?_, fun t p q => ?_⟩
        · show undo _ i j = c
          rw [y.2.1, ← hc]
          exact undo_step (h.zero i (Nat.le_refl _)) ..
        · show setAt _ _ _ t = _
          by_cases z : t = i + 49 - 256
          · rw [z, setAt_self, y.2.1]; exact sj.2
          · rw [setAt_ne _ _ z]; exact y.2.2 t ((o t).2 ⟨p, z⟩) q
end Threshold.Target.Rep
