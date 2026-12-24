import Rep3.Protocol.Defs
/-! How the completed run depends on its past. -/
namespace Faest.Rep3.Three.Misses
variable {F G : Full} {r s : Nat}

theorem right_ne_left : ∀ c : Party, c + 1 ≠ c + 2 := by decide
theorem corrupt_ne_left : ∀ c : Party, c ≠ c + 2 := by decide
theorem honest_cases : ∀ {c i : Party}, i ≠ c → i = c + 2 ∨ i = c + 1 := by decide

/-- The same streams and the same messages to `L` before step `r`. -/
structure Same (r : Nat) (F G : Full) : Prop where
  c : G.c = F.c
  fixed : G.fixed = F.fixed
  path : G.path = F.path
  input : G.input = F.input
  blocks : ∀ j s, s < r → G.blocks j s = F.blocks j s
  left : ∀ s, s < r → G.got (F.c + 2) s = F.got (F.c + 2) s

/-- And the same messages to `R` in layers. -/
structure Twin (r : Nat) (F G : Full) : Prop extends Same r F G where
  right : ∀ s ps sh, s < r → F.op s = .layer ps sh → G.got (F.c + 1) s = F.got (F.c + 1) s

theorem Same.op (h : Same r F G) : G.op s = F.op s := congrArg (opAt · s) h.path

theorem Twin.shares (h : Twin r F G) (hs : s ≤ r) : G.shares s = F.shares s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have l : G.leftOf s = F.leftOf s := by
      funext x; simp only [Full.leftOf, Full.hand, h.c, h.fixed, h.input, h.blocks _ s hs]
    have r : G.rightOf s = F.rightOf s := by
      funext x; simp only [Full.rightOf, Full.hand, h.c, h.fixed, h.input, h.blocks _ s hs]
    simp only [Full.shares, ih (by omega), l, r, h.op, h.c, h.left s hs]
    congr 1
    cases e : F.op s with
    | layer ps sh => rw [h.right s ps sh hs e]
    | _ => rfl

theorem Twin.leftMe (h : Twin r F G) (hs : s < r) : G.left s = F.left s := by
  simp only [Full.left, Full.leftOf, Full.hand, h.c, h.fixed, h.input, h.blocks _ s hs, h.shares (Nat.le_of_lt hs)]
theorem Twin.rightMe (h : Twin r F G) (hs : s < r) : G.right s = F.right s := by
  simp only [Full.right, Full.rightOf, Full.hand, h.c, h.fixed, h.input, h.blocks _ s hs, h.shares (Nat.le_of_lt hs)]
theorem Twin.nominal (h : Twin r F G) (hs : s < r) : G.nominal s = F.nominal s := by
  simp only [Full.nominal, h.leftMe hs, h.rightMe hs]

theorem Twin.tosses (h : Twin r F G) (hs : s ≤ r) : G.tosses s = F.tosses s := congrArg (·.1.1.tosses) (h.shares hs)

theorem Twin.slips (h : Twin r F G) (hs : s ≤ r) : G.slips s = F.slips s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [Full.slips, Full.errors, ih (by omega), h.op, h.nominal hs, h.c, h.left s hs]

/-- The run in which the corrupt party does not equivocate. -/
def consistent (F : Full) : Full := { F with
  got := fun i s => if i = F.c + 2 then F.got i s else match F.op s with | .layer ps _ => maskedPart ps (F.got (F.c + 2) s) | _ => [] }

theorem consistent_left : (consistent F).got (F.c + 2) s = F.got (F.c + 2) s := ite_eq_left rfl
theorem consistent_right {ps sh} (e : F.op s = .layer ps sh) : (consistent F).got (F.c + 1) s = maskedPart ps (F.got (F.c + 2) s) := by
  simp only [consistent, ite_eq_right (right_ne_left _), e]

theorem Same.twin (h : Same r F G) : Twin r (consistent F) (consistent G) := by
  refine ⟨⟨h.c, h.fixed, h.path, h.input, h.blocks, fun s hs => ?_⟩, fun s ps sh hs (e : F.op s = _) => ?_⟩
  · have := consistent_left (F := G) (s := s)
    rw [h.c, h.left s hs] at this
    exact this.trans consistent_left.symm
  · have := consistent_right (h.op.trans e)
    rw [h.c, h.left s hs] at this
    exact this.trans (consistent_right e).symm

theorem twin_of_agreed (h : F.agreed r = true) : Twin r F (consistent F) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => consistent_left⟩, fun s ps sh hs e => ?_⟩
  have := List.all_eq_true.1 h s (List.mem_range.2 hs)
  simp only [e, decide_eq_true_eq] at this
  rw [consistent_right e, this]

/-! ## Reaching a step -/
variable {a b : Sent} {i : Party}

theorem reach_le (h : F.reach a r i) (hs : s ≤ r) : F.reach a s i := by
  induction hs with
  | refl => exact h
  | step _ ih => exact ih h.1

theorem incoming_mono {path i j q q' m} (h : q <+: q') (e : incoming path i j q r = some m) : incoming path i j q' r = some m := by
  obtain ⟨t, rfl⟩ := h
  unfold incoming at e ⊢
  split
  next k => rw [ite_eq_left k] at e; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
  next k => rwa [ite_eq_right k] at e

theorem reach_mono (h : Sub a b) : F.reach a r i → F.reach b r i := by
  induction r generalizing i with
  | zero => exact id
  | succ r ih => exact fun ⟨x, l, y, m, g, o⟩ => ⟨ih x, l, fun j n w => ih (y j n w), m, ⟨incoming_mono (h i) g.1, g.2⟩, o⟩

theorem reach_iff_seen : F.reach a r i ↔ (F.seen a i r).isSome = true := by
  by_cases h : F.reach a r i <;> simp [Full.seen, h]

/-- Nobody completes a toss before `L` has reached it. -/
theorem left_of_toss {p k} (e : F.op r = .toss p k) (h : F.reach a s i) (hs : r < s) : F.reach a r (F.c + 2) := by
  have h := reach_le (s := r + 1) h hs
  rcases honest_cases (reach_le h (Nat.zero_le _)) with rfl | rfl
  · exact h.1
  · refine h.2.2.1 _ (corrupt_ne_left _).symm ?_
    rw [e, Op.size, ite_eq_left ((by decide : ∀ c : Party, c + 1 = c + 2 + 2) _)]; rfl

theorem Twin.line (h : Twin r F G) (hg : G.got = F.got) (ho : G.out = F.out) (hs : s < r) : G.line i s = F.line i s := by
  have ag : G.agreed s = F.agreed s := by simp only [Full.agreed, h.op, hg, h.c]
  have d : G.dead s = F.dead s := by simp only [Full.dead, h.op, ag, h.leftMe hs]
  simp only [Full.line, d, Full.leftLine, Full.rightLine, Full.forced, h.op, ag, h.leftMe hs, h.rightMe hs, h.nominal hs, h.c, h.path, ho]

theorem Twin.reach (h : Twin r F G) (hg : G.got = F.got) (ho : G.out = F.out) (hs : s ≤ r) : G.reach a s = F.reach a s := by
  induction s with
  | zero => funext i; simp only [Full.reach, h.c]
  | succ s ih => funext i; simp only [Full.reach, Full.Gets, ih (by omega), h.line hg ho hs, h.op, h.c, h.path]

/-- Until `L` reaches a toss, nothing of it is seen but the tag of `R`. -/
theorem Twin.seen {p k} (h : Twin r F G) (hg : G.got = F.got) (ho : G.out = F.out) (e : F.op r = .toss p k)
    (tag : (G.line (F.c + 1) r).message = (F.line (F.c + 1) r).message) (no : ¬ F.reach a r (F.c + 2)) : G.seen a = F.seen a := by
  funext i s
  unfold Full.seen
  by_cases l : s ≤ r
  · rw [h.reach hg ho l, h.op, h.path, h.c]
    by_cases l' : s < r
    · rw [h.line hg ho l']
    obtain rfl : s = r := by omega
    split
    next x =>
      rcases honest_cases (reach_le x (Nat.zero_le _)) with rfl | rfl
      · exact absurd x no
      · rw [tag]
    next => rfl
  · rw [ite_eq_right fun x : F.reach a s i => no (left_of_toss e x (by omega))]
    refine ite_eq_right fun x => no ?_
    have := left_of_toss (h.op.trans e) x (by omega)
    rwa [h.reach hg ho (Nat.le_refl r), h.c] at this

theorem toss_tag {p k} (e : F.op r = .toss p k) : (F.line (F.c + 1) r).message =
    elements [element (F.blocks (F.c + 2) r .pad) 0 + hash (F.blocks (F.c + 1) r .keys) (F.blocks (F.c + 2) r .main) + (F.shares r).2.1.H] := by
  have d : F.dead r = false := by simp only [Full.dead, e]
  simp only [Full.line, d, ite_eq_right (right_ne_left _), Full.rightLine, e]
  rfl

end Faest.Rep3.Three.Misses
