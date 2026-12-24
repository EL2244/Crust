import Rep3.Protocol.Order
/-! What has been seen depends neither on later messages nor, before the input is supplied, on the box. -/
namespace Faest.Rep3.Three
namespace Causal
open Paths Order
variable {F G : Full} {C : Choice} {P : Program} {B r s : Nat} {a b : Sent} {i j : Party}

theorem shares_left (F : Full) (r) :
    (F.shares (r + 1)).1 = (F.left r).update (F.op r) ((F.right r).toNext (F.op r)) (F.got (F.c + 2) r) := rfl

theorem shares_right (F : Full) (r) : (F.shares (r + 1)).2 = (F.right r).update (F.op r)
    (if ((F.op r).shows (F.c + 1)).isSome then (F.nominal r).toNext (F.op r) else F.got (F.c + 1) r) ((F.left r).toPrev (F.op r)) := rfl

theorem left_accepts (m) : (F.leftLine r).accepts m = (F.left r).accepts (F.op r) ((F.right r).toNext (F.op r)) m := rfl

theorem right_accepts (m) : (F.rightLine r).accepts m = ((((F.op r).shows (F.c + 1)).isNone || F.agreed r && m = (F.nominal r).toNext (F.op r)) &&
    (F.right r).passes (F.op r) m ((F.left r).toPrev (F.op r))) := rfl

theorem waits_of_shows {op : Op} {c : Party} (h : (op.shows (c + 1)).isSome) : (op.size (c + 2) (c + 1)).isSome := by
  rw [Len.size_LR]; cases op <;> first | exact absurd h Bool.false_ne_true | simpa [Op.sizeToPrev] using h

theorem eq_of_silent {x y : Bits} {n : Option Nat} (hx : x.length = n.getD 0) (hy : y.length = n.getD 0) (h : n.isSome → x = y) : x = y := by
  cases n with
  | none => rw [List.eq_nil_of_length_eq_zero hx, List.eq_nil_of_length_eq_zero hy]
  | some _ => exact h rfl

theorem of_take {p q : List Op} (h : q.take (r + 1) = p.take (r + 1)) : q.take r = p.take r ∧ q[r]? = p[r]? ∧ opAt q r = opAt p r := by
  have e : q[r]? = p[r]? := by simpa using congrArg (·[r]?) h
  exact ⟨by simpa [List.take_take] using congrArg (·.take r) h, e, by simp [opAt, e]⟩

/-- `G` is the same as `F` wherever a party gets to. -/
structure Near (F G : Full) (C : Choice) (P : Program) (B : Nat) (a : Sent) : Prop where
  f : F.Good C P B
  g : G.Good C P B
  c : G.c = F.c
  fixed : G.fixed = F.fixed
  input : G.input = F.input
  out : Supplied P F.c a → G.out = F.out
  path : ∀ {r}, F.Reached a r → G.path.take (r + 1) = F.path.take (r + 1)
  blocks : ∀ {r}, F.Reached a r → ∀ j, G.blocks j r = F.blocks j r
  got : ∀ {r i}, F.reach a (r + 1) i → G.got i r = F.got i r

/-- The parties that reach step `r` are in the same state. -/
def Equal (F G : Full) (a : Sent) (r : Nat) : Prop :=
  (F.reach a r (F.c + 2) → G.left r = F.left r) ∧ (F.reach a r (F.c + 1) → G.right r = F.right r)

namespace Near
variable (n : Near F G C P B a)
include n

theorem op (h : F.Reached a r) : G.op r = F.op r := (of_take (n.path h)).2.2

theorem toLeft (q : Equal F G a r) (h : F.Reached a r) (w : ∀ j, j ≠ F.c → ((F.op r).size j (F.c + 2)).isSome → F.reach a r j) :
    (G.right r).toNext (F.op r) = (F.right r).toNext (F.op r) := by
  have := n.g.length_rightNext r
  rw [n.op h, n.c] at this
  exact eq_of_silent this (n.f.length_rightNext r) fun x => by rw [q.2 (w _ (ne10 _) (by rwa [Len.size_RL]))]

theorem toRight (q : Equal F G a r) (h : F.Reached a r) (w : ∀ j, j ≠ F.c → ((F.op r).size j (F.c + 1)).isSome → F.reach a r j) :
    (G.left r).toPrev (F.op r) = (F.left r).toPrev (F.op r) := by
  have := n.g.length_leftPrev r
  rw [n.op h, n.c] at this
  exact eq_of_silent this (n.f.length_leftPrev r) fun x => by rw [q.1 (w _ (ne20 _) (by rwa [Len.size_LR]))]

theorem equal (r) : Equal F G a r := by
  have lift {r} (l : F.reach a r (F.c + 2) → (G.shares r).1 = (F.shares r).1) (m : F.reach a r (F.c + 1) → (G.shares r).2 = (F.shares r).2) :
      Equal F G a r :=
    ⟨fun h => by simp only [Full.left, Full.leftOf, Full.hand, l h, n.c, n.fixed, n.input, n.blocks ⟨_, h⟩],
     fun h => by simp only [Full.right, Full.rightOf, Full.hand, m h, n.c, n.fixed, n.input, n.blocks ⟨_, h⟩]⟩
  induction r with
  | zero => exact lift (fun _ => rfl) fun _ => rfl
  | succ r q =>
    refine lift (fun h => ?_) fun h => ?_
    · rw [shares_left, shares_left, n.op ⟨_, h.1⟩, n.c, n.got h, q.1 h.1, n.toLeft q ⟨_, h.1⟩ h.2.2.1]
    · rw [shares_right, shares_right, n.op ⟨_, h.1⟩, n.c, n.got h, q.2 h.1, n.toRight q ⟨_, h.1⟩ h.2.2.1]
      split
      · simp only [Full.nominal, q.2 h.1, q.1 (h.2.2.1 _ (ne20 _) (waits_of_shows ‹_›))]
      · rfl

theorem agreed (l : F.reach a r (F.c + 2)) (m : F.reach a r (F.c + 1)) : G.agreed r = F.agreed r := by
  rw [Bool.eq_iff_iff, agreed_iff, agreed_iff]
  refine forall_congr' fun s => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h => ?_
  rw [n.op ⟨_, reach_le l (Nat.le_of_lt h)⟩, n.c, n.got (reach_le l h), n.got (reach_le m h)]

theorem reach (r) : G.reach a r = F.reach a r := by
  induction r with
  | zero => funext i; simp only [Full.reach, n.c]
  | succ r ih =>
    funext i
    simp only [Full.reach, ih]
    refine propext (and_congr_right fun h => ?_)
    have hr : F.Reached a r := ⟨i, h⟩
    obtain ⟨t, e, o⟩ := of_take (n.path hr)
    have gets (m) : G.Gets a i r m = F.Gets a i r m := by simp only [Full.Gets, incoming, Full.op, t, o, n.c]
    have q := n.equal r
    rw [n.op hr, n.c]
    refine and_congr (by simpa using congrArg (·.isSome = true) e) (and_congr_right fun w => exists_congr fun m => ?_)
    suffices (G.line i r).accepts m = (F.line i r).accepts m by rw [this, gets]
    simp only [Full.line, alive n.f hr, alive n.g ⟨i, ih ▸ h⟩, n.c, Bool.false_eq_true, ite_false]
    rcases honest h with rfl | rfl
    · rw [ite_eq_right (ne12 _), ite_eq_right (ne12 _), right_accepts, right_accepts, n.op hr, n.c, q.2 h, n.toRight q hr w]
      cases s : (F.op r).shows (F.c + 1) with
      | none => simp only [Option.isNone_none, Bool.true_or]
      | some _ =>
        have l := w _ (ne20 _) (waits_of_shows (by rw [s]; rfl))
        rw [n.agreed l h, show G.nominal r = F.nominal r by rw [Full.nominal, q.1 l, q.2 h]; rfl]
    · rw [ite_eq_left rfl, ite_eq_left rfl, left_accepts, left_accepts, n.op hr, q.1 h, n.toLeft q hr w]

/-- At an opening the nominal shares are settled, even if one party has not got there. -/
theorem nominal {all x} (h : F.Reached a r) (e : F.op r = .opening all x) (hs : s ≤ r) :
    (G.left s).nxt.state = (F.left s).nxt.state ∧ (G.right s).own.state = (F.right s).own.state := by
  induction s with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih =>
    by_cases past : ∀ j, j ≠ F.c → F.reach a (s + 1) j
    · rw [(n.equal _).1 (past _ (ne20 _)), (n.equal _).2 (past _ (ne10 _))]; exact ⟨rfl, rfl⟩
    have ih := ih (by omega)
    have hr := reached_le h (show s ≤ r by omega)
    show (G.shares (s + 1)).1.2.state = (F.shares (s + 1)).1.2.state ∧ (G.shares (s + 1)).2.1.state = (F.shares (s + 1)).2.1.state
    simp only [shares_left, shares_right, n.op hr, Me.update]
    cases o : F.op s with
    | input => cases n.f.shape.input o; exact absurd (fun _ => inputs_done n.f h e) past
    | layer ps =>
      cases ps with
      | nil => exact ih
      | cons q ps =>
        obtain ⟨t, p, x, y, v⟩ := checked n.f e hs o List.mem_cons_self
        exact absurd (fun _ hj => reach_le (both h y (by rw [v]; trivial) hj) x) past
    | random =>
      simp only [Hand.update, ih.1, ih.2]
      simp only [Full.left, Full.right, Full.leftOf, Full.rightOf, Full.hand, n.c, n.blocks hr, and_self]
    | _ => exact ih

theorem forced {all x} (h : F.Reached a r) (e : F.op r = .opening all x) : G.forced r = F.forced r := by
  have o := n.out (supplied n.f (inputs_done n.f h e (ne20 _)))
  have k := n.nominal h e (Nat.le_refl r)
  have p : G.path = F.path := by rw [n.g.path, n.f.path, o]
  simp only [Full.forced, n.op h, e, o, p, n.c, Full.nominal, Hand.secret, Hand.get, k.1, k.2]
  simp only [Full.left, Full.right, Full.leftOf, Full.rightOf, Full.hand, n.c, n.fixed]
  rfl

theorem seen : G.seen a = F.seen a := by
  funext i r
  unfold Full.seen
  rw [n.reach]
  split
  next h =>
    have hr : F.Reached a r := ⟨i, h⟩
    suffices (G.line i r).message = (F.line i r).message by rw [this, (of_take (n.path hr)).2.1, n.op hr, n.c]
    simp only [Full.line, alive n.f hr, alive n.g ⟨i, n.reach r ▸ h⟩, n.c, Bool.false_eq_true, ite_false]
    rcases honest h with rfl | rfl
    · simp only [ne12, ite_false, Full.rightLine, n.op hr, (n.equal r).2 h]
      cases e : F.op r <;> first | rw [n.forced hr e] | simp only [Bool.false_eq_true, ite_false]
    · simp only [ite_true, Full.leftLine, n.op hr, (n.equal r).1 h]
      cases e : F.op r <;> first | rw [n.forced hr e] | simp only [Bool.false_eq_true, ite_false]
  · rfl

end Near

/-- All branches are the same until the first opening. -/
theorem follow_take (S : Settings) (L : Listing) (o o' before k) (h : ∀ all x, Op.opening all x ∉ (S.opsFrom before (follow L o)).take k) :
    (S.opsFrom before (follow L o')).take k = (S.opsFrom before (follow L o)).take k := by
  induction L generalizing before k with
  | done => rfl
  | step i next ih =>
    simp only [follow, Settings.opsFrom, List.take_append, List.mem_append, not_or] at h ⊢
    congr 1
    cases i with
    | opening x =>
      have : k - (S.ops before (.opening x)).length = 0 := Classical.byContradiction fun z =>
        (h true fun _ => some x).1 (by rw [List.take_of_length_le (by omega)]; simp [Settings.ops])
      rw [this]; rfl
    | _ => exact ih _ _ _ fun all x => (h all x).2

theorem incoming_mono {path q q' m} (h : q <+: q') (e : incoming path i j q r = some m) : incoming path i j q' r = some m := by
  obtain ⟨t, rfl⟩ := h
  unfold incoming at *
  split at e
  · rw [ite_eq_left ‹_›, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
  · rw [ite_eq_right ‹_›, e]

end Causal
open Causal

theorem causalStep : CausalStep := by
  intro I σ input a b out out' sub same
  have f := I.good σ input a out
  have path {r} (h : (I.full σ input a out).Reached a r) : (I.path out').take (r + 1) = (I.path out).take (r + 1) := by
    by_cases s : Supplied I.P I.c a
    · rw [same s]
    refine congrArg (_ :: ·) (follow_take _ _ _ _ _ _ fun all x m => ?_)
    obtain ⟨t, l, e⟩ := Paths.of_mem_take (path := I.path out) (r := r + 1) (List.mem_cons_of_mem _ m)
    exact s ((orderStep _ _ _ _ a f).opening t all x (Order.reached_le h (by omega)) e).2.2
  refine Near.seen ⟨f, I.good .., rfl, rfl, rfl, same, path, fun {r} h j => ?_, fun {r i} h => ?_⟩
  · obtain ⟨t, -, o⟩ := of_take (path h)
    show block (I.path out') _ _ _ = block (I.path out) _ _ _
    rw [block, t, o]; rfl
  · obtain ⟨t, -, o⟩ := of_take (path ⟨i, h.1⟩)
    obtain ⟨m, ⟨e : incoming (I.path out) I.c i (a i) r = _, -⟩, -⟩ := h.2.2.2
    show fit (((opAt (I.path out') r).size I.c i).getD 0) ((incoming (I.path out') I.c i (b i) r).getD []) =
      fit (((opAt (I.path out) r).size I.c i).getD 0) ((incoming (I.path out) I.c i (a i) r).getD [])
    rw [e, ← incoming_mono (sub i) e]
    simp only [incoming, t, o]

/-- The same for the simulator's run. -/
theorem Causal.sim (I : Inst) (box σ) {a b} (sub : Sub a b) : (I.sim box σ b).seen a = (I.sim box σ a).seen a := by
  refine causalStep I σ _ a b _ _ sub fun s => congrArg box ?_
  obtain ⟨t, e⟩ := sub (I.c + 2)
  rcases s with s | s
  · rw [s]; rfl
  · obtain ⟨x, l, s⟩ := List.exists_cons_of_ne_nil s
    rw [← e, s]; rfl

end Faest.Rep3.Three
