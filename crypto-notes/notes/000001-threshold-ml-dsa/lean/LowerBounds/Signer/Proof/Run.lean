import LowerBounds.Signer.Statement.Beside
/-! # Runs tick by tick

A run is read through the packets that each tick sends. What a party has received is a function of these packets. -/
noncomputable section
namespace LowerBounds.Signer.Lag.Proof
open Classical Finset Function

variable {P Pay : Type} (R : Simplex P)

section Rules
variable {R}

theorem Quorum.mono {s s' : Set (P × Vote Pay)} (h : s ⊆ s') {v : Vote Pay} (q : R.Quorum s v) : R.Quorum s' v :=
  let ⟨Q, c, hQ⟩ := q; ⟨Q, c, fun x hx => h (hQ x hx)⟩

theorem Extends.mono {s s' : Set (P × Vote Pay)} (h : s ⊆ s') {v : ℕ} {b : Block Pay} (q : R.Extends s v b) :
    R.Extends s' v b :=
  ⟨q.1, q.2.1.imp id (Quorum.mono h), fun w h1 h2 => Quorum.mono h (q.2.2 w h1 h2)⟩

/-- No quorum if the voters lie in a small set. -/
theorem not_quorum {s : Set (P × Vote Pay)} {v : Vote Pay} (Q : Finset P) (hQ : #Q ≤ 2 * R.f)
    (h : ∀ q, (q, v) ∈ s → q ∈ Q) : ¬ R.Quorum s v := fun ⟨Q', c, hQ'⟩ => by
  have := card_le_card (s := Q') (t := Q) fun x hx => h x (hQ' x hx)
  omega

theorem enter_cases (t : ℕ) (n : Node P Pay) :
    (∃ b : Block Pay, b.view = n.view ∧ R.Quorum n.seen (.notarize b) ∧ R.enter t n =
      ({ n with view := n.view + 1, since := t,
                cast := n.cast ∪ {s | s = .finalize b ∧ .nullify n.view ∉ n.cast} }, {e ∈ n.seen | e.2 = .notarize b})) ∨
    ((¬ ∃ b : Block Pay, b.view = n.view ∧ R.Quorum n.seen (.notarize b)) ∧ R.Quorum n.seen (.nullify n.view) ∧
      R.enter t n = ({ n with view := n.view + 1, since := t }, {e ∈ n.seen | e.2 = .nullify n.view})) ∨
    ((¬ ∃ b : Block Pay, b.view = n.view ∧ R.Quorum n.seen (.notarize b)) ∧ ¬ R.Quorum n.seen (.nullify n.view) ∧
      R.enter t n = (n, ∅)) := by
  unfold Simplex.enter
  split_ifs with h1 h2
  · exact .inl ⟨_, h1.choose_spec.1, h1.choose_spec.2, rfl⟩
  · exact .inr (.inl ⟨h1, h2, rfl⟩)
  · exact .inr (.inr ⟨h1, h2, rfl⟩)

theorem notarize_cases (n : Node P Pay) :
    ((∀ s ∈ n.cast, s.view ≠ n.view) ∧ ∃ b, (R.lead n.view, b) ∈ n.props ∧
      (∃ a x, b = .mk n.view a x ∧ R.Extends n.seen n.view a) ∧
      R.notarize n = { n with cast := insert (.notarize b) n.cast }) ∨
    (¬ ((∀ s ∈ n.cast, s.view ≠ n.view) ∧
      ∃ b, (R.lead n.view, b) ∈ n.props ∧ ∃ a x, b = .mk n.view a x ∧ R.Extends n.seen n.view a) ∧
      R.notarize n = n) := by
  unfold Simplex.notarize
  split_ifs with h
  · exact .inl ⟨h.1, _, h.2.choose_spec.1, h.2.choose_spec.2, rfl⟩
  · exact .inr ⟨h, rfl⟩

/-- The state after the arrivals are recorded. -/
def record (props : Set (P × Block Pay)) (votes : Set (P × Vote Pay)) (n : Node P Pay) : Node P Pay :=
  { n with props := n.props ∪ props, seen := n.seen ∪ votes }

theorem step_fst (p : P) (t : ℕ) (pay) (props) (votes) (n : Node P Pay) :
    (R.step p t pay props votes n).1 = R.timeout t (R.notarize (R.enter t (record props votes n)).1) := rfl

theorem enter_keeps (t : ℕ) (n : Node P Pay) : (R.enter t n).1.seen = n.seen ∧ (R.enter t n).1.props = n.props ∧
    n.cast ⊆ (R.enter t n).1.cast ∧ (R.enter t n).2 ⊆ n.seen := by
  rcases enter_cases (R := R) t n with ⟨b, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> simp

theorem notarize_keeps (n : Node P Pay) : (R.notarize n).seen = n.seen ∧ (R.notarize n).props = n.props ∧
    n.cast ⊆ (R.notarize n).cast ∧ (R.notarize n).view = n.view ∧ (R.notarize n).since = n.since := by
  rcases notarize_cases (R := R) n with ⟨_, b, _, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp

theorem timeout_keeps (t : ℕ) (n : Node P Pay) : (R.timeout t n).seen = n.seen ∧ (R.timeout t n).props = n.props ∧
    n.cast ⊆ (R.timeout t n).cast ∧ (R.timeout t n).view = n.view ∧ (R.timeout t n).since = n.since := by
  unfold Simplex.timeout; split_ifs <;> simp

theorem step_seen (p : P) (t : ℕ) (pay) (props) (votes) (n : Node P Pay) :
    (R.step p t pay props votes n).1.seen = n.seen ∪ votes := by
  rw [step_fst, (timeout_keeps _ _).1, (notarize_keeps _).1, (enter_keeps _ _).1]; rfl

theorem step_props (p : P) (t : ℕ) (pay) (props) (votes) (n : Node P Pay) :
    (R.step p t pay props votes n).1.props = n.props ∪ props := by
  rw [step_fst, (timeout_keeps _ _).2.1, (notarize_keeps _).2.1, (enter_keeps _ _).2.1]; rfl

theorem step_cast (p : P) (t : ℕ) (pay) (props) (votes) (n : Node P Pay) :
    n.cast ⊆ (R.step p t pay props votes n).1.cast :=
  ((enter_keeps (R := R) t (record props votes n)).2.2.1.trans (notarize_keeps _).2.2.1).trans (timeout_keeps _ _).2.2.1

/-- A vote in a post was received, or was cast by the sender. -/
theorem step_votes (p : P) (t : ℕ) (pay) (props) (votes) (n : Node P Pay) {e}
    (h : e ∈ (R.step p t pay props votes n).2.votes) :
    e ∈ (R.step p t pay props votes n).1.seen ∨ e.1 = p ∧ e.2 ∈ (R.step p t pay props votes n).1.cast := by
  rcases h with (h | h) | h
  · exact .inl (by rw [step_seen]; exact (enter_keeps (R := R) t (record props votes n)).2.2.2 h)
  · exact .inl h.1
  · exact .inr ⟨h.1, h.2.1⟩

/-- A vote is posted in the tick in which it is cast. -/
theorem step_posts (p : P) (t : ℕ) (pay) (props) (votes) (n : Node P Pay) {s}
    (h : s ∈ (R.step p t pay props votes n).1.cast) (h' : s ∉ n.cast) :
    (p, s) ∈ (R.step p t pay props votes n).2.votes := .inr ⟨rfl, h, h'⟩

end Rules

variable (D : Design P Pay) (A : Adversary P Pay) (ω : P → D.S)

/-- The state of a party at the start of a tick. -/
def st (t : ℕ) (p : P) : Node P Pay × D.S := (run R D A ω t).st p
/-- The state of a copy at the start of a tick. -/
def cp (t : ℕ) (p : P) : Node P Pay × D.S := (run R D A ω t).copy p
/-- The packet that a tick sends. -/
def pk (s : ℕ) (a d : P) : Packet D := (run R D A ω (s + 1)).sent s a d
/-- What arrives at a party in a tick. -/
def arr (t : ℕ) (p : P) (u : ℕ) (a : P) : Packet D := if A.net u a p = t then pk R D A ω u a p else .none D
/-- What the party's code reads in a tick. -/
def inbox (t : ℕ) (p : P) (u : ℕ) (a : P) : Packet D :=
  if p ∈ A.bad ∧ ¬ A.hear t p a then .none D else arr R D A ω t p u a
/-- What the party's code returns in a tick. -/
def out (t : ℕ) (p : P) : (Node P Pay × D.S) × (P → Packet D) :=
  act R D p t (inbox R D A ω t p) ∅ (st R D A ω t p)

theorem sent_eq (s t : ℕ) (h : s < t) : (run R D A ω t).sent s = (run R D A ω (s + 1)).sent s := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [← ih h]; simp [run, tick, update_of_ne h.ne]
    · rfl

theorem arr_eq (t : ℕ) (p : P) :
    (fun u a => if A.net u a p = t then (run R D A ω t).sent u a p else Packet.none D) = arr R D A ω t p := by
  funext u a
  unfold arr pk
  split_ifs with h
  · rw [sent_eq R D A ω u t (h ▸ A.later u a p)]
  · rfl

theorem inbox_eq (t : ℕ) (p : P) : (fun u a => if p ∈ A.bad ∧ ¬ A.hear t p a then Packet.none D else
    if A.net u a p = t then (run R D A ω t).sent u a p else Packet.none D) = inbox R D A ω t p := by
  funext u a
  unfold inbox
  rw [← arr_eq]

theorem st_zero (p : P) : st R D A ω 0 p = (.start, ω p) := rfl
theorem cp_zero (p : P) : cp R D A ω 0 p = (.start, ω p) := rfl

theorem st_succ (t : ℕ) (p : P) : st R D A ω (t + 1) p = (out R D A ω t p).1 := by
  unfold out; rw [← inbox_eq]; rfl

theorem cp_succ (t : ℕ) (p : P) : cp R D A ω (t + 1) p =
    (act R D p t (arr R D A ω t p) (A.fake t p (cp R D A ω t p).1) (cp R D A ω t p)).1 := by
  rw [← arr_eq]; rfl

theorem pk_eq (t : ℕ) (p d : P) : pk R D A ω t p d =
    if p ∈ A.bad then A.send D t p d (out R D A ω t p).1.1 ((out R D A ω t p).2 d) else (out R D A ω t p).2 d := by
  unfold out; rw [← inbox_eq]; simp [pk, run, tick, st]

/-- The Simplex state of a party at the start of a tick. -/
def nd (t : ℕ) (p : P) : Node P Pay := (st R D A ω t p).1
/-- The proposals that the code reads in a tick. -/
def inProps (t : ℕ) (p : P) : Set (P × Block Pay) := {e | ∃ u, e.2 ∈ (inbox R D A ω t p u e.1).1.props}
/-- The votes that the code reads in a tick. -/
def inVotes (t : ℕ) (p : P) : Set (P × Vote Pay) := {e | ∃ u a, e ∈ (inbox R D A ω t p u a).1.votes}
/-- The step of Simplex in a tick. -/
def sx (t : ℕ) (p : P) : Node P Pay × Post P Pay :=
  R.step p t (D.pay p (st R D A ω t p).2) (inProps R D A ω t p) (inVotes R D A ω t p) (nd R D A ω t p)

theorem out_node (t : ℕ) (p : P) : (out R D A ω t p).1.1 = (sx R D A ω t p).1 := by
  simp [out, act, sx, inProps, inVotes, nd]
theorem out_post (t : ℕ) (p d : P) : ((out R D A ω t p).2 d).1 = (sx R D A ω t p).2 := by
  simp [out, act, sx, inProps, inVotes, nd]
theorem nd_succ (t : ℕ) (p : P) : nd R D A ω (t + 1) p = (sx R D A ω t p).1 := by
  rw [nd, st_succ, out_node]
theorem nd_zero (p : P) : nd R D A ω 0 p = .start := rfl

theorem seen_succ (t : ℕ) (p : P) : (nd R D A ω (t + 1) p).seen = (nd R D A ω t p).seen ∪ inVotes R D A ω t p := by
  rw [nd_succ, sx, step_seen]
theorem props_succ (t : ℕ) (p : P) : (nd R D A ω (t + 1) p).props = (nd R D A ω t p).props ∪ inProps R D A ω t p := by
  rw [nd_succ, sx, step_props]

theorem seen_iff (t : ℕ) (p : P) (e) : e ∈ (nd R D A ω t p).seen ↔ ∃ v < t, e ∈ inVotes R D A ω v p := by
  induction t with
  | zero => simp [nd_zero, Node.start]
  | succ t ih => rw [seen_succ, Set.mem_union, ih, Nat.exists_lt_succ_right]
theorem props_iff (t : ℕ) (p : P) (e) : e ∈ (nd R D A ω t p).props ↔ ∃ v < t, e ∈ inProps R D A ω v p := by
  induction t with
  | zero => simp [nd_zero, Node.start]
  | succ t ih => rw [props_succ, Set.mem_union, ih, Nat.exists_lt_succ_right]

theorem seen_mono (p : P) {t t' : ℕ} (h : t ≤ t') : (nd R D A ω t p).seen ⊆ (nd R D A ω t' p).seen := fun e he => by
  rw [seen_iff] at he ⊢
  obtain ⟨v, hv, he⟩ := he
  exact ⟨v, by omega, he⟩

theorem cast_mono (p : P) {t t' : ℕ} (h : t ≤ t') : (nd R D A ω t p).cast ⊆ (nd R D A ω t' p).cast := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => rw [nd_succ]; exact ih.trans (step_cast _ _ _ _ _ _)

theorem mem_inVotes {t : ℕ} {p : P} {e} : e ∈ inVotes R D A ω t p ↔
    ∃ u a, (p ∈ A.bad → A.hear t p a) ∧ A.net u a p = t ∧ e ∈ (pk R D A ω u a p).1.votes := by
  simp only [inVotes, inbox, arr, Set.mem_ofPred_eq]
  refine exists₂_congr fun u a => ?_
  split_ifs with h1 h2 <;> simp_all [Packet.none]
theorem mem_inProps {t : ℕ} {p : P} {e} : e ∈ inProps R D A ω t p ↔
    ∃ u, (p ∈ A.bad → A.hear t p e.1) ∧ A.net u e.1 p = t ∧ e.2 ∈ (pk R D A ω u e.1 p).1.props := by
  simp only [inProps, inbox, arr, Set.mem_ofPred_eq]
  refine exists_congr fun u => ?_
  split_ifs with h1 h2 <;> simp_all [Packet.none]

theorem pk_votes (t : ℕ) (p d : P) (e) : e ∈ (pk R D A ω t p d).1.votes ↔
    ((p ∈ A.bad → A.keep t p d) ∧ e ∈ (sx R D A ω t p).2.votes) ∨
    (p ∈ A.bad ∧ e ∈ (A.extra t p d (nd R D A ω (t + 1) p)).votes ∧ (e.1 ∈ A.bad ∨ e ∈ (nd R D A ω (t + 1) p).seen)) := by
  rw [pk_eq, nd_succ, ← out_node]
  split_ifs with h
  · by_cases hk : A.keep t p d <;> simp [Adversary.send, h, hk, out_post, and_or_left]
  · simp [h, out_post]
theorem pk_props (t : ℕ) (p d : P) (e) : e ∈ (pk R D A ω t p d).1.props ↔
    ((p ∈ A.bad → A.keep t p d) ∧ e ∈ (sx R D A ω t p).2.props) ∨
    (p ∈ A.bad ∧ e ∈ (A.extra t p d (nd R D A ω (t + 1) p)).props) := by
  rw [pk_eq, nd_succ, ← out_node]
  split_ifs with h
  · by_cases hk : A.keep t p d <;> simp [Adversary.send, h, hk, out_post]
  · simp [h, out_post]
theorem pk_msg (t : ℕ) (p d : P) : (pk R D A ω t p d).2 =
    if p ∈ A.bad → A.tell t p d then ((out R D A ω t p).2 d).2 else none := by
  rw [pk_eq]
  by_cases h : p ∈ A.bad
  · by_cases hk : A.tell t p d <;> simp [Adversary.send, h, hk]
  · simp [h]

theorem final_iff (t : ℕ) (b : Block Pay) : Final R D A ω t b ↔
    ∃ b', b.Below b' ∧ ∃ p ∉ A.bad, R.Quorum (nd R D A ω (t + 1) p).seen (.finalize b') := Iff.rfl

end LowerBounds.Signer.Lag.Proof
