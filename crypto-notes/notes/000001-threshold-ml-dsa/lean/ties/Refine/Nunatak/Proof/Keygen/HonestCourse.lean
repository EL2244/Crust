import Refine.Nunatak.Proof.Keygen.HonestKem
import Refine.Nunatak.Proof.Keygen.HonestLink
import Refine.Nunatak.Proof.Keygen.HonestRun
import Refine.Nunatak.Proof.Keygen.Bodies
/-! # The course of an honest run: the model's steps, and their messages through the link -/
noncomputable section
namespace Refine.Nunatak.Keygen.Honest
open Classical Function Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen Session

variable (H : Hashes) (own : Party → Bytes) (ρ : Roles) (fresh : Party → Str32)
/-- The messages of party p in round r. -/
def sent : ℕ → Party → Outbox field (kem H)
  | 0, p => toAll H (.hello (helloOf H own fresh p)) p
  | 1, p => toAll H (.cts (ctsOf H own p)) p
  | r + 2, p => (sessionOf H own ρ fresh).box H (r + 2) (ρ.symm p)
/-- The states of party p at each stage. -/
def At : ℕ → Party → State H → Prop
  | 0, p, st => st = .init p ρ (fresh p)
  | 1, p, st => st = state₁ H own ρ fresh p
  | 2, p, st => st = state₂ H own ρ fresh p
  | s + 3, p, st => (sessionOf H own ρ fresh).Knows H (ρ.symm p) (s + 2) st ∧ st.stage = s + 3 ∧
      (s = 7 → st.kept = some ((sessionOf H own ρ fresh).share H (ρ.symm p)))
/-- A state that holds the run's name and all pair keys. -/
def whole : State H :=
  { (PState.init 0 ρ 0 : State H) with sid := (sessionOf H own ρ fresh).sid, keys := (sessionOf H own ρ fresh).key }
def wire (r : ℕ) (i j : Party) : Bytes := (sent H own ρ fresh r i j).elim [] fun m => if r < 2 then msgBytes H m else
  let tag := tagOn H (whole H own ρ fresh) r i j (headBytes H m ++ msgBytes H m)
  padded H (whole H own ρ fresh) r i j tag (msgBytes H m) ++ tag
variable {H own ρ fresh} {s r : ℕ} {p i j : Party} {st : State H}
theorem At.facts (h : At H own ρ fresh s p st) : st.me = p ∧ st.roles = ρ ∧ st.stage = s := by
  match s, h with
  | 0, h | 1, h | 2, h => subst h; exact ⟨rfl, rfl, rfl⟩
  | s + 3, h => exact ⟨h.1.me.trans (ρ.apply_symm_apply p), h.1.roles, h.2.1⟩
theorem sent_self (r p) : sent H own ρ fresh r p p = none := by
  match r with
  | 0 | 1 => simp [sent, toAll]
  | r + 2 => simp [sent, Session.box, body, sessionOf]
theorem At.step (A : Agree H own) (h : At H own ρ fresh s p st) (hs : s ≤ 9) (ib : Outbox field (kem H))
    (e : ∀ r, s = r + 1 → ib = fun i => sent H own ρ fresh r i p) :
    ∃ st', run H (own p) (st.step noExt expandA ib) = some (sent H own ρ fresh s p, st') ∧ At H own ρ fresh (s + 1) p st' := by
  obtain ⟨b, rfl⟩ := ρ.surjective p
  have cast (m : Party → Msg field (kem H)) : (fun i => toAll H (m i) i (ρ b)) = fromAll H m (ρ b) := by
    funext i; simp only [toAll, fromAll, eq_comm]
  have fin {s prog} (x : (sessionOf H own ρ fresh).Steps H (own (ρ b)) (s + 2) b st prog) : ∃ st', run H (own (ρ b)) prog =
      some (sent H own ρ fresh (s + 2) (ρ b), st') ∧ At H own ρ fresh (s + 3) (ρ b) st' := by
    obtain ⟨st', a₁, a₂, a₃, a₄⟩ := x
    simp only [sent, At, Equiv.symm_apply_apply]
    exact ⟨st', a₁, a₂, a₃, fun x => a₄ (by omega)⟩
  unfold PState.step
  rw [h.facts.2.2]
  match s, h, hs, e with
  | 0, h, _, _ => subst h; exact ⟨_, round₀_eq H own ρ fresh _, rfl⟩
  | 1, h, _, e => subst h; rw [e 0 rfl]; erw [cast]; exact ⟨_, round₁_eq H own ρ fresh _, rfl⟩
  | 2, h, _, e => subst h; rw [e 1 rfl]; erw [cast]; exact fin (round₂_steps ρ fresh A b)
  | s + 3, h, hs, e =>
    have k := h.1
    rw [Equiv.symm_apply_apply] at k
    rw [show ib = (sessionOf H own ρ fresh).inb H (s + 2) b from e _ rfl]
    match s, k, hs with
    | 0, k, _ => exact fin (round₃ k)
    | 1, k, _ => exact fin (round₄ k)
    | 2, k, _ => exact fin (round₅ k)
    | 3, k, _ => exact fin (round₆ k)
    | 4, k, _ => exact fin (round₇ k)
    | 5, k, _ => exact fin (round₈ k)
    | 6, k, _ => exact fin (last k)
theorem reached (A : Agree H own) (hs : s ≤ 9) (p) : ∃ st, At H own ρ fresh s p st := by
  induction s with
  | zero => exact ⟨_, rfl⟩
  | succ s ih =>
    obtain ⟨st, h⟩ := ih (by omega)
    obtain ⟨st', -, h'⟩ := h.step A (by omega) (fun i => sent H own ρ fresh (s - 1) i p) fun r e => by rw [e]; rfl
    exact ⟨st', h'⟩
theorem reads (A : Agree H own) (R : Reads H) (hr : r ≤ 8) (d : j ≠ i) :
    (2 ≤ r → ((sent H own ρ fresh r i j).isSome ↔ 0 < bodyLength ρ r i j)) ∧ ∀ m ∈ sent H own ρ fresh r i j,
      (msgBytes H m).length = bodyLength ρ r i j ∧ ∀ hd b, m = .body hd b → readBody ρ r i j (bodyBytes b) = some b := by
  obtain ⟨st, h⟩ := reached (ρ := ρ) (fresh := fresh) A (show r ≤ 9 by omega) i
  obtain ⟨st', e, -⟩ := h.step A (by omega) (fun k => sent H own ρ fresh (r - 1) k i) fun r e => by rw [e]; rfl
  obtain ⟨a₁, a₂, a₃⟩ := h.facts
  have := R _ st _ _ e (by omega) j (a₁ ▸ d)
  rw [a₁, a₂, a₃] at this
  exact ⟨this.1, fun m hm => ⟨(this.2 m hm).1, by rintro hd b rfl; exact (this.2 _ hm).2.2⟩⟩
theorem sent_early (hr : r < 2) (d : j ≠ i) : sent H own ρ fresh r i j = sent H own ρ fresh r i (i + 1) ∧
    (sent H own ρ fresh r i j).isSome := by
  match r, hr with
  | 0, _ | 1, _ => simp [sent, toAll, d, (near i).1]
theorem length_self (r i) : bodyLength ρ r i i = 0 := by simp [bodyLength]
theorem wire_length (A : Agree H own) (R : Reads H) (hr : r ≤ 8) (i j) :
    (wire H own ρ fresh r i j).length = messageLength ρ r i j := by
  unfold wire messageLength
  by_cases d : j = i
  · subst d; simp [sent_self, length_self]
  obtain ⟨a, b⟩ := reads (ρ := ρ) (fresh := fresh) A R hr d
  cases o : sent H own ρ fresh r i j with
  | none =>
    have two : 2 ≤ r := by by_contra x; simpa [o] using (sent_early (H := H) (own := own) (ρ := ρ) (fresh := fresh) (not_le.1 x) d).2
    have : bodyLength ρ r i j = 0 := by simpa [o] using a two
    simp [this]
  | some m =>
    have l := (b m o).1
    by_cases two : r < 2
    · simp [two, l, not_le.2 two]
    · have : 0 < bodyLength ρ r i j := (a (not_lt.1 two)).1 (by simp [o])
      simp [two, l, not_lt.1 two, this, padded, tagOn]
theorem At.link (h : At H own ρ fresh (r + 3) p st) (d : i ≠ j) (e : p = i ∨ p = j) (n : ℕ) :
    tagOn H st n i j = tagOn H (whole H own ρ fresh) n i j ∧ padded H st n i j = padded H (whole H own ρ fresh) n i j := by
  have k : st.keys (third i j) = (whole H own ρ fresh).keys (third i j) := h.1.keys _ (by
    rw [h.facts.1]; rcases e with rfl | rfl; exacts [(third_facts _ _ d).1, (third_facts _ _ d).2])
  have s : st.sid = (whole H own ρ fresh).sid := h.1.sid
  exact ⟨funext fun _ => by rw [tagOn, tagOn, k, s], funext₂ fun _ _ => by rw [padded, padded, k, s]⟩
theorem At.sealed (h : At H own ρ fresh (r + 1) p st) :
    sealed H st r (sent H own ρ fresh r p) = replyOf (wire H own ρ fresh) r p := by
  unfold Keygen.sealed replyOf
  rw [h.facts.1]
  split
  · rename_i x; simp only [wire, x, if_true]
  · rename_i x
    obtain ⟨r, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
    refine congrArg (List.flatMap · _) (funext fun j => ?_)
    by_cases d : p = j
    · subst d; simp [wire, sent_self]
    · simp only [wire, x, if_false, (h.link d (.inl rfl) _).1, (h.link d (.inl rfl) _).2]
theorem _root_.Refine.Nunatak.Keygen.Honest.Session.Knows.prefixOf_eq {W : Session} {a b k x} {o : Bytes} (h : W.Knows H b k st)
    (e : W.body H k a b = some x) : prefixOf H o st k (W.ρ a) (bodyBytes x) = headBytes H (.body (W.heads H k a b) x) := by
  obtain ⟨d, two, three⟩ := body_some e
  unfold prefixOf headBytes heads
  simp only [h.roles, Equiv.symm_apply_apply, h.role]
  congr 1
  · by_cases z : a = 0
    · simp [z]
    rw [if_neg z, if_neg z]
    split
    · rename_i y
      obtain ⟨y, rfl⟩ := y
      rcases three_cases a with rfl | rfl | rfl <;> rcases three_cases b with rfl | rfl | rfl <;> first
        | exact absurd rfl z
        | exact absurd rfl y
        | exact absurd rfl d
        | cases e; simp [bodyBytes, List.append_assoc, List.take_left']
    · rename_i y
      rw [h.delta z (fun x y => absurd (x.trans y.symm) d) fun u _ => h.got _ ?_ a]
      have : k ≠ a.val + 1 := fun w => y ⟨u, w⟩
      rcases three_cases a with rfl | rfl | rfl
      · exact absurd rfl z
      · simp at this ⊢; omega
      · have := three rfl; simp at *; omega
  · cases o : finalOf k a b with
    | none => rfl
    | some q => simp [h.myDigests (finalOf_some o d).2.1 (finalOf_some o d).2.2]
/-- The plain bytes of each sender. -/
def plain (H : Hashes) (own : Party → Bytes) (ρ : Roles) (fresh : Party → Str32) (r : ℕ) (p i : Party) : Bytes := (sent H own ρ fresh r i p).elim [] (msgBytes H)
theorem sent_late {m} (e : sent H own ρ fresh (r + 2) i p = some m) : ∃ x, (sessionOf H own ρ fresh).body H (r + 2) (ρ.symm i)
    (ρ.symm p) = some x ∧ m = .body ((sessionOf H own ρ fresh).heads H (r + 2) (ρ.symm i) (ρ.symm p)) x := by
  obtain ⟨x, a, b⟩ := Option.map_eq_some_iff.1 e
  exact ⟨x, a, b.symm⟩
theorem At.opened (A : Agree H own) (R : Reads H) (hr : r ≤ 8) (h : At H own ρ fresh (r + 1) p st) (o : Bytes) :
    opened H o st (inputOf (wire H own ρ fresh) (r + 1) p) = .ok (plain H own ρ fresh r p) := by
  obtain ⟨rfl, a₂, a₃⟩ := h.facts
  refine opened_wire (wire_length A R hr) (by omega) a₃ a₂ _ fun i => ?_
  unfold wire plain
  cases e : sent H own ρ fresh r i st.me with
  | none =>
    rw [if_pos]; · rfl
    by_cases d : st.me = i
    · exact .inr (d ▸ length_self _ _)
    · by_cases two : r < 2
      exacts [.inl two, .inr (by simpa [e] using (reads (ρ := ρ) (fresh := fresh) A R hr d).1 (not_lt.1 two))]
  | some m =>
    by_cases two : r < 2
    · simp [two]
    have d : st.me ≠ i := by rintro rfl; simp [sent_self] at e
    have pos := ((reads (ρ := ρ) (fresh := fresh) A R hr d).1 (not_lt.1 two)).1 (by simp [e])
    obtain ⟨r, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
    obtain ⟨x, b, rfl⟩ := sent_late e
    have pre := h.1.prefixOf_eq (o := o) b
    rw [show (sessionOf H own ρ fresh).ρ (ρ.symm i) = i from ρ.apply_symm_apply i] at pre
    rw [if_neg (by omega)]
    simp only [Option.elim, if_neg two, (h.link d.symm (.inr rfl) _).1, (h.link d.symm (.inr rfl) _).2, msgBytes, pre]
theorem hello_length (i : Party) : (helloOf H own fresh i).2.length = 2 - i.val := by
  rcases three_cases i with rfl | rfl | rfl <;> rfl
theorem At.inbox (A : Agree H own) (R : Reads H) (hr : r ≤ 8) (h : At H own ρ fresh (r + 1) p st)
    (takes : ∀ i, ¬ KeyRefused H (own p) i p (helloBytes H (helloOf H own fresh i))) :
    inbox H (own p) st (plain H own ρ fresh r p) = fun i => sent H own ρ fresh r i p := by
  obtain ⟨a₁, a₂, a₃⟩ := h.facts
  funext i
  unfold Keygen.inbox
  rw [a₁, a₂, a₃, Nat.add_sub_cancel]
  by_cases d : i = p
  · rw [if_pos d, d, sent_self]
  rw [if_neg d]
  match r, hr, h with
  | 0, _, _ =>
    simp only [plain, sent, toAll, if_neg (Ne.symm d), Option.elim, msgBytes, if_neg (takes i)]
    exact congrArg (some ∘ Msg.hello) (read_hello (helloOf H own fresh i) (n := 2 - i.val) (hello_length i))
  | 1, _, _ =>
    simp only [plain, sent, toAll, if_neg (Ne.symm d), Option.elim, msgBytes]
    exact congrArg (some ∘ Msg.cts) (read_cts (ctsOf H own i) (n := i.val) (by rcases three_cases i with rfl | rfl | rfl <;> rfl))
  | r + 2, hr, h =>
    obtain ⟨a, b⟩ := reads (ρ := ρ) (fresh := fresh) A R hr (Ne.symm d)
    show (if _ then _ else _) = _
    unfold plain
    cases e : sent H own ρ fresh (r + 2) i p with
    | none => rw [if_pos (by simpa [e] using a (by omega))]
    | some m =>
      obtain ⟨x, y, rfl⟩ := sent_late e
      have hd := (h.1.keep i x).headsFrom (own := own p) y (by simp [PState.keep, sessionOf])
      rw [show (sessionOf H own ρ fresh).ρ (ρ.symm i) = i from ρ.apply_symm_apply i] at hd
      rw [if_neg (by have := (a (by omega)).1 (by simp [e]); omega)]
      simp only [Option.elim, msgBytes, (b _ e).2 _ _ rfl, Option.getD_some, hd]
theorem course (A : Agree H own) (R : Reads H)
    (takes : ∀ p i, ¬ KeyRefused H (own p) i p (helloBytes H (helloOf H own fresh i))) :
    Course H own ρ (At H own ρ fresh) (inputOf (wire H own ρ fresh)) (replyOf (wire H own ρ fresh)) := by
  refine ⟨fun _ _ _ h => h.facts.2.2, fun r hr p st e h => ?_, fun r hr => relayed_wire (wire_length A R (by omega)) hr
    fun two i j d => by unfold wire; rw [(sent_early two d.symm).1]; simp only [two, if_true]⟩
  unfold next
  cases r with
  | zero =>
    obtain ⟨st', a, b⟩ := h.step A hr (inbox H (own p) st fun _ => []) fun r x => by omega
    refine ⟨(_, st'), ?_, b, fun _ => b.sealed⟩
    rw [show opened H (own p) st (inputOf (wire H own ρ fresh) 0 p) = .ok fun _ => [] by
      simp [Keygen.opened, openWith, h.facts.2.2, inputOf]]
    simp only [bind, Except.bind, a]; rfl
  | succ r =>
    obtain ⟨st', a, b⟩ := h.step A hr (fun i => sent H own ρ fresh r i p) fun _ x => by rw [Nat.succ.inj x]
    refine ⟨(_, st'), ?_, b, fun _ => b.sealed⟩
    rw [h.opened A R (by omega)]
    simp only [bind, Except.bind, h.inbox A R (by omega) (takes p), a]; rfl

end Refine.Nunatak.Keygen.Honest
