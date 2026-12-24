import GyreHelped.Links.Proof.Steps
/-! # The simulator's record: how a meaning comes from an input, growth, and why two inputs share no meaning -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {cap : Cap p}

/-! ## Numbers of nonces -/

theorem Cap.above_inj {v w : Digest} (h : cap.above v = cap.above w) : v = w := by
  have := congrArg Fin.val h
  simp only [Cap.above, add_right_inj] at this
  exact Digest.value.injective (Fin.ext this)
theorem Cap.le_above (v : Digest) : cap.n ≤ (cap.above v).val := Nat.le_add_right _ _
/-- The number `n` stands for the value `v` at party `a`: it lies above the cap for `v`, or it is the place of a nonce `v` of `a`. -/
def Numbered (cap : Cap p) {ι : Type} (l : List (ι × Run p × Digest)) (a : ι) (v : Digest) (n : Nonce p) : Prop :=
  n = cap.above v ∨ n.val < cap.n ∧ ∃ r, l[n.val]? = some (a, r, v)
theorem numbered {ι : Type} (l : List (ι × Run p × Digest)) (a : ι) (v : Digest) : Numbered cap l a v (cap.number l a v) := by
  unfold Cap.number
  dsimp only
  split
  · next h =>
    refine .inr ⟨h.2, (l[l.findIdx fun y => y.1 = a ∧ y.2.2 = v]'h.1).2.1, ?_⟩
    have := List.findIdx_getElem (w := h.1)
    simp only [decide_eq_true_eq] at this
    rw [List.getElem?_eq_getElem h.1]
    exact congrArg some (Prod.ext this.1 (Prod.ext rfl this.2))
  · exact .inl rfl
theorem Numbered.mono {ι : Type} {l l' : List (ι × Run p × Digest)} (h : l <+: l') {a v n} (k : Numbered cap l a v n) :
    Numbered cap l' a v n := k.imp id fun ⟨h1, r, h2⟩ => ⟨h1, r, by
      obtain ⟨t, rfl⟩ := h
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2⟩
theorem Numbered.unique {ι : Type} {l : List (ι × Run p × Digest)} {a v w n} (k : Numbered cap l a v n) (k' : Numbered cap l a w n) :
    v = w := by
  rcases k with k | ⟨h1, r, h2⟩ <;> rcases k' with k' | ⟨h1', r', h2'⟩
  · exact Cap.above_inj (k.symm.trans k')
  · exact absurd (k ▸ h1') (not_lt.2 (Cap.le_above v))
  · exact absurd (k' ▸ h1) (not_lt.2 (Cap.le_above w))
  · rw [h2] at h2'; cases h2'; rfl
/-- A new nonce changes no number but its own. -/
theorem number_append {ι : Type} (l : List (ι × Run p × Digest)) {a b : ι} {r : Run p} {v w : Digest} (h : ¬ (b = a ∧ w = v)) :
    cap.number (l ++ [(b, r, w)]) a v = cap.number l a v := by
  unfold Cap.number
  by_cases e : l.findIdx (fun y => y.1 = a ∧ y.2.2 = v) < l.length
  · have e' : (l ++ [(b, r, w)]).findIdx (fun y => y.1 = a ∧ y.2.2 = v) = l.findIdx fun y => y.1 = a ∧ y.2.2 = v := by
      rw [List.findIdx_append, if_pos e]
    simp only [e', List.length_append, List.length_singleton, e, Nat.lt_succ_of_lt e, true_and]
  · have e' : (l ++ [(b, r, w)]).findIdx (fun y => y.1 = a ∧ y.2.2 = v) = l.length + 1 := by
      rw [List.findIdx_append, if_neg e, List.findIdx_cons]; simp [h, add_comm]
    simp only [e', List.length_append, List.length_singleton, lt_irrefl, false_and, e, dite_false]

namespace Core
/-- The name of run `r`'s key is `kid`. -/
def Kid (c : Core p) (r : Run p) (kid : Digest) : Prop := (c.kids r).map (·.1) = some kid
/-- The meaning `m` comes from the input `x`, as the record now reads it. -/
def Means (cap : Cap p) (c : Core p) : Node p → Meaning p → Prop
  | .name r, m => m = .key r []
  | .keyNext d i, m => ∃ r V, c.get d = some (.key r V) ∧ m = .key r (V ++ [i])
  | .kid .., _ => False
  | .batch kid t ns, m => ∃ r f, c.Kid r kid ∧ (∃ a, (a, r, ns a) ∈ c.starts) ∧ m = .batch ⟨r, t, f⟩ [] ∧
      ∀ a, Numbered cap c.starts a (ns a) (f a)
  | .next d i, m => ∃ b V, c.get d = some (.batch b V) ∧ m = .batch b (V ++ [i])
  | .label kid rid rq pub, m => (∃ b f, c.get rid = some (.batch b []) ∧ c.Kid b.run kid ∧
      m = .label ⟨b, ⟨rq.groups, rq.signers, f, rq.level, rq.senders⟩, pub⟩ ∧ ∀ i, Numbered cap c.nonces i (rq.nonces i) (f i)) ∨
      ∃ r, c.Kid r kid ∧ (∃ i, (i, r, rq.nonces i) ∈ c.nonces) ∧ m = .stray r
  | .attempt lab g l msg, m => ∃ b, c.get lab = some (.label b) ∧ m = .d1 ((b, g, l), msg)
  | .reply d e, m => ∃ a, c.get d = some (.d1 a) ∧ m = .d2 (a.1, a.2, e)
  | .replies d psi psi', m => ∃ a, c.get d = some (.d2 a) ∧ m = .d3 (a.1, a.2.1, a.2.2, psi, psi')
variable {c c' : Core p}
theorem runOf_some {kid r} (h : c.runOf kid = some r) : c.Kid r kid := by
  have := List.find?_some h
  exact @of_decide_eq_true _ (_) this
theorem label_eq {d b} : c.label d = some b ↔ c.get d = some (.label b) := by
  unfold label
  cases c.get d with
  | none => simp
  | some m => cases m <;> simp
theorem means_of {x : Node p} {m} (h : c.meaning cap x = some m) : c.Means cap x m := by
  cases x with
  | name r => exact (Option.some.inj h).symm
  | keyNext d i =>
    obtain ⟨m', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    cases m' <;> simp only [reduceCtorEq, Option.some.injEq] at h2
    exact ⟨_, _, h1, h2.symm⟩
  | kid => cases h
  | batch kid t ns =>
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    split at h2
    · next e => exact ⟨r, _, runOf_some h1, e, (Option.some.inj h2).symm, fun a => numbered ..⟩
    · cases h2
  | next d i =>
    obtain ⟨m', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    cases m' <;> simp only [reduceCtorEq, Option.some.injEq] at h2
    exact ⟨_, _, h1, h2.symm⟩
  | label kid rid rq pub =>
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have stray (h2 : (if ∃ i, (i, r, rq.nonces i) ∈ c.nonces then some (Meaning.stray r) else none) = some m) :
        c.Means cap (.label kid rid rq pub) m := by
      split at h2
      · next e => exact .inr ⟨r, runOf_some h1, e, (Option.some.inj h2).symm⟩
      · cases h2
    split at h2
    · next b e =>
      split at h2
      · next e' => exact .inl ⟨b, _, e, e' ▸ runOf_some h1, (Option.some.inj h2).symm, fun a => numbered ..⟩
      · exact stray h2
    · exact stray h2
  | attempt lab g l msg =>
    obtain ⟨b, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact ⟨b, label_eq.1 h1, h2.symm⟩
  | reply d e =>
    obtain ⟨m', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    cases m' <;> simp only [reduceCtorEq, Option.some.injEq] at h2
    exact ⟨_, h1, h2.symm⟩
  | replies d psi psi' =>
    obtain ⟨m', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    cases m' <;> simp only [reduceCtorEq, Option.some.injEq] at h2
    exact ⟨_, h1, h2.symm⟩

/-! ## Growth -/

/-- The record `c'` extends `c`: meanings and names of keys stay, and the lists grow at their ends. -/
structure Grows (c c' : Core p) : Prop where
  get : ∀ d m, c.get d = some m → c'.get d = some m
  kids : ∀ r k, c.kids r = some k → c'.kids r = some k
  starts : c.starts <+: c'.starts
  nonces : c.nonces <+: c'.nonces
  hashed : ∀ x ∈ c.hashed, x ∈ c'.hashed
theorem Grows.refl (c : Core p) : c.Grows c := ⟨fun _ _ => id, fun _ _ => id, List.prefix_rfl, List.prefix_rfl, fun _ => id⟩
theorem Grows.trans {c'' : Core p} (h : c.Grows c') (h' : c'.Grows c'') : c.Grows c'' :=
  ⟨fun d m e => h'.get d m (h.get d m e), fun r k e => h'.kids r k (h.kids r k e), h.starts.trans h'.starts,
    h.nonces.trans h'.nonces, fun x e => h'.hashed x (h.hashed x e)⟩
theorem Grows.kid (h : c.Grows c') {r kid} (k : c.Kid r kid) : c'.Kid r kid := by
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 k
  simp [Kid, h.kids r y e]
theorem Kid.unique {r kid kid'} (k : c.Kid r kid) (k' : c.Kid r kid') : kid = kid' := Option.some.inj (k.symm.trans k')
theorem Means.mono (h : c.Grows c') {x m} (k : c.Means cap x m) : c'.Means cap x m := by
  cases x with
  | name r => exact k
  | kid => exact k
  | keyNext d i => obtain ⟨r, V, e, e'⟩ := k; exact ⟨r, V, h.get _ _ e, e'⟩
  | batch kid t ns =>
    obtain ⟨r, f, e1, ⟨a, e2⟩, e3, e4⟩ := k
    exact ⟨r, f, h.kid e1, ⟨a, h.starts.subset e2⟩, e3, fun a => (e4 a).mono h.starts⟩
  | next d i => obtain ⟨r, V, e, e'⟩ := k; exact ⟨r, V, h.get _ _ e, e'⟩
  | label kid rid rq pub =>
    rcases k with ⟨b, f, e1, e2, e3, e4⟩ | ⟨r, e1, ⟨i, e2⟩, e3⟩
    · exact .inl ⟨b, f, h.get _ _ e1, h.kid e2, e3, fun a => (e4 a).mono h.nonces⟩
    · exact .inr ⟨r, h.kid e1, ⟨i, h.nonces.subset e2⟩, e3⟩
  | attempt lab g l msg => obtain ⟨b, e, e'⟩ := k; exact ⟨b, h.get _ _ e, e'⟩
  | reply d e => obtain ⟨b, e, e'⟩ := k; exact ⟨b, h.get _ _ e, e'⟩
  | replies d psi psi' => obtain ⟨b, e, e'⟩ := k; exact ⟨b, h.get _ _ e, e'⟩
theorem get_note (x : Node p) (d e : Digest) : (c.note cap x d).get e =
    if x ∈ c.hashed then c.get e else (c.get e).or (if e = d then c.meaning cap x else none) := by
  unfold note
  split
  · rfl
  · rw [get, get]
    dsimp only
    rw [List.find?_append, Option.map_or]
    refine congrArg _ ?_
    cases c.meaning cap x with
    | none => exact (ite_self _).symm
    | some m =>
      simp only [Option.map_some, Option.toList_some, List.find?_cons, List.find?_nil]
      by_cases h : e = d
      · rw [if_pos h, decide_eq_true h.symm]; rfl
      · rw [if_neg h, decide_eq_false (Ne.symm h)]; rfl
theorem get_note_ne {x : Node p} {d e : Digest} (h : e ≠ d) : (c.note cap x d).get e = c.get e := by
  rw [get_note]; split <;> simp [h]
theorem le_note (x : Node p) (d : Digest) : c.Grows (c.note cap x d) := by
  refine ⟨fun e m h => ?_, ?_, ?_, ?_, ?_⟩
  · rw [get_note]; split <;> simp [h]
  all_goals unfold note; split
  all_goals first | exact fun _ _ => id | exact List.prefix_rfl | exact fun _ => id | exact fun _ => List.mem_cons_of_mem _
theorem note_kids (x : Node p) (d : Digest) : (c.note cap x d).kids = c.kids := by unfold note; split <;> rfl
theorem note_starts (x : Node p) (d : Digest) : (c.note cap x d).starts = c.starts := by unfold note; split <;> rfl
theorem note_nonces (x : Node p) (d : Digest) : (c.note cap x d).nonces = c.nonces := by unfold note; split <;> rfl
theorem mem_note {x y : Node p} {d : Digest} : y ∈ (c.note cap x d).hashed ↔ y = x ∨ y ∈ c.hashed := by
  unfold note; split
  · next h => exact ⟨.inr, fun e => e.elim (· ▸ h) id⟩
  · exact List.mem_cons
theorem after_means (x : Signal p L) : (c.after x).means = c.means := by
  cases x <;> try rfl
  simp only [after]; split <;> rfl
theorem after_hashed (x : Signal p L) : (c.after x).hashed = c.hashed := by
  cases x <;> try rfl
  simp only [after]; split <;> rfl
theorem get_after (x : Signal p L) : (c.after x).get = c.get := by funext d; simp only [get, after_means]
theorem le_after (x : Signal p L) : c.Grows (c.after x) := by
  refine ⟨fun d m h => by rw [get_after]; exact h, fun r k h => ?_, ?_, ?_, fun y h => by rw [after_hashed]; exact h⟩
  · cases x <;> try exact h
    simp only [after]; split
    · next j r' _ _ e =>
      have ne : r ≠ r' := fun e' => by rw [e', e.2] at h; cases h
      dsimp only; rw [update_of_ne ne]; exact h
    · exact h
  · cases x <;> first | exact List.prefix_rfl | exact List.prefix_append _ _ | (simp only [after]; split <;> exact List.prefix_rfl)
  · cases x <;> first | exact List.prefix_rfl | exact List.prefix_append _ _ | (simp only [after]; split <;> exact List.prefix_rfl)

/-! ## Two inputs share no meaning -/

/-- No two digests have one meaning, but for stray labels. -/
def Inj (c : Core p) : Prop := ∀ d d' m, (∀ r, m ≠ .stray r) → c.get d = some m → c.get d' = some m → d = d'
/-- The kind of input from which a meaning comes. -/
def _root_.GyreHelped.Links.Node.kind : Node p → ℕ
  | .name _ => 0 | .keyNext .. => 1 | .kid .. => 2 | .batch .. => 3 | .next .. => 4 | .label .. => 5 | .attempt .. => 6
  | .reply .. => 7 | .replies .. => 8
def _root_.GyreHelped.Links.Meaning.kind : Meaning p → ℕ
  | .key _ [] => 0 | .key .. => 1 | .batch _ [] => 3 | .batch .. => 4 | .label _ => 5 | .d1 _ => 6 | .d2 _ => 7 | .d3 _ => 8
  | .stray _ => 9
theorem Means.kind {x m} (hm : ∀ r, m ≠ .stray r) (k : c.Means cap x m) : m.kind = x.kind := by
  cases x with
  | name r => cases k; rfl
  | kid => exact k.elim
  | keyNext d i => obtain ⟨r, V, -, rfl⟩ := k; cases V <;> rfl
  | batch kid t ns => obtain ⟨r, f, -, -, rfl, -⟩ := k; rfl
  | next d i => obtain ⟨r, V, -, rfl⟩ := k; cases V <;> rfl
  | label kid rid rq pub =>
    rcases k with ⟨b, f, -, -, rfl, -⟩ | ⟨r, -, -, rfl⟩
    · rfl
    · exact absurd rfl (hm r)
  | attempt => obtain ⟨b, -, rfl⟩ := k; rfl
  | reply => obtain ⟨b, -, rfl⟩ := k; rfl
  | replies => obtain ⟨b, -, rfl⟩ := k; rfl
theorem Means.unique (hc : c.Inj) {x y m} (hm : ∀ r, m ≠ .stray r) (k : c.Means cap x m) (k' : c.Means cap y m) : x = y := by
  have hk := (Means.kind hm k).symm.trans (Means.kind hm k')
  cases x <;> cases y <;> (try (exfalso; simp only [Node.kind] at hk; omega)) <;> simp only [Means] at k k'
  case name.name => subst k; cases k'; rfl
  case keyNext.keyNext =>
    obtain ⟨r, V, e, rfl⟩ := k; obtain ⟨r', V', e', h⟩ := k'
    simp only [Meaning.key.injEq, List.append_singleton_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [hc _ _ _ (by simp) e e']
  case batch.batch =>
    obtain ⟨r, f, e1, -, rfl, e4⟩ := k; obtain ⟨r', f', e1', -, h, e4'⟩ := k'
    simp only [Meaning.batch.injEq, Rid.mk.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [e1.unique e1', funext fun a => (e4 a).unique (e4' a)]
  case next.next =>
    obtain ⟨r, V, e, rfl⟩ := k; obtain ⟨r', V', e', h⟩ := k'
    simp only [Meaning.batch.injEq, List.append_singleton_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [hc _ _ _ (by simp) e e']
  case label.label kid rid rq pub kid' rid' rq' pub' =>
    rcases k with ⟨b, f, e1, e2, rfl, e4⟩ | ⟨r, -, -, rfl⟩
    swap; · exact absurd rfl (hm r)
    rcases k' with ⟨b', f', e1', e2', h, e4'⟩ | ⟨r, -, -, h⟩
    swap; · cases h
    simp only [Meaning.label.injEq, Label.mk.injEq, Engine.Request.mk.injEq] at h
    obtain ⟨rfl, ⟨h1, h2, rfl, h3, h4⟩, rfl⟩ := h
    have : rq = rq' := by
      cases rq; cases rq'
      simp only [Request.mk.injEq]
      exact ⟨h1, h2, funext fun a => (e4 a).unique (e4' a), h3, h4⟩
    rw [e2.unique e2', hc _ _ _ (by simp) e1 e1', this]
  case attempt.attempt =>
    obtain ⟨b, e, rfl⟩ := k; obtain ⟨b', e', h⟩ := k'
    simp only [Meaning.d1.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    rw [hc _ _ _ (by simp) e e']
  case reply.reply =>
    obtain ⟨⟨a, b⟩, e, rfl⟩ := k; obtain ⟨⟨a', b'⟩, e', h⟩ := k'
    simp only [Meaning.d2.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [hc _ _ _ (by simp) e e']
  case replies.replies =>
    obtain ⟨⟨a, b, t⟩, e, rfl⟩ := k; obtain ⟨⟨a', b', t'⟩, e', h⟩ := k'
    simp only [Meaning.d3.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    rw [hc _ _ _ (by simp) e e']
end Core
end GyreHelped.Links
