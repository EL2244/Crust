import Graupel.Moves.Proof.SoundWorld
/-! # Chains of hashed inputs, and pairs of marks in a ledger -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

/-! ## Chains grow with the list, and are unique while the trace is alive -/
section
variable {H H' : List (Hashed E L)} {d d' tid rid rid' view handle : Digest} {q q' : Request L} {u u' : Number → Option Digest}
theorem Names.mono (h : Names C H tid q) (m : H ⊆ H') : Names C H' tid q :=
  let ⟨ek, ek', a, b, c, e⟩ := h; ⟨ek, ek', m a, m b, m c, e⟩
theorem Runs.mono (h : Runs C H rid q u) (m : H ⊆ H') : Runs C H' rid q u := let ⟨t, a, b, e⟩ := h; ⟨t, a.mono m, m b, e⟩
theorem Views.mono (h : Views C H view rid) (m : H ⊆ H') : Views C H' view rid := let ⟨b, a, e⟩ := h; ⟨b, m a, e⟩
theorem Hands.mono (h : Hands C H handle rid) (m : H ⊆ H') : Hands C H' handle rid :=
  let ⟨v, l, a, b, e⟩ := h; ⟨v, l, a.mono m, m b, e⟩
theorem Titled.mono {c o} (h : Titled C H d c o) (m : H ⊆ H') : Titled C H' d c o := by
  cases o with
  | none => exact h
  | some rid => obtain ⟨p, T, N, k, q, u, a, b, c, e⟩ := h; exact ⟨p, T, N, k, q, u, m a, b.mono m, c.mono m, e⟩
theorem Root.mono {c o} (h : Root C H d c o) (m : H ⊆ H') : Root C H' d c o := by
  induction h with
  | base h => exact .base (h.mono m)
  | next a p _ ih => exact .next (m a) p ih
variable {t : Trace E L} (a : t.Alive C.F C.handle)
include a
theorem Names.unique (h : Names C t.hashed tid q) (h' : Names C t.hashed tid q') : q = q' := by
  obtain ⟨k₁, k₂, a₁, a₂, a₃, e⟩ := h
  obtain ⟨k₃, k₄, b₁, b₂, b₃, e'⟩ := h'
  have x := a.1 _ a₃ _ b₃ (e.symm.trans e')
  simp only [Sum.inr.injEq, RunInput.task.injEq] at x
  have o := a.1 _ a₁ _ b₁ x.2.1
  have n := a.1 _ a₂ _ b₂ x.2.2.1
  simp only [roster, Sum.inr.injEq, RunInput.committee.injEq] at o n
  cases q; cases q'
  simp only [Request.mk.injEq]
  exact ⟨Fin.ext o.2.2.1, x.1, x.2.2.2, Fin.ext n.2.2.1⟩
theorem Runs.unique (h : Runs C t.hashed rid q u) (h' : Runs C t.hashed rid q' u') : q = q' ∧ u = u' := by
  obtain ⟨t₁, n, m, e⟩ := h
  obtain ⟨t₂, n', m', e'⟩ := h'
  have x := a.1 _ m _ m' (e.symm.trans e')
  simp only [Sum.inr.injEq, RunInput.run.injEq] at x
  exact ⟨n.unique a (x.1 ▸ n'), x.2⟩
theorem Views.unique (h : Views C t.hashed view rid) (h' : Views C t.hashed view rid') : rid = rid' := by
  obtain ⟨b, m, e⟩ := h
  obtain ⟨b', m', e'⟩ := h'
  have x := a.1 _ m _ m' (e.symm.trans e')
  simp only [Sum.inr.injEq, RunInput.view.injEq] at x
  exact x.1
theorem Hands.unique (h : Hands C t.hashed handle rid) (h' : Hands C t.hashed handle rid') : rid = rid' := by
  obtain ⟨v, l, n, m, e⟩ := h
  obtain ⟨v', l', n', m', e'⟩ := h'
  have x := a.1 _ m _ m' (e.symm.trans e')
  simp only [Sum.inr.injEq, RunInput.handle.injEq] at x
  exact n.unique a (x.1 ▸ n')
/-- The first name is no later one, since no new handle is the picked one. -/
theorem Titled.first (top : title C.handle C.table ∈ t.hashed) {c} (h : Titled C t.hashed (C.F.hash (title C.handle C.table)) c (some rid)) :
    False := by
  obtain ⟨p, T, N, k, q, u, m, ⟨v, l, -, n, e⟩, -, -, e'⟩ := h
  have x := a.1 _ top _ m e'
  cases hd : C.handle with
  | none => simp [title, hd] at x
  | some y =>
    simp only [title, hd, Option.elim_some, Sum.inr.injEq, RunInput.group.injEq] at x
    exact a.2.2 y hd v l n (e.symm.trans x.2.2.2.symm)
theorem Titled.unique (top : title C.handle C.table ∈ t.hashed) {c c' o o'} (h : Titled C t.hashed d c o) (h' : Titled C t.hashed d c' o') :
    c = c' ∧ o = o' := by
  rcases o with _ | rid <;> rcases o' with _ | rid'
  · exact ⟨h.1.trans h'.1.symm, rfl⟩
  · exact (Titled.first a top (h.2 ▸ h')).elim
  · exact (Titled.first a top (h'.2 ▸ h)).elim
  · obtain ⟨p, T, N, k, q, u, m, f, g, rfl, e⟩ := h
    obtain ⟨p', T', N', k', q', u', m', f', g', rfl, e'⟩ := h'
    have x := a.1 _ m _ m' (e.symm.trans e')
    simp only [Sum.inr.injEq, RunInput.group.injEq] at x
    obtain rfl := f.unique a (x.2.2.2 ▸ f')
    exact ⟨congrArg _ (g.unique a g').1, rfl⟩
/-- A name continues no digest. -/
theorem Titled.last (top : title C.handle C.table ∈ t.hashed) {c o x} (h : Titled C t.hashed (C.F.hash (.inl x)) c o)
    (m : .inl x ∈ t.hashed) : parent x = none := by
  rcases o with _ | rid
  · have y := a.1 _ m _ top h.2
    cases hd : C.handle with
    | none => simp only [title, hd, Option.elim_none, Sum.inl.injEq] at y; rw [y]; rfl
    | some y' => simp [title, hd] at y
  · obtain ⟨p, T, N, k, q, u, m', -, -, -, e⟩ := h
    cases a.1 _ m _ m' e
theorem Root.unique (top : title C.handle C.table ∈ t.hashed) {c c' o o'} (h : Root C t.hashed d c o) (h' : Root C t.hashed d c' o') :
    c = c' ∧ o = o' := by
  induction h generalizing c' o' with
  | base h =>
    cases h' with
    | base h' => exact h.unique a top h'
    | next m p _ => simp [h.last a top m] at p
  | @next x d c o m p _ ih =>
    generalize e : C.F.hash (.inl x) = z at h'
    cases h' with
    | base h' => simp [(e ▸ h').last a top m] at p
    | next m' p' r =>
      obtain rfl := Sum.inl.inj (a.1 _ m _ m' e)
      exact ih (Option.some.inj (p'.symm.trans p) ▸ r)
end

/-! ## Numbers and machines -/
section
variable {q : Request L} {a b : Number}
theorem party_old (j : Party) : (oldNo j).party = j := Fin.ext (by simp [Number.party, oldNo, Fin.ofNat, Nat.mod_eq_of_lt j.2])
theorem party_new (j : Party) : (newNo j).party = j := Fin.ext (by simp [Number.party, newNo, Fin.ofNat, Nat.mod_eq_of_lt j.2])
theorem old_lt (j : Party) : (oldNo j).val < 128 := j.2
theorem le_new (j : Party) : 128 ≤ (newNo j).val := Nat.le_add_right ..
theorem old_party (h : a.val < 128) : oldNo a.party = a := Fin.ext (by simp [Number.party, oldNo, Fin.ofNat, Nat.mod_eq_of_lt h])
theorem new_party (h : 128 ≤ a.val) : newNo a.party = a :=
  Fin.ext (by have := a.2; simp only [Number.party, newNo, Fin.ofNat, Fin.val_natAdd]; omega)
theorem seat_inj (h : q.Admits) (e : q.seat a = q.seat b) : a = b := by
  have n := h.2.2.ne
  simp only [Request.seat, Prod.mk.injEq] at e
  by_cases x : a.val < 128 <;> by_cases y : b.val < 128 <;> simp only [x, y, if_true, if_false] at e
  · rw [← old_party x, e.2, old_party y]
  · exact (n e.1).elim
  · exact (n e.1.symm).elim
  · rw [← new_party (not_lt.1 x), e.2, new_party (not_lt.1 y)]
theorem other_eq {me k k' : Number} (h : k ≠ me) (lo : min me k = min me k') (hi : max me k = max me k') : k = k' := by
  have := congrArg Fin.val lo; have := congrArg Fin.val hi; have := Fin.val_ne_of_ne h
  simp only [Fin.coe_min, Fin.coe_max] at *; exact Fin.ext (by omega)
theorem xor_comm (a b : Key) : xor a b = xor b a := funext fun i => Fin.ext (by simp [Graupel.xor, Fin.xor_val, Nat.xor_comm])
end

/-! ## Marks -/
section
variable {l l' : List (Mark L kem.CT)} {e e' : Mark L kem.CT} {P : List (Mark L kem.CT) → Mark L kem.CT → Prop}
  {h h' : Label L kem.CT} {k k' : Key} {x x' : PrfIn kem.CT}
theorem ever_cons : Ever (e :: l) P ↔ P l e ∨ Ever l P := by
  refine ⟨fun ⟨a, t, s, p⟩ => ?_, fun h => h.elim (fun p => ⟨e, l, List.suffix_rfl, p⟩) fun ⟨a, t, s, p⟩ => ⟨a, t, s.trans (List.suffix_cons ..), p⟩⟩
  rcases List.suffix_cons_iff.1 s with s | s
  · cases s; exact .inl p
  · exact .inr ⟨a, t, s, p⟩
theorem Ever.mono (h : Ever l P) (m : l <:+ l') : Ever l' P := let ⟨a, t, s, p⟩ := h; ⟨a, t, s.trans m, p⟩
theorem suffix_of_mem (m : e ∈ l) : ∃ t, e :: t <:+ l := let ⟨a, t, p⟩ := List.append_of_mem m; ⟨t, a, p.symm⟩
/-- Of two marks, one comes after the other. -/
theorem ordered (m : e ∈ l) (m' : e' ∈ l) (n : e ≠ e') : (∃ t, e :: t <:+ l ∧ e' ∈ t) ∨ ∃ t, e' :: t <:+ l ∧ e ∈ t := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    rcases List.mem_cons.1 m with rfl | x
    · exact .inl ⟨l, List.suffix_rfl, (List.mem_cons.1 m').resolve_left n.symm⟩
    rcases List.mem_cons.1 m' with rfl | y
    · exact .inr ⟨l, List.suffix_rfl, x⟩
    exact (ih x y).imp (fun ⟨t, s, p⟩ => ⟨t, s.trans (List.suffix_cons ..), p⟩) fun ⟨t, s, p⟩ => ⟨t, s.trans (List.suffix_cons ..), p⟩
theorem twins_none {H : List (Hashed E L)} : twins C.F H = none ↔ ∀ x ∈ H, ∀ y ∈ H, C.F.hash x = C.F.hash y → x = y := by
  simp only [twins, List.find?_eq_none, decide_eq_true_eq, not_and, Prod.forall, List.mem_product]
  exact ⟨fun h x a y b e => by_contra fun n => h x y ⟨a, b⟩ n e, fun h x y m n e => n (h x m.1 y m.2 e)⟩
theorem Calm.mono (h : Calm C l') (m : l <:+ l') : Calm C l :=
  have s := (List.Sublist.filterMap _ (List.Sublist.filterMap _ m.sublist)).subset
  ⟨fun e => h.1 (Ever.mono e m), twins_none.2 fun x a y b => twins_none.1 h.2 x (s a) y (s b)⟩
theorem Clean.clash (h : Clean C l) (c : Calm C l) : ¬ Ever l Clash := fun ⟨a, t, s, p⟩ => h ⟨a, t, s, p, c.mono s⟩
theorem Clean.cons (h : Clean C l) (n : Calm C (e :: l) → ¬ Clash l e) : Clean C (e :: l) :=
  fun p => (ever_cons.1 p).elim (fun p => n p.2 p.1) h
/-- Two records with one hash are equal. -/
theorem Calm.record (c : Calm C l) {y y' : RunInput L} (m : .event (.recorded y) ∈ l) (m' : .event (.recorded y') ∈ l)
    (e : C.F.hash (.inr y) = C.F.hash (.inr y')) : y = y' :=
  have mem {z : RunInput L} (h : .event (.recorded z) ∈ l) :
      .inr z ∈ records (E := E) (l.filterMap fun | .event y => some y | _ => none) :=
    List.mem_filterMap.2 ⟨.recorded z, List.mem_filterMap.2 ⟨_, h, rfl⟩, rfl⟩
  Sum.inr.inj (twins_none.1 c.2 _ (mem m) _ (mem m') e)
theorem wrap_unique (n : ¬ Ever l Steady.Rare) {c a b a' b'} (m : .event (.wrapped c k a b true) ∈ l) (m' : .event (.wrapped c k' a' b' true) ∈ l) :
    k = k' ∧ a = a' ∧ b = b' := by
  by_contra f
  rcases ordered m m' (fun e => f (by simpa using e)) with ⟨t, s, p⟩ | ⟨t, s, p⟩ <;>
    exact n ⟨_, t, s, .inr (.inl ⟨c, _, _, _, _, _, _, rfl, .inl p⟩)⟩
/-- A mark is a read of one input under one name and one key. -/
theorem uses_eq (u : e.Uses h k x) (u' : e.Uses h' k' x') : h = h' ∧ k = k' ∧ x = x' := by
  rcases u with u | rfl <;> rcases u' with u' | u'
  · unfold Mark.Claims at u u'; split at u <;> simp_all
  · subst u'; exact u.elim
  · exact u'.elim
  · simpa using u'
theorem claim_unique (n : ¬ Ever l Steady.Rare) (n' : ¬ Ever l Clash) (m : e ∈ l) (m' : e' ∈ l) (c : e.Claims h k x) (c' : e'.Claims h' k x) :
    h = h' := by
  by_contra f
  rcases ordered m m' (fun p => f (uses_eq (.inl c) (.inl (p ▸ c'))).1) with ⟨t, s, p⟩ | ⟨t, s, p⟩
  · exact n ⟨_, t, s, .inr (.inr (.inr (.inr (.inl ⟨fun z => n' ⟨_, t, s, z⟩, h, h', k, x, c, Ne.symm f, _, p, c'⟩))))⟩
  · exact n ⟨_, t, s, .inr (.inr (.inr (.inr (.inl ⟨fun z => n' ⟨_, t, s, z⟩, h', h, k, x, c', f, _, p, c⟩))))⟩
theorem twofold_tag (x : PrfIn CT) : Twofold (tagOf x) ↔ Twofold x := by
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> exact Iff.rfl
theorem name_unique (n : ¬ Ever l Clash) (m : e ∈ l) (m' : e' ∈ l) (u : e.Uses h k x) (u' : e'.Uses h' k' x') (t : ¬ Twofold x)
    (g : tagOf x' = tagOf x) : h = h' := by
  by_contra f
  rcases ordered m m' (fun p => f (uses_eq u (p ▸ u')).1) with ⟨z, s, p⟩ | ⟨z, s, p⟩
  · exact n ⟨_, z, s, .inr ⟨h, k, x, u, .inl ⟨t, h', Ne.symm f, k', x', g, _, p, u'⟩⟩⟩
  · exact n ⟨_, z, s, .inr ⟨h', k', x', u', .inl ⟨fun y => t ((twofold_tag x).1 (g ▸ (twofold_tag x').2 y)), h, f, k, x, g.symm, _, p, u⟩⟩⟩
theorem key_unique (n : ¬ Ever l Clash) (m : e ∈ l) (m' : e' ∈ l) (u : e.Uses h k x) (u' : e'.Uses h k' x') : k = k' := by
  by_contra f
  rcases ordered m m' (fun p => f (uses_eq u (p ▸ u')).2.1) with ⟨z, s, p⟩ | ⟨z, s, p⟩
  · exact n ⟨_, z, s, .inr ⟨h, k, x, u, .inr (.inr (.inl ⟨k', Ne.symm f, x', _, p, u'⟩))⟩⟩
  · exact n ⟨_, z, s, .inr ⟨h, k', x', u', .inr (.inr (.inl ⟨k, f, x, _, p, u⟩))⟩⟩
theorem told_of_passed (n : ¬ Ever l Steady.Rare) {y : TagIn} (m : .passed h y ∈ l) : .told h y ∈ l := by
  obtain ⟨t, s⟩ := suffix_of_mem m
  by_contra f
  exact n ⟨_, t, s, .inr (.inr (.inl ⟨h, y, rfl, fun p => f (s.subset (List.mem_cons_of_mem _ p))⟩))⟩
theorem tagOf_eq (p : Twofold x ∨ (∃ a b, x = .coinKey a b) ∨ (∃ i j m y, x = .base (.pad i j m y)) ∨ ∃ i j v t, x = .base (.gate i j v t))
    (g : tagOf x' = tagOf x) : x' = x := by
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rcases x' with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;>
    simp_all [tagOf, Twofold]
end
end Graupel.Reshare.Moves.Sound
