import MoulinCores.Statement.Engine.Game

/-! # Requests that the engine and the signers refuse -/
noncomputable section
namespace MoulinCores.Run.Controls
open Common Finset Function Classical SeedEngine SeedEngine.Setting Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') {o : F.Order}

/-- Party `j` is refused in the engine with the state `s` and in the functionality with the state `s'`. Neither state changes. -/
def Refused (o : F.Order) (j : p.Party) (s : (F.setting C C').Real) (s' : (F.setting C C').Func) : Prop := ∀ w,
  engine X.profile (.start j (.inl o) w) s = pure (none, s) ∧ user X.profile (.start j (.inl o) w) s' = pure (none, s')
/-- The addresses that `j` holds in the engine and in the functionality. -/
def inEngine (s : (F.setting C C').Real) (j : p.Party) (g : F.Dg) (k : Sort') (y : F.Made k) := (s.memory j g k y).bind (·.address)
def inFunc (s : (F.setting C C').Func) (j : p.Party) (g : F.Dg) (k : Sort') (y : F.Made k) : Option (F.setting C C').Address :=
  if s.holds j g then ((s.made g).bind (· k y)).bind (·.1) else none

theorem refused {j : p.Party} {s : (F.setting C C').Real} {s' : (F.setting C C').Func}
    (h : ∀ salt w t, ¬ (o.request (X.layout o)).Fits j salt w (inEngine s j) t)
    (h' : ∀ salt w t, ¬ (o.request (X.layout o)).Fits j salt w (inFunc s' j) t) : Refused X o j s s' := fun w => by
  by_cases e : o.size ≤ F.most
  · have : X.profile.parse (.inl o) = some (o.request (X.layout o)) := if_pos e
    simp only [engine, user, this]
    exact ⟨if_neg (h _ _ _), if_neg (h' _ _ _)⟩
  · have : X.profile.parse (.inl o) = none := if_neg e
    simp only [engine, user, this, and_self]

theorem reads_residue (L : F.Layout C C') {a b y} {i : Place} (ha : o.Has .attempts a) (hb : p.slot i = b) (hy : o.carried a b = some y) :
    (o.request L).prog.reads .residue (a, i) = some ⟨y.2.1, (y.2.2, i, none), default, ∅⟩ ∧
    (o.request L).source .residue (a, i) = (y.1, false, y.2.2, i) := by
  subst hb
  exact ⟨by change o.address a i none = _; rw [Order.address, if_pos ha, hy]; rfl, by simp [Order.request, hy]⟩

/-- **Control.** A request carries a block under the digest `y.1`, and names the batch `y.2.1` as its maker. A party whose wire at this digest has
no address, or that of another batch, index or place, refuses. -/
theorem other_address {a y j} {i : Place} {s : (F.setting C C').Real} {s' : (F.setting C C').Func} (ha : o.Has .attempts a)
    (hy : o.carried a (p.slot i) = some y)
    (h : inEngine s j y.1 .residue (false, y.2.2, i) ≠ some ⟨y.2.1, (y.2.2, i, none), default, ∅⟩)
    (h' : inFunc s' j y.1 .residue (false, y.2.2, i) ≠ some ⟨y.2.1, (y.2.2, i, none), default, ∅⟩) : Refused X o j s s' := by
  obtain ⟨r, t⟩ := reads_residue (X.layout o) ha rfl hy
  refine refused X (fun _ _ _ f => h ?_) fun _ _ _ f => h' ?_ <;> simpa only [t] using f.2.2.2.2.1 _ _ _ r

/-- **Control.** A request in which two attempts carry one block is refused by all parties. -/
theorem named_twice {a a' y y'} {i : Place} (ha : o.Has .attempts a) (ha' : o.Has .attempts a') (ne : a ≠ a')
    (hy : o.carried a (p.slot i) = some y) (hy' : o.carried a' (p.slot i) = some y') (e : y.1 = y'.1 ∧ y.2.2 = y'.2.2) (j s s') :
    Refused X o j s s' := by
  obtain ⟨r, t⟩ := reads_residue (X.layout o) ha rfl hy
  obtain ⟨r', t'⟩ := reads_residue (X.layout o) ha' rfl hy'
  refine refused X (fun _ _ _ f => ne ?_) fun _ _ _ f => ne ?_ <;>
    exact congrArg Prod.fst (f.2.2.2.2.2 .residue (a, i) (a', i) (by rw [r]; rfl) (by rw [r']; rfl) (by rw [t, t', e.1, e.2]))

/-- **Control.** A batch of nonces is refused while a coefficient of `s₁` is not stored in some slot. -/
theorem no_key (hp : o.program = .nonces) {j} {s : (F.setting C C').Real} {s' : (F.setting C C').Func} {i : F.Position × Entry}
    (h : s.stood j (.short ⟨16, by omega⟩) i = none) (h' : s'.stood j (.short ⟨16, by omega⟩) i = none) : Refused X o j s s' := fun w => by
  by_cases e : o.size ≤ F.most
  · have : X.profile.parse (.inl o) = some (o.request (X.layout o)) := if_pos e
    simp only [engine, user, this]
    exact ⟨if_neg fun f => Option.isSome_iff_ne_none.1 (f.2.2.2.1 (.short ⟨16, by omega⟩) i ⟨hp, rfl⟩) h,
      if_neg fun f => Option.isSome_iff_ne_none.1 (f.2.2.2.1 (.short ⟨16, by omega⟩) i ⟨hp, rfl⟩) h'⟩
  · have : X.profile.parse (.inl o) = none := if_neg e
    simp only [engine, user, this, and_self]

/-! ## The tests of a signer -/
variable {N : Counts} {s : F.Front} {j : p.Party}
theorem join_none {r y} (hr : (s.list o).desk.book.requests[s.number o]? = some r) (hy : r.Carries y)
    (h : ¬ (s.list o).desk.book.Free j r.crew y) : s.join N C j o = none := by
  refine if_neg fun e => ?_
  have := e.1
  unfold Front.local' at this
  cases k : (s.list o).desk.book.key with
  | none => simp [Book.step, k, pure, Prog.ret.injEq] at this
  | some k' =>
    simp only [Book.step, k, hr, Book.act] at this
    rw [if_neg fun g => h (g.2.2.2 y hy)] at this
    simp [pure] at this

theorem list_new (ho : o ∉ s.orders) (len : s.desk.book.requests.length = s.orders.length) :
    (s.list o).desk.book.requests = s.desk.book.requests ++ [s.request o] ∧ (s.list o).desk.book.held = s.desk.book.held ∧
    (s.list o).desk.book.requests[s.number o]? = some (s.request o) := by
  have : s.number o = s.desk.book.requests.length := by rw [len]; exact List.idxOf_eq_length_iff.2 ho
  simp [Front.list, ho, Front.book, this]

theorem carries_nonce {a} (ha : o.Has .attempts a) : (s.request o).Carries
    (.nonce ((s.batch (o.nonce a).1).getD (s.number o), (o.nonce a).2)) := ⟨ha.1, a, ha.2, .inl (by simp [Front.request])⟩

/-- **Control.** A signer refuses a new request for attempts if it does not hold a named nonce as free: it never passed its batch, or the nonce
is locked, bound, spent or dropped. -/
theorem nonce_not_free {a} (ho : o ∉ s.orders) (len : s.desk.book.requests.length = s.orders.length) (ha : o.Has .attempts a)
    (h : s.desk.book.held j (.nonce ((s.batch (o.nonce a).1).getD (s.number o), (o.nonce a).2)) ≠ some .free) : s.join N C j o = none :=
  let ⟨_, b, c⟩ := list_new ho len
  join_none c (carries_nonce ha) fun f => h (b ▸ f.1)

/-- **Control.** A signer refuses a new request for attempts if a named nonce was made for another set of signers. -/
theorem nonce_of_others {a n r} (ho : o ∉ s.orders) (len : s.desk.book.requests.length = s.orders.length) (ha : o.Has .attempts a)
    (hn : s.batch (o.nonce a).1 = some n) (hr : s.desk.book.requests[n]? = some r) (h : p.signers r.crew ≠ p.signers o.crew) :
    s.join N C j o = none := by
  obtain ⟨a', -, c⟩ := list_new ho len
  refine join_none c (carries_nonce ha) fun ⟨_, r', e, f, _⟩ => h ?_
  rw [a', hn] at e
  change (s.desk.book.requests ++ _)[n]? = _ at e
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hr).1, hr] at e
  exact Option.some.inj e ▸ f

/-- **Control.** A signer refuses a new request that takes the count of attempts over the cap. -/
theorem over_cap (ho : o ∉ s.orders) (hp : o.program = .attempts) (h : N.tries < s.desk.book.tries + o.size) : s.join N C j o = none :=
  if_neg fun e => by
    have := e.2
    simp [Front.list, ho, Front.book, hp] at this
    omega

end MoulinCores.Run.Controls
