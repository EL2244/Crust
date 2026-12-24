import KeyMoves.Proof.Course
import KeyMoves.Proof.Members

/-! # Steps on symbols: the parts of a state after an update, and the tests that many steps share -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {st : State T} {α β : Type} {p q n : ℕ}

theorem Can.bind {c : Code T α} {f : α → Code T β} {b} (h : Can (c >>= f) b) : ∃ a, Can c a ∧ Can (f a) b := (can_bind ..).1 h
theorem Can.guard {P : Prop} [Decidable P] {f : Unit → Code T β} {b} (h : Can (guard P >>= f) b) : P ∧ Can (f ()) b := by
  obtain ⟨_, h, h'⟩ := h.bind; exact ⟨(can_guard ..).1 h, h'⟩
theorem Can.some {x : Option α} {f : α → Code T β} {b} (h : Can (some? x >>= f) b) : ∃ a, x = some a ∧ Can (f a) b := h.bind
theorem Can.done {a b : α} (h : Can (pure a : Code T α) b) : b = a := ((can_pure ..).1 h).symm
theorem Can.last {o o' : α} {s s' : β} (h : Can (pure (o', s') : Code T (α × β)) (o, s)) : s = s' := congrArg Prod.snd h.done

namespace State
variable (x : Local T) (r : Option (Run T)) (ws : List (Word T)) (ts : List (Key T × Word T)) (us : List (Wrap T)) (ks : List (Key T)) (r₀ : Run T)
theorem put_place : (st.put p x).place q = if q = p then x else st.place q := by simp only [put, update_apply]
@[simp] theorem put_self : (st.put p x).place p = x := by simp [put]
theorem put_ne (h : q ≠ p) : (st.put p x).place q = st.place q := by simp [put, h]
@[simp] theorem put_logs : (st.put p x).logs = st.logs := rfl
@[simp] theorem put_bound : (st.put p x).bound = st.bound := rfl
@[simp] theorem put_births : (st.put p x).births = st.births := rfl
@[simp] theorem put_gens : (st.put p x).gens = st.gens := rfl
@[simp] theorem put_chain : (st.put p x).chain = st.chain := rfl
@[simp] theorem put_past : (st.put p x).past = st.past := rfl
theorem putRun_place : (st.putRun p n r).place q = if q = p then { st.place p with runs := update (st.place p).runs n r } else st.place q :=
  put_place _
@[simp] theorem putRun_self : (st.putRun p n r).place p = { st.place p with runs := update (st.place p).runs n r } := put_self _
@[simp] theorem putRun_logs : (st.putRun p n r).logs = st.logs := rfl
@[simp] theorem putRun_bound : (st.putRun p n r).bound = st.bound := rfl
@[simp] theorem putRun_births : (st.putRun p n r).births = st.births := rfl
@[simp] theorem putRun_gens : (st.putRun p n r).gens = st.gens := rfl
@[simp] theorem putRun_chain : (st.putRun p n r).chain = st.chain := rfl
@[simp] theorem putRun_past : (st.putRun p n r).past = st.past := rfl
@[simp] theorem sign_sigs : (st.sign D p ws).logs.sigs = st.logs.sigs ++ ws.map fun w => (p, D.H w) := rfl
@[simp] theorem sign_tags : (st.sign D p ws).logs.tags = st.logs.tags := rfl
@[simp] theorem sign_wraps : (st.sign D p ws).logs.wraps = st.logs.wraps := rfl
@[simp] theorem sign_shown : (st.sign D p ws).logs.shown = st.logs.shown := rfl
@[simp] theorem sign_bound : (st.sign D p ws).bound = st.bound := rfl
@[simp] theorem sign_births : (st.sign D p ws).births = st.births := rfl
@[simp] theorem sign_gens : (st.sign D p ws).gens = st.gens := rfl
@[simp] theorem sign_chain : (st.sign D p ws).chain = st.chain := rfl
@[simp] theorem sign_place : (st.sign D p ws).place = st.place := rfl
@[simp] theorem sign_past : (st.sign D p ws).past = st.past := rfl
@[simp] theorem tag_sigs : (st.tag D ts).logs.sigs = st.logs.sigs := rfl
@[simp] theorem tag_tags : (st.tag D ts).logs.tags = st.logs.tags ++ ts.map fun y => (y.1, D.H y.2) := rfl
@[simp] theorem tag_wraps : (st.tag D ts).logs.wraps = st.logs.wraps := rfl
@[simp] theorem tag_shown : (st.tag D ts).logs.shown = st.logs.shown := rfl
@[simp] theorem tag_bound : (st.tag D ts).bound = st.bound := rfl
@[simp] theorem tag_births : (st.tag D ts).births = st.births := rfl
@[simp] theorem tag_gens : (st.tag D ts).gens = st.gens := rfl
@[simp] theorem tag_chain : (st.tag D ts).chain = st.chain := rfl
@[simp] theorem tag_place : (st.tag D ts).place = st.place := rfl
@[simp] theorem tag_past : (st.tag D ts).past = st.past := rfl
@[simp] theorem wrap_sigs : (st.wrap us).logs.sigs = st.logs.sigs := rfl
@[simp] theorem wrap_tags : (st.wrap us).logs.tags = st.logs.tags := rfl
@[simp] theorem wrap_wraps : (st.wrap us).logs.wraps = st.logs.wraps ++ us := rfl
@[simp] theorem wrap_shown : (st.wrap us).logs.shown = st.logs.shown := rfl
@[simp] theorem wrap_bound : (st.wrap us).bound = st.bound := rfl
@[simp] theorem wrap_births : (st.wrap us).births = st.births := rfl
@[simp] theorem wrap_gens : (st.wrap us).gens = st.gens := rfl
@[simp] theorem wrap_chain : (st.wrap us).chain = st.chain := rfl
@[simp] theorem wrap_place : (st.wrap us).place = st.place := rfl
@[simp] theorem wrap_past : (st.wrap us).past = st.past := rfl
@[simp] theorem show_sigs : (st.show ks).logs.sigs = st.logs.sigs := rfl
@[simp] theorem show_tags : (st.show ks).logs.tags = st.logs.tags := rfl
@[simp] theorem show_wraps : (st.show ks).logs.wraps = st.logs.wraps := rfl
@[simp] theorem show_shown : (st.show ks).logs.shown = st.logs.shown ++ ks := rfl
@[simp] theorem show_bound : (st.show ks).bound = st.bound := rfl
@[simp] theorem show_births : (st.show ks).births = st.births := rfl
@[simp] theorem show_gens : (st.show ks).gens = st.gens := rfl
@[simp] theorem show_chain : (st.show ks).chain = st.chain := rfl
@[simp] theorem show_place : (st.show ks).place = st.place := rfl
@[simp] theorem show_past : (st.show ks).past = st.past := rfl
@[simp] theorem quit_sigs : (st.quit p n r₀ ks).logs.sigs = st.logs.sigs := rfl
@[simp] theorem quit_tags : (st.quit p n r₀ ks).logs.tags = st.logs.tags := rfl
@[simp] theorem quit_wraps : (st.quit p n r₀ ks).logs.wraps = st.logs.wraps := rfl
@[simp] theorem quit_shown : (st.quit p n r₀ ks).logs.shown = st.logs.shown ++ ks := rfl
@[simp] theorem quit_bound : (st.quit p n r₀ ks).bound = st.bound := rfl
@[simp] theorem quit_births : (st.quit p n r₀ ks).births = st.births := rfl
@[simp] theorem quit_gens : (st.quit p n r₀ ks).gens = st.gens := rfl
@[simp] theorem quit_chain : (st.quit p n r₀ ks).chain = st.chain := rfl
@[simp] theorem quit_place : (st.quit p n r₀ ks).place = (st.putRun p n none).place := rfl
@[simp] theorem quit_past : (st.quit p n r₀ ks).past = { st.past with opened := r₀.rid :: st.past.opened } := rfl
theorem put_put (y : Local T) : (st.put p x).put p y = st.put p y := by simp [put]
theorem put_putRun : (st.put p x).putRun p n r = st.put p { x with runs := update x.runs n r } := by simp [putRun, put_put]

variable (D st p)
/-- An honest place that has not erased sits at line `j` of `K`. -/
structure Sits (K : Com T) (j : ℕ) : Prop where
  (named : D.named p = false) (gone : (st.place p).gone = false) (seat : (st.place p).seat = some (K, j))
/-- The same, after genesis. -/
structure Member (K : Com T) (j : ℕ) (G : Genesis T) : Prop extends st.Sits D p K j where gen : (st.place p).gen = some G
/-- The place holds run number `n` in this form. -/
structure Live (n : ℕ) (r : Run T) : Prop where (sits : ∃ K j, st.Sits D p K j) (run : (st.place p).runs n = some r)
/-- The place holds an admitted set-up, and sits at a line `j`. -/
structure Admits (su : T.Name) (s : Setup T) (j : ℕ) : Prop where
  (sits : ∃ K, st.Sits D p K j) (setup : (st.place p).setups su = some s) (admitted : s.admitted = true)
end State

def Run.Rows (r : Run T) (old new : Com T) : Prop := ∃ S R S' ticket, r.invite = .rows old S R new S' ticket
theorem Run.Rows.unique {r : Run T} {a b a' b'} (h : r.Rows a b) (h' : r.Rows a' b') : a = a' ∧ b = b' := by
  obtain ⟨_, _, _, _, h⟩ := h; obtain ⟨_, _, _, _, h'⟩ := h'; rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
theorem Run.Rows.not_setup {r : Run T} {a b K kind I} (h : r.Rows a b) : r.invite ≠ .setup K kind I := by
  obtain ⟨_, _, _, _, h⟩ := h; simp [h]
theorem State.Sits.unique {K j K' j'} (a : st.Sits D p K j) (b : st.Sits D p K' j') : K = K' ∧ j = j' := by
  have := a.seat.symm.trans b.seat; simpa using this

theorem Can.seat {y} (h : Can (st.seat D p) y) : st.Sits D p y.1 y.2 := by
  obtain ⟨g, h⟩ := h.guard; exact ⟨g.1, g.2, h⟩
theorem Can.member {y} (h : Can (st.member D p) y) : st.Member D p y.1 y.2.1 y.2.2 := by
  obtain ⟨⟨K, j⟩, a, h⟩ := h.bind; obtain ⟨G, b, h⟩ := h.some; cases h.done; exact ⟨a.seat, b⟩
theorem Can.run {s r} (h : Can (st.run D p n s) r) : st.Live D p n r ∧ r.step = s := by
  obtain ⟨y, a, h⟩ := h.bind; obtain ⟨r', b, h⟩ := h.some; obtain ⟨c, h⟩ := h.guard; cases h.done; exact ⟨⟨⟨_, _, a.seat⟩, b⟩, c⟩
theorem Can.rowsRun {s y} (h : Can (st.rowsRun D p n s) y) : st.Live D p n y.1 ∧ y.1.step = s ∧ y.1.Rows y.2.1 y.2.2 := by
  obtain ⟨r, a, h⟩ := h.bind
  split at h
  · cases h.done; exact ⟨a.run.1, a.run.2, _, _, _, _, ‹_›⟩
  · exact (can_failure _ h).elim
theorem Can.setupRun {s y} (h : Can (st.setupRun D p n s) y) : st.Live D p n y.1 ∧ y.1.step = s ∧ (∃ I, y.1.invite = .setup y.2.1 y.2.2.1 I) ∧
    y.2.2.2 = D.forest y.2.1 y.2.2.1 y.1.sets.1 := by
  obtain ⟨r, a, h⟩ := h.bind
  split at h
  · cases h.done; exact ⟨a.run.1, a.run.2, ⟨_, ‹_›⟩, rfl⟩
  · exact (can_failure _ h).elim
theorem Can.admitted {su y} (h : Can (st.admitted D p su) y) : st.Admits D p su y.1 y.2.1 ∧ y.2.2 = D.forest y.1.K y.1.kind y.1.L := by
  obtain ⟨⟨K, j⟩, a, h⟩ := h.bind; obtain ⟨s, b, h⟩ := h.some; obtain ⟨c, h⟩ := h.guard; cases h.done; exact ⟨⟨⟨_, a.seat⟩, b, c⟩, rfl⟩
theorem Can.seed {su U y} (h : Can (st.seed D p su U) y) : ∃ j, st.Admits D p su y.1 j ∧ y.2 = D.forest y.1.K y.1.kind y.1.L ∧ U ∈ y.2.family ∧ j ∉ U := by
  obtain ⟨⟨s, j, z⟩, a, h⟩ := h.bind; obtain ⟨c, h⟩ := h.guard; cases h.done; exact ⟨j, a.admitted.1, a.admitted.2, c⟩
theorem Can.barePoint {R su v} (h : Can (st.barePoint D p R su) v) :
    ∃ s j row, st.Admits D p su s j ∧ (st.place p).rows.lookup R = Option.some row ∧ s.kind = .whole := by
  obtain ⟨⟨s, j, z⟩, a, h⟩ := h.bind; obtain ⟨row, b, h⟩ := h.some; obtain ⟨c, h⟩ := h.guard; exact ⟨s, j, row, a.admitted.1, b, c⟩

theorem mem_roles {S S' : Finset ℕ} {l : Role} : l ∈ roles S S' ↔ if l.new then l.index ∈ S' else l.index ∈ S := by
  obtain ⟨_ | _, i⟩ := l <;> simp [roles, mem_rising]
theorem mem_peers {v : Invite T} {me l : Role} : l ∈ v.peers me ↔ l ∈ v.invited ∧ l ≠ me ∧ ¬ (l.new = true ∧ me.new = true) := by
  simp only [Invite.peers, List.mem_filter, decide_eq_true_eq]
theorem mem_others {r : Run T} {l : Role} : l ∈ r.others ↔ l.new = false ∧ l.index ∈ r.sets.1 ∧ l ≠ r.me := by
  obtain ⟨_ | _, i⟩ := l <;> simp [Run.others, mem_roles]
theorem mem_tags {r : Run T} {s xs y} : y ∈ r.tags s xs ↔
    ∃ l x a b, (l, x) ∈ xs ∧ r.out l = some a ∧ r.got l = some b ∧ y = (b.tagKey, .tag s r.me l r.th a.ct x) := by
  simp only [Run.tags, List.mem_filterMap]; constructor
  · rintro ⟨⟨l, x⟩, h, e⟩
    rcases a : r.out l with _ | a' <;> rcases b : r.got l with _ | b' <;> simp [a, b] at e
    exact ⟨l, x, a', b', h, a, b, e.symm⟩
  · rintro ⟨l, x, a, b, h, ea, eb, rfl⟩; exact ⟨(l, x), h, by simp [ea, eb]⟩

end KeyMoves
