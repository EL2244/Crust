import LargeTables.Proof.Signer.Use.Steps

/-! # Complete lists, complete steps and verdicts -/
noncomputable section
namespace LargeTables.Signer.Using
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position)
open MoulinTables.Listing (mem_items at_attempt at_kit)
open MoulinCores (Chal)
variable {p : Profile} {C : Finset p.Party} {B : Book p}

theorem agreed_send {j n o v} (hv : v ≠ o.view) : (B.send j n o).Agreed C v ↔ B.Agreed C v := by simp [Agreed, send_called, hv]
theorem agreed_up {j n o v} (h : B.Agreed C v) : (B.send j n o).Agreed C v := fun l e => (send_called ..).2 (.inr (h l e))
theorem Dead.passed {l i r} (h : Dead B l i) (hr : B.records l.coin = some r) : ∃ k < i, r.passed = some k := by
  obtain ⟨r', e, -, k⟩ := h; rwa [Option.some.inj (hr.symm.trans e)]
theorem Dead.note {B' : Book p} {l i n r'} (h : Dead B l i) (hB : B'.records = update B.records n (some r'))
    (hr : B.records n = none ∨ ∃ r, B.records n = some r ∧ r'.list = r.list ∧ ∀ k, r.passed = some k → r'.passed = some k) : Dead B' l i := by
  obtain ⟨r, a, b, t, c, d⟩ := h
  by_cases w : l.coin = n
  · rcases hr with u | ⟨r₀, u, v, x⟩
    · rw [← w, a] at u; cases u
    · obtain rfl := Option.some.inj (u.symm.trans (w ▸ a))
      exact ⟨r', by simp [hB, w], v.trans b, t, c, x t d⟩
  · exact ⟨r, by rw [hB, update_of_ne w]; exact a, b, t, c, d⟩
/-- An honest party has sent on both views. -/
theorem common (ok : p.Ok) (hf : #C ≤ p.f) {B₁ B₂ : Book p} {v v' : View p} (a : Valid v.list) (a' : Valid v'.list)
    (b : B₁.Agreed C v) (b' : B₂.Agreed C v') : ∃ j ∉ C, j ∈ v.list.signers ∧ v ∈ B₁.called j ∧ v' ∈ B₂.called j :=
  let ⟨j, x, y, z⟩ := exists_common ok hf a a'
  ⟨j, z, x, b j (mem_sdiff.2 ⟨x, z⟩), b' j (mem_sdiff.2 ⟨y, z⟩)⟩

/-- A record survives a message that completes no list. -/
theorem Recorded.send (h : Recorded C B) {B₀ : Book p} (hc : B₀.called = B.called) (hr : B₀.records = B.records) {j n o}
    (hn : ¬ (B₀.send j n o).Agreed C o.view ∨ o.view.toss ≠ none) : Recorded C (B₀.send j n o) := by
  have ag (v) : B₀.Agreed C v ↔ B.Agreed C v := by simp only [Agreed, hc]
  refine ⟨fun m r e => ?_, fun l hl e => ?_⟩
  · obtain ⟨a, b, c, d, t⟩ := h.records m r (hr ▸ e)
    exact ⟨a, b, agreed_up ((ag _).2 c), fun x => let ⟨s, y, z⟩ := d x; ⟨s, agreed_up ((ag _).2 y), z⟩, t⟩
  · refine (show (B₀.send j n o).records = B.records from hr) ▸ h.complete l hl ((ag _).1 ?_)
    by_cases z : baseOf l = o.view
    · exact (hn.elim (· (z ▸ e)) fun u => u (z ▸ rfl)).elim
    · exact (agreed_send z).1 e
theorem Sound.list (h : Sound C B) {j l} (t : Lists B j l) (hn : ¬ (listed B j l).Agreed C (baseOf l)) : Sound C (listed B j l) :=
  ⟨h.toLocal.list t, h.toRecorded.send (B₀ := B.setMarks j _) rfl rfl (.inl hn)⟩
theorem Sound.later (h : Sound C B) {j n o o' t} (ho : B.lists j n = some o) (a : Later o o' t) : Sound C (B.send j n o') :=
  ⟨h.toLocal.later ho a, h.toRecorded.send rfl rfl (.inr (by simp [a.toss]))⟩
/-- One record changes and keeps its list and its pass. -/
theorem Sound.note (h : Sound C B) {n r r'} (hr : B.records n = some r) (hl : r'.list = r.list) (hp : ∀ k, r.passed = some k → r'.passed = some k)
    (ht : (r'.numbers ≠ [] → ∃ t, B.Agreed C (tossed r'.list t) ∧ (r'.true → t = r'.toss)) ∧ (r'.true → r'.numbers ≠ []) ∧ (0 < r'.ready → r'.true) ∧
      ∀ k, r'.passed = some k → r'.asked = k + 1) : Sound C (B.note n r') := by
  refine ⟨h.toLocal.note rfl rfl rfl rfl rfl fun l i d => d.note rfl (.inr ⟨r, hr, hl, hp⟩), fun m s e => ?_, fun l v e => ?_⟩
  · rw [note_records] at e
    split_ifs at e with y
    · obtain rfl := Option.some.inj e
      obtain ⟨a, b, c, -⟩ := h.records n r hr
      exact ⟨hl ▸ y ▸ a, hl ▸ b, hl ▸ c, ht⟩
    · exact h.records m s e
  · obtain ⟨s, x, y⟩ := h.complete l v e
    by_cases z : l.coin = n
    · obtain rfl : s = r := Option.some.inj (by rw [← x, z]; exact hr)
      exact ⟨_, (note_records ..).trans (if_pos z), hl.trans y⟩
    · exact ⟨s, by rw [note_records, if_neg z]; exact x, y⟩
theorem Sound.ask (h : Sound C B) {n r} (hr : B.records n = some r) (hp : r.passed = none) {β} (z : Option β) :
    Sound C (B.note n { r with asked := r.asked + 1, passed := z.map fun _ => r.asked }) :=
  let ⟨_, _, _, a, b, c, _⟩ := h.records n r hr
  h.note hr rfl (by simp [hp]) ⟨a, b, c, fun k e => by cases z <;> simp_all⟩
theorem Sound.ready (h : Sound C B) {n r} (hr : B.records n = some r) (ht : r.true) (u : ℕ) : Sound C (B.note n { r with ready := u }) :=
  let ⟨_, _, _, a, b, _, c⟩ := h.records n r hr
  h.note hr rfl (fun _ e => e) ⟨a, b, fun _ => ht, c⟩

section
variable (ok : p.Ok) (hf : #C ≤ p.f) (h : Sound C B)
include ok hf h
section
variable {j : p.Party} {l : Listing p} (t : Lists B j l) (ha : (listed B j l).Agreed C (baseOf l))
include t ha
/-- The coin of a list that completes has no record. -/
theorem Sound.untossed : B.records l.coin = none := by
  by_contra e
  obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨a, b, c, -⟩ := h.records _ r e
  obtain ⟨k, -, -, x, y⟩ := common (v := baseOf r.list) (v' := baseOf l) ok hf b t.valid c ha
  have z : r.list = l := (h.toLocal.list t).once k _ ((listed_called ..).2 (.inr x)) _ y a
  exact h.toLocal.fresh t (c j (mem_sdiff.2 ⟨z ▸ t.signs, h.toLocal.lists_honest t⟩)) a
/-- An item of a list that completes is dead in each earlier complete list, and is no kit. -/
theorem Sound.earlier {n r i i' y} (hr : B.records n = some r) (a : r.list.At i y) (a' : l.At i' y) : Dead B r.list i ∧ ∀ κ, y ≠ .kit κ := by
  have un := h.untossed ok hf t ha
  have h' := h.toLocal.list t
  obtain ⟨rn, va, c, -⟩ := h.records n r hr
  have ne : l ≠ r.list := fun e => by rw [e, rn, hr] at un; cases un
  have alive {i} : ¬ Dead (listed B j l) l i := fun ⟨_, e, _⟩ => by rw [show (listed B j l).records = B.records from rfl, un] at e; cases e
  obtain ⟨k, -, -, x, z⟩ := common (v := baseOf r.list) (v' := baseOf l) ok hf va t.valid c ha
  have xb : baseOf r.list ∈ (listed B j l).called k := (listed_called ..).2 (.inr x)
  refine ⟨(h'.pair k l r.list i' i y z xb ne a' a).resolve_left alive, fun κ e => ?_⟩
  subst e
  exact ne (h'.single k l r.list i' i κ z xb a' a)
theorem Sound.completed (κ : p.Toss) (S) : Sound C { (listed B j l).note l.coin { list := l, toss := κ } with signed := S } := by
  have un := h.untossed ok hf t ha
  have h' := h.toLocal.list t
  have rc (m) : Book.records { (listed B j l).note l.coin { list := l, toss := κ } with signed := S } m =
      if m = l.coin then some { list := l, toss := κ } else B.records m := note_records ..
  refine ⟨h'.note rfl rfl rfl rfl rfl fun l' i d => d.note rfl (.inl un), fun m r e => ?_, fun l' v e => ?_⟩
  · rw [rc] at e
    split_ifs at e with z
    · obtain rfl := Option.some.inj e
      exact ⟨z.symm, t.valid, ha, fun e => (e rfl).elim, False.elim, fun e => (Nat.lt_irrefl _ e).elim, nofun⟩
    · obtain ⟨a, b, c, d, u⟩ := h.records m r e
      exact ⟨a, b, agreed_up (B := B.setMarks j _) (n := l.coin) c,
        fun x => let ⟨s, y, z⟩ := d x; ⟨s, agreed_up (B := B.setMarks j _) (n := l.coin) y, z⟩, u⟩
  · by_cases z : l' = l
    · exact ⟨_, (rc _).trans (if_pos (congrArg _ z)), z.symm⟩
    · obtain ⟨r, a, b⟩ := h.complete l' v ((agreed_send (B := B.setMarks j _) (n := l.coin) fun s => z (congrArg View.list s)).1 e)
      refine ⟨r, ?_, b⟩
      rw [rc, if_neg]; exact a
      intro s; rw [s, un] at a; cases a
end

/-- The position that is asked for has had no verdict, in this list or in another. -/
theorem Sound.untested {n r x m r' i} (hr : B.records n = some r) (hx : r.list.positions[r.asked]? = some x) (hp : r.passed = none)
    (hr' : B.records m = some r') (a : r'.list.At i (.attempt x.attempt)) : r'.asked ≤ i := by
  obtain ⟨rn, va, c, -⟩ := h.records n r hr
  obtain ⟨rn', va', c', -, -, -, pk⟩ := h.records m r' hr'
  by_cases e : r'.list = r.list
  · obtain rfl : r' = r := Option.some.inj (by rw [← hr', ← hr, ← rn, ← rn', e])
    exact ((at_attempt hx).unique va.2.2.2 a).le
  · obtain ⟨k, -, -, y, z⟩ := common (v := baseOf r'.list) (v' := baseOf r.list) ok hf va' va c' c
    rcases h.pair k _ _ _ _ _ y z e a (at_attempt hx) with d | d
    · obtain ⟨s, lt, d⟩ := d.passed (rn' ▸ hr'); rw [pk s d]; omega
    · obtain ⟨s, -, d⟩ := d.passed (rn ▸ hr); rw [hp] at d; cases d
/-- A kit stands in one complete list, at one position. -/
theorem Sound.unshared {n r m r' i i' κ} (hr : B.records n = some r) (hr' : B.records m = some r') (a : r.list.At i (.kit κ))
    (a' : r'.list.At i' (.kit κ)) : m = n ∧ r' = r ∧ i' = i := by
  obtain ⟨rn, va, c, -⟩ := h.records n r hr
  obtain ⟨rn', va', c', -⟩ := h.records m r' hr'
  obtain ⟨k, -, -, y, z⟩ := common (v := baseOf r'.list) (v' := baseOf r.list) ok hf va' va c' c
  have e : r'.list = r.list := h.single k _ _ _ _ κ y z a' a
  have e' : m = n := by rw [← rn, ← rn', e]
  exact ⟨e', Option.some.inj (by rw [← hr', ← hr, e']), (e ▸ a').unique va.2.2.2 a⟩
end

section
variable (h : Sound C B) {j n} {o : Open p} {t} {chals : List Chal} (ho : B.lists j n = some o) (hn : o.view.toss = none)
  (hc : chals.length = o.view.list.positions.length)
include h ho hn hc
theorem Sound.toss_later : Later o ⟨tossed o.view.list t, chals⟩ t := by
  obtain ⟨oc, oi, ob, -⟩ := h.opened j n o ho
  exact ⟨rfl, rfl, .inl ⟨hn, rfl⟩, hc, by rw [ob hn _ oc oi]; exact le_rfl⟩
variable {r} (hr : B.records n = some r) (ha : (B.send j n ⟨tossed o.view.list t, chals⟩).Agreed C (tossed o.view.list t))
include hr ha
/-- The record of a step 2 that completes is that of its list, and holds no number. -/
theorem Sound.aligned : r.list = o.view.list ∧ r.numbers = [] := by
  have h' := h.toLocal.later ho (h.toss_later (t := t) ho hn hc)
  obtain ⟨oc, oi, ob, -⟩ := h.opened j n o ho
  obtain ⟨os, oh, ov, -⟩ := h.called j _ oc
  obtain ⟨r', e, rl⟩ := h.complete o.view.list ov fun k e =>
    ((send_called ..).1 (h'.called k _ (ha k e)).2.2.2.1).resolve_left fun z => by cases congrArg View.toss z.2
  obtain rfl : r' = r := Option.some.inj (by rw [← e, oi, hr])
  refine ⟨rl, by_contra fun e => ?_⟩
  obtain ⟨s, a, -⟩ := (h.records n r' hr).2.2.2.1 e
  cases congrArg View.toss (ob hn _ (a j (mem_sdiff.2 ⟨rl ▸ os, oh⟩)) (rl ▸ oi))
theorem Sound.numbers {M : List (Chal × Long)} (hM : M ≠ []) :
    Sound C ((B.send j n ⟨tossed o.view.list t, chals⟩).note n { r with numbers := M, true := t = r.toss }) := by
  obtain ⟨rl, rm⟩ := h.aligned ho hn hc hr ha
  obtain ⟨-, -, -, -, a, b, c⟩ := h.records n r hr
  exact (h.later ho (h.toss_later ho hn hc)).note hr rfl (fun _ e => e) ⟨fun _ => ⟨t, rl ▸ ha, id⟩, fun _ => hM, fun e => (a (b e) rm).elim, c⟩
end

theorem Sound.first (ok : p.Ok) (hf : #C ≤ p.f) : Sound C ({} : Book p) := by
  refine ⟨by constructor <;> simp, by simp, fun l v e => ?_⟩
  obtain ⟨k, -, -, x, -⟩ := common (v := baseOf l) (v' := baseOf l) ok hf v v e e
  exact x.elim

end LargeTables.Signer.Using
