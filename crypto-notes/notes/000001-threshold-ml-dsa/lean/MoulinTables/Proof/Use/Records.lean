import MoulinTables.Proof.Use.Steps

/-! # Complete lists, complete steps and verdicts -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} {C C' : Finset p.Party} {B : Book p}
namespace Book

theorem agreed_send {j n o v} (hv : v ≠ o.view) : (B.send j n o).Agreed C v ↔ B.Agreed C v := by simp [Agreed, send_called, hv]
theorem Agreed.send {j n o v} (h : B.Agreed C v) : (B.send j n o).Agreed C v := fun l e => (send_called ..).2 (.inr (h l e))
theorem Dead.passed {l i r} (h : B.Dead l i) (hr : B.records l.coin = some r) : ∃ k < i, r.passed = some k := by
  obtain ⟨r', e, -, k⟩ := h; rwa [Option.some.inj (hr.symm.trans e)]
/-- A party outside `C⁺` has sent on both views. -/
theorem common (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) {B₁ B₂ : Book p} {v v' : View p} (a : v.list.Valid) (a' : v'.list.Valid)
    (b : B₁.Agreed C v) (b' : B₂.Agreed C v') : ∃ j ∉ C', j ∈ v.list.signers ∧ v ∈ B₁.called j ∧ v' ∈ B₂.called j :=
  let ⟨j, x, y, z⟩ := exists_common ok hf a a'
  ⟨j, z, x, b j (mem_sdiff.2 ⟨x, fun e => z (hC e)⟩), b' j (mem_sdiff.2 ⟨y, fun e => z (hC e)⟩)⟩

/-- A record survives a message that completes nothing on its list. -/
theorem Recorded.send (h : B.Recorded C) {j n o f} (hn : ¬ ((B.setMarks j f).send j n o).Agreed C o.view ∨
    (o.view.steps ≠ [] ∧ ∀ m r, B.records m = some r → r.list ≠ o.view.list)) : ((B.setMarks j f).send j n o).Recorded C := by
  refine ⟨fun m r e => ?_, fun l hl e => h.complete l hl ?_⟩
  · obtain ⟨a, b, c, ⟨w, d, g⟩, k, t⟩ := h.records m r e
    refine ⟨a, b, Agreed.send (B := B.setMarks j f) c, ⟨w, Agreed.send (B := B.setMarks j f) d, g⟩, fun v x y => ?_, t⟩
    by_cases z : v = o.view
    · subst z; exact (hn.elim (· x) fun u => u.2 m r e y.symm).elim
    · exact k v ((agreed_send (B := B.setMarks j f) z).1 x) y
  · by_cases z : l.base = o.view
    · exact (hn.elim (· (z ▸ e)) fun u => u.1 (z ▸ rfl)).elim
    · exact (agreed_send (B := B.setMarks j f) z).1 e
theorem Sound.list (h : B.Sound C C') {j l} (t : B.Lists j l) (hn : ¬ (B.listed j l).Agreed C l.base) : (B.listed j l).Sound C C' :=
  ⟨h.toLocal.list t, h.toRecorded.send (.inl hn)⟩

/-- Some signer outside `C⁺` has left the list, and did not mask the position. -/
def Left (C' : Finset p.Party) (B : Book p) (l : Listing p) (i : ℕ) : Prop :=
  ∃ j ∉ C', j ∈ l.signers ∧ l.base ∈ B.called j ∧ B.lists j l.coin = none ∧ ∀ v ∈ B.called j, v.list = l → v.total ≤ i

section
variable (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (h : B.Sound C C')
include ok hC hf h
section
variable {j : p.Party} {l : Listing p} (t : B.Lists j l) (ha : (B.listed j l).Agreed C l.base)
include t ha
/-- The coin of a list that completes has no record. -/
theorem Sound.untossed : B.records l.coin = none := by
  by_contra e
  obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨a, b, c, -⟩ := h.records _ r e
  obtain ⟨k, -, -, x, y⟩ := common (v := r.list.base) (v' := l.base) ok hC hf b t.valid c ha
  have z : r.list = l := (h.toLocal.list t).once k _ ((listed_called ..).2 (.inr x)) _ y a
  exact h.toLocal.fresh t (c j (mem_sdiff.2 ⟨z ▸ t.signs, (h.honest j (.coin l.coin) (by simp [t.coin])).1⟩)) a
/-- An item of a list that completes is dead in each earlier complete list. A kit was not masked there, and will not be. -/
theorem Sound.earlier {n r i y} (hr : B.records n = some r) (a : r.list.At i y) (hy : y ∈ l.items) :
    B.Dead r.list i ∧ ∀ κ, y = .kit κ → r.masks.length ≤ i ∧ Left C' (B.listed j l) r.list i := by
  have un := h.untossed ok hC hf t ha
  have h' := h.toLocal.list t
  obtain ⟨i', a'⟩ := Listing.mem_items.1 hy
  obtain ⟨rn, va, c, ⟨w, wa, wl, wt⟩, -⟩ := h.records n r hr
  have ne : l ≠ r.list := fun e => by rw [e, rn, hr] at un; cases un
  have alive {i} : ¬ (B.listed j l).Dead l i := fun ⟨_, e, _⟩ => by rw [show (B.listed j l).records = B.records from rfl, un] at e; cases e
  obtain ⟨k, kc, ks, x, z⟩ := common (v := w) (v' := l.base) ok hC hf (wl ▸ va) t.valid wa ha
  have x' : w ∈ (B.listed j l).called k := (listed_called ..).2 (.inr x)
  have xb : r.list.base ∈ (B.listed j l).called k := wl ▸ (h'.called k w x').2.2.2.1
  refine ⟨(h'.pair k kc l r.list i' i y z xb ne a' a).resolve_left alive, fun κ e => ?_⟩
  subst e
  have none (v) (e : v ∈ (B.listed j l).called k) (vl : v.list = r.list) : v.total ≤ i :=
    not_lt.1 fun lt => alive (h'.after k kc v e l i i' κ z (vl ▸ ne) lt (vl ▸ a) a')
  refine ⟨wt ▸ none w x' wl, k, kc, wl ▸ ks, xb, by_contra fun e => ?_, none⟩
  obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨oc, oi, -, -, -, om⟩ := h'.opened k _ o e
  have ol : o.view.list = r.list := h'.once k _ oc _ xb oi
  obtain ⟨x, hx, rfl⟩ := a.kit
  have m := (om i x (ol ▸ hx)).2
  have nc : l.coin ≠ r.list.coin := fun e => ne (h'.once k _ z _ xb e)
  have := (h'.held k kc l i' _ z a').resolve_right alive
  simp only [Bound, In, m] at this
  grind
theorem Sound.completed (κ : Toss) (S) : Sound C C' { (B.listed j l).note l.coin { list := l, toss := κ } with signed := S } := by
  have un := h.untossed ok hC hf t ha
  have h' := h.toLocal.list t
  have rc (m) : Book.records { (B.listed j l).note l.coin { list := l, toss := κ } with signed := S } m =
      if m = l.coin then some { list := l, toss := κ } else B.records m := note_records ..
  refine ⟨h'.note rfl rfl rfl rfl rfl fun l' i ⟨r, e, x⟩ => ⟨r, ?_, x⟩, fun m r e => ?_, fun l' v e => ?_⟩
  · rw [rc, if_neg]; exact e
    intro z; rw [z, show (B.listed j l).records = B.records from rfl, un] at e; cases e
  · rw [rc] at e
    split_ifs at e with z
    · obtain rfl := Option.some.inj e
      refine ⟨z.symm, t.valid, ha, ⟨_, ha, rfl, rfl⟩, fun v x y => ?_, le_rfl, le_rfl, nofun⟩
      rcases (listed_called ..).1 (x j (mem_sdiff.2 ⟨y ▸ t.signs, (h.honest j (.coin l.coin) (by simp [t.coin])).1⟩)) with ⟨-, rfl⟩ | u
      exacts [le_rfl, (h.toLocal.fresh t u (congrArg _ y)).elim]
    · obtain ⟨a, b, c, ⟨w, d, g⟩, k, u⟩ := h.records m r e
      refine ⟨a, b, Agreed.send (B := B.setMarks j _) (n := l.coin) c, ⟨w, Agreed.send (B := B.setMarks j _) (n := l.coin) d, g⟩, fun v x y =>
        k v ((agreed_send (B := B.setMarks j _) (n := l.coin) fun s => z ?_).1 x) y, u⟩
      rw [← a, ← y, s]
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
  obtain ⟨rn', va', c', -, -, -, -, pk⟩ := h.records m r' hr'
  by_cases e : r'.list = r.list
  · obtain rfl : r' = r := Option.some.inj (by rw [← hr', ← hr, ← rn, ← rn', e])
    exact ((Listing.at_attempt hx).unique va.2.2.2.2 a).le
  · obtain ⟨k, kc, -, y, z⟩ := common (v := r'.list.base) (v' := r.list.base) ok hC hf va' va c' c
    rcases h.pair k kc _ _ _ _ _ y z e a (Listing.at_attempt hx) with d | d
    · obtain ⟨s, lt, d⟩ := d.passed (rn' ▸ hr'); rw [pk s d]; omega
    · obtain ⟨s, -, d⟩ := d.passed (rn ▸ hr); rw [hp] at d; cases d

section
variable {j n o toss reply more chals} (ho : B.lists j n = some o) (hm : o.chals.length + more ≤ o.view.list.positions.length)
  (hc : chals.length = more) {r} (hr : B.records n = some r) (ha : (B.stepped j n o toss reply more chals).Agreed C (next o toss reply more))
include ho hm hc hr ha
omit ok hC hf in
/-- The record of a step that completes is that of its list, and holds a number for each position that was masked before. -/
theorem Sound.aligned : r.list = o.view.list ∧ r.masks.length = o.chals.length := by
  have h' := h.toLocal.step (toss := toss) (reply := reply) ho hm hc
  obtain ⟨oc, oi, ol, ot, om, -⟩ := h.opened j n o ho
  obtain ⟨os, oh, ov, -⟩ := h.called j _ oc
  have old {v k} (e : v ∈ (B.stepped j n o toss reply more chals).called k) (hv : v.steps.length ≤ o.view.steps.length) : v ∈ B.called k :=
    ((stepped_called ..).1 e).resolve_left fun a => by rw [a.2] at hv; simp at hv
  have ag : B.Agreed C o.view := fun k e => by
    have := old (h'.before k _ (ha k e) _ _ rfl) le_rfl
    convert this using 1
    by_cases z : o.view.steps = []
    · rw [if_pos z, ← ot z]
    · simp only [next, if_neg z]
  obtain ⟨r', e, rl⟩ := h.complete o.view.list ov fun k e => (h.called k _ (ag k e)).2.2.2.1
  obtain rfl : r' = r := Option.some.inj (by rw [← e, oi, hr])
  obtain ⟨-, -, -, ⟨w, wa, wl, wt⟩, mx, -⟩ := h.records n r' hr
  refine ⟨rl, le_antisymm ?_ (ol ▸ mx _ ag rl.symm)⟩
  rw [← wt, ol]
  exact om w (wa j (mem_sdiff.2 ⟨by rw [wl, rl]; exact os, oh⟩)) (by rw [wl, rl, oi])
/-- A kit that a complete step masks was not masked before, and its list was left by no signer. -/
theorem Sound.unmasked {i κ} (lo : o.chals.length ≤ i) (hi : i < o.chals.length + more) (a : o.view.list.At i (.kit κ)) :
    (∀ m r' i', B.records m = some r' → r'.list.At i' (.kit κ) → r'.masks.length ≤ i') ∧ ¬ Left C' B o.view.list i := by
  have h' := h.toLocal.step (toss := toss) (reply := reply) ho hm hc
  obtain ⟨rl, rm⟩ := h.aligned ho hm hc hr ha
  obtain ⟨oc, oi, ol, -⟩ := h.opened j n o ho
  obtain ⟨-, -, ov, -⟩ := h.called j _ oc
  have tot : i < (next o toss reply more).total := by rw [total_next, ← ol]; exact hi
  refine ⟨fun m r' i' e a' => not_lt.1 fun lt => ?_, fun ⟨k, kc, ks, _, kl, kt⟩ => ?_⟩
  · obtain ⟨rn, va, -, ⟨w, wa, wl, wt⟩, -⟩ := h.records m r' e
    obtain ⟨k, -, -, x, y⟩ := common (v := w) (v' := next o toss reply more) ok hC hf (wl ▸ va) ov wa ha
    have z : w.list = o.view.list := h'.single k w ((stepped_called ..).2 (.inr x)) (next o toss reply more) y i' (wt ▸ lt) i tot κ (wl ▸ a') a
    obtain rfl : r' = r := Option.some.inj (by rw [← e, ← hr, ← rn, ← wl, z, oi])
    have := a.unique ov.2.2.2.2 (rl ▸ a')
    omega
  · rcases (stepped_called ..).1 (ha k (mem_sdiff.2 ⟨ks, fun e => kc (hC e)⟩)) with ⟨rfl, -⟩ | e
    · rw [oi, ho] at kl; cases kl
    · exact absurd (kt _ e rfl) (not_le.2 tot)
omit ok hC hf in
theorem Sound.masks {M : List (Chal × Fp)} (hM : M.length = more) (T : Prop) [Decidable T] : Sound C C' ((B.stepped j n o toss reply more chals).note n
    { r with masks := r.masks ++ M, true := T, ready := if T then o.chals.length else r.ready }) := by
  have h' := h.toLocal.step (toss := toss) (reply := reply) ho hm hc
  obtain ⟨rl, rm⟩ := h.aligned ho hm hc hr ha
  obtain ⟨oc, oi, ol, -, om, -⟩ := h.opened j n o ho
  obtain ⟨os, oh, -⟩ := h.called j _ oc
  obtain ⟨a, b, c, -, -, g, k, u⟩ := h.records n r hr
  refine ⟨h'.note rfl rfl rfl rfl rfl fun l i ⟨r', e, x⟩ => ?_, fun m r' e => ?_, fun l v e => ?_⟩
  · by_cases z : l.coin = n
    · obtain rfl : r' = r := Option.some.inj (by rw [← e, z]; exact hr)
      exact ⟨_, (note_records ..).trans (if_pos z), x⟩
    · exact ⟨r', by rw [note_records, if_neg z]; exact e, x⟩
  · rw [note_records] at e
    by_cases z : m = n
    · rw [if_pos z] at e
      obtain rfl := Option.some.inj e
      refine ⟨z ▸ a, b, Agreed.send (B := B.setMarks j _) (n := n) c, ⟨_, ha, rl.symm, by simp [total_next, rm, ol, hM]⟩, fun v x y => ?_,
        by show r.asked ≤ ite _ _ _; split_ifs <;> omega, by show ite _ _ _ ≤ (r.masks ++ M).length; rw [List.length_append]; split_ifs <;> omega, u⟩
      rcases (stepped_called ..).1 (x j (mem_sdiff.2 ⟨by rw [y]; exact rl ▸ os, oh⟩)) with ⟨-, rfl⟩ | s
      · simp [total_next, rm, ol, hM]
      · exact (om v s (by rw [y]; exact a)).trans (by simp [rm, ol])
    · rw [if_neg z] at e
      obtain ⟨a, b, c, ⟨w, d, g⟩, k, u⟩ := h.records m r' e
      refine ⟨a, b, Agreed.send (B := B.setMarks j _) (n := n) c, ⟨w, Agreed.send (B := B.setMarks j _) (n := n) d, g⟩, fun v x y =>
        k v ((agreed_send (B := B.setMarks j _) (n := n) fun s => z ?_).1 x) y, u⟩
      rw [← a, ← y, s]; exact oi
  · obtain ⟨r', x, y⟩ := h.complete l v ((agreed_send (B := B.setMarks j _) (n := n) fun s => by simpa using congrArg View.steps s).1 e)
    by_cases z : l.coin = n
    · obtain rfl : r' = r := Option.some.inj (by rw [← x, z]; exact hr)
      exact ⟨_, (note_records ..).trans (if_pos z), y⟩
    · exact ⟨r', by rw [note_records, if_neg z]; exact x, y⟩
end
end

theorem Sound.step (h : B.Sound C C') {j n o toss reply more chals} (ho : B.lists j n = some o)
    (hm : o.chals.length + more ≤ o.view.list.positions.length) (hc : chals.length = more)
    (hn : ¬ (B.stepped j n o toss reply more chals).Agreed C (next o toss reply more) ∨ B.records n = none) :
    (B.stepped j n o toss reply more chals).Sound C C' :=
  ⟨h.toLocal.step ho hm hc, h.toRecorded.send (hn.imp id fun e => ⟨by simp, fun m r x y => by
    rw [← (h.opened j n o ho).2.1, ← show r.list = o.view.list from y, (h.records m r x).1, x] at e; cases e⟩)⟩
theorem Sound.ask (h : B.Sound C C') {n r} (hr : B.records n = some r) (lt : r.asked < r.ready) (hp : r.passed = none) {β} (z : Option β) :
    Sound C C' (B.note n { r with asked := r.asked + 1, passed := z.map fun _ => r.asked }) := by
  refine ⟨h.toLocal.note rfl rfl rfl rfl rfl fun l i ⟨r', e, x⟩ => ⟨r', ?_, x⟩, fun m r' e => ?_, fun l v e => ?_⟩
  · rw [note_records, if_neg]; exact e
    rintro rfl
    obtain rfl : r' = r := Option.some.inj (e.symm.trans hr)
    obtain ⟨-, k, -, x⟩ := x
    rw [hp] at x; cases x
  · rw [note_records] at e
    split_ifs at e with y
    · obtain rfl := Option.some.inj e
      obtain ⟨a, b, c, d, g, -, k, -⟩ := h.records n r hr
      exact ⟨y ▸ a, b, c, d, g, lt, k, fun k e => by cases z <;> simp_all⟩
    · exact h.records m r' e
  · obtain ⟨r', x, y⟩ := h.complete l v e
    by_cases z : l.coin = n
    · obtain rfl : r' = r := Option.some.inj (by rw [← x, z]; exact hr)
      exact ⟨_, (note_records ..).trans (if_pos z), y⟩
    · exact ⟨r', by rw [note_records, if_neg z]; exact x, y⟩
theorem Sound.first (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) : Sound C C' ({} : Book p) := by
  refine ⟨by constructor <;> simp, by simp, fun l v e => ?_⟩
  obtain ⟨k, -, -, x, -⟩ := common (v := l.base) (v' := l.base) ok hC hf v v e e
  exact x.elim
end Book

end MoulinTables
