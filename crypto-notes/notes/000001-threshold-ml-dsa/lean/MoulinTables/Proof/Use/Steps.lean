import MoulinTables.Proof.Use.Sound

/-! # List, the later steps and the records keep the invariant -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} {C C' : Finset p.Party} {B B' : Book p}
namespace Book

theorem send_called (j n o l v) : v ∈ (B.send j n o).called l ↔ (l = j ∧ v = o.view) ∨ v ∈ B.called l := by
  by_cases e : l = j <;> simp [send, e]
theorem send_lists (j n o l m) : (B.send j n o).lists l m = if l = j ∧ m = n then some o else B.lists l m := by
  by_cases e : l = j <;> simp [send, e, update_apply]
theorem note_records (n r m) : (B.note n r).records m = if m = n then some r else B.records m := by simp [note, update_apply]

/-- The book after party `j` has sent List. -/
def listed (B : Book p) (j : p.Party) (l : Listing p) : Book p :=
  (B.setMarks j fun y => if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else B.mark j y).send
    j l.coin { view := { list := l } }
/-- The tests of List. -/
structure Lists (B : Book p) (j : p.Party) (l : Listing p) : Prop where
  (valid : l.Valid) (signs : j ∈ l.signers) (coin : B.mark j (.coin l.coin) = some .free) (items : ∀ y ∈ l.items, B.mark j y = some .free)
theorem listed_mark (j l k y) : (B.listed j l).mark k y =
    if k = j then (if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else B.mark j y) else B.mark k y :=
  setMarks_mark ..
theorem listed_called (j l k v) : v ∈ (B.listed j l).called k ↔ (k = j ∧ v = l.base) ∨ v ∈ B.called k := send_called ..
theorem Local.fresh (h : B.Local C C') {j l} (t : B.Lists j l) {v} (e : v ∈ B.called j) : v.list.coin ≠ l.coin := fun a => by
  have := (h.called j v e).2.2.2.2.1
  rw [a, t.coin] at this; cases this

theorem Local.list (h : B.Local C C') {j l} (t : B.Lists j l) : (B.listed j l).Local C C' := by
  have fresh := @h.fresh _ _ _ _ j l t
  have jc := (h.honest j (.coin l.coin) (by simp [t.coin])).1
  have keep (k y m) (e : B.mark k y = some m) (hm : m ≠ .free) : (B.listed j l).mark k y = some m := by
    have := t.coin; have := t.items y; rw [listed_mark]; grind
  have dead (l' i) : (B.listed j l).Dead l' i ↔ B.Dead l' i := Iff.rfl
  have was (l' : Listing p) (i y) (hj : j ∉ C') (e : l'.base ∈ B.called j) (a : l'.At i y) (b : y ∈ l.items) : B.Dead l' i :=
    (h.held j hj l' i y e a).resolve_left (by simp [Bound, In, t.items y b])
  have mine (i y) (a : l.At i y) : (B.listed j l).mark j y = some (.listed l.coin) := by
    rw [listed_mark, if_pos rfl, if_neg (fun e => Listing.At.not_coin (e ▸ a)), if_pos (Listing.mem_items.2 ⟨i, a⟩)]
  refine ⟨fun k y e => ?_, fun k a e => h.free k a ?_, fun k v e => ?_, fun k v e v' e' a => ?_, fun k v e s x a => ?_, fun k n o e => ?_,
    fun k hk l' i y e a => ?_, fun k v e i hi κ a => ?_, fun k hk l₁ l₂ i i' y e e' ne a a' => ?_, fun k hk v e l' i i' κ e' ne hi a a' => ?_,
    fun k v e v' e' i hi i' hi' κ a a' => ?_⟩
  · refine h.honest k y fun x => e ?_
    have := t.coin; have := t.items y; rw [listed_mark]; grind
  · rw [listed_mark] at e; grind
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
    · exact ⟨t.signs, jc, t.valid, (listed_called ..).2 (.inl ⟨rfl, rfl⟩), by rw [listed_mark]; simp, Nat.zero_le _, fun x hx =>
        h.free k _ (t.items _ (by obtain ⟨i, a⟩ := List.mem_iff_getElem?.1 hx; exact Listing.mem_items.2 ⟨i, Listing.at_attempt a⟩))⟩
    · obtain ⟨a, b, c, d, g, m⟩ := h.called k v e
      exact ⟨a, b, c, (listed_called ..).2 (.inr d), keep _ _ _ g (by simp), m⟩
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e <;> rcases (listed_called ..).1 e' with ⟨x, rfl⟩ | e'
    exacts [rfl, (fresh e' a.symm).elim, (fresh (x ▸ e) a).elim, h.once k v e v' e' a]
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
    · simp at a
    · exact (listed_called ..).2 (.inr (h.before k v e s x a))
  · rw [listed, send_lists] at e
    split_ifs at e with a
    · obtain ⟨rfl, rfl⟩ := a
      obtain rfl := Option.some.inj e
      refine ⟨(listed_called ..).2 (.inl ⟨rfl, rfl⟩), rfl, rfl, fun _ => rfl, fun v e a => ?_, fun i x e => ⟨mine i _ (Listing.at_attempt e), ?_⟩⟩
      · rcases (listed_called ..).1 e with ⟨-, rfl⟩ | e
        exacts [le_rfl, (fresh e a).elim]
      · rw [mine i _ (Listing.at_kit e)]; simp [View.total]
    · obtain ⟨b, c, d, g, m, u⟩ := h.opened k n o e
      refine ⟨(listed_called ..).2 (.inr b), c, d, g, fun v e a' => ?_, fun i x e => ⟨keep _ _ _ (u i x e).1 (by simp), keep _ _ _ (u i x e).2 ?_⟩⟩
      · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
        exacts [(a ⟨rfl, a'.symm⟩).elim, m v e a']
      · split_ifs <;> simp
  · rcases (listed_called ..).1 e with ⟨rfl, z⟩ | e
    · obtain rfl : l' = l := congrArg View.list z
      exact .inl (.inl (.inl (mine i y a)))
    · rcases h.held k hk l' i y e a with ((b | b) | b) | b
      exacts [.inl (.inl (.inl (keep _ _ _ b (by simp)))), .inl (.inl (.inr (keep _ _ _ b (by simp)))), .inl (.inr (keep _ _ _ b (by simp))), .inr b]
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
    · simp [View.total] at hi
    · exact (h.masked k v e i hi κ a).imp (keep _ _ _ · (by simp)) (keep _ _ _ · (by simp))
  · rcases (listed_called ..).1 e with ⟨w, z⟩ | z <;> rcases (listed_called ..).1 e' with ⟨x, z'⟩ | z'
    · exact (ne (congrArg View.list (z.trans z'.symm))).elim
    · obtain rfl : l₁ = l := congrArg View.list z
      exact .inr (was l₂ i' y (w ▸ hk) (w ▸ z') a' (Listing.mem_items.2 ⟨i, a⟩))
    · obtain rfl : l₂ = l := congrArg View.list z'
      exact .inl (was l₁ i y (x ▸ hk) (x ▸ z) a (Listing.mem_items.2 ⟨i', a'⟩))
    · exact h.pair k hk l₁ l₂ i i' y z z' ne a a'
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | w
    · simp [View.total] at hi
    · rcases (listed_called ..).1 e' with ⟨rfl, z⟩ | e'
      · obtain rfl : l' = l := congrArg View.list z
        have := h.masked k v w i hi κ a
        simp [t.items _ (Listing.mem_items.2 ⟨i', a'⟩)] at this
      · exact h.after k hk v w l' i i' κ e' ne hi a a'
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
    · simp [View.total] at hi
    · rcases (listed_called ..).1 e' with ⟨rfl, rfl⟩ | e'
      · simp [View.total] at hi'
      · exact h.single k v e v' e' i hi i' hi' κ a a'

/-- The view of a later request. -/
abbrev next (o : Open p) (toss : Toss) (reply : List Fp) (more : ℕ) : View p :=
  ⟨o.view.list, if o.view.steps = [] then toss else o.view.toss, o.view.steps ++ [(reply, more)]⟩
/-- The positions that it masks. -/
abbrev new (o : Open p) (more : ℕ) : List Position := (o.view.list.positions.drop o.chals.length).take more
/-- The book after party `j` has answered a later request. -/
def stepped (B : Book p) (j : p.Party) (n : Name) (o : Open p) (toss : Toss) (reply : List Fp) (more : ℕ) (chals : List Chal) : Book p :=
  (B.setMarks j fun y => if ∃ x ∈ new o more, y = .kit x.kit then some (.masked n) else B.mark j y).send j n
    ⟨next o toss reply more, o.chals ++ chals, o.chals.length⟩
theorem total_next (o : Open p) (toss reply more) : (next o toss reply more).total = o.view.total + more := by simp [View.total]
theorem mem_new {o : Open p} {more x} : x ∈ new o more ↔ ∃ i, o.chals.length ≤ i ∧ i < o.chals.length + more ∧ o.view.list.positions[i]? = some x := by
  simp only [List.mem_iff_getElem?, List.getElem?_take, List.getElem?_drop]
  constructor
  · rintro ⟨i, e⟩; split_ifs at e with a; exact ⟨_, by omega, by omega, e⟩
  · rintro ⟨i, a, b, e⟩; exact ⟨i - o.chals.length, by rw [if_pos (by omega), ← e]; congr 1; omega⟩
section
variable {j n o toss reply more chals}
theorem stepped_called (k v) : v ∈ (B.stepped j n o toss reply more chals).called k ↔ (k = j ∧ v = next o toss reply more) ∨ v ∈ B.called k :=
  send_called ..
theorem stepped_mark (k y) : (B.stepped j n o toss reply more chals).mark k y =
    if k = j ∧ ∃ x ∈ new o more, y = .kit x.kit then some (.masked n) else B.mark k y := by
  show (B.setMarks j _).mark k y = _
  rw [setMarks_mark]; by_cases e : k = j <;> simp [e]

theorem Local.step (h : B.Local C C') (ho : B.lists j n = some o) (hm : o.chals.length + more ≤ o.view.list.positions.length)
    (hc : chals.length = more) : (B.stepped j n o toss reply more chals).Local C C' := by
  obtain ⟨oc, oi, ol, ot, om, ok⟩ := h.opened j n o ho
  obtain ⟨os, oh, ov, ob, op, -, oa⟩ := h.called j _ oc
  set B' := B.stepped j n o toss reply more chals
  have up {k v} (e : v ∈ B.called k) : v ∈ B'.called k := (stepped_called ..).2 (.inr e)
  have was (x) (e : x ∈ new o more) : B.mark j (.kit x.kit) = some (.listed n) := by
    obtain ⟨i, a, -, e⟩ := mem_new.1 e
    rw [(ok i x e).2, if_neg (by omega)]
  have keep (k y m) (e : B.mark k y = some m) (hm : k = j → m ≠ .listed n) : B'.mark k y = some m := by
    rw [stepped_mark]; split_ifs with a
    · obtain ⟨rfl, x, a, rfl⟩ := a
      exact (hm rfl (Option.some.inj (e.symm.trans (was x a)))).elim
    · exact e
  have base {k} {l : Listing p} (e : l.base ∈ B'.called k) : l.base ∈ B.called k :=
    ((stepped_called ..).1 e).resolve_left fun a => by simpa using congrArg View.steps a.2
  have dead (l' i) : B'.Dead l' i ↔ B.Dead l' i := Iff.rfl
  have now {i κ} (a : o.view.list.At i (.kit κ)) (lo : o.view.total ≤ i) (hi : i < o.view.total + more) :
      B.mark j (.kit κ) = some (.listed n) ∧ B'.mark j (.kit κ) = some (.masked n) := by
    obtain ⟨x, e, rfl⟩ := a.kit
    have := mem_new.2 ⟨i, ol ▸ lo, ol ▸ hi, e⟩
    exact ⟨was x this, by rw [stepped_mark, if_pos ⟨rfl, x, this, rfl⟩]⟩
  refine ⟨fun k y e => ?_, fun k a e => h.free k a ?_, fun k v e => ?_, fun k v e v' e' a => ?_, fun k v e s x a => ?_, fun k m o' e => ?_,
    fun k hk l' i y e a => ?_, fun k v e i hi κ a => ?_, fun k hk l₁ l₂ i i' y e e' => h.pair k hk l₁ l₂ i i' y (base e) (base e'),
    fun k hk v e l' i i' κ e' ne hi a a' => ?_, fun k v e v' e' i hi i' hi' κ a a' => ?_⟩
  · refine h.honest k y fun x => e ?_
    rw [stepped_mark, if_neg, x]
    rintro ⟨rfl, z, a, rfl⟩
    simp [was z a] at x
  · rw [stepped_mark] at e; simpa using e
  · rcases (stepped_called ..).1 e with ⟨rfl, rfl⟩ | e
    · exact ⟨os, oh, ov, up ob, keep _ _ _ op (by simp), by rw [total_next, ← ol]; exact hm, oa⟩
    · obtain ⟨a, b, c, d, g, m⟩ := h.called k v e
      exact ⟨a, b, c, up d, keep _ _ _ g (by simp), m⟩
  · rcases (stepped_called ..).1 e with ⟨rfl, rfl⟩ | e <;> rcases (stepped_called ..).1 e' with ⟨x, rfl⟩ | e'
    exacts [rfl, h.once _ _ oc _ e' a, h.once j v (x ▸ e) o.view oc a, h.once k v e v' e' a]
  · rcases (stepped_called ..).1 e with ⟨rfl, rfl⟩ | e
    · obtain ⟨rfl, -⟩ := List.append_inj' a rfl
      refine up (?_ : _ ∈ B.called k)
      convert oc using 1
      by_cases z : o.view.steps = []
      · rw [if_pos z, ← ot z]
      · simp only [next, if_neg z]
    · exact up (h.before k v e s x a)
  · rw [show B'.lists k m = _ from send_lists ..] at e
    split_ifs at e with a
    · obtain ⟨rfl, rfl⟩ := a
      obtain rfl := Option.some.inj e
      refine ⟨(stepped_called ..).2 (.inl ⟨rfl, rfl⟩), oi, by simp [total_next, ol, hc], by simp, fun v e a => ?_, fun i x e => ⟨?_, ?_⟩⟩
      · rcases (stepped_called ..).1 e with ⟨-, rfl⟩ | e
        exacts [le_rfl, (om v e a).trans (by simp [total_next])]
      · rw [stepped_mark, if_neg (by simp)]; exact (ok i x e).1
      · show _ = some (if i < (next o toss reply more).total then _ else _)
        rw [total_next]
        by_cases lo : i < o.view.total
        · rw [if_pos (by omega)]; exact keep _ _ _ (by rw [(ok i x e).2, if_pos lo]) (by simp)
        · by_cases hi : i < o.view.total + more
          · rw [if_pos hi]; exact (now (Listing.at_kit e) (by omega) hi).2
          · rw [if_neg hi, stepped_mark, if_neg, (ok i x e).2, if_neg lo]
            rintro ⟨-, z, a, b⟩
            obtain ⟨i', -, c, d⟩ := mem_new.1 a
            have := (Listing.at_kit e).unique ov.2.2.2.2 (b ▸ Listing.at_kit d)
            omega
    · obtain ⟨b, c, d, g, t, u⟩ := h.opened k m o' e
      have ne : k = j → m ≠ n := fun x y => a ⟨x, y⟩
      refine ⟨up b, c, d, g, fun v e a' => ?_, fun i x e => ⟨keep _ _ _ (u i x e).1 (by simpa using ne), keep _ _ _ (u i x e).2 ?_⟩⟩
      · rcases (stepped_called ..).1 e with ⟨rfl, rfl⟩ | e
        exacts [(ne rfl (a'.symm.trans oi)).elim, t v e a']
      · split_ifs
        · simp
        · simpa using ne
  · rcases h.held k hk l' i y (base e) a with ((b | b) | b) | b
    · refine .inl (.inl ?_)
      unfold In; rw [stepped_mark]; split_ifs with z
      · obtain ⟨rfl, x, z, rfl⟩ := z
        exact .inr (by rw [Mark.listed.inj (Option.some.inj (b.symm.trans (was x z)))])
      · exact .inl b
    exacts [.inl (.inl (.inr (keep _ _ _ b (by simp)))), .inl (.inr (keep _ _ _ b (by simp))), .inr b]
  · rcases (stepped_called ..).1 e with ⟨rfl, rfl⟩ | e
    · by_cases lo : i < o.view.total
      · exact (h.masked k _ oc i lo κ a).imp (keep _ _ _ · (by simp)) (keep _ _ _ · (by simp))
      · exact .inl (by rw [(now a (by omega) (total_next .. ▸ hi)).2, ← oi])
    · exact (h.masked k v e i hi κ a).imp (keep _ _ _ · (by simp)) (keep _ _ _ · (by simp))
  · rcases (stepped_called ..).1 e with ⟨rfl, rfl⟩ | e
    · by_cases lo : i < o.view.total
      · exact h.after k hk _ oc l' i i' κ (base e') ne lo a a'
      · refine (h.held k hk l' i' _ (base e') a').resolve_left fun b => ne (h.once k _ (base e') o.view oc ?_)
        simpa [Bound, In, (now a (by omega) (total_next .. ▸ hi)).1, ← oi, eq_comm] using b
    · exact h.after k hk v e l' i i' κ (base e') ne hi a a'
  · have one {v' i i' κ} (e' : v' ∈ B.called j) (hi : i < (next o toss reply more).total) (hi' : i' < v'.total) (a : o.view.list.At i (.kit κ))
        (a' : v'.list.At i' (.kit κ)) : o.view.list = v'.list := by
      by_cases lo : i < o.view.total
      · exact h.single j _ oc v' e' i lo i' hi' κ a a'
      · have := h.masked j v' e' i' hi' κ a'
        simp [(now a (by omega) (total_next .. ▸ hi)).1] at this
    rcases (stepped_called ..).1 e with ⟨rfl, rfl⟩ | e <;> rcases (stepped_called ..).1 e' with ⟨x, rfl⟩ | e'
    exacts [rfl, one e' hi hi' a a', (one (x ▸ e) hi' hi a' a).symm, h.single k v e v' e' i hi i' hi' κ a a']
end

/-- A record changes, and what was dead stays dead. -/
theorem Local.note (h : B.Local C C') (hm : B'.mark = B.mark) (hc : B'.called = B.called) (hl : B'.lists = B.lists) (h₁ : B'.made = B.made)
    (h₂ : B'.committed = B.committed) (hd : ∀ l i, B.Dead l i → B'.Dead l i) : B'.Local C C' := by
  refine ⟨?_, ?_, ?_, hc ▸ h.once, hc ▸ h.before, ?_, fun j hj l i y e a => ?_, ?_, fun j hj l l' i i' y e e' ne a a' => ?_,
    fun j hj v e l i i' κ e' ne hi a a' => hd _ _ (h.after j hj v (hc ▸ e) l i i' κ (hc ▸ e') ne hi a a'), hc ▸ h.single⟩
  · rw [hm, h₁]; exact h.honest
  · rw [hm, h₂]; exact h.free
  · rw [hm, hc, h₂]; exact h.called
  · rw [hm, hc, hl]; exact h.opened
  · exact (h.held j hj l i y (hc ▸ e) a).imp (by simp [Bound, In, hm]) (hd _ _)
  · rw [hm, hc]; exact h.masked
  · exact (h.pair j hj l l' i i' y (hc ▸ e) (hc ▸ e') ne a a').imp (hd _ _) (hd _ _)
end Book

end MoulinTables
