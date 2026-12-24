import MoulinTables.Witness.Two.Wire.Run.Picks

/-! # What the clerk holds while lists are served -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical Book
open MoulinCores (Chal)
open Honest (Guide)
variable {p : Profile} {R : Rings p} (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (G : Guide p) (V : Vault p) (C C' : Finset p.Party)

/-- The view `v` has released position `i` of the record on the true coin. -/
structure Good (B : Book p) (r : Record p) (i : ℕ) (v : View p) : Prop where
  (list : v.list = r.list) (released : Released v i) (agreed : B.Agreed C v) (toss : v.toss = r.toss)
  ready : r.ready[i]? = some (chalOf H key G v i)
  inside : i < r.list.positions.length
/-- The record of a list. -/
structure Noted (B : Book p) (T : Tally R) (n : Name) (r : Record p) : Prop where
  toss : r.toss = V.coins n
  committed : ∀ x ∈ r.list.positions, x.attempt ∈ B.committed
  good : ∀ i < r.ready.length, Good H key G C B r i (T.views n i)
  gate : r.ready ≠ [] → ∀ j ∈ r.list.signers, T.gate n j = gateOf g C' n j
  keys : ∀ k < r.asked, ∀ a, At r.list a k → ∀ j, T.keys a j = keyOf g C C' a j (decide (r.passed ∧ r.asked = k + 1))
structure Told (B : Book p) (T : Tally R) : Prop where
  sound : B.Sound C C'
  views : Views C B
  stored : Stored g key C C' V B T
  pos : ∀ j n o, B.lists j n = some o → o.view.steps ≠ [] → 0 < o.sent
  shape : ∀ j, ∀ v ∈ B.called j, T.msg (labelOf v) j = sentAt g C C' (jobOf R H key G V v) j (labelOf v)
  records : ∀ n r, B.records n = some r → Noted H g key G V C C' B T n r

variable {H g key G V C C'} {ε : ℝ} {B B' : Book p} {T T' : Tally R}
theorem Told.heard (h : Told H g key G V C C' B T) {v : View p} (a : B.Agreed C v) {j} (hj : j ∈ v.list.signers \ C) : Heard H g key G V C C' T v :=
  ⟨(h.sound.joined j _ (h.views.called j v (a j hj)).2.1).2.size, fun l hl => h.shape l v (a l hl)⟩
theorem Good.grow {r r' : Record p} {i v} (h : Good H key G C B r i v) (a : ∀ v, B.Agreed C v → B'.Agreed C v) (l : r'.list = r.list)
    (t : r'.toss = r.toss) (m : r'.ready[i]? = r.ready[i]?) : Good H key G C B' r' i v :=
  ⟨h.list.trans l.symm, h.released, a _ h.agreed, h.toss.trans t.symm, m.trans h.ready, l ▸ h.inside⟩
/-- A record stays. -/
theorem Noted.keep {n r} (y : Noted H g key G V C C' B T n r) (a : ∀ v, B.Agreed C v → B'.Agreed C v) (c : B'.committed = B.committed)
    (l : T'.views n = T.views n) (s : T'.gate n = T.gate n) (k : ∀ i < r.asked, ∀ a, At r.list a i → T'.keys a = T.keys a) :
    Noted H g key G V C C' B' T' n r :=
  ⟨y.toss, c ▸ y.committed, fun i hi => l ▸ (y.good i hi).grow a rfl rfl rfl, s ▸ y.gate, fun i hi b x => k i hi b x ▸ y.keys i hi b x⟩
/-- A change that keeps the calls, the records and all that the clerk has summed. -/
theorem Told.same (h : Told H g key G V C C' B T) (s : B'.Sound C C') (w : Views C B') (c : B'.called = B.called) (r : B'.records = B.records)
    (k : B'.committed = B.committed) (l : ∀ j n o, B'.lists j n = some o → B.lists j n = some o) (e : T' = { T with book := T'.book }) :
    Told H g key G V C C' B' T' := by
  rw [e]
  exact ⟨s, w, fun a ha => h.stored a (k ▸ ha), fun j n o x => h.pos j n o (l j n o x), c ▸ h.shape,
    fun n x hx => (h.records n x (r ▸ hx)).keep (fun v a => by simpa only [Agreed, c] using a) k rfl rfl fun _ _ _ _ => rfl⟩
/-- A party sends on a view `o.view`. -/
theorem Told.send (h : Told H g key G V C C' B T) {j n o} (s : B'.Sound C C') (w : Views C B') (c : B'.called = (B.send j n o).called)
    (l : B'.lists = (B.send j n o).lists) (k : B'.committed = B.committed) (hp : o.view.steps ≠ [] → 0 < o.sent)
    (m : T'.msg = update T.msg (labelOf o.view) (update (T.msg (labelOf o.view)) j (sentAt g C C' (jobOf R H key G V o.view) j (labelOf o.view))))
    (rec : ∀ n r, B'.records n = some r → Noted H g key G V C C' B' T' n r) : Told H g key G V C C' B' T' := by
  refine ⟨s, w, fun a ha i hi => ?_, fun i x y e => ?_, fun i v e => ?_, rec⟩
  · have : Label.commit a ≠ labelOf o.view := by unfold labelOf; split_ifs <;> nofun
    rw [m, update_of_ne this]; exact h.stored a (k ▸ ha) i hi
  · rw [l, send_lists] at e
    split_ifs at e
    exacts [Option.some.inj e ▸ hp, h.pos i x y e]
  · have e₀ := e
    rw [c, send_called] at e
    rcases e with e | ⟨rfl, rfl⟩; swap; · simp [m]
    rw [m]
    by_cases x : labelOf v = labelOf o.view
    · by_cases y : i = j
      · subst y
        obtain rfl : v = o.view := by
          have n₁ := (w.called i v e₀).2.2
          have n₂ := (w.called i o.view (by rw [c, send_called]; exact .inr ⟨rfl, rfl⟩)).2.2
          unfold labelOf at x; split_ifs at x with a b b
          exacts [by rw [n₁ a, n₂ b, Label.list.inj x], Label.step.inj x]
        simp
      · refine Eq.trans ?_ (h.shape i v e)
        generalize labelOf v = L at x ⊢
        subst x; simp [update_of_ne y]
    · rw [update_of_ne x]; exact h.shape i v e

section List
variable {j : p.Party} {l : Listing p} (h : Told H g key G V C C' B T) (f : Formed l) (hj : j ∈ l.signers) (hc : B.mark j (.coin l.coin) = some .free)
  (ha : ∀ x ∈ l.positions, B.mark j (.attempt x.attempt) = some .free)
  (e : T' = { T.add j (some ⟨.list l, sentAt g C C' (jobOf R H key G V { list := l }) j (.list l)⟩) with book := T'.book })
include h f hj hc ha e
theorem Told.list (hn : ¬ (B.listing j l).Agreed C { list := l }) : Told H g key G V C C' (B.listing j l) T' :=
  h.send (o := { view := { list := l } }) (h.sound.join f hc ha) (h.views.listed h.sound hj hc ha rfl rfl rfl rfl (.inl ⟨hn, rfl⟩)) rfl rfl rfl
    (fun x => (x rfl).elim) (by rw [e]; rfl) fun n r hr => (h.records n r hr).keep (fun _ a => Agreed.send (B := B.setMarks j _) a) rfl
      (by rw [e]; rfl) (by rw [e]; rfl) fun _ _ _ _ => by rw [e]; rfl
theorem Told.complete (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (all : (B.listing j l).Agreed C { list := l }) :
    Told H g key G V C C' { (B.listing j l).note l.coin { list := l, toss := V.coins l.coin } with signed := l.msg :: (B.listing j l).signed } T' := by
  have no := h.sound.no_record ok hC hf f hj hc all
  refine h.send (o := { view := { list := l } }) (((h.sound.join f hc ha).complete ok hC hf f no all _).same _ rfl rfl rfl rfl rfl le_rfl)
    (h.views.listed h.sound hj hc ha rfl rfl rfl rfl (.inr ⟨all, no, _, rfl⟩)) rfl rfl rfl (fun x => (x rfl).elim) (by rw [e]; rfl) fun n r hr => ?_
  change ((B.listing j l).note _ _).records n = _ at hr
  rw [note_records] at hr
  split_ifs at hr with x
  · obtain rfl := Option.some.inj hr
    exact ⟨x ▸ rfl, fun y hy => h.sound.free j _ (ha y hy), fun _ hi => absurd hi (Nat.not_lt_zero _), fun z => (z rfl).elim,
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  · exact (h.records n r hr).keep (fun _ a => Agreed.send (B := B.setMarks j _) (n := l.coin) a) rfl (by rw [e]; rfl) (by rw [e]; rfl)
      fun _ _ _ _ => by rw [e]; rfl
end List

/-- An answer is asked for. -/
theorem Told.ask (h : Told H g key G V C C' B T) {n r a} (hr : B.records n = some r) (hp : ¬ r.passed) (x : At r.list a r.asked) (b : Bool)
    {keys : p.Party → Bunch R} (hs : ∀ j, keys j = keyOf g C C' a j b) (e : T' = { T with book := T'.book, keys := update T.keys a keys }) :
    Told H g key G V C C' { B.note n { r with asked := r.asked + 1, passed := b } with passed := if b then insert a B.passed else B.passed } T' := by
  have new := h.sound.unasked hr hp x
  rw [e]
  refine ⟨h.sound.note hr _ rfl rfl rfl rfl rfl rfl (h.sound.records n r hr).2.2.2 (absurd · hp) (fun a y => ?_) fun a y => ?_,
    h.views.change _ rfl (fun _ _ _ => id) h.views.made fun l => ?_, h.stored, h.pos, h.shape, fun m y hy => ?_⟩
  · show a ∈ ite _ _ _; split_ifs; exacts [.inr y, y]
  · change a ∈ ite _ _ _ at y; split_ifs at y with v
    exacts [y.elim (fun y => .inr ⟨v, _, rfl, y ▸ x⟩) .inl, .inl y]
  · refine (congrArg _ (Book.note_records ..)).trans ?_
    split_ifs with y; exacts [by simp [y, hr], rfl]
  · change (B.note _ _).records m = _ at hy
    rw [note_records] at hy
    split_ifs at hy with u
    · obtain rfl := Option.some.inj hy
      subst u
      have y := h.records m r hr
      refine ⟨y.toss, y.committed, fun i hi => (y.good i hi).grow (fun _ a => a) rfl rfl rfl, y.gate, fun k hk c z j => ?_⟩
      by_cases w : k = r.asked
      · subst w
        obtain rfl : c = a := by obtain ⟨_, a₁, rfl⟩ := x; obtain ⟨_, a₂, rfl⟩ := z; rw [Option.some.inj (a₁.symm.trans a₂)]
        simp [hs]
      · have lt : k < r.asked := by simp only at hk; omega
        have ne : c ≠ a := fun u => new ⟨m, r, k, hr, lt, u ▸ z⟩
        simp only [update_of_ne ne, y.keys k lt c z j, hp, false_and]
        congr 1; simp [Ne.symm w]
    · exact (h.records m y hy).keep (fun _ a => a) rfl rfl rfl fun i hi c z => update_of_ne (fun u : c = a => new ⟨m, y, i, hy, hi, u ▸ z⟩) ..

section Step
variable {j : p.Party} {n : Name} {o : Open p} {toss : Toss} {more : ℕ} (h : Told H g key G V C C' B T) (ho : B.lists j n = some o) (hm : 0 < more)
/-- The message of a later request. -/
abbrev stepMsg (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (G : Guide p) (V : Vault p) (C C' : Finset p.Party) (j : p.Party) (v : View p) :
    Message R := ⟨.step v, sentAt g C C' (jobOf R H key G V v) j (.step v)⟩
theorem label_next : labelOf (next o toss more) = .step (next o toss more) := if_neg (by simp [next])
include h ho hm
theorem Told.stepping (s : B'.Sound C C') (w : Views C B') (c : B'.called = (B.send j n ⟨next o toss more, o.sent + more⟩).called)
    (l : B'.lists = (B.send j n ⟨next o toss more, o.sent + more⟩).lists) (k : B'.committed = B.committed)
    (m : T'.msg = (T.add j (some (stepMsg H g key G V C C' j (next o toss more)))).msg)
    (rec : ∀ n r, B'.records n = some r → Noted H g key G V C C' B' T' n r) : Told H g key G V C C' B' T' :=
  h.send s w c l k (fun _ => by simp only; omega) (by rw [m, label_next]; rfl) rec
theorem Told.step (hn : ∀ r, B.records n = some r →
      ¬ ((B.send j n ⟨next o toss more, o.sent + more⟩).Agreed C (next o toss more) ∧ (next o toss more).toss = r.toss))
    (e : T' = { T.add j (some (stepMsg H g key G V C C' j (next o toss more))) with book := T'.book }) :
    Told H g key G V C C' (B.send j n ⟨next o toss more, o.sent + more⟩) T' :=
  h.stepping ho hm (h.sound.step ho rfl (by simp [next])) (h.views.step h.sound ho toss more rfl rfl rfl rfl (.inl ⟨hn, rfl⟩)) rfl rfl rfl
    (by rw [e]) fun m r hr => (h.records m r hr).keep (fun _ a => a.send) rfl (by rw [e]; rfl) (by rw [e]; rfl) fun _ _ _ _ => by rw [e]; rfl
/-- The step is complete, on the true coin. -/
theorem Told.agreed (hq : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) (hl : o.sent + more ≤ o.view.list.positions.length) {r}
    (hr : B.records n = some r) (ha : (B.send j n ⟨next o toss more, o.sent + more⟩).Agreed C (next o toss more)) (ht : (next o toss more).toss = r.toss)
    (hp : ∀ i ∈ List.range' o.sent more, pickOf H key G o.view.list (next o toss more).toss i ≠ none) {T₁ : Tally R}
    (e₁ : T₁ = { T.add j (some (stepMsg H g key G V C C' j (next o toss more))) with book := T₁.book })
    (e : T' = { T₁ with
      gate := if (next o toss more).steps.length = 1 then update T₁.gate n (T₁.sum C (.step (next o toss more)) o.view.list.signers).1 else T₁.gate
      views := update T₁.views n fun i => if Released (next o toss more) i then next o toss more else T₁.views n i }) :
    Told H g key G V C C' ((B.send j n ⟨next o toss more, o.sent + more⟩).note n
      { r with ready := r.ready ++ (List.range' o.sent more).map (chalOf H key G (next o toss more)) }) T' := by
  obtain ⟨rl, rs⟩ := h.views.aligned h.sound ho toss more hr ha ht
  obtain ⟨oc, os, -⟩ := h.views.opened j n o ho
  obtain ⟨oi, oj⟩ := h.sound.lists j n o ho
  have y := h.records n r hr
  have s := (h.sound.step (o' := ⟨next o toss more, o.sent + more⟩) ho rfl (by simp [next])).note (r' := { r with
      ready := r.ready ++ (List.range' o.sent more).map (chalOf H key G (next o toss more)) }) hr
    ((B.send j n ⟨next o toss more, o.sent + more⟩).note n _) rfl rfl rfl rfl rfl rfl (fun c x => (List.mem_append.1 x).elim
      ((h.sound.records n r hr).2.2.2 c) fun x => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 x; exact fit_chalOf (hp i hi))
    (fun x => ⟨x, rfl⟩) le_rfl fun _ => .inl
  have hj : j ∈ (next o toss more).list.signers \ C :=
    mem_sdiff.2 ⟨(h.views.called j _ oc).1, h.sound.honest j _ ((h.sound.joined j _ oj).1 ▸ Option.some_ne_none _)⟩
  have hd : Heard H g key G V C C' T₁ (next o toss more) := ⟨(h.sound.joined j _ oj).2.size, fun k hk => by
    rw [e₁, label_next]
    by_cases u : k = j
    · simp [u, Tally.add]
    · have := h.shape k _ (((send_called ..).1 (ha k hk)).resolve_right fun x => u x.1)
      rw [label_next] at this
      simp [Tally.add, update_of_ne u, this]⟩
  have rel (i) : Released (next o toss more) i ↔ o.sent ≤ i ∧ i < o.sent + more := by simp [Released, sent, next, os]
  refine h.stepping ho hm s (h.views.step h.sound ho toss more rfl rfl rfl rfl (.inr ⟨r, _, hr, ha, ht, by simp, rfl⟩)) rfl rfl rfl
    (by rw [e, e₁]) fun m x hx => ?_
  rw [note_records] at hx
  split_ifs at hx with u
  · obtain rfl := Option.some.inj hx
    subst u
    refine ⟨y.toss, y.committed, fun i hi => ?_, fun _ k hk => ?_, by rw [e, e₁]; exact y.keys⟩
    · simp only [List.length_append, List.length_map, List.length_range', rs] at hi
      simp only [e, update_self, rel]
      split_ifs with z
      · refine ⟨rl.symm, (rel i).2 z, ha, ht, ?_, rl ▸ z.2.trans_le hl⟩
        simp only
        rw [List.getElem?_append_right (rs ▸ z.1), rs, List.getElem?_map, List.getElem?_range' (by omega)]
        simp [Nat.add_sub_cancel' z.1]
      · have lt : i < r.ready.length := by omega
        rw [e₁]
        exact (y.good i lt).grow (fun _ a => a.send (n := m)) rfl rfl (List.getElem?_append_left lt)
    · simp only [e]
      split_ifs with z
      · rw [update_self, ← oi]
        exact sum_gate hq hR hC hf hd (by simp [next]) (ht.trans (y.toss.trans (oi ▸ rfl))) z (rl ▸ hk)
      · have := h.pos j _ o ho fun w => z (by simp [next, w])
        rw [e₁]
        exact y.gate (fun w => by simp [w] at rs; omega) k hk
  · refine (h.records m x hx).keep (fun _ a => a.send (n := n)) rfl (by rw [e, e₁]; exact update_of_ne u ..) ?_ fun _ _ _ _ => by rw [e, e₁]; rfl
    rw [e, e₁]; dsimp only; split_ifs
    exacts [update_of_ne u .., rfl]
end Step

end MoulinTables.Two.Wire.Witness
