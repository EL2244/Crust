import MoulinTables.Witness.Wire.Run.Keys

/-! # What the clerk holds while lists are served -/
noncomputable section
namespace MoulinTables.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical Book
open MoulinCores (Chal)
open Honest (Guide)
variable {p : Profile} {R : Rings p} (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (G : Guide p) (V : Vault p) (C C' : Finset p.Party)

def maskOf (v : View p) (i : ℕ) : Chal × Fp := (chalOf H key G v i, numberOf H key G V v i)
/-- The view `v` has released position `i` of the record on true values. -/
structure Good (B : Book p) (T : Tally R) (r : Record p) (i : ℕ) (v : View p) : Prop where
  (list : v.list = r.list) (released : Released v i) (agreed : B.Agreed C v) (true : TrueView H key G V v) (keyed : Keyed g C' T v)
  mask : r.masks[i]? = some (maskOf H key G V v i)
/-- The record of a list, with its last complete view `u`. -/
structure Noted (B : Book p) (T : Tally R) (n : Name) (r : Record p) (u : View p) : Prop where
  toss : r.toss = V.coins n
  (agreed : B.Agreed C u) (list : u.list = r.list)
  last : ∀ w, B.Agreed C w → w.list = r.list → w.steps.length ≤ u.steps.length
  masks : r.masks = (List.range u.total).map (maskOf H key G V u)
  ready : r.ready ≤ done u
  true : r.true → TrueView H key G V u ∧ Keyed g C' T u ∧ r.ready = done u
  good : ∀ i < r.ready, ∃ v, T.released n i = some v ∧ Good H g key G V C C' B T r i v
  seeds : ∀ k < r.asked, ∀ j ∈ r.list.signers, T.seed n k j =
    if r.passed = some k then Named.accept C' {} (kitKeys g r.list k) j else (Named.seeds C' {} (kitKeys g r.list k) j).1
structure Told (B : Book p) (T : Tally R) : Prop where
  sound : B.Sound C C'
  lists : ∀ j n o, B.lists j n = some o → o.chals = chalsOf H key G o.view ∧ o.sent = done o.view ∧
    ∀ w ∈ B.called j, w.list.coin = n → w = o.view ∨ w.steps.length < o.view.steps.length
  shape : ∀ j, ∀ v ∈ B.called j, (v.steps.flatMap (·.1)).length = done v ∧ (∀ i < v.total, pickOf H key G v.list v.toss i ≠ none) ∧
    T.msg (labelOf v) j = sentAt g C C' (jobOf R H key G V v) j (labelOf v)
  records : ∀ n r, B.records n = some r → ∃ u, Noted H g key G V C C' B T n r u
  blank : ∀ v, v.steps = [] → T.guards v = []

variable {H g key G V C C'} {ε : ℝ} {B B' : Book p} {T T' : Tally R}
theorem Told.heard (h : Told H g key G V C C' B T) {v : View p} (a : B.Agreed C v) {j} (hj : j ∈ v.list.signers \ C) : Heard H g key G V C C' T v :=
  have c := h.sound.called j v (a j hj)
  ⟨c.2.2.1, c.2.2.2.2.2.1, fun l hl => (h.shape l v (a l hl)).2.2⟩
theorem Good.grow {r r' : Record p} {i v} (h : Good H g key G V C C' B T r i v) (a : ∀ v, B.Agreed C v → B'.Agreed C v) (k : Keyed g C' T' v)
    (l : r'.list = r.list) (m : r'.masks[i]? = r.masks[i]?) : Good H g key G V C C' B' T' r' i v :=
  ⟨h.list.trans l.symm, h.released, a _ h.agreed, h.true, k, m.trans h.mask⟩
/-- A change that keeps the calls, the records and all that the clerk has summed. -/
theorem Told.same (h : Told H g key G V C C' B T) (s : B'.Sound C C') (c : B'.called = B.called) (r : B'.records = B.records)
    (l : ∀ j n o, B'.lists j n = some o → B.lists j n = some o) (e : T' = { T with book := T'.book }) : Told H g key G V C C' B' T' := by
  have ag (v) : B'.Agreed C v ↔ B.Agreed C v := by simp only [Agreed, c]
  rw [e]
  refine ⟨s, fun j n o x => c ▸ h.lists j n o (l j n o x), c ▸ h.shape, fun n x hx => ?_, h.blank⟩
  obtain ⟨u, y⟩ := h.records n x (r ▸ hx)
  exact ⟨u, y.toss, (ag _).2 y.agreed, y.list, fun w a => y.last w ((ag _).1 a), y.masks, y.ready, y.true,
    fun i hi => (y.good i hi).imp fun v z => ⟨z.1, z.2.grow (fun v => (ag v).2) z.2.keyed rfl rfl⟩, y.seeds⟩
/-- A party sends on a new view `o.view`. The records stay as long as the view is not agreed. -/
theorem Told.send (h : Told H g key G V C C' B T) {j n o f} (s : B'.Sound C C') (c : B'.called = ((B.setMarks j f).send j n o).called)
    (l : B'.lists = ((B.setMarks j f).send j n o).lists) (hn : o.view.list.coin = n) (hc : o.chals = chalsOf H key G o.view) (hs : o.sent = done o.view)
    (long : ∀ w ∈ B.called j, w.list.coin = n → w.steps.length < o.view.steps.length) (len : (o.view.steps.flatMap (·.1)).length = done o.view)
    (pk : ∀ i < o.view.total, pickOf H key G o.view.list o.view.toss i ≠ none)
    (m : T'.msg = update T.msg (labelOf o.view) (update (T.msg (labelOf o.view)) j (sentAt g C C' (jobOf R H key G V o.view) j (labelOf o.view))))
    (rec : ∀ n r, B'.records n = some r → ∃ u, Noted H g key G V C C' B' T' n r u) (bl : ∀ v, v.steps = [] → T'.guards v = []) :
    Told H g key G V C C' B' T' := by
  refine ⟨s, fun k x y e => ?_, fun k v e => ?_, rec, bl⟩
  · rw [l, send_lists] at e
    simp only [c, send_called]
    split_ifs at e with a
    · obtain rfl := Option.some.inj e
      exact ⟨hc, hs, fun w hw z => hw.elim (fun b => .inl b.2) fun b => .inr (long w (a.1 ▸ b) (a.2 ▸ z))⟩
    · obtain ⟨b, d, k'⟩ := h.lists k x y e
      exact ⟨b, d, fun w hw z => hw.elim (fun b => (a ⟨b.1, by rw [← z, b.2, hn]⟩).elim) fun b => k' w b z⟩
  · rw [c, send_called] at e
    rcases e with ⟨rfl, rfl⟩ | e
    · exact ⟨len, pk, by simp [m]⟩
    · obtain ⟨a, b, d⟩ := h.shape k v e
      refine ⟨a, b, Eq.trans ?_ d⟩
      rw [m]
      by_cases x : labelOf v = labelOf o.view
      · by_cases y : k = j
        · subst y
          have : v.list = o.view.list ∧ v.steps.length = o.view.steps.length := by
            unfold labelOf at x; split_ifs at x with a b b
            exacts [⟨Label.list.inj x, by rw [a, b]⟩, by rw [Label.step.inj x]; exact ⟨rfl, rfl⟩]
          exact absurd (long v e (this.1 ▸ hn)) (by omega)
        · generalize labelOf v = L at x ⊢
          subst x; simp [update_of_ne y]
      · rw [update_of_ne x]
/-- A record stays if no view of its list becomes agreed. -/
theorem Noted.keep {n r u} (y : Noted H g key G V C C' B T n r u) (a : ∀ v, B.Agreed C v → B'.Agreed C v)
    (b : ∀ v, B'.Agreed C v → v.list = r.list → B.Agreed C v) (k : ∀ v, B.Agreed C v → v.list = r.list → Keyed g C' T v → Keyed g C' T' v)
    (l : T'.released n = T.released n) (s : T'.seed n = T.seed n) : Noted H g key G V C C' B' T' n r u :=
  ⟨y.toss, a _ y.agreed, y.list, fun w c d => y.last w (b w c d) d, y.masks, y.ready,
    fun t => ⟨(y.true t).1, k _ y.agreed y.list (y.true t).2.1, (y.true t).2.2⟩,
    fun i hi => (y.good i hi).imp fun v z => ⟨l ▸ z.1, z.2.grow a (k _ z.2.agreed z.2.list z.2.keyed) rfl rfl⟩, s ▸ y.seeds⟩

section List
variable {j : p.Party} {l : Listing p} (h : Told H g key G V C C' B T) (t : B.Lists j l)
  (e : T' = { T.add j (some ⟨.list l, sentAt g C C' (jobOf R H key G V l.base) j (.list l)⟩) with book := T'.book })
include h t e
theorem Told.listing (s : B'.Sound C C') (c : B'.called = (B.listed j l).called) (k : B'.lists = (B.listed j l).lists)
    (rec : ∀ n r, B'.records n = some r → ∃ u, Noted H g key G V C C' B' T' n r u) : Told H g key G V C C' B' T' :=
  h.send (o := { view := { list := l } }) s c k rfl rfl rfl (fun w hw z => (h.sound.fresh t hw z).elim) rfl (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (by rw [e]; rfl) rec (by rw [e]; exact h.blank)
theorem Told.list (hn : ¬ (B.listed j l).Agreed C l.base) : Told H g key G V C C' (B.listed j l) T' :=
  h.listing t e (h.sound.list t hn) rfl rfl fun n r hr => (h.records n r hr).imp fun u y => y.keep (fun _ a => Agreed.send (B := B.setMarks j _) a)
    (fun v a _ => (agreed_send (B := B.setMarks j _) fun x : v = l.base => hn (x ▸ a)).1 a) (fun _ _ _ k => by rw [e]; exact k) (by rw [e]; rfl) (by rw [e]; rfl)
theorem Told.complete (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (ha : (B.listed j l).Agreed C l.base) :
    Told H g key G V C C' { (B.listed j l).note l.coin { list := l, toss := V.coins l.coin } with signed := l.msg :: (B.listed j l).signed } T' := by
  refine h.listing t e (h.sound.completed ok hC hf t ha _ _) rfl rfl fun n r hr => ?_
  change ((B.listed j l).note _ _).records n = _ at hr
  rw [note_records] at hr
  split_ifs at hr with x
  · obtain rfl := Option.some.inj hr
    refine ⟨l.base, x ▸ rfl, ha, rfl, fun w a b => ?_, rfl, le_rfl, fun _ => ⟨⟨fun z => (z rfl).elim, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩,
      ⟨fun z => absurd z (lt_irrefl _), fun k _ => by rw [e]; exact congrArg _ (h.blank _ rfl)⟩, rfl⟩, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    have := (listed_called ..).1 (a j (mem_sdiff.2 ⟨b ▸ t.signs, (h.sound.honest j _ (by rw [t.coin]; nofun)).1⟩))
    exact this.elim (fun z => z.2 ▸ le_rfl) fun z => (h.sound.fresh t z (b ▸ rfl)).elim
  · refine (h.records n r hr).imp fun u y => y.keep (fun _ a => Agreed.send (B := B.setMarks j _) (n := l.coin) a)
      (fun v a b => (agreed_send (B := B.setMarks j _) (n := l.coin) fun z => x ?_).1 a) (fun _ _ _ k => by rw [e]; exact k) (by rw [e]; rfl) (by rw [e]; rfl)
    rw [← (h.sound.records n r hr).1, ← b, z]
end List

/-- A verdict is asked for. -/
theorem Told.ask (h : Told H g key G V C C' B T) {n r} (hr : B.records n = some r) (lt : r.asked < r.ready) (hp : r.passed = none) {β} (z : Option β)
    {seeds : p.Party → R.K} (hs : ∀ j ∈ r.list.signers, seeds j = if z ≠ none then Named.accept C' {} (kitKeys g r.list r.asked) j
      else (Named.seeds C' {} (kitKeys g r.list r.asked) j).1)
    (e : T' = { T with book := T'.book, seed := update T.seed n (update (T.seed n) r.asked seeds) }) :
    Told H g key G V C C' (B.note n { r with asked := r.asked + 1, passed := z.map fun _ => r.asked }) T' := by
  rw [e]
  refine ⟨h.sound.ask hr lt hp z, h.lists, h.shape, fun m x hx => ?_, h.blank⟩
  rw [note_records] at hx
  split_ifs at hx with a
  · obtain rfl := Option.some.inj hx
    subst a
    obtain ⟨u, y⟩ := h.records m r hr
    refine ⟨u, y.toss, y.agreed, y.list, y.last, y.masks, y.ready, y.true,
      fun i hi => (y.good i hi).imp fun v w => ⟨w.1, w.2.grow (fun _ a => a) w.2.keyed rfl rfl⟩, fun k hk j hj => ?_⟩
    simp only [update_self]
    by_cases c : k = r.asked
    · subst c; rw [update_self, hs j hj]; cases z <;> simp
    · rw [update_of_ne c, y.seeds k (by simp only at hk; omega) j hj, hp]
      cases z <;> simp [Ne.symm c]
  · exact (h.records m x hx).imp fun u y => y.keep (fun _ a => a) (fun _ a _ => a) (fun _ _ _ k => k) rfl (update_of_ne a ..)
/-- Seeds at a position that was not asked for are free. -/
theorem Told.seed (h : Told H g key G V C C' B T) {n r} (hr : B.records n = some r) (seeds : p.Party → R.K) :
    Told H g key G V C C' B { T with seed := update T.seed n (update (T.seed n) r.asked seeds) } := by
  refine ⟨h.sound, h.lists, h.shape, fun m x hx => (h.records m x hx).imp fun u y => ?_, h.blank⟩
  by_cases a : m = n
  · subst a
    obtain rfl := Option.some.inj (hr.symm.trans hx)
    exact ⟨y.toss, y.agreed, y.list, y.last, y.masks, y.ready, y.true,
      fun i hi => (y.good i hi).imp fun v w => ⟨w.1, w.2.grow (fun _ a => a) w.2.keyed rfl rfl⟩, fun k hk j hj => by
        simp only [update_self, update_of_ne hk.ne]; exact y.seeds k hk j hj⟩
  · exact y.keep (fun _ a => a) (fun _ a _ => a) (fun _ _ _ k => k) rfl (update_of_ne a ..)

end MoulinTables.Wire.Witness
