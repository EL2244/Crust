import LargeTables.Proof.Signer.Use.Masked
import LargeTables.Statement.Claims

/-! # One use -/
noncomputable section
namespace LargeTables.Signer.Using
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fit firstAdmitted)
open MoulinTables.Listing (mem_items at_attempt at_kit)
open MoulinCores (Chal)
variable {p : Profile} {C : Finset p.Party} {Q : ℕ} {k : Public} {B : Book p}

/-- The monitor of `Obeys`. -/
abbrev plainUse (p : Profile) : Monitor p := ⟨Used, fun _ _ => True, Used.Allows, fun u x r u' => u' = u.note x r⟩
theorem Abides.obeys {α : Type} {P} {c : Code p α} {u : Used} (h : Abides (plainUse p) P c u) : Obeys c u := by
  induction c generalizing u with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact fun r => ih r (h r trivial)
    | inr x => exact ⟨h.1, fun r => ih r (h.2 r _ rfl)⟩
structure Tied (B : Book p) (u : Used) : Prop where
  made : u.made = B.made
  committed : u.committed = B.committed
  tossed : ∀ n ∈ u.tossed, B.records n ≠ none
  tested : ∀ a, a ∈ u.tested ↔ ∃ n r i, B.records n = some r ∧ r.list.At i (.attempt a) ∧ i < r.asked
  masks : Masked B u.numbers
  lists : ∀ n, u.lists n = (B.records n).map (·.list.positions)
  latest : ∀ n r i a, B.records n = some r → r.list.At i (.attempt a) → u.latest a = n ∨ Dead B r.list i
  passed : ∀ n a, (n, a) ∈ u.passed ↔ ∃ r k, B.records n = some r ∧ r.passed = some k ∧ r.list.At k (.attempt a)
/-- A statement on some record, after one record has changed. -/
theorem exists_record {B' : Book p} {n r'} (hB : B'.records = update B.records n (some r')) (m) (P : Record p → Prop) :
    (∃ r, B'.records m = some r ∧ P r) ↔ if m = n then P r' else ∃ r, B.records m = some r ∧ P r := by
  rw [hB, update_apply]; split_ifs <;> simp
theorem take_at {l : Listing p} {i z} : z ∈ l.positions.take i ↔ ∃ k < i, l.positions[k]? = some z := by
  simp only [List.mem_iff_getElem?, List.getElem?_take]
  exact exists_congr fun k => by split_ifs <;> simp [*]

/-- A record changes its numbers or its count of bodies. -/
theorem Tied.note {u : Used} {n r r'} (made : u.made = B.made) (committed : u.committed = B.committed) (tossed : ∀ n ∈ u.tossed, B.records n ≠ none)
    (tested : ∀ a, a ∈ u.tested ↔ ∃ n r i, B.records n = some r ∧ r.list.At i (.attempt a) ∧ i < r.asked)
    (lists : ∀ n, u.lists n = (B.records n).map (·.list.positions))
    (latest : ∀ n r i a, B.records n = some r → r.list.At i (.attempt a) → u.latest a = n ∨ Dead B r.list i)
    (passed : ∀ n a, (n, a) ∈ u.passed ↔ ∃ r k, B.records n = some r ∧ r.passed = some k ∧ r.list.At k (.attempt a))
    (hr : B.records n = some r) (e₁ : r'.list = r.list) (e₂ : r'.asked = r.asked) (e₃ : r'.passed = r.passed) (c : Masked (B.note n r') u.numbers) :
    Tied (B.note n r') u := by
  have hB : (B.note n r').records = update B.records n (some r') := rfl
  have same (m) (P : Record p → Prop) (e : P r' ↔ P r) : (∃ s, (B.note n r').records m = some s ∧ P s) ↔ ∃ s, B.records m = some s ∧ P s := by
    rw [exists_record hB]; split_ifs with z
    exacts [by simp [z, hr, e], .rfl]
  refine ⟨made, committed, fun m z => ?_, fun a => (tested a).trans (exists_congr fun m => by
      simpa only [← exists_and_left] using (same m (fun s => ∃ i, s.list.At i (.attempt a) ∧ i < s.asked) (by rw [e₁, e₂])).symm), c, fun m => ?_,
    fun m s i a e y => ?_, fun m a => (passed m a).trans (by
      simpa only [← exists_and_left] using (same m (fun s => ∃ i, s.passed = some i ∧ s.list.At i (.attempt a)) (by rw [e₁, e₃])).symm)⟩
  · rw [hB, update_apply]; split_ifs
    exacts [by simp, tossed m z]
  · rw [lists, hB, update_apply]; split_ifs with z
    exacts [by rw [z, hr]; simp [e₁], rfl]
  · have dead {l i} (d : Dead B l i) := d.note hB (.inr ⟨r, hr, e₁, fun _ e => e₃ ▸ e⟩)
    rw [hB, update_apply] at e; split_ifs at e with z
    · obtain rfl := Option.some.inj e
      rw [e₁] at y ⊢
      exact (latest m r i a (z ▸ hr) y).imp id dead
    · exact (latest m s i a e y).imp id dead

theorem follows_plain (ok : p.Ok) (hf : #C ≤ p.f) :
    Follows (plainUse p) C Q k Tied fun _ _ _ c _ => ∀ c', c = some c' → Fit c' where
  fades h f a b _ _ := ⟨a ▸ h.made, b ▸ h.committed, f ▸ h.tossed, f ▸ h.tested,
    ⟨f ▸ h.masks.source, f ▸ h.masks.value⟩, f ▸ h.lists, by simpa only [Dead, f] using h.latest, f ▸ h.passed⟩
  nonce h a := ⟨fun e => a (h.made ▸ e), fun _ _ e => e ▸ { h with made := congrArg (insert _) h.made, masks := { h.masks with } }⟩
  kit h a := ⟨fun e => a (h.made ▸ e), fun _ _ e => e ▸ { h with made := congrArg (insert _) h.made, masks := { h.masks with } }⟩
  coin h a := ⟨fun e => a (h.made ▸ e), fun _ _ e => e ▸ { h with made := congrArg (insert _) h.made, masks := { h.masks with } }⟩
  commit h m a _ _ := ⟨⟨h.made ▸ m, fun e => a (h.committed ▸ e)⟩, fun _ _ e => e ▸
    { h with committed := congrArg (insert _) h.committed, masks := { h.masks with } }⟩
  plus h := ⟨trivial, fun _ _ e => e ▸ h⟩
  complete {B u j l} hs h t a := by
    have un := hs.untossed ok hf t a
    refine ⟨⟨h.made ▸ (hs.honest j _ (by simp [t.coin])).2, fun e => h.tossed _ e un, t.valid.2.2.2, t.valid.2.2.1, fun x hx => ?_⟩, fun κ _ e => ?_⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
      have m₁ := at_attempt hi; have m₂ := at_kit hi
      refine ⟨h.committed ▸ hs.free j _ (t.at m₁), fun e => ?_, h.made ▸ (hs.honest j _ (by simp [t.at m₂])).2, fun n l' e i' y hy => ?_⟩
      · obtain ⟨n, r, i', b₁, b₂, b₃⟩ := (h.tested _).1 e
        obtain ⟨rn, -, -, -, -, -, pk⟩ := hs.records n r b₁
        obtain ⟨s, lt, d⟩ := (hs.earlier ok hf t a b₁ b₂ m₁).1.passed (rn ▸ b₁)
        have := pk s d; omega
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 ((h.lists n).symm.trans e)
        have rn := (hs.records n r hr).1
        refine ⟨fun z => (hs.earlier ok hf t a hr (at_kit hy) (z ▸ m₂)).2 _ rfl, fun z => ?_⟩
        obtain ⟨s, lt, d⟩ := (hs.earlier ok hf t a hr (at_attempt hy) (z ▸ m₁)).1.passed (rn ▸ hr)
        have w := List.getElem?_eq_getElem (lt.trans (List.getElem?_eq_some_iff.1 hy).1)
        exact ⟨_, take_at.2 ⟨s, lt, w⟩, (h.passed _ _).2 ⟨r, s, hr, d, at_attempt w⟩⟩
    · subst e
      set B' : Book p := B.note l.coin { list := l, toss := κ }
      have hB : B'.records = update B.records l.coin (some { list := l, toss := κ }) := rfl
      have old {m r} (e : B.records m = some r) : B'.records m = some r := by
        rw [hB, update_of_ne, e]; rintro rfl; rw [un] at e; cases e
      have back {m r} (e : B'.records m = some r) : (m = l.coin ∧ r = { list := l, toss := κ }) ∨ B.records m = some r := by
        rw [hB, update_apply] at e; split_ifs at e with z
        exacts [.inl ⟨z, (Option.some.inj e).symm⟩, .inr e]
      refine { h with
        tossed := fun m z => z.elim (fun z => by simp [z, note_records]) fun z => ?_
        tested := fun a => (h.tested a).trans ⟨fun ⟨m, r, i, e, z⟩ => ⟨m, r, i, old e, z⟩, fun ⟨m, r, i, e, z⟩ => ?_⟩
        masks := h.masks.note rfl (.inl ⟨un, rfl⟩), lists := fun m => ?_, latest := fun m r i a' e y => ?_
        passed := fun m a' => (h.passed m a').trans ⟨fun ⟨r, i, e, z⟩ => ⟨r, i, old e, z⟩, fun ⟨r, i, e, z⟩ => ?_⟩ }
      · obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 (h.tossed m z); exact Option.ne_none_iff_exists'.2 ⟨r, old e⟩
      · rcases back e with ⟨-, rfl⟩ | e
        exacts [absurd z.2 (Nat.not_lt_zero _), ⟨m, r, i, e, z⟩]
      · show update u.lists _ _ m = _
        rw [hB, update_apply, update_apply]; split_ifs
        exacts [rfl, h.lists m]
      · show (if _ then _ else _) = _ ∨ _
        rcases back e with ⟨z, rfl⟩ | e
        · exact .inl (by rw [if_pos (mem_items.2 ⟨i, y⟩), z])
        · split_ifs with w
          · obtain ⟨i', w⟩ := mem_items.1 w
            exact .inr ((hs.earlier ok hf t a e y w).1.note rfl (.inl un))
          · exact (h.latest m r i a' e y).imp id (·.note rfl (.inl un))
      · rcases back e with ⟨-, rfl⟩ | e
        · cases z.1
        · exact ⟨r, i, e, z⟩
  pick {B u l κ i} h := by
    unfold LargeTables.pick
    split
    · exact ⟨h, nofun, fun _ _ e => e⟩
    · simp only [digest, Abides.seq_iff, Abides.map_iff, Abides.vault_iff, Abides.hash_iff, Abides.pure_iff]
      refine ⟨trivial, fun y u' e a _ b _ => ?_⟩
      subst e
      refine (Abides.each (M := plainUse p) _ (fun _ c => ∃ o, c = sampleInBall o) fun j => ?_).mono fun v _ ⟨e, hv⟩ => ⟨e ▸ h, fun c z => ?_, fun _ _ e => e⟩
      · simp only [challengeOf, Abides.seq_iff, Abides.map_iff, Abides.hash_iff, Abides.pure_iff]
        exact fun _ _ o _ => ⟨trivial, o, rfl⟩
      · choose o ho using hv
        exact fit_first (o := o) (funext ho ▸ z)
  numbers {B u n r t chals} hs h hr rm hc cm pk := by
    refine (number_loop (M := plainUse p) (·.numbers) (fun u' => ∃ m, u' = { u with numbers := m }) ok hf hs hr rm hc h.masks ⟨_, rfl⟩
      (fun _ i x c ⟨m, a⟩ e' e un => ?_) (t = r.toss)).mono fun D u' ⟨⟨m, a⟩, b, c⟩ => ⟨?_, b⟩
    · subst a
      exact ⟨⟨h.committed ▸ (cm x (List.mem_of_getElem? e')).1, h.made ▸ (cm x (List.mem_of_getElem? e')).2, un,
        pk i c e c rfl⟩, fun _ _ e => e ▸ ⟨⟨_, rfl⟩, rfl⟩⟩
    · subst a
      exact Tied.note (u := { u with numbers := m }) h.made h.committed h.tossed h.tested h.lists h.latest h.passed hr rfl rfl rfl c
  ready u h hr := Tied.note h.made h.committed h.tossed h.tested h.lists h.latest h.passed hr rfl rfl rfl (h.masks.note rfl (.inr ⟨_, hr, rfl, rfl⟩))
  ask {B u n r x y} hs h hr hx hy _ hp := by
    obtain ⟨rn, va, -⟩ := hs.records n r hr
    have la : u.latest x.attempt = n := (h.latest n r _ _ hr (at_attempt hx)).resolve_right fun z => by
      obtain ⟨_, -, d⟩ := z.passed (rn ▸ hr); rw [hp] at d; cases d
    have none {a} : (n, a) ∉ u.passed := fun e => by
      obtain ⟨r', s, a, b, -⟩ := (h.passed _ _).1 e
      rw [← Option.some.inj (hr.symm.trans a), hp] at b; cases b
    refine ⟨⟨fun e => ?_, h.masks.value n r _ x y hr hx hy, r.list.positions, by rw [la, h.lists, hr]; rfl, r.asked, x, hx, rfl, rfl, fun z e => ?_⟩,
      fun z _ e => ?_⟩
    · obtain ⟨m, r', i, b₁, b₂, b₃⟩ := (h.tested _).1 e
      exact absurd (hs.untested ok hf hr hx hp b₁ b₂) (not_le.2 b₃)
    · obtain ⟨s, lt, e⟩ := take_at.1 e
      exact ⟨(h.tested _).2 ⟨n, r, s, hr, at_attempt e, lt⟩, la ▸ none⟩
    · subst e
      set r' : Record p := { r with asked := r.asked + 1, passed := z.map fun _ => r.asked }
      have hB : (B.note n r').records = update B.records n (some r') := rfl
      have one {a} : r.list.At r.asked (.attempt a) ↔ a = x.attempt := ⟨fun ⟨x', e, w⟩ => by
        obtain rfl := Option.some.inj (hx.symm.trans e); simpa using w, fun e => e ▸ at_attempt hx⟩
      refine { h with
        tossed := fun m w => ?_, tested := fun a => ?_, masks := h.masks.note rfl (.inr ⟨r, hr, rfl, rfl⟩), lists := fun m => ?_
        latest := fun m s i a e w => ?_, passed := fun m a => ?_ }
      · rw [hB, update_apply]; split_ifs
        exacts [by simp, h.tossed m w]
      · show a = x.attempt ∨ a ∈ u.tested ↔ _
        rw [h.tested]
        constructor
        · rintro (e | ⟨m, s, i, e, b, c⟩)
          · exact ⟨n, r', r.asked, (note_records ..).trans (if_pos rfl), one.2 e, Nat.lt_succ_self _⟩
          · by_cases w : m = n
            · obtain rfl : s = r := Option.some.inj (by rw [← e, w, hr])
              exact ⟨n, r', i, (note_records ..).trans (if_pos rfl), b, Nat.lt_succ_of_lt c⟩
            · exact ⟨m, s, i, by rw [hB, update_of_ne w]; exact e, b, c⟩
        · rintro ⟨m, s, i, e, b, c⟩
          rw [hB, update_apply] at e; split_ifs at e with w
          · obtain rfl := Option.some.inj e
            exact (Nat.lt_succ_iff_lt_or_eq.1 c).elim (fun c => .inr ⟨n, r, i, hr, b, c⟩) fun c => .inl (one.1 (c ▸ b))
          · exact .inr ⟨m, s, i, e, b, c⟩
      · show u.lists m = _
        rw [h.lists, hB, update_apply]; split_ifs with w
        exacts [by rw [w, hr]; rfl, rfl]
      · have dead {l i} (d : Dead B l i) := d.note hB (.inr ⟨r, hr, rfl, by simp [hp]⟩)
        rw [hB, update_apply] at e; split_ifs at e with t
        · obtain rfl := Option.some.inj e
          exact (h.latest m r i a (t ▸ hr) w).imp id dead
        · exact (h.latest m s i a e w).imp id dead
      · show (m, a) ∈ (if z = Option.none then u.passed else insert (u.latest x.attempt, x.attempt) u.passed) ↔ _
        have := exists_record hB m fun s => ∃ i, s.passed = some i ∧ s.list.At i (.attempt a)
        simp only [← exists_and_left] at this
        rw [this, la]
        by_cases w : m = n
        · subst w; cases z <;> simp [r', none, one]
        · have := h.passed m a
          simp only [if_neg w, ← this]; split_ifs <;> simp [w]

theorem _root_.LargeTables.Signer.oneUse : OneUse := fun p C Q _ A ok hf => Abides.obeys <|
  Abides.serve (M := plainUse p) (fun B u => Sound C B ∧ Tied B u) _ (fun x B u h => by
    rcases x with x | x
    · exact fun _ _ => h
    · show Abides _ _ (Book.step C Q x B) u
      unfold Book.step
      split
      · exact (follows_plain ok hf).act ok hf h.1 h.2 x
      · split
        · simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
          exact ⟨fun _ => h, fun _ => ⟨trivial, fun _ _ e => e ▸ ⟨h.1.fades (.grow h.1.toLocal rfl rfl rfl rfl (fun _ e => e) fun _ e => e),
            { h.2 with masks := { h.2.masks with } }⟩⟩⟩
        · exact h) A {} {} ⟨Sound.first ok hf, rfl, rfl, by simp, by simp, ⟨by simp, by simp⟩, by simp, by simp, by simp⟩

end LargeTables.Signer.Using
