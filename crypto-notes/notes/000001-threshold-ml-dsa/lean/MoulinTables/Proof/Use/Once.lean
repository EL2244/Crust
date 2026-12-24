import MoulinTables.Proof.Use.Keeps
import MoulinTables.Statement.Claims

/-! # One use -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} {C C' : Finset p.Party} {Q : ℕ} {k : Public} {B : Book p}

/-- The masks that have shown are those of the records. -/
structure Masked (B : Book p) (m : Name → Option (Name × Chal × Fp)) : Prop where
  source : ∀ κ, m κ ≠ none → ∃ n r i, B.records n = some r ∧ r.list.At i (.kit κ) ∧ i < r.masks.length
  value : ∀ n r (i : ℕ) (x : Position) (y : Chal × Fp), B.records n = some r → r.list.positions[i]? = some x → r.masks[i]? = some y → m x.kit = some (x.attempt, y.1, y.2)
/-- One record changes, and keeps its list and its masks, or is new and has none. -/
theorem Masked.note {m n r'} {B' : Book p} (h : Masked B m) (hB : B'.records = update B.records n (some r'))
    (hr : (B.records n = none ∧ r'.masks = []) ∨ ∃ r, B.records n = some r ∧ r'.list = r.list ∧ r'.masks = r.masks) : Masked B' m := by
  refine ⟨fun κ e => ?_, fun n' r i x y e a b => ?_⟩
  · obtain ⟨n', r, i, a, b, c⟩ := h.source κ e
    by_cases z : n' = n
    · subst z
      rcases hr with ⟨u, -⟩ | ⟨r₀, u, v, w⟩
      · rw [u] at a; cases a
      · obtain rfl := Option.some.inj (u.symm.trans a)
        exact ⟨n', r', i, by simp [hB], v ▸ b, w ▸ c⟩
    · exact ⟨n', r, i, by rw [hB, update_of_ne z]; exact a, b, c⟩
  · by_cases z : n' = n
    · subst z
      obtain rfl : r' = r := by simpa [hB] using e
      rcases hr with ⟨-, u⟩ | ⟨r₀, u, v, w⟩
      · simp [u] at b
      · exact h.value _ r₀ i x y u (v ▸ a) (w ▸ b)
    · exact h.value n' r i x y (by rwa [hB, update_of_ne z] at e) a b

/-- The masks of a complete step, one after the other. -/
theorem mask_loop {M : Monitor p} (ms : M.σ → Name → Option (Name × Chal × Fp)) (J : M.σ → Prop) (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f)
    (h : B.Sound C C') {j n o toss reply more chals r s} (ho : B.lists j n = some o) (hm : o.chals.length + more ≤ o.view.list.positions.length)
    (hc : chals.length = more) (hr : B.records n = some r) (ha : (B.stepped j n o toss reply more chals).Agreed C (next o toss reply more))
    (hs : Masked B (ms s)) (hJ : J s) (call : ∀ s (t : ℕ) (x : Position) c, J s → o.view.list.positions[o.chals.length + t]? = some x → chals[t]? = some c →
      ms s x.kit = none → Abides M (fun D s' => J s' ∧ ms s' = update (ms s) x.kit (some (x.attempt, c, D))) (vault (.mask x.attempt x.kit c)) s)
    (T : Prop) (u : ℕ) : Abides M (fun D s => J s ∧ D.length = more ∧ Masked ((B.stepped j n o toss reply more chals).note n
      { r with masks := r.masks ++ chals.zip D, true := T, ready := u }) (ms s))
      (((new o more).zip chals).mapM fun x => vault (.mask x.1.attempt x.1.kit x.2)) s := by
  obtain ⟨rl, rm⟩ := h.aligned ho hm hc hr ha
  have nd := (h.records n r hr).2.1.2.2.2.2
  rw [rl] at nd
  have at' {t : ℕ} {x c} : ((new o more).zip chals)[t]? = some (x, c) ↔ o.view.list.positions[o.chals.length + t]? = some x ∧ chals[t]? = some c := by
    rw [List.getElem?_zip_eq_some, List.getElem?_take, List.getElem?_drop]
    refine and_congr_left fun e => ?_
    rw [if_pos (hc ▸ (List.getElem?_eq_some_iff.1 e).1)]
  have len : ((new o more).zip chals).length = more := by simp [hc]; omega
  refine (Abides.mapM (M := M) _ (fun l d s' => J s' ∧ l = ((new o more).zip chals).drop d.length ∧ d.length ≤ more ∧
      (∀ κ, ms s' κ ≠ none → ms s κ ≠ none ∨ ∃ t < d.length, o.view.list.At (o.chals.length + t) (.kit κ)) ∧ (∀ κ, ms s κ ≠ none → ms s' κ = ms s κ) ∧
      ∀ (t : ℕ) (x : Position) c D, o.view.list.positions[o.chals.length + t]? = some x → chals[t]? = some c → d[t]? = some D → ms s' x.kit = some (x.attempt, c, D))
    (fun ⟨x, c⟩ l d s' ⟨a₁, a₂, _, a₃, a₄, a₅⟩ => ?_) _ [] s ⟨hJ, rfl, Nat.zero_le _, fun _ => .inl, fun _ _ => rfl, by simp⟩).mono
    fun D s' ⟨a₁, a₂, a₀, a₃, a₄, a₅⟩ => ?_
  · have e : ((new o more).zip chals)[d.length]? = some (x, c) := by rw [← add_zero d.length, ← List.getElem?_drop, ← a₂]; rfl
    have lt : d.length < more := len ▸ (List.getElem?_eq_some_iff.1 e).1
    obtain ⟨e₁, e₂⟩ := at'.1 e
    have un : ms s' x.kit = none := by_contra fun z => (a₃ _ z).elim (fun z =>
      let ⟨m, r', i, b₁, b₂, b₃⟩ := hs.source _ z
      absurd ((h.unmasked ok hC hf ho hm hc hr ha (by omega) (by omega) (Listing.at_kit e₁)).1 m r' i b₁ b₂) (not_le.2 b₃))
      fun ⟨t, b₁, b₂⟩ => by have := b₂.unique nd (Listing.at_kit e₁); omega
    refine (call s' _ x c a₁ e₁ e₂ un).mono fun D s'' ⟨b₁, b₂⟩ => ⟨b₁, by simpa using (congrArg List.tail a₂), by simpa using lt, fun κ z => ?_,
      fun κ z => ?_, fun t x' c' D' z₁ z₂ z₃ => ?_⟩
    · by_cases y : κ = x.kit
      · exact .inr ⟨d.length, by simp, y ▸ Listing.at_kit e₁⟩
      · rw [b₂, update_of_ne y] at z
        exact (a₃ κ z).imp id fun ⟨t, u, v⟩ => ⟨t, by simp; omega, v⟩
    · rw [b₂, update_of_ne, a₄ κ z]
      rintro rfl; exact z ((a₄ _ z).symm.trans un)
    · rcases lt_or_ge t d.length with y | y
      · rw [List.getElem?_append_left y] at z₃
        rw [b₂, update_of_ne, a₅ t x' c' D' z₁ z₂ z₃]
        intro w
        have := (Listing.at_kit z₁).unique nd (w ▸ Listing.at_kit e₁); omega
      · rw [List.getElem?_append_right y, List.getElem?_singleton] at z₃
        split_ifs at z₃ with w
        obtain rfl : t = d.length := by omega
        obtain rfl := Option.some.inj (e₁.symm.trans z₁); obtain rfl := Option.some.inj (e₂.symm.trans z₂); obtain rfl := Option.some.inj z₃
        simp [b₂]
  · rw [List.nil_append] at *
    have dl : D.length = more := by have := congrArg List.length a₂; simp only [List.length_nil, List.length_drop, len] at this; omega
    refine ⟨a₁, dl, fun κ z => ?_, fun m r' i x y z₁ z₂ z₃ => ?_⟩
    · rcases a₃ κ z with z | ⟨t, u, v⟩
      · obtain ⟨m, r', i, b₁, b₂, b₃⟩ := hs.source κ z
        by_cases w : m = n
        · obtain rfl : r' = r := Option.some.inj (by rw [← b₁, w, hr])
          exact ⟨n, _, i, (note_records ..).trans (if_pos rfl), b₂, by simp; omega⟩
        · exact ⟨m, r', i, by rw [note_records, if_neg w]; exact b₁, b₂, b₃⟩
      · exact ⟨n, _, _, (note_records ..).trans (if_pos rfl), rl ▸ v, by simp [hc, dl]; omega⟩
    · have old (m r') (i : ℕ) (x : Position) (y : Chal × Fp) (b₁ : B.records m = some r') (b₂ : r'.list.positions[i]? = some x) (b₃ : r'.masks[i]? = some y) :
          ms s' x.kit = some (x.attempt, y.1, y.2) := by rw [a₄ _ (by simp [hs.value m r' i x y b₁ b₂ b₃]), hs.value m r' i x y b₁ b₂ b₃]
      rw [note_records] at z₁
      split_ifs at z₁ with w
      · obtain rfl := Option.some.inj z₁
        rcases lt_or_ge i r.masks.length with lt | ge
        · exact old n r i x y hr z₂ (by rwa [List.getElem?_append_left lt] at z₃)
        · rw [List.getElem?_append_right ge, List.getElem?_zip_eq_some] at z₃
          exact a₅ _ x _ _ (by rw [← rl, ← z₂]; congr 1; omega) z₃.1 z₃.2
      · exact old m r' i x y z₁ z₂ z₃

/-- The monitor of `Obeys`. -/
abbrev plainUse (p : Profile) : Monitor p := ⟨Used, fun _ _ => True, Used.Allows, fun u x r u' => u' = u.note x r⟩
theorem Abides.obeys {α : Type} {P} {c : Code p α} {u : Used} (h : Abides (plainUse p) P c u) : Obeys c u := by
  induction c generalizing u with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact fun r => ih r (h r trivial)
    | inr x => exact ⟨h.1, fun r => ih r (h.2 r _ rfl)⟩
theorem Book.Dead.note {B' : Book p} {l i n r'} (h : B.Dead l i) (hB : B'.records = update B.records n (some r'))
    (hr : B.records n = none ∨ ∃ r, B.records n = some r ∧ r'.list = r.list ∧ ∀ k, r.passed = some k → r'.passed = some k) : B'.Dead l i := by
  obtain ⟨r, a, b, t, c, d⟩ := h
  by_cases w : l.coin = n
  · rcases hr with u | ⟨r₀, u, v, x⟩
    · rw [← w, a] at u; cases u
    · obtain rfl := Option.some.inj (u.symm.trans (w ▸ a))
      exact ⟨r', by simp [hB, w], v.trans b, t, c, x t d⟩
  · exact ⟨r, by rw [hB, update_of_ne w]; exact a, b, t, c, d⟩
structure Tied (B : Book p) (u : Used) : Prop where
  made : u.made = B.made
  committed : u.committed = B.committed
  tossed : ∀ n ∈ u.tossed, B.records n ≠ none
  tested : ∀ a, a ∈ u.tested ↔ ∃ n r i, B.records n = some r ∧ r.list.At i (.attempt a) ∧ i < r.asked
  masks : Masked B u.masks
  lists : ∀ n, u.lists n = (B.records n).map (·.list.positions)
  latest : ∀ n r i a, B.records n = some r → r.list.At i (.attempt a) → u.latest a = n ∨ B.Dead r.list i
  passed : ∀ n a, (n, a) ∈ u.passed ↔ ∃ r k, B.records n = some r ∧ r.passed = some k ∧ r.list.At k (.attempt a)
/-- A statement on some record, after one record has changed. -/
theorem exists_record {B' : Book p} {n r'} (hB : B'.records = update B.records n (some r')) (m) (P : Record p → Prop) :
    (∃ r, B'.records m = some r ∧ P r) ↔ if m = n then P r' else ∃ r, B.records m = some r ∧ P r := by
  rw [hB, update_apply]; split_ifs <;> simp
theorem take_at {l : Listing p} {i z} : z ∈ l.positions.take i ↔ ∃ k < i, l.positions[k]? = some z := by
  simp only [List.mem_iff_getElem?, List.getElem?_take]
  exact exists_congr fun k => by split_ifs <;> simp [*]

theorem follows_plain (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) :
    Follows (plainUse p) C C' Q k Tied fun _ _ _ c _ => ∀ c', c = some c' → Fit c' where
  fades _ f a b _ _ h := ⟨a ▸ h.made, b ▸ h.committed, f.records ▸ h.tossed, f.records ▸ h.tested,
    ⟨f.records ▸ h.masks.source, f.records ▸ h.masks.value⟩, f.records ▸ h.lists, by simpa only [Dead, f.records] using h.latest, f.records ▸ h.passed⟩
  nonce _ h a := ⟨fun e => a (h.made ▸ e), fun _ _ e => e ▸ { h with made := congrArg (insert _) h.made, masks := { h.masks with } }⟩
  kit _ h a := ⟨fun e => a (h.made ▸ e), fun _ _ e => e ▸ { h with made := congrArg (insert _) h.made, masks := { h.masks with } }⟩
  coin _ h a := ⟨fun e => a (h.made ▸ e), fun _ _ e => e ▸ { h with made := congrArg (insert _) h.made, masks := { h.masks with } }⟩
  commit _ h m a _ _ := ⟨⟨h.made ▸ m, fun e => a (h.committed ▸ e)⟩, fun _ _ e => e ▸
    { h with committed := congrArg (insert _) h.committed, masks := { h.masks with } }⟩
  plus h := ⟨trivial, fun _ _ e => e ▸ h⟩
  list _ h _ := { h with masks := { h.masks with } }
  complete {B u j l} hs h t a := by
    have un := hs.untossed ok hC hf t a
    refine ⟨⟨h.made ▸ (hs.honest j _ (by simp [t.coin])).2, fun e => h.tossed _ e un, t.valid.2.2.2.2, fun x hx => ?_⟩, fun κ _ e => ?_⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
      have m₁ := Listing.mem_items.2 ⟨i, Listing.at_attempt hi⟩; have m₂ := Listing.mem_items.2 ⟨i, Listing.at_kit hi⟩
      refine ⟨h.committed ▸ hs.free j _ (t.items _ m₁), fun e => ?_, h.made ▸ (hs.honest j _ (by simp [t.items _ m₂])).2, by_contra fun e => ?_,
        fun n l' e i' y hy z => ?_⟩
      · obtain ⟨n, r, i', b₁, b₂, b₃⟩ := (h.tested _).1 e
        obtain ⟨rn, -, -, -, -, -, -, pk⟩ := hs.records n r b₁
        obtain ⟨s, lt, d⟩ := (hs.earlier ok hC hf t a b₁ b₂ m₁).1.passed (rn ▸ b₁)
        have := pk s d; omega
      · obtain ⟨n, r, i', b₁, b₂, b₃⟩ := h.masks.source _ e
        exact absurd ((hs.earlier ok hC hf t a b₁ b₂ m₂).2 _ rfl).1 (not_le.2 b₃)
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 ((h.lists n).symm.trans e)
        have rn := (hs.records n r hr).1
        obtain ⟨s, lt, d⟩ : ∃ s < i', r.passed = some s := z.elim
          (fun z => (hs.earlier ok hC hf t a hr (Listing.at_attempt hy) (z ▸ m₁)).1.passed (rn ▸ hr))
          fun z => (hs.earlier ok hC hf t a hr (Listing.at_kit hy) (z ▸ m₂)).1.passed (rn ▸ hr)
        have w := List.getElem?_eq_getElem (lt.trans (List.getElem?_eq_some_iff.1 hy).1)
        exact ⟨_, take_at.2 ⟨s, lt, w⟩, (h.passed _ _).2 ⟨r, s, hr, d, Listing.at_attempt w⟩⟩
    · subst e
      set B' : Book p := { (B.listed j l).note l.coin { list := l, toss := κ } with signed := l.msg :: B.signed }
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
        · exact .inl (by rw [if_pos (Listing.mem_items.2 ⟨i, y⟩), z])
        · split_ifs with w
          · exact .inr ((hs.earlier ok hC hf t a e y w).1.note rfl (.inl un))
          · exact (h.latest m r i a' e y).imp id (·.note rfl (.inl un))
      · rcases back e with ⟨-, rfl⟩ | e
        · cases z.1
        · exact ⟨r, i, e, z⟩
  pick {B u l κ i} h := by
    unfold MoulinTables.pick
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
  step _ h _ := { h with masks := { h.masks with } }
  masks {B u j n o toss reply more chals r} hs h ho hm hc hr ha pk T _ _ := by
    obtain ⟨oc, -, -, -, -, om⟩ := hs.opened j n o ho
    refine (mask_loop (M := plainUse p) (·.masks) (fun u' => ∃ m, u' = { u with masks := m }) ok hC hf hs ho hm hc hr ha h.masks ⟨_, rfl⟩
      (fun _ t x c ⟨m, a⟩ e' e un => ?_) T (if T then o.chals.length else r.ready)).mono fun D u' ⟨⟨m, a⟩, b, c⟩ => ⟨?_, b⟩
    · subst a
      exact ⟨⟨h.committed ▸ (hs.called j _ oc).2.2.2.2.2.2 x (List.mem_of_getElem? e'), h.made ▸ (hs.honest j _ (by simp [(om _ x e').2])).2, un,
        pk t c e c rfl⟩, fun _ _ e => e ▸ ⟨⟨_, rfl⟩, rfl⟩⟩
    · subst a
      set r' : Record p := { r with masks := r.masks ++ chals.zip D, true := T, ready := if T then o.chals.length else r.ready }
      have hB : ((B.stepped j n o toss reply more chals).note n r').records = update B.records n (some r') := rfl
      have same (m) (P : Record p → Prop) (e : P r' ↔ P r) : (∃ s, ((B.stepped j n o toss reply more chals).note n r').records m = some s ∧ P s) ↔
          ∃ s, B.records m = some s ∧ P s := by
        rw [exists_record hB]; split_ifs with z
        exacts [by simp [z, hr, e], .rfl]
      refine { h with
        tossed := fun m z => ?_, masks := c, lists := fun m => ?_, latest := fun m s i a e y => ?_
        tested := fun a => (h.tested a).trans (exists_congr fun m => by
          simpa only [← exists_and_left] using (same m (fun s => ∃ i, s.list.At i (.attempt a) ∧ i < s.asked) .rfl).symm)
        passed := fun m a => (h.passed m a).trans (by
          simpa only [← exists_and_left] using (same m (fun s => ∃ i, s.passed = some i ∧ s.list.At i (.attempt a)) .rfl).symm) }
      · rw [hB, update_apply]; split_ifs
        exacts [by simp, h.tossed m z]
      · rw [h.lists, hB, update_apply]; split_ifs with z
        exacts [by rw [z, hr]; rfl, rfl]
      · have dead {l i} (d : B.Dead l i) := d.note hB (.inr ⟨r, hr, rfl, fun _ e => e⟩)
        rw [hB, update_apply] at e; split_ifs at e with z
        · obtain rfl := Option.some.inj e
          exact (h.latest m r i a (z ▸ hr) y).imp id dead
        · exact (h.latest m s i a e y).imp id dead
  ask {B u n r x y} hs h hr hx hy _ hp := by
    obtain ⟨rn, va, -⟩ := hs.records n r hr
    have la : u.latest x.attempt = n := (h.latest n r _ _ hr (Listing.at_attempt hx)).resolve_right fun z => by
      obtain ⟨_, -, d⟩ := z.passed (rn ▸ hr); rw [hp] at d; cases d
    have none {a} : (n, a) ∉ u.passed := fun e => by
      obtain ⟨r', s, a, b, -⟩ := (h.passed _ _).1 e
      rw [← Option.some.inj (hr.symm.trans a), hp] at b; cases b
    refine ⟨⟨fun e => ?_, h.masks.value n r _ x y hr hx hy, r.list.positions, by rw [la, h.lists, hr]; rfl, r.asked, x, hx, rfl, rfl, fun z e => ?_⟩,
      fun z _ e => ?_⟩
    · obtain ⟨m, r', i, b₁, b₂, b₃⟩ := (h.tested _).1 e
      exact absurd (hs.untested ok hC hf hr hx hp b₁ b₂) (not_le.2 b₃)
    · obtain ⟨s, lt, e⟩ := take_at.1 e
      exact ⟨(h.tested _).2 ⟨n, r, s, hr, Listing.at_attempt e, lt⟩, la ▸ none⟩
    · subst e
      set r' : Record p := { r with asked := r.asked + 1, passed := z.map fun _ => r.asked }
      have hB : (B.note n r').records = update B.records n (some r') := rfl
      have one {a} : r.list.At r.asked (.attempt a) ↔ a = x.attempt := ⟨fun ⟨x', e, w⟩ => by
        obtain rfl := Option.some.inj (hx.symm.trans e); simpa using w, fun e => e ▸ Listing.at_attempt hx⟩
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
      · have dead {l i} (d : B.Dead l i) := d.note hB (.inr ⟨r, hr, rfl, by simp [hp]⟩)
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

theorem oneUse : OneUse := fun p C C' Q _ A ok hC hf => Abides.obeys <|
  Abides.serve (M := plainUse p) (fun B u => B.Sound C C' ∧ Tied B u) _ (fun x B u h => by
    rcases x with x | x
    · exact fun _ _ => h
    · show Abides _ _ (Book.step C C' Q x B) u
      unfold Book.step
      split
      · exact (follows_plain ok hC hf).act ok hC hf h.1 h.2 x
      · split
        · simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
          exact ⟨fun _ => h, fun _ => ⟨trivial, fun _ _ e => e ▸ ⟨h.1.fades (.grow h.1.toLocal rfl rfl rfl rfl (fun _ e => e) fun _ e => e),
            { h.2 with masks := { h.2.masks with } }⟩⟩⟩
        · exact h) A {} {} ⟨Sound.first ok hC hf, rfl, rfl, by simp, by simp, ⟨by simp, by simp⟩, by simp, by simp, by simp⟩

end MoulinTables
