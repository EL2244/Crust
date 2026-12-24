import Refine.Serac.Proof.Book.Acts
/-! # The acts that spend an item -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open Refine.NunatakCores (Ident Stand out block atCore)
open Common (Bytes)
variable {π : MoulinCores.Profile} {η : Naming π} {sh : key.Share} {j : π.Party} {C : Finset π.Party} {N : Counts} {B B' : Book π}
  {m m' : Memory Flying} {w : Option (ℕ × order.Order)} {i : ℕ} {a : Opened Flying} {x x' : Flying}

theorem always_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {y z : Code π α} (hy : Always P y) (hz : Always P z) :
    Always P (if c then y else z) := by split_ifs <;> assumption
/-- The item that a spend takes serves the part that names it. -/
theorem InBook.part (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) {h : Kept} (hh : h ∈ m.items) {part : ℕ}
    (n : a.names[part]? = some h.id) (s : h.state = .bound a.key) : partOf h.item = part ∧ Named η sh j B h.id part a.signers := by
  have n1 := (r.items h hh (r.bound h hh _ s).2).1
  have n2 := (r.attempts a (List.mem_of_getElem? e)).names.2 part _ n
  refine ⟨?_, n2⟩
  unfold Named at n1 n2
  split_ifs at n1 n2 with c c'
  · omega
  · obtain ⟨_, q, hq, p1, _⟩ := n1
    obtain ⟨_, q', hq', p2, _⟩ := n2.1
    obtain rfl := Option.some.inj (hq.symm.trans hq')
    simp [p1] at p2
  · obtain ⟨_, q, hq, p1, _⟩ := n1.1
    obtain ⟨_, q', hq', p2, _⟩ := n2
    obtain rfl := Option.some.inj (hq.symm.trans hq')
    simp [p1] at p2
  · omega
/-- Two items that stand for one block or nonce have one name. -/
theorem stands_inj (f : Fits η sh j C) {h h' : Kept} {S S' : ℕ} (n : Named η sh j B h.id (partOf h.item) S)
    (n' : Named η sh j B h'.id (partOf h'.item) S') {y : Item π} (s : Stands η sh h y) (s' : Stands η sh h' y) : h.id = h'.id := by
  unfold Stands at s s'
  cases e : h.item <;> cases e' : h'.item <;> simp only [e, e'] at s s'
  · obtain ⟨b, hb, rfl⟩ := s
    obtain ⟨b', hb', q⟩ := s'
    simp only [Item.block.injEq, Prod.mk.injEq, birth] at q
    obtain ⟨⟨q1, q2⟩, rfl⟩ := q
    simp only [Named, e, e', partOf, Nat.add_eq_zero_iff, one_ne_zero, false_and, if_false] at n n'
    refine Prod.ext (f.batch q1) ?_
    rw [← Nat.div_add_mod h.id.2 (stages sh.group.profile), ← Nat.div_add_mod h'.id.2 (stages sh.group.profile), q2]
    omega
  · obtain ⟨_, _, rfl⟩ := s; cases s'
  · obtain ⟨_, _, rfl⟩ := s'; cases s
  · exact nameOf_inj f.batch (by rw [s] at s'; exact Item.nonce.inj s')
theorem not_kit {h : Kept} {κ : Name} : ¬ Stands η sh h (.kit κ) := by
  unfold Stands; cases h.item <;> simp
/-- What a spend of a part means in the book: the spent item stands for the items in Y, which are bound, and no other item does. -/
theorem InBook.spent (f : Fits η sh j C) (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) (hx : a.flight = some x)
    (now : x.sent ≤ stages sh.group.profile) {part : ℕ} {h : Kept} (sp : m.spend i part = some (h, m')) :
    partOf h.item = part ∧ a.names[part]! = h.id ∧ InBook η sh j id m' w B ∧ m'.attempts = m.attempts ∧ m'.kits = m.kits ∧ Thins m m' ∧
    (∀ y, Stands η sh h y → B.held j y = some (.bound (nameOf η a.key))) ∧
    ∀ h' ∈ m'.items, (signersOf h'.item).testBit j.val → ∀ y, Stands η sh h' y → ¬ Stands η sh h y := by
  obtain ⟨a', k, e', n, s, hk, rfl⟩ := spend_some sp
  obtain rfl := Option.some.inj (e.symm.trans e')
  have hh := List.mem_of_getElem? hk
  have r' := r.erased f (thins_erase r.tied k) rfl
  have mine := r.items h hh (r.bound h hh _ s).2
  refine ⟨(r.part e hh n s).1, by simp [n], r', rfl, rfl, thins_erase r.tied k, fun y hy => ?_, fun h' hh' q y s1 s2 => ?_⟩
  · rw [mine.2.1 y hy, s, hold_own r.apart e, if_neg (by simp [hx]; omega)]
  · exact erase_gone r.tied hk (stands_inj f (r'.items h' hh' q).1 mine.1 s1 s2 ▸ List.mem_map_of_mem hh')

/-- The opening of a stage, from the memory m₁ after the kit was taken. -/
theorem takes_open (f : Fits η sh j C) (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) (hx : a.flight = some x)
    (hw : x.waits = false) (hs : x.sent < stages sh.group.profile) {m₁ : Memory Flying} {h : Kept} {M}
    (t : Thins m m₁) (same : m₁.attempts = m.attempts) (sp : m₁.spend i (x.sent + 1) = some (h, m'))
    (e1 : x'.message = x.message) (e2 : x'.view = x.view) (e3 : x'.sent = x.sent + 1) (e4 : x'.waits = true)
    (kit : if x.sent + 1 = stages sh.group.profile then ∃ κ ∈ m.kits, x'.kit = some κ ∧ κ.2.signers.val = a.signers ∧ κ.1 ∉ m₁.kits.map (·.1)
      else x'.kit = x.kit) :
    Takes C N [.act (η.batch a.key.1) (.open a.key.2 j (view η sh M x').kit)] B (InBook η sh j id (flown m' i x') w) := by
  have ha := List.mem_of_getElem? e
  obtain ⟨_, q, -, hq, crew, st⟩ := r.act (C := C) (N := N) ha
  obtain ⟨-, hl, M', ap, ph⟩ := r.flies e hx
  have r₁ := r.erased f t (by simp only [Memory.keys, same])
  obtain ⟨part, nm, r₂, att, kits, -, bound, apart⟩ := r₁.spent f (same ▸ e) hx hs.le sp
  have req := ((r.attempts a ha).request q hq).2
  have last := f.last.1
  rw [if_neg (by omega)] at ph
  simp only [phase, hw, hs, if_true, nameOf, Bool.false_eq_true, if_false] at ph
  obtain ⟨z, hz⟩ : ∃ z, h.item = .Block z := by cases c : h.item <;> simp [c, partOf] at part ⊢
  have blocks (y : Item π) : (∃ b, π.stage b = x.sent ∧ y = .block (q.blockAt (η.batch a.key.1) a.key.2 b)) ↔ Stands η sh h y := by
    have : z.stage.val = x.sent := by simp only [hz, partOf] at part; omega
    simp only [Stands, hz, this]
    exact exists_congr fun b => and_congr_right fun c => by rw [req, c, Nat.add_comm, nm]
  have free : x.sent = π.last → B.held j (.kit (view η sh M x').kit) = some .free ∧ B.Free j q.crew (.kit (view η sh M x').kit) ∧
      ∀ κ ∈ m'.kits, nameOf η κ.1 ≠ (view η sh M x').kit := fun c => by
    rw [if_pos (by omega)] at kit
    obtain ⟨κ, hκ, k1, k2, k3⟩ := kit
    obtain ⟨⟨_, q', hq', _, c'⟩, fr⟩ := r.kits κ hκ
    simp only [view, k1, Option.elim_some]
    exact ⟨fr, ⟨fr, q', hq', by rw [c', crew, k2], by simp⟩, fun κ' hκ' z => k3 (nameOf_inj f.batch z ▸ kits ▸ List.mem_map_of_mem hκ')⟩
  have v' : (if x.sent = π.last then { view η sh M' x with kit := (view η sh M x').kit } else view η sh M' x) = view η sh M' x' := by
    have : told sh x' = told sh x := by simp [told, e3, e4, hw]
    split_ifs with c
    · simp only [view, e2, this]
    · rw [if_neg (by omega)] at kit; simp only [view, e2, this, kit]
  have ends (B' : Book π) (s : Still B B') (h2 : B'.releases = B.releases)
      (h1 : B'.phase = (B.setPhase j (nameOf η a.key) (some (.after x.sent, view η sh M' x'))).phase)
      (h3 : ∀ y, B'.held j y = if Stands η sh h y ∨ x.sent = π.last ∧ y = .kit (view η sh M x').kit then some .spent else B.held j y) :
      InBook η sh j id (flown m' i x') w B' := by
    have e' : m'.attempts[i]? = some a := by rw [att, same]; exact e
    refine r₂.fly f e' s (fun y hy => by simp [h1, Book.setPhase, hy]) (fun _ _ => by rw [h2])
      ⟨by have := last_le sh.group.profile; omega, e2 ▸ hl, M', e1 ▸ e2 ▸ ap, ?_⟩ (fun h' hh' c y hy => ?_) (fun κ hκ => ?_) fun y n hy => ?_
    · rw [if_neg (by omega)]; simp [h1, Book.setPhase, phase, e3, e4]
    · rw [h3, if_neg (by rintro (z | ⟨_, rfl⟩); exacts [apart h' hh' c y hy z, not_kit hy]), (r₂.items h' hh' c).2.1 y hy, hold_flown r₂.apart e']
      by_cases z : h'.state = .bound a.key
      · rw [if_pos z, z, hold_own r₂.apart e', if_neg (by simp [hx]; omega), if_neg (by omega)]
      · rw [if_neg z]
    · rw [h3, if_neg (by rintro (z | ⟨c, z⟩); exacts [not_kit z, (free c).2.2 κ hκ (Item.kit.inj z)]), (r₂.kits κ hκ).2]
    · rw [h3, if_neg, hy]
      rintro (z | ⟨c, rfl⟩)
      · simp [bound y z] at hy
      · simp [(free c).1] at hy
  rw [takes_one, st]
  simp only [Book.act, ph, v', blocks]
  rw [if_pos ⟨fun b c => bound _ ((blocks _).1 ⟨b, c, rfl⟩), fun c => (free c).2.1⟩]
  simp only [always_map, always_bind, Accepted, Option.isSome_some, true_and]
  refine fun ψ => always_ite (fun _ _ => ?_) ?_ <;> exact ends _ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl fun y => by simp [Book.setPhase, Book.mark]

/-- The first step of a release: the book accepts it, spends the nonce, closes the attempt and records the view. -/
theorem takes_release (f : Fits η sh j C) (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) (hx : a.flight = some x)
    (hw : x.waits = false) (hs : x.sent = stages sh.group.profile) {h : Kept} (sp : m.spend i 0 = some (h, m')) {P : Book π → Prop}
    (ends : ∀ B' M', Approves sh M' x.message x.view.mu → Still B B' → B'.phase = (B.close j (nameOf η a.key)).phase →
      B'.releases (nameOf η a.key) j = some (view η sh M' x) → (∀ y ≠ nameOf η a.key, B'.releases y j = B.releases y j) →
      (∀ y, B'.held j y = if Stands η sh h y then some .spent else (B.close j (nameOf η a.key)).held j y) → P B') :
    Takes C N [.act (η.batch a.key.1) (.release a.key.2 j)] B P := by
  have ha := List.mem_of_getElem? e
  obtain ⟨_, q, -, hq, -, st⟩ := r.act (C := C) (N := N) ha
  obtain ⟨-, -, M', ap, ph⟩ := r.flies e hx
  obtain ⟨part, nm, -, -, -, -, bound, -⟩ := r.spent f e hx hs.le sp
  have req := ((r.attempts a ha).request q hq).1
  rw [if_neg (by omega)] at ph
  simp only [phase, hw, hs, lt_irrefl, nameOf, Bool.false_eq_true, if_false] at ph
  have nonce (y : Item π) : y = .nonce (q.nonce a.key.2) ↔ Stands η sh h y := by
    unfold Stands
    cases c : h.item with
    | Block z => simp [c, partOf] at part
    | Nonce => rw [req, nm]
  rw [takes_one, st]
  simp only [Book.act, ph, nonce]
  rw [if_pos (show _ = some (Hold.bound (η.batch a.key.1, a.key.2)) from bound _ ((nonce _).1 rfl))]
  simp only [always_map, Accepted, Option.isSome_some, true_and]
  have held (y : Item π) : ((B.mark j (Stands η sh h) .spent).close j (nameOf η a.key)).held j y =
      if Stands η sh h y then some .spent else (B.close j (nameOf η a.key)).held j y := by
    by_cases c : Stands η sh h y <;> simp [Book.close, Book.mark, Book.setPhase, c]
  refine always_ite (fun t => ?_) ?_
  · show P (if t then _ else _)
    split_ifs <;> exact ends _ M' ap ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [nameOf]) (fun y hy => by simp [show y ≠ (η.batch a.key.1, a.key.2) from hy]) held
  · exact ends _ M' ap ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [nameOf]) (fun y hy => by simp [show y ≠ (η.batch a.key.1, a.key.2) from hy]) held
/-- In the first kind the signer still owes Answer. -/
theorem takes_open_first (f : Fits η sh j C) (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) (hx : a.flight = some x)
    (hw : x.waits = false) (hs : x.sent = stages sh.group.profile) {h : Kept} (sp : m.spend i 0 = some (h, m'))
    (more : x.sent + 1 ≠ lastStep sh.group.profile) : Takes C N [.act (η.batch a.key.1) (.release a.key.2 j)] B
      (InBook η sh j id (flown m' i { x with sent := x.sent + 1, waits := true }) w) := by
  obtain ⟨-, -, r', att, -, -, bound, apart⟩ := r.spent f e hx hs.le sp
  have e' : m'.attempts[i]? = some a := att ▸ e
  refine takes_release f r e hx hw hs sp fun B' M' ap s h1 h2 h3 h4 => r'.fly f e' s (fun y hy => by simp [h1, Book.close, Book.setPhase, Book.mark, hy]) h3
    ⟨by have := last_le sh.group.profile; simp only; omega, (r.flies e hx).2.1, M', ap, ?_⟩ (fun h' hh' c y hy => ?_) (fun κ hκ => ?_) fun y n hy => ?_
  · rw [if_pos (by simp only; omega), h2]
    simp [view, told, hw]
  · rw [h4, if_neg (apart h' hh' c y hy), close_held, (r'.items h' hh' c).2.1 y hy, hold_flown r'.apart e']
    by_cases z : h'.state = .bound a.key
    · rw [if_pos z, z, hold_own r'.apart e']
      simp [hx, hs]
    · rw [if_neg z, if_neg]
      cases c : h'.state <;> simp only [hold, reduceCtorEq, Option.some.injEq, not_false_eq_true]
      split_ifs <;> simp only [Hold.bound.injEq, not_false_eq_true]
      exact fun q => z (c.trans (congrArg _ (nameOf_inj f.batch q)))
  · rw [h4, if_neg not_kit, close_held, (r'.kits κ hκ).2]; simp
  · rw [h4, if_neg fun z => by simp [bound y z] at hy, close_held, hy]; simp
/-- In the second kind the attempt closes. -/
theorem takes_release_last (f : Fits η sh j C) (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) (hx : a.flight = some x)
    (hw : x.waits = false) (hs : x.sent = stages sh.group.profile) {h : Kept} (sp : m.spend i 0 = some (h, m')) :
    Takes C N [.act (η.batch a.key.1) (.release a.key.2 j)] B (InBook η sh j id (m'.close i) w) := by
  obtain ⟨-, -, r', att, -, -, bound, apart⟩ := r.spent f e hx hs.le sp
  have e' : m'.attempts[i]? = some a := att ▸ e
  have t := thins_close r'.tied i
  have rc := r'.thin f t
  have held (y : Item π) : (shut η j B (m'.keys.filter (· ∉ (m'.close i).keys))).held j y = (B.close j (nameOf η a.key)).held j y := by
    rw [shut_held, close_held]
    refine if_congr ⟨?_, fun z => ⟨a.key, by simpa using ⟨List.mem_map_of_mem (List.mem_of_getElem? e'), close_gone r'.tied e'⟩, z⟩⟩ rfl rfl
    rintro ⟨k, hk, z⟩
    simp only [List.mem_filter, close_keys r'.tied e', decide_eq_true_eq, not_and, not_not] at hk
    exact hk.2 hk.1 ▸ z
  obtain ⟨s1, s2, s3, s4, s5⟩ := shut_rest (η := η) (j := j) (B := B) (m'.keys.filter (· ∉ (m'.close i).keys))
  refine takes_release f r e hx hw hs sp fun B' M' _ s h1 _ h3 h4 => ?_
  have s' : Still (shut η j B (m'.keys.filter (· ∉ (m'.close i).keys))) B' := ⟨s1 ▸ s.1, s2 ▸ s.2.1, s3 ▸ s.2.2.1, s4 ▸ s.2.2.2⟩
  refine rc.update _ rfl s' (fun b hb => ?_) (fun h' hh' c y hy => ?_) (fun κ hκ => ?_) fun y n hy => ?_
  · have hb' : b.key ∈ (m'.close i).keys := List.mem_map_of_mem hb
    have ne : nameOf η b.key ≠ nameOf η a.key := fun q => ((close_keys r'.tied e').1 hb').2 (nameOf_inj f.batch q)
    refine (rc.attempts b hb).same s' ?_ (by rw [h3 _ ne, s5])
    rw [shut_phase, if_neg, h1]
    · simp [Book.close, Book.setPhase, Book.mark, ne]
    · rintro ⟨k, hk, z⟩
      exact (by simpa using (List.mem_filter.1 hk).2 : k ∉ _) (nameOf_inj f.batch z ▸ hb')
  · obtain ⟨h₀, hh₀, rfl⟩ := t.items h' hh'
    rw [h4, if_neg (apart h₀ hh₀ c y hy), ← held]
    exact (rc.items _ hh' c).2.1 y hy
  · rw [h4, if_neg not_kit, ← held, (rc.kits κ hκ).2]
  · rw [held] at hy
    rw [h4, if_neg fun z => by simp [close_held, bound y z] at hy, hy]

end Refine.Serac.Model
