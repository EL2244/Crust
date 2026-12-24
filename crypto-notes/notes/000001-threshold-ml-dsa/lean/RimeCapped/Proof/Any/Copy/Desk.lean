import RimeCapped.Proof.Any.Copy.Ledger
/-! # Any T of N: what the steps of the late box do to slots and attempts -/
noncomputable section
namespace RimeCapped.Any
open Classical Finset Function Common Row
variable {G : Sharing} {κ : Choice} {ℓ s : ℕ} {d d' : Desk G} {g : Ledger G} {i : Party G} {m n : Name G} {u : Box.Entry G}
  {c : Challenge}

namespace Desk
/-- The slot m is open, or it was never opened. -/
def Open (d : Desk G) (m : Name G) : Prop := m.2 ∈ (d.books m.1).slots
def Fresh (d : Desk G) (m : Name G) : Prop := (d.books m.1).next ≤ m.2
/-- The attempt n is not drawn yet, or its slot is open. -/
def Live (d : Desk G) (n : Name G) : Prop := ∀ u, d.entries n = some u → d.Open (n.1, u.slot)
/-- The number of responses that may still leave. -/
def spare (d : Desk G) : ℕ := ∑ i ∈ G.C.1ᶜ, RimeCapped.spare (d.books i)
abbrev booked (d : Desk G) (i : Party G) (b : Books G.ρ) : Desk G := { d with books := update d.books i b }
end Desk
/-- What holds along each run of a box. An armed attempt leads itself. -/
structure Tidy (d : Desk G) (g : Ledger G) : Prop extends Fair d.books g where
  entry : ∀ n u, d.entries n = some u →
    n.2 < (d.books n.1).att ∧ u.slot < (d.books n.1).next ∧ ((d.armed n).isSome → u.lead = some n)
/-- A step that opens no slot. -/
structure Less (d d' : Desk G) : Prop where
  opens : ∀ m, d'.Open m → d.Open m
  fresh : ∀ m, d'.Fresh m → d.Fresh m
  live : ∀ n, d'.Live n → d.Live n
  spare : d'.spare ≤ d.spare
/-- A step that closes the slot m. -/
structure Shuts (d d' : Desk G) (m : Name G) : Prop extends Less d d' where
  was : d.Open m
  now : ¬ d'.Open m
  fewer : d'.spare < d.spare
/-- A step that opens the slot m. -/
structure Opens (d d' : Desk G) (m : Name G) : Prop where
  lt : m.2 < G.ρ.Qa
  was : d.Fresh m
  now : ¬ d'.Fresh m
  opens : ∀ m', d'.Open m' → m' = m ∨ d.Open m'
  fresh : ∀ m, d'.Fresh m → d.Fresh m
  live : ∀ n, d'.Live n → d.Live n
  spare : d'.spare = d.spare

theorem Tidy.empty (F : Fit G κ ℓ) : Tidy (.empty : Desk G) (0, []) := ⟨.empty F, by simp [Desk.empty]⟩
theorem Tidy.lt (t : Tidy d g) (h : d.Open m) : m.2 < G.ρ.Qa := (t.sound m.1).lt h
theorem Tidy.used (t : Tidy d g) (h : d.Open m) : ¬ d.Fresh m := ((t.sound m.1).below _ h).not_ge
theorem spare_changed (hi : i ∉ G.C.1) {b : Books G.ρ} (hb : d'.books = update d.books i b) :
    d'.spare + RimeCapped.spare (d.books i) = d.spare + RimeCapped.spare b := by
  rw [Desk.spare, hb]; exact sum_changed RimeCapped.spare d.books (mem_holders hi) b
theorem Less.refl (d : Desk G) : Less d d := ⟨fun _ => id, fun _ => id, fun _ => id, le_rfl⟩
theorem Less.of (hb : ∀ i, (d'.books i).slots ⊆ (d.books i).slots ∧ (d'.books i).next = (d.books i).next)
    (he : ∀ n u, d.entries n = some u → ∃ u', d'.entries n = some u' ∧ u'.slot = u.slot) : Less d d' :=
  ⟨fun m h => (hb m.1).1 h, fun m h => (hb m.1).2.ge.trans h, fun n h u hu => let ⟨u', h1, h2⟩ := he n u hu; (hb n.1).1 (h2 ▸ h u' h1),
    sum_le_sum fun i _ => by rw [RimeCapped.spare, (hb i).2]; exact Nat.add_le_add_left (card_le_card (hb i).1) _⟩
theorem Shuts.of (t : Tidy d g) (hs : s ∈ (d.books i).slots) {b : Books G.ρ} (hb : d'.books = update d.books i b)
    (slots : b.slots = (d.books i).slots.erase s) (next : b.next = (d.books i).next)
    (he : ∀ n u, d.entries n = some u → ∃ u', d'.entries n = some u' ∧ u'.slot = u.slot) : Shuts d d' (i, s) := by
  refine ⟨.of (hb ▸ all_changed (R := fun x y : Books G.ρ => y.slots ⊆ x.slots ∧ y.next = x.next) (fun _ => ⟨Subset.rfl, rfl⟩)
    ⟨slots ▸ erase_subset _ _, next⟩) he, hs, by simp [Desk.Open, hb, slots], ?_⟩
  have := spare_changed (t.honest i s hs) hb
  have := card_erase_add_one hs
  simp only [RimeCapped.spare, slots, next] at *
  omega
theorem Tidy.booked (t : Tidy d g) {g' : Ledger G} {b : Books G.ρ} (h : Fair (update d.books i b) g') (att : (d.books i).att ≤ b.att)
    (next : (d.books i).next ≤ b.next) : Tidy (d.booked i b) g' :=
  have m := all_changed (R := fun x y : Books G.ρ => x.att ≤ y.att ∧ x.next ≤ y.next) (fun _ => ⟨le_rfl, le_rfl⟩) ⟨att, next⟩
  ⟨h, fun n u hu => ⟨(t.entry n u hu).1.trans_le (m n.1).1, (t.entry n u hu).2.1.trans_le (m n.1).2, (t.entry n u hu).2.2⟩⟩
theorem Tidy.opens (t : Tidy d g) (hi : i ∉ G.C.1) (o : (d.books i).MayOpen) :
    Opens d (d.booked i ((d.books i).opened 1)) (i, (d.books i).next) := by
  have opens (m : Name G) (h : (d.booked i ((d.books i).opened 1)).Open m) : m = (i, (d.books i).next) ∨ d.Open m := by
    obtain ⟨j, s⟩ := m
    by_cases e : j = i
    · subst e; simpa [Desk.Open, Books.slots_opened_one] using h
    · exact .inr (by simpa [Desk.Open, e] using h)
  refine ⟨o.1, le_rfl, by simp [Desk.Fresh, Books.opened], opens, fun m h => le_trans (all_changed
    (R := fun x y : Books G.ρ => x.next ≤ y.next) (fun _ => le_rfl) le_self_add m.1) h, fun n h u hu => (opens _ (h u hu)).resolve_left ?_, ?_⟩
  · intro e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact (t.entry n u hu).2.1.ne e
  · have := spare_changed (d' := d.booked i ((d.books i).opened 1)) hi rfl
    have := Books.card_opened (t.sound i).below 1
    have := o.1
    have : ((d.books i).opened 1).next = (d.books i).next + 1 := rfl
    simp only [RimeCapped.spare] at *
    omega
theorem kept_slot {v : Box.Entry G} (hu : d.entries n = some u) (hv : v.slot = u.slot) (m : Name G) (w : Box.Entry G)
    (hw : d.entries m = some w) : ∃ w', update d.entries n (some v) m = some w' ∧ w'.slot = w.slot := by
  by_cases e : m = n
  · subst e; exact ⟨v, update_self .., by rw [hv, Option.some.inj (hu.symm.trans hw)]⟩
  · exact ⟨w, by rwa [update_of_ne e], rfl⟩
theorem Tidy.changed (t : Tidy d g) {v : Box.Entry G} (hu : d.entries n = some u) (hv : v.slot = u.slot) (hl : v.lead = u.lead)
    {a : Name G → Option (Box.Armed G)} (ha : ∀ m, (a m).isSome → (d.armed m).isSome) :
    Tidy ⟨d.books, update d.entries n (some v), a⟩ g := by
  refine ⟨t.toFair, fun m w hw => ?_⟩
  by_cases e : m = n
  · subst e
    obtain rfl : v = w := by simpa using hw
    exact hv ▸ hl ▸ ⟨(t.entry m u hu).1, (t.entry m u hu).2.1, fun h => (t.entry m u hu).2.2 (ha m h)⟩
  · have := t.entry m w (by simpa [e] using hw)
    exact ⟨this.1, this.2.1, fun h => this.2.2 (ha m h)⟩

theorem Tidy.refined (t : Tidy d g) (hu : d.entries n = some u) (I : Places G.ρ.m) (r : Option (Vec 6 ℤ)) :
    Tidy (d.refined n u I r) g ∧ Less d (d.refined n u I r) :=
  ⟨t.changed (v := { u with refined := some (r.map (I, ·)) }) hu rfl rfl fun _ => id, .of (fun _ => ⟨Subset.rfl, rfl⟩) (kept_slot hu rfl)⟩
theorem Tidy.responded (t : Tidy d g) (hu : d.entries n = some u) (o : (d.books n.1).MayAnswer u.slot) (I : Places G.ρ.m)
    {z : Option (Box.Armed G × Pair)} (hz : z.isSome → (d.armed n).isSome) {g' : Ledger G}
    (h : Fair (update d.books n.1 ((d.books n.1).answered u.slot I c)) g') :
    Tidy (d.responded n u I c z) g' ∧ Shuts d (d.responded n u I c z) (n.1, u.slot) ∧ ¬ (d.responded n u I c z).Live n := by
  have shut : Shuts d (d.responded n u I c z) (n.1, u.slot) := .of t o.2 rfl rfl rfl (kept_slot hu rfl)
  refine ⟨(t.booked h le_rfl le_rfl).changed (v := { u with responded := true }) hu rfl rfl fun m hm => ?_, shut,
    fun l => shut.now (l { u with responded := true } (update_self ..))⟩
  rcases z with _ | z
  · exact hm
  by_cases e : m = n
  · exact e ▸ hz rfl
  · simpa [e] using hm
theorem Tidy.drawn (F : Fit G κ ℓ) (t : Tidy d g) {arm : Option (Box.Arm G)} (o : d.MayDraw i s arm) (r : G.ρ.Index × Pair) :
    Tidy (d.drawn i s arm (some r)) g ∧ Less d (d.drawn i s arm (some r)) := by
  have old (m : Name G) (w : Box.Entry G) (hw : d.entries m = some w) : m ≠ (i, (d.books i).att) := by
    rintro rfl; exact (t.entry _ w hw).1.ne rfl
  have t' := t.booked (t.toFair.drawn F o.1) le_self_add le_rfl
  refine ⟨⟨t'.toFair, fun m w hw => ?_⟩, .of (all_changed (R := fun x y : Books G.ρ => y.slots ⊆ x.slots ∧ y.next = x.next)
    (fun _ => ⟨Subset.rfl, rfl⟩) ⟨Subset.rfl, rfl⟩) fun m w hw => ?_⟩
  swap
  · simp only [Desk.drawn, update_of_ne (old m w hw), hw, Option.map_some]
    exact ⟨_, rfl, by split_ifs <;> rfl⟩
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hw
  by_cases e : m = (i, (d.books i).att)
  · subst e
    obtain rfl : (⟨s, r.1, none, none, false⟩ : Box.Entry G) = v := by simpa using hv
    refine ⟨by simp [Desk.drawn, Books.drawn], ?_, fun h => ?_⟩
    · have := (t.sound i).below s o.1.2
      split_ifs <;> simpa [Desk.drawn, Books.drawn] using this
    · rcases arm with _ | x
      · simp [Desk.drawn] at h
      · rw [if_pos ⟨x, rfl, 0, rfl⟩]
  · rw [update_of_ne e] at hv
    have := t'.entry m v hv
    refine ⟨this.1, by split_ifs <;> exact this.2.1, fun h => ?_⟩
    have h' := this.2.2 (by simpa [Desk.drawn, e] using h)
    rw [if_neg, h']
    rintro ⟨x, hx, l, rfl⟩
    rcases l.eq_zero_or_eq_succ with rfl | ⟨l, rfl⟩
    · exact e rfl
    · obtain ⟨w, hw, hl, -⟩ := (o.2 x hx).2.2.2 l
      obtain rfl : w = v := Option.some.inj (hw.symm.trans hv)
      simp [hl] at h'
end RimeCapped.Any
