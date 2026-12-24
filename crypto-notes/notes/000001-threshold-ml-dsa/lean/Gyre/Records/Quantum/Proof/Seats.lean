import Gyre.Records.Quantum.Proof.Values
import Gyre.Records.Quantum.Proof.FormatRead
/-! # Records, their members and numbers, tasks, slots and links -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Reading
variable {p : Setup} {π : Primitives} {z : Seeds p.N π} {l l' : Log p π}

theorem same (hc : ¬ Clash l) {a b d} (ha : (a, d) ∈ l) (hb : (b, d) ∈ l) : a = b := by
  by_contra h; exact hc ⟨_, ha, .inr ⟨_, hb, h, rfl⟩⟩
theorem nonzero (hc : ¬ Clash l) {a} (ha : (a, 0) ∈ l) : False := hc ⟨_, ha, .inl rfl⟩
theorem Clash.mono (h : Clash l) (s : l ⊆ l') : Clash l' :=
  let ⟨a, ha, e⟩ := h; ⟨a, s ha, e.imp id fun ⟨b, hb, e⟩ => ⟨b, s hb, e⟩⟩

/-! ## Seats -/
section Seats
variable {pub : Public p.N π} {f T : ℕ} {ids : List π.sig.PK} {c : Committee p} {i j : Party p}
theorem num_pos (ok : c.Ok) (hj : j ∈ c.members) : 0 < num c j := Nat.pos_of_ne_zero fun e => ok.2.2.2.2.2 j hj ((ZMod.val_eq_zero _).1 e)
theorem everyone_length (c : Committee p) : (everyone c).length = #c.members := ordered_length c c.members
/-- An honest party sits at its key. A corrupt one sits by place, at a key that is no honest party's. -/
theorem seat_some {k} (h : seat pub ids k = some j) : ∃ v, ids[k]? = some v ∧ (j ∉ p.C ∧ pub j = v ∨ j ∈ p.C ∧ ∀ l ∉ p.C, pub l ≠ v) := by
  obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨v, hv, ?_⟩
  rcases a : (List.finRange p.N).find? fun j => j ∉ p.C ∧ pub j = v with _ | l <;> rw [a] at e
  · exact .inr ⟨mem_toList.1 (List.mem_of_getElem? e), fun l hl z => by simpa [hl, z] using List.find?_eq_none.1 a l (List.mem_finRange _)⟩
  · cases e; exact .inl (by simpa using List.find?_some a)
theorem seats_point (hj : j ∈ (seats pub f T ids).members) :
    ∃ k < ids.length, seat pub ids k = some j ∧ (seats pub f T ids).point j = (k + 1 : ℕ) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hj).2
  exact ⟨k, List.mem_range.1 (List.mem_of_find?_eq_some e), by simpa using List.find?_some e, by simp only [seats, e, Option.elim_some]⟩
theorem members_lt (ok : c.Ok) : #c.members < q := by
  have := card_le_card_of_injOn (s := c.members) (t := Ioo 0 q) (num c)
    (fun j hj => mem_coe.2 (mem_Ioo.2 ⟨num_pos ok hj, ZMod.val_lt _⟩)) fun _ a _ b => num_same ok a b
  rw [Nat.card_Ioo] at this
  exact this.trans_lt (by norm_num)
/-- If each place has a member of its own, then a member sits at its number. -/
theorem seat_num (ok : (seats pub f T ids).Ok) (len : #(seats pub f T ids).members = ids.length) (hj : j ∈ (seats pub f T ids).members) :
    seat pub ids (num (seats pub f T ids) j - 1) = some j ∧ num (seats pub f T ids) j ≤ ids.length := by
  obtain ⟨k, lt, s, e⟩ := seats_point hj
  have := members_lt ok
  rw [num, e, ZMod.val_natCast_of_lt (by omega), Nat.add_sub_cancel]
  exact ⟨s, lt⟩
/-- Each member has a seat if the committee is not larger than the number of seats. -/
theorem seat_isSome (ok : c.Ok) (h : p.T ≤ π.seats) (hi : i ∈ c.members) : (seatOf π c i).isSome := by
  have : #{j ∈ c.members | j < i} < π.seats :=
    (card_lt_card ((filter_ssubset (p := (· < i))).2 ⟨i, hi, lt_irrefl i⟩)).trans_le (ok.1.trans h)
  rw [seatOf, dif_pos ⟨hi, this⟩]; rfl
end Seats

/-! ## Slots and links -/
theorem slot_some {σ : Drawn p π} {P a} (h : σ.slot P = some a) : ∃ x, σ[a.val]? = some x ∧ P x := by
  simpa using List.find?_some h
theorem slot_none {σ : Drawn p π} {P} (h : σ.slot P = none) (a : Slot π) {x} (hx : σ[a.val]? = some x) : ¬ P x := fun q => by
  simpa [hx, q] using List.find?_eq_none.1 h a (List.mem_finRange _)
theorem uniformKey_link (t : Tag π.seats) (s : Slot π) : uniformKey True z s (z.link t s).1 = some (linkV z t s).2 := by
  have : (uniformKey True z s (z.link t s).1).isSome := by
    simp only [uniformKey, Option.isSome_map, List.find?_isSome]
    exact ⟨t, List.mem_finRange _, by simp⟩
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 this
  rw [linkV, hK]; rfl
/-- The slot of a link finds the key of the link. -/
theorem opensAt_link (t : Tag π.seats) (s : Slot π) : opensAt z s (linkV z t s).1 = (linkV z t s).2 := by
  rw [opensAt, show (linkV z t s).1 = (z.link t s).1 from rfl, uniformKey_link]; rfl
/-- The key of a link is the hidden key of its ciphertext. -/
theorem secret_link (hz : Apart z) (t : Tag π.seats) (s : Slot π) : secret z (linkV z t s).1 = some (linkV z t s).2 := by
  have no (a : Slot π) {K} (h : uniformKey True z a (z.link t s).1 = some K) : a = s := by
    obtain ⟨t', ht, -⟩ := Option.map_eq_some_iff.1 h
    exact hz.2 t' a t s (by simpa using List.find?_some ht)
  show secret z (z.link t s).1 = _
  rcases e : secret z (z.link t s).1 with _ | K
  · have := List.findSome?_eq_none_iff.1 e s (List.mem_finRange _)
    rw [uniformKey_link] at this; cases this
  · obtain ⟨a, -, h⟩ := List.exists_of_findSome?_eq_some e
    cases no a h; rw [← h, uniformKey_link]
theorem find_disk (s : State p π) (i a) : find (s.disk.map (·.1)) i a = (s.stored i a).map (·.1) := List.find?_map
theorem stored_some {s : State p π} {i a k} (h : s.stored i a = some k) : k ∈ s.disk ∧ k.1.party = i ∧ k.1.name = a :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-! ## Records -/
variable [Inhabited π.kem.EK] {c c' : Record p π} {u u' a a' : Digest} {i j : Party p}
theorem Seated.com {pub : Public p.N π} (h : Seated pub c) : c.com = seats pub c.f c.T c.ids := congrArg (·.com) h
theorem seated_sheet (pub : Public p.N π) (s : Sheet π) : Seated pub (s.seated pub) := rfl
/-- One digest names one record. -/
theorem record_eq (hc : ¬ Clash l) (s : Seated z.public c) (s' : Seated z.public c')
    (h₁ : (.purpose c.label c.origin c.parent c.f c.T c.ids, u) ∈ l) (h₂ : (.record u c.links, a) ∈ l)
    (k₁ : (.purpose c'.label c'.origin c'.parent c'.f c'.T c'.ids, u') ∈ l) (k₂ : (.record u' c'.links, a) ∈ l) : c = c' ∧ u = u' := by
  obtain ⟨rfl, e⟩ := Node.record.inj (same hc h₂ k₂)
  have e' := Node.purpose.inj (same hc h₁ k₁)
  refine ⟨?_, rfl⟩
  rw [s, s']
  congr 1
  obtain ⟨⟨⟩⟩ := c; obtain ⟨⟨⟩⟩ := c'
  simp_all
namespace Named
theorem mono (h : Named z l c u a) (s : l ⊆ l') : Named z l' c u a := { h with purpose := s h.purpose, record := s h.record }
theorem eq (hc : ¬ Clash l) (h : Named z l c u a) (h' : Named z l c' u' a) : c = c' ∧ u = u' :=
  record_eq hc h.seated h'.seated h.purpose h.record h'.purpose h'.record
/-- One purpose names one committee. -/
theorem com_eq (hc : ¬ Clash l) (h : Named z l c u a) {label origin parent f T ids} (k : (.purpose label origin parent f T ids, u) ∈ l) :
    c.com = seats z.public f T ids ∧ c.parent = parent := by
  obtain ⟨-, -, e, rfl, rfl, rfl⟩ := Node.purpose.inj (same hc h.purpose k)
  exact ⟨h.seated.com, e⟩
theorem digests {T : Table p π} (hl : ∀ e ∈ l, e.2 = T.hash e.1) (h : Named z l c u a) : u = purposeV T c ∧ a = recordV T c := by
  have e : u = purposeV T c := hl _ h.purpose
  exact ⟨e, (hl _ h.record).trans (by rw [e]; rfl)⟩
variable (h : Named z l c u a)
include h
theorem place (hj : j ∈ c.com.members) : seat z.public c.ids (num c.com j - 1) = some j ∧ num c.com j ≤ c.ids.length := by
  have len := congrArg List.length h.ids
  rw [List.length_map, List.length_map, everyone_length] at len
  have ok := h.ok
  rw [h.seated.com] at ok len hj ⊢
  exact seat_num ok len hj
theorem num_le (hj : j ∈ c.com.members) : num c.com j ≤ p.T := by
  have len := congrArg List.length h.ids
  rw [List.length_map, List.length_map, everyone_length] at len
  exact (h.place hj).2.trans (len ▸ h.ok.1)
theorem num_inj (hi : i ∈ c.com.members) (hj : j ∈ c.com.members) (e : num c.com i = num c.com j) : i = j := num_same h.ok hi hj e
theorem vk_eq (j : Party p) : c.vk j = c.ids[num c.com j - 1]? := by
  have e := congrFun (congrArg (·.vk) h.seated) j
  rw [h.seated.com]; exact e
theorem vk_honest (hj : j ∈ c.com.members) (hC : j ∉ p.C) : c.vk j = some (z.public j) := by
  obtain ⟨v, e, ⟨-, rfl⟩ | ⟨k, -⟩⟩ := seat_some (h.place hj).1
  exacts [(h.vk_eq j).trans e, absurd k hC]
theorem vk_corrupt (hj : j ∈ c.com.members) (hC : j ∈ p.C) (hi : i ∉ p.C) : c.vk j ≠ some (z.public i) := by
  obtain ⟨v, e, ⟨k, -⟩ | ⟨-, k⟩⟩ := seat_some (h.place hj).1
  exacts [absurd hC k, fun q => k i hi (Option.some.inj (q.symm.trans ((h.vk_eq j).trans e)))]
end Named

/-! ## Tasks -/
/-- Two duties for one task. A signing does not read the record that takes shares. -/
structure SameTask (d d' : Duty p π) : Prop where
  job : d.job = d'.job
  key : d.key = d'.key
  who : d.who = d'.who
  purpose : d.purpose = d'.purpose
  committee : d.committee = d'.committee
  next : (∀ a w B, d.job ≠ .sign a w B) → d.next = d'.next
section
omit [Inhabited π.kem.EK]
variable {d d' : Duty p π}
theorem SameTask.symm (h : SameTask d d') : SameTask d' d :=
  ⟨h.job.symm, h.key.symm, h.who.symm, h.purpose.symm, h.committee.symm, fun k => (h.next (h.job ▸ k)).symm⟩
theorem SameTask.moved (h : SameTask d d') {a n} (e : d.job = .reshare a n) : d.next = d'.next := h.next (by simp [e])
theorem SameTask.late (h : SameTask d d') : job' d = job' d' := by
  unfold job'; rw [← h.job, ← h.who]
  split
  · rfl
  · rfl
  · rw [h.moved ‹_›]
theorem SameTask.rows (h : SameTask d d') : d.rows = d'.rows := by
  funext M; unfold Duty.rows; rw [← h.job, ← h.who]
  cases e : d.job
  · rfl
  · rfl
  · rw [h.moved e]
theorem SameTask.kind (h : SameTask d d') : d.kind = d'.kind := by
  unfold Duty.kind; rw [← h.job, ← h.who, ← h.key]
  dsimp only
  split
  · rfl
  · rfl
  · rw [h.moved ‹_›]
theorem SameTask.num {x y : Proc p π} (h : SameTask x.duty y.duty) : x.num = y.num := funext fun i => by rw [Proc.num, Proc.num, h.who]
end
theorem Tasked.mono {d : Duty p π} (h : Tasked z l d) (s : l ⊆ l') : Tasked z l' d := by
  refine ⟨h.who.mono s, ?_⟩
  have := h.job
  split <;> rename_i e <;> simp only [e] at this
  · exact ⟨s this.1, this.2⟩
  · exact ⟨s this.1, s this.2⟩
  · obtain ⟨⟨u, e, h₁, h₂⟩, h₃, h₄⟩ := this
    exact ⟨⟨u, e, s h₁, h₂.mono s⟩, s h₃, h₄⟩
theorem Tasked.keygen {d : Duty p π} (h : Tasked z l d) {n} (e : d.job = .keygen n) : (.task (.keygen n) d.committee none none, d.task) ∈ l ∧
    d.key = (0, 0, 0) ∧ d.next = d.who ∧ d.who.origin = 0 ∧ d.who.parent = 0 ∧ d.root = 0 ∧ d.fit = d.who.com.Fit := by
  have := h.job; simpa only [e] using this
theorem Tasked.sign {d : Duty p π} (h : Tasked z l d) {a w B} (e : d.job = .sign a w B) :
    (.task (.sign a w B) d.committee (some d.key.2.2) none, d.task) ∈ l ∧ (.key d.key.1 d.key.2.1, d.key.2.2) ∈ l := by
  have := h.job; simpa only [e] using this
theorem Tasked.reshare {d : Duty p π} (h : Tasked z l d) {a n} (e : d.job = .reshare a n) :
    (∃ u e, (.task (.reshare a n) d.committee (some d.key.2.2) (some e), d.task) ∈ l ∧ Named z l d.next u e) ∧
      (.key d.key.1 d.key.2.1, d.key.2.2) ∈ l ∧ d.next.origin = a ∧ d.next.parent = d.committee := by
  have := h.job; simpa only [e] using this
theorem Tasked.key {d : Duty p π} (h : Tasked z l d) (e : ∀ n, d.job ≠ .keygen n) : (.key d.key.1 d.key.2.1, d.key.2.2) ∈ l := by
  cases hj : d.job
  exacts [(e _ hj).elim, (h.sign hj).2, (h.reshare hj).2.1]
/-- One digest names one task. -/
theorem Tasked.eq (hc : ¬ Clash l) {d d' : Duty p π} (h : Tasked z l d) (h' : Tasked z l d') (e : d.task = d'.task) : SameTask d d' := by
  have who (k : d.committee = d'.committee) := h.who.eq hc (k ▸ h'.who)
  have key (a : ∀ n, d.job ≠ .keygen n) (a' : ∀ n, d'.job ≠ .keygen n) (k : d.key.2.2 = d'.key.2.2) : d.key = d'.key := by
    obtain ⟨e₁, e₂⟩ := Node.key.inj (same hc (h.key a) (k ▸ h'.key a'))
    exact Prod.ext e₁ (Prod.ext e₂ k)
  cases hj : d.job <;> cases hj' : d'.job
  · have a := h.keygen hj; have b := h'.keygen hj'
    obtain ⟨k₁, k, -⟩ := Node.task.inj (same hc a.1 (e ▸ b.1))
    exact ⟨hj.trans (k₁.trans hj'.symm), a.2.1.trans b.2.1.symm, (who k).1, (who k).2, k, fun _ => by rw [a.2.2.1, b.2.2.1, (who k).1]⟩
  · cases same hc (h.keygen hj).1 (e ▸ (h'.sign hj').1)
  · obtain ⟨_, _, b, -⟩ := (h'.reshare hj').1; cases same hc (h.keygen hj).1 (e ▸ b)
  · cases same hc (h.sign hj).1 (e ▸ (h'.keygen hj').1)
  · obtain ⟨k₁, k, k₂, -⟩ := Node.task.inj (same hc (h.sign hj).1 (e ▸ (h'.sign hj').1))
    exact ⟨hj.trans (k₁.trans hj'.symm), key (by simp [hj]) (by simp [hj']) (Option.some.inj k₂), (who k).1, (who k).2, k,
      fun n => (n _ _ _ hj).elim⟩
  · obtain ⟨_, _, b, -⟩ := (h'.reshare hj').1; cases same hc (h.sign hj).1 (e ▸ b)
  · obtain ⟨_, _, a, -⟩ := (h.reshare hj).1; cases same hc a (e ▸ (h'.keygen hj').1)
  · obtain ⟨_, _, a, -⟩ := (h.reshare hj).1; cases same hc a (e ▸ (h'.sign hj').1)
  · obtain ⟨_, _, a, N⟩ := (h.reshare hj).1; obtain ⟨_, _, b, N'⟩ := (h'.reshare hj').1
    obtain ⟨k₁, k, k₂, k₃⟩ := Node.task.inj (same hc a (e ▸ b))
    cases k₃
    exact ⟨hj.trans (k₁.trans hj'.symm), key (by simp [hj]) (by simp [hj']) (Option.some.inj k₂), (who k).1, (who k).2, k,
      fun _ => (N.eq hc N').1⟩
end Gyre.Records.Typed.Lifted
