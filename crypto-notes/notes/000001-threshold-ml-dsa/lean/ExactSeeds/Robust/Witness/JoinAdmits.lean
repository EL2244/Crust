import ExactSeeds.Robust.Witness.JoinSetup
/-! # A party that holds the outputs of its batches admits runs on them

Attempt `i` of each batch has one layout, whether its kept part is new or carried. Its residues and gate `i` stand in slot `i % 9`. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Nine
open Classical Finset Function Common Join Setup
open SlotBatch.Witness (Eight slot)
open SlotBatch.Witness.Full (request made_le)
open SlotBatch.Prep.Design (program outForm Makes)
open ExactSeeds.Witness (layouts)
open Shares (Rg Wire)

variable {admits : Bytes → Prop} {cap span : ℕ} {κ : Eight} {A : Mat} {books : List (setup admits cap span κ A).Book}
variable (admits cap span κ) in
/-- The slots in which attempt `i` reads its bits and its wires modulo `p`. -/
def lay (i : ℕ) : (engine admits cap span κ).Lay :=
  ⟨⟨fun k e => slot (4 * k + e), fun _ j => slot (i + j), fun _ j => slot (i + j), fun _ _ => slot i, fun _ _ => slot i⟩, trivial⟩
variable (books) in
/-- The party holds the sharing of the wire in the slot. -/
def Holds (c : Rg) (w : Wire c) (t : Fin 9) : Prop := ∃ b ∈ Shares.Wire.batch c w, ∃ B ∈ books[b]?, ∃ o ∈ B.out,
  ∃ y ∈ (setup admits cap span κ A).address c w, o.held (ring c) (y, t) ≠ none
variable (books) in
/-- The party holds all outputs of its batch `n`, which ran on the first or on the second request. -/
def Has (n : ℕ) (b : Bool) : Prop := ∃ B ∈ books[n]?, ∃ o ∈ B.out, ∃ rid, ∀ s z, (program (order κ A b rid)).out s z ≠ none → o.held s z ≠ none

theorem below_eq {n l : ℕ} (h : l < n) : below n l = some ⟨l, h⟩ := dif_pos h
theorem seat_div {m i j : ℕ} (hj : j < m) : (m * i + j) / m = i ∧ (m * i + j) % m = j :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩
variable {b : Bool} {x : Name} (has : Has books x.1 b)
include has
theorem Has.holds (c w o t) (hb : Shares.Wire.batch c w = some x.1) (ho : (setup admits cap span κ A).address c w = some o)
    (made : Makes (D := SlotBatch.Witness.Full.design κ A) (request b) o) (form : ∀ rid, outForm (order κ A b rid) (ring c) o ≠ none)
    (at' : (slots κ A (request b)).holds o t) : Holds books c w t := by
  obtain ⟨B, hB, y, hy, rid, held⟩ := has
  exact ⟨_, hb, B, hB, y, hy, o, ho,
    held _ _ ((SlotBatch.Prep.Proof.sharings _ _ (order κ A b rid) _ _ _).1.2 ⟨at', (if_pos made).trans_ne (form rid)⟩)⟩
/-- The wires of a test slot. -/
theorem Has.seat {P : Part} {j : ℕ} (hi : x.2 < Batch.made (request b) P) (hj : j < (layouts P).slots) :
    (∀ h < P.height, Holds books .short (.a x P j h) (slot (x.2 + j))) ∧ (∀ i < P.width, Holds books .short (.b x P j i) (slot (x.2 + j))) ∧
    Holds books .short (.zeta x P j) (slot (x.2 + j)) ∧ Holds books .two (.lam x P j) (slot x.2) ∧
    (∀ h < 34, Holds books .two (.rows x P j h) (slot x.2)) ∧ ∀ l < 32, Holds books .two (.columns x P j l) (slot x.2) := by
  have made : (layouts P).slots * x.2 + j < (layouts P).slots * Batch.made (request b) P :=
    (Nat.add_lt_add_left hj _).trans_le ((Nat.mul_succ ..).symm.trans_le (Nat.mul_le_mul_left _ hi))
  have hl : (layouts P).slots * x.2 + j < 55575 := made.trans_le (((order_ok κ A b 0).fits.1 (.mask P)).1)
  have e : below (setup admits cap span κ A).D.n (((setup admits cap span κ A).D.lay P).slots * x.2 + j) = some ⟨_, hl⟩ := below_eq hl
  obtain ⟨d, m⟩ := seat_div (i := x.2) hj
  have short : slot (x.2 + j) = slot (((layouts P).slots * x.2 + j) / (layouts P).slots + ((layouts P).slots * x.2 + j) % (layouts P).slots) := by
    rw [d, m]
  have bits : slot x.2 = slot (((layouts P).slots * x.2 + j) / (layouts P).slots) := by rw [d]
  refine ⟨fun h hh => ?_, fun i hh => ?_, has.holds .short _ (.zeta P ⟨_, hl⟩) _ rfl (by simp only [address, e]; rfl) made (fun _ => nofun) short,
    has.holds .two _ (.lam P ⟨_, hl⟩) _ rfl (by simp only [address, e]; rfl) made (fun _ => nofun) bits, fun h hh => ?_, fun l hh => ?_⟩
  · have he : h < 64 := hh.trans_le (by cases P <;> decide)
    exact has.holds .short _ (.vector (P, true) ⟨_, hl⟩ ⟨h, he⟩) _ rfl (by simp only [address, e, below_eq he]; rfl) made (fun _ => nofun) short
  · have he : i < 64 := hh.trans_le (by cases P <;> decide)
    exact has.holds .short _ (.vector (P, false) ⟨_, hl⟩ ⟨i, he⟩) _ rfl (by simp only [address, e, below_eq he]; rfl) made (fun _ => nofun) short
  · exact has.holds .two _ (.table P ⟨_, hl⟩ true ⟨h, hh⟩) _ rfl (by simp only [address, e, below_eq hh]; rfl) made (fun _ => nofun) bits
  · have he : l < 34 := hh.trans (by decide)
    exact has.holds .two _ (.table P ⟨_, hl⟩ false ⟨l, he⟩) _ rfl (by simp only [address, e, below_eq he]; rfl) made (fun _ => nofun) bits
theorem Has.top (hi : x.2 < 36) (k : Fin (6 * 256)) (i : Fin 4) : Holds books .two (.top x k i) (slot (4 * k + i)) := by
  have hk : k.val < 1536 := k.2
  have hl : 1536 * x.2 + k.val < 55575 := by omega
  have e : below (setup admits cap span κ A).D.n (1536 * x.2 + k.val) = some ⟨_, hl⟩ := below_eq hl
  refine has.holds .two _ (.w1 ⟨_, hl⟩ i) _ rfl (by simp only [address, e]; rfl) (show 1536 * x.2 + k.val < 1536 * 36 by omega)
    (fun _ => nofun) (.inr ?_)
  rw [(seat_div hk).2]
theorem Has.gate (hi : x.2 < 36) (k : Fin (6 * 256)) : Holds books .long (.gate x k) (slot x.2) := by
  have hk : k.val < 1536 := k.2
  have made : 1536 * x.2 + k.val < 1536 * 36 := by omega
  have hl : 1536 * x.2 + k.val < 55575 := by omega
  have e : below (setup admits cap span κ A).D.n (1536 * x.2 + k.val) = some ⟨_, hl⟩ := below_eq hl
  exact has.holds .long _ (.gate ⟨_, hl⟩) _ rfl (by simp only [address, e]; rfl) made (fun _ => (if_pos made).trans_ne nofun)
    (congrArg slot (seat_div hk).1.symm)
theorem Has.fresh (hi : x.2 < 36) (i : Fin (2 * 256)) : Holds books .long (.fresh x i) (slot x.2) := by
  have ht : i.val < 512 := i.2
  have ht' : i.val < 768 := by omega
  have hl : x.2 < 55575 := by omega
  have e : below (setup admits cap span κ A).D.n x.2 = some ⟨_, hl⟩ := below_eq hl
  exact has.holds .long _ (.part true ⟨_, hl⟩ ⟨i, ht'⟩) _ rfl (by simp only [address, e, below_eq ht']; rfl) ⟨hi, ht⟩ (fun _ => nofun) rfl
omit has
theorem Has.kept (has : Has books x.1 false) (hi : x.2 < 36) (i : Fin (3 * 256)) : Holds books .long (.kept x i) (slot x.2) := by
  have hl : x.2 < 55575 := by omega
  have e : below (setup admits cap span κ A).D.n x.2 = some ⟨_, hl⟩ := below_eq hl
  exact has.holds .long _ (.part false ⟨_, hl⟩ i) _ rfl (by simp only [address, e]; rfl) hi (fun _ => nofun) rfl

/-- Each wire that a place touches, but the gate, is held in the slot in which the place reads it. -/
theorem serves {s : (engine admits cap span κ).Seen} {m n i : ℕ} (lt : i < 36) (own : Has books m b) (first : Has books n false)
    (name : s.name = (m, i)) (kept : s.kept = (n, i)) (fresh : s.fresh = (m, i)) (l : s.lay = lay admits cap span κ i) (t : s.slot = slot i)
    (c y w) (touch : Touches s c y w) : (∃ k, (⟨c, w⟩ : Σ c, Wire c) = ⟨.long, .gate s.gate k⟩ ∧ s.home c y = s.slot) ∨
      Holds books c w ((s.apart c w).getD (s.home c y)) := by
  have seat (z : Shares.Seat design) := (show (s.owner z.1).2 = i ∧ ∃ b, Has books (s.owner z.1).1 b ∧ i < Batch.made (request b) z.1 by
    obtain ⟨P, -⟩ := z
    cases P <;> simp only [Engine.Seen.owner, name, kept, fresh, true_and]
    exacts [⟨b, own, lt⟩, ⟨false, first, lt⟩, ⟨b, own, lt⟩]).elim fun e h => h.elim fun _ h => by
      have := h.1.seat (e ▸ h.2) (j := z.2) (by obtain ⟨P, j⟩ := z; cases P <;> exact j.2)
      rwa [e] at this
  have nonce {w : Wire .long} (h : (∃ i, w = .kept s.kept i) ∨ ∃ i, w = .fresh s.fresh i) : Holds books .long w s.slot := by
    rw [t, kept, fresh] at *
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    exacts [Has.kept (x := (n, i)) first lt _, Has.fresh (x := (m, i)) own lt _]
  rcases c with _ | _ | _ <;> cases y
  case two.top k e =>
    obtain rfl := touch
    simp only [Engine.Seen.apart, Engine.Seen.home, l, name]
    exact .inr (Has.top (x := (m, i)) own lt k e)
  case two.mark z =>
    rcases touch with rfl | ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩ <;> simp only [Engine.Seen.apart, Engine.Seen.home, l]
    exacts [.inr (seat z).2.2.2.1, .inr ((seat z).2.2.2.2.1 h hh), .inr ((seat z).2.2.2.2.2 h hh)]
  case short.fetch z h =>
    obtain ⟨j, hj, rfl⟩ := touch
    simp only [Engine.Seen.apart, Engine.Seen.home, l]
    exact .inr ((seat z).2.1 j hj)
  case short.shift z =>
    rcases touch with rfl | ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩ <;> simp only [Engine.Seen.apart, Engine.Seen.home, l]
    exacts [.inr (seat z).2.2.1, .inr ((seat z).1 h hh), .inr ((seat z).2.1 h hh)]
  case long.low k =>
    rcases touch with h | h | rfl
    exacts [.inr (nonce (.inl h)), .inr (nonce (.inr h)), .inl ⟨k, rfl, rfl⟩]
  case long.band k => exact .inl ⟨k, congrArg _ touch, rfl⟩
  case long.release k => exact .inr (nonce touch)

/-- A request is admitted if its attempts and gates come from such batches, and it names the slots of their numbers. -/
theorem admits_of (r : Request (wide admits))
    (attempts : ∀ x ∈ r.attempts, x.2 < 36 ∧ ∃ b n, Has books x.1 b ∧ Has books n false ∧
      (books[x.1]?).bind (·.req.attempts[x.2]?) = some ((n, x.2), (x.1, x.2)))
    (gates : ∀ x ∈ r.gates, x.2 < 36 ∧ ∃ b, Has books x.1 b) (hs : ∀ a < r.attempts.length, r.slot a = slot (r.name a).2)
    (hg : ∀ g < r.gates.length, r.gateSlot g = slot (r.gates.getD g default).2) :
    Admits books r (r.attempts.map fun x => lay admits cap span κ x.2) := by
  rintro c w t ⟨a, la, y, need⟩
  obtain ⟨lt, b, n, own, first, parts⟩ := attempts _ (List.getElem_mem la)
  have key (g : Name) := serves (s := { ((mem (ρ := noRule) books Notes.start).first r (r.attempts.map fun x => lay admits cap span κ x.2)
      (Classical.arbitrary _)).seen a with gate := g }) lt own first
    (by simp [Engine.Mem.first, List.getElem?_eq_getElem la])
    (by simp [Engine.Mem.first, mem, List.getElem?_eq_getElem la, Option.bind_map, comp_def, parts])
    (by simp [Engine.Mem.first, mem, List.getElem?_eq_getElem la, Option.bind_map, comp_def, parts])
    (by simp [Engine.Mem.first, List.getElem?_eq_getElem la])
    ((hs a la).trans (by rw [Request.name, List.getD_eq_getElem _ _ la])) c y w
  have moved {o o' : Option (Fin 9)} {d} (h : Holds books c w (o.getD d)) (e : o = o') (e' : o'.getD d = t) : Holds books c w t := e' ▸ e ▸ h
  rcases need with ⟨apart, touch⟩ | ⟨g, lg, apart, home, touch, same⟩
  · rcases key default touch with ⟨k, e, -⟩ | h
    · cases e
      exact nomatch apart
    · exact moved h apart rfl
  · rcases key _ touch with ⟨k, e, at'⟩ | h
    · obtain ⟨lt', b', has⟩ := gates (r.gates.getD g default) (by rw [List.getD_eq_getElem _ _ lg]; exact List.getElem_mem lg)
      have := has.gate lt' k
      rw [← hg g lg, same ⟨k, e⟩] at this
      cases e
      exact (home.symm.trans at') ▸ this
    · exact moved h apart home
end ExactSeeds.Robust.Witness.Nine
