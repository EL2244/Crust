import Refine.Yedoma.Proof.Batch.SafeNear
/-! # A pass gives items of their shapes -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

section Counts
omit X
/-- The parts of some lots whose kind has the place j. -/
def tally (j : ℕ) (l : List Lot) : ℕ := (l.map fun x => if side x.kind = j then x.count else 0).sum
def totals (o : Order) : List ℕ := [o.kept.length, o.fresh.length, o.attempts.length]
theorem share_sum {p : Profile} (hp : 0 < p.slots) (c : ℕ) : ((List.range p.slots).map fun s => (share p c s).2).sum = c := by
  have key (k : ℕ) : ((List.range k).map fun s => (share p c s).2).sum = min (upTo c p.slots * k) c := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.mul_succ]; simp [share]; omega
  have := Nat.div_add_mod (c + p.slots - 1) p.slots
  have := Nat.mod_lt (c + p.slots - 1) hp
  rw [key, upTo, Nat.mul_comm]; omega
theorem tally_lotsIn (p : Profile) (o : Order) (s j : ℕ) (hj : j < 3) : tally j (lotsIn p o s).1 = (share p (totals o)[j]! s).2 := by
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  simp only [lotsIn, List.foldl_cons, List.foldl_nil]
  rcases this with rfl | rfl | rfl <;> split_ifs <;> simp [tally, side, totals] <;> omega
theorem tally_slots {L : Layout} {n turns counts} (hp : 0 < L.profile.slots)
    (h : L.slots.map (·.1) = (List.range L.profile.slots).filter fun s => (lotsIn L.profile L.order s).1 ≠ [])
    (H : ∀ l ∈ L.slots, L.Holds n turns counts l.1 l.2) (j : ℕ) (hj : j < 3) : (L.slots.map (tally j ·.2.lots)).sum = (totals L.order)[j]! := by
  have e : L.slots.map (tally j ·.2.lots) = (L.slots.map (·.1)).map fun s => tally j (lotsIn L.profile L.order s).1 := by
    rw [List.map_map]
    refine List.map_congr_left fun l hl => ?_
    simp only [Function.comp, ← (H l hl).lots.1, tally, List.map_map]; rfl
  rw [e, h, ← share_sum hp (totals L.order)[j]!]
  generalize List.range L.profile.slots = all
  induction all with
  | nil => rfl
  | cons s all ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih, ← tally_lotsIn _ _ s j hj]
    split
    · simp
    · next h => simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_not] at h; simp [h, tally]
/-- The outputs so far: the counts k of parts and attempts, all gates, and the shapes. -/
def SoFar (p : Profile) (o : Order) (k : ℕ → ℕ) (x : Outputs) : Prop :=
  (x.kept.length = k 0 ∧ x.fresh.length = k 1 ∧ x.attempts.length = k 2 ∧ x.gates.length = o.gates) ∧
  (∀ y, some y ∈ x.kept → y.Fits p ∧ y.kind = .Kept) ∧ (∀ y, some y ∈ x.fresh → y.Fits p ∧ y.kind = .Fresh) ∧
  (∀ y, some y ∈ x.attempts → y.Fits p) ∧ ∀ y ∈ x.gates, y.Fits p
theorem each_of {α : Type} {P : α → Prop} {n : ℕ} {m : List (Option α)} (h : List.Forall₂ (fun _ z => ∀ y ∈ z, P y) (List.range n) m) :
    m.length = n ∧ ∀ y, some y ∈ m → P y :=
  let ⟨h1, h2⟩ := at_range h
  ⟨h1, fun y hy => by obtain ⟨j, hj, e⟩ := List.getElem_of_mem hy; exact h2 j hj y e⟩
end Counts

variable {E : Sight} {x : Seen} {b : Mind} {U : U32} {carried : List New} (G : Ground E x b U carried)
include G

theorem origin_fits {i} (hi : i < 256) (hU : U.val < 2 ^ b.p.n) (ho : b.o.online &&& U = b.o.online) : Stays E x (b.origin i) (·.Fits b.p) :=
  (origin_stays G i).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1 ▸ hi, h2 ▸ hU, h2 ▸ G.stands.formed.2.2.2.1, by rw [h2, h3, ho]⟩
section
variable (P : Past x) (hU : U.val < 2 ^ b.p.n) (ho : b.o.online &&& U = b.o.online) {turns counts hot zeta s l z} {good : List Bool}
  (hs : s < b.p.slots) (H : b.layout.Holds x.net turns counts s l) (hz : z ∈ l.lots) (hh : Hot b.p counts hot)
  (hζ : Residues 1021 l.masks.count zeta) (hg : good.length = (totals b.o)[side z.kind]!) (hi : z.first + z.count ≤ (totals b.o)[side z.kind]!)
include P hU ho hs H hz hh hζ hg hi
theorem parts_stay (hk : z.kind ≠ .Low) (sh : Shaped b) (hf : Full b) : Stays E x (b.parts s l z good hot zeta) fun m =>
    m.length = z.count ∧ ∀ y, some y ∈ m → y.Fits b.p ∧ y.kind = z.kind := by
  refine (Stays.mapM (fun _ o => ∀ y ∈ o, Part.Fits b.p y ∧ y.kind = z.kind) fun a ha => ?_).mono fun _ => each_of
  simp only [List.mem_range] at ha
  refine ((Stays.entry (by omega)).mono (p' := fun _ => True) fun _ _ => trivial).bind fun gd _ => ?_
  cases gd with
  | false => exact .pure nofun
  | true =>
    have c := G.stands.formed.1.2.1.counts
    have h3 : side z.kind < b.held.length := by rw [sh.1.1]; cases z.kind <;> simp [side]
    have h4 : (b.held[side z.kind].length = (totals b.o)[side z.kind]! ∧ (b.o.news z.kind).length = (totals b.o)[side z.kind]!) ∧
        (∀ h ∈ b.held[side z.kind], h.Fits b.p z.kind) ∧ (∀ n ∈ b.o.news z.kind, n ∈ b.o.kept ++ b.o.fresh) ∧
        b.o.index z.kind (z.first + a) < 256 := by
      rw [← getElem!_pos b.held _ h3]
      revert hi hk
      cases z.kind <;> intro hi hk
      · exact (hk rfl).elim
      · exact ⟨⟨sh.1.2.1, by simp [Order.news, side, totals]⟩, hf.1, fun _ h => List.mem_append_left _ (by simpa [Order.news] using h),
          by change _ ≤ b.layout.order.kept.length at hi; simp only [Order.index]; omega⟩
      · exact ⟨⟨sh.1.2.2, by simp [Order.news, side, totals]⟩, hf.2, fun _ h => List.mem_append_right _ (by simpa [Order.news] using h), by
          change _ ≤ b.layout.order.fresh.length at hi; simp only [Order.index, Mind.o]; omega⟩
    refine (near_stays G P hs H hz hh hζ ha).bind fun nr hn => (Stays.entry h3).bind ?_
    rintro _ rfl
    refine (Stays.entry (by omega)).bind fun h eh => (origin_fits G h4.2.2.2 hU ho).bind fun og hog => (Stays.entry (by omega)).bind
      fun n en => .pure ?_
    rintro _ ⟨⟩
    obtain ⟨f1, f2, f3, f4⟩ := h4.2.1 h (eh ▸ List.getElem_mem _)
    have := G.stands.formed.2.2.1.1 n (h4.2.2.1 n (en ▸ List.getElem_mem _))
    have v := G.stands.formed.1.1.sizes
    exact ⟨⟨hk, hog, by split at this <;> simp only [Mind.p] <;> omega, by split at this <;> simp only [Mind.p] at * <;> omega,
      f1, f2, f3, f4, hn⟩, rfl⟩
theorem lows_stay (hk : z.kind = .Low) : Stays E x (b.lows s l z good hot zeta) fun m => m.length = z.count ∧ ∀ y, some y ∈ m → y.Fits b.p := by
  refine (Stays.mapM (fun _ o => ∀ y ∈ o, Low.Fits b.p y) fun a ha => ?_).mono fun _ => each_of
  simp only [List.mem_range] at ha
  refine (Stays.entry (by omega)).bind fun gd _ => ?_
  cases gd with
  | false => exact .pure nofun
  | true =>
    have c := G.stands.formed.1.2.1.counts
    refine (origin_fits G (by simp [hk, side, totals, Mind.o] at hi; simp only [Order.index, Mind.o]; omega) hU ho).bind fun og hog => ?_
    cases hr : l.rounding with
    | none => exact .pure nofun
    | some r =>
      obtain ⟨z', hz', hk', -, h4, h5⟩ := H.rounding.2 r hr
      have same (y : Lot) (hy : y ∈ l.lots) (e : y.kind = .Low) : y.count = (share b.p b.o.attempts.length s).2 := by
        have := (lotsIn_mem (H.lots.1 ▸ List.mem_map_of_mem (f := Lot.bare) hy)).2.2.2.2
        simpa [Lot.bare, e, side] using congrArg Prod.snd this
      rw [same z' (List.mem_of_getLast? hz') hk', ← same z hz hk] at h5
      refine Stays.map ((near_stays G P hs H hz hh hζ ha).bind fun nr hn => (top_stays G P h4 ha h5).bind fun w hw => .pure ?_)
      rintro _ ⟨⟩
      exact ⟨hog, hw.1, hw.2, hk ▸ hn⟩
end

theorem made_stays (g) (now : x.stage = .passed) (hs : Shaped b) (hf : Full b) (hg : Residues q (b.o.gates * 1536) b.gates)
    (hU : U.val < 2 ^ b.p.n) (ho : b.o.online &&& U = b.o.online) : Stays E x (b.made g) (·.Fit b.p b.o) := by
  intro r hr
  have st := G.laws.serves.state r x hr
  have P : Past x := ⟨now, st.2.2.2.2.1 now ▸ st.2.1, st.2.2.2.2.2.1⟩
  suffices Stays E x (b.made g) (·.Fit b.p b.o) from this r hr
  obtain ⟨hsl, counts, H, hp1, hp2⟩ := G.stands.slots
  have hv := slots_le G.stands.formed.1.1
  have c := G.stands.formed.1.2.1.counts
  have hlen : b.layout.slots.length ≤ 32 := by
    have := congrArg List.length hsl
    have := List.length_filter_le (fun s => decide ((lotsIn b.layout.profile b.layout.order s).1 ≠ [])) (List.range b.layout.profile.slots)
    simp only [List.length_map, List.length_range] at *; omega
  refine (Stays.need ⟨G.stands.formed.1, hlen⟩).bind fun _ _ => (heard_stays G P).bind ?_
  rintro _ ⟨f, f', rfl, hy⟩
  refine (Stays.may ((G.below.replies _ _ _ _ _ _ G.stands hy).2 P.last)).bind fun good hgood => ?_
  refine (Stays.mapM (fun _ (y : Gate) => y.Fits b.p) fun i hi => ?_).bind fun gates hgates => (hot_stays G P hp1 hp2).bind fun hot hh => ?_
  · simp only [List.mem_range] at hi
    have := Nat.mul_le_mul_right 1536 (Nat.succ_le_of_lt hi)
    refine (Stays.need (by rw [hg.1]; exact this)).bind fun _ _ => (origin_fits G (by simp only [Order.gate, Order.index, Mind.o] at *; omega) hU ho).bind
      fun og hog => .pure ⟨hog, by simp [hg.1]; omega, fun a ha => hg.2 a (List.mem_of_mem_drop (List.mem_of_mem_take ha))⟩
  obtain ⟨g1, g2⟩ := at_range hgates
  refine (Stays.foldlM (fun i => SoFar b.p b.o fun j => ((b.layout.slots.take i).map (tally j ·.2.lots)).sum)
    ⟨⟨rfl, rfl, rfl, g1⟩, by simp, by simp, by simp, fun y hy => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy; exact g2 j hj⟩
    fun i hi out hout => ?_).mono fun out h => ?_
  swap
  · simp only [SoFar, List.take_length, tally_slots (by omega) hsl H _ (show 0 < 3 by simp), tally_slots (by omega) hsl H _ (show 1 < 3 by simp),
      tally_slots (by omega) hsl H _ (show 2 < 3 by simp)] at h
    exact h
  have hm := List.getElem_mem hi
  simp only [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]
  generalize b.layout.slots[i] = sl at hm
  obtain ⟨s, l⟩ := sl
  have Hl := H _ hm
  have hs' : s < b.p.slots := by
    have : s ∈ b.layout.slots.map (·.1) := List.mem_map_of_mem (f := (·.1)) hm
    rw [hsl] at this
    exact List.mem_range.1 (List.mem_filter.1 this).1
  refine (Stays.look fun r hr => ((G.below.deal E G.laws.serves _ x G.stands.dealing.1 (by simp [now])).1 _ r hr Hl.lines.2.2.1).2).bind
    fun zeta hζ => ?_
  have hζ' : Residues 1021 l.masks.count zeta := by
    have := Hl.lines.2.2.2.2.2.1
    simpa only [Residues, Deal.modulusOf, if_neg this] using hζ
  refine (Stays.foldlM (fun k => SoFar b.p b.o fun j => ((b.layout.slots.take i).map (tally j ·.2.lots)).sum + tally j (l.lots.take k))
    (by simpa [tally] using hout) fun k hk out ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3⟩ => ?_).mono fun out h => by simpa using h
  have hz := List.getElem_mem hk
  simp only [tally, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton] at a0 a1 a2 ⊢
  generalize l.lots[k] = z at hz
  have hi' : z.first + z.count ≤ (totals b.o)[side z.kind]! := (G.stands.formed.1.2.2 _ hm).2 z hz
  cases hk' : z.kind <;> dsimp only
  · refine (lows_stay G P hU ho hs' Hl hz hh hζ' (by simpa [hk', side, totals] using hgood.2.2) hi' hk').bind fun m ⟨m1, m2⟩ => .pure ?_
    exact ⟨⟨by simpa [side] using a0, by simpa [side] using a1, by simp [side, a2, m1]; omega, a3⟩, b0, b1,
      fun y hy => (List.mem_append.1 hy).elim (b2 y) (m2 y), b3⟩
  · refine (parts_stay G P hU ho hs' Hl hz hh hζ' (by simpa [hk', side, totals] using hgood.1) hi' (by simp [hk']) hs hf).bind
      fun m ⟨m1, m2⟩ => .pure ?_
    exact ⟨⟨by simp [side, a0, m1]; omega, by simpa [side] using a1, by simpa [side] using a2, a3⟩,
      fun y hy => (List.mem_append.1 hy).elim (b0 y) (hk' ▸ m2 y), b1, b2, b3⟩
  · refine (parts_stay G P hU ho hs' Hl hz hh hζ' (by simpa [hk', side, totals] using hgood.2.1) hi' (by simp [hk']) hs hf).bind
      fun m ⟨m1, m2⟩ => .pure ?_
    exact ⟨⟨by simpa [side] using a0, by simp [side, a1, m1]; omega, by simpa [side] using a2, a3⟩, b0,
      fun y hy => (List.mem_append.1 hy).elim (b1 y) (hk' ▸ m2 y), b2, b3⟩

end Refine.Yedoma.Proof.Batch
