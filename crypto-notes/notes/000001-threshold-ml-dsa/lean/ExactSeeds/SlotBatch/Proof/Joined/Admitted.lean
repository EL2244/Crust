import ExactSeeds.SlotBatch.Statement.Met
import ExactSeeds.SlotBatch.Proof.Joined.PointsValue
/-! # After batches under Table 1, each request has slots that its party holds -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns SlotRuns.Engine
open Prep.Design (outWire outForm Makes program)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {Λ : J.D.Pattern} {node : J.D.Node → J.E.σ} {books : List J.Book}

/-- The party holds what the order of a batch gives out. -/
def Has (books : List J.Book) (b : ℕ) (y : J.D.Order) : Prop := ∀ c w o s, Wire.batch c w = some b → J.address c w = some o →
  Makes y.r o → outForm y (ring c) o ≠ none → y.slots.holds o s → Holds books c w (J.slot.symm s)
theorem has_of {x : Name} {Here} (h : Passed Λ node books x Here) : ∃ y, y.Ok ∧ y.Table Λ node ∧ Has books x.1 y ∧ Here y := by
  obtain ⟨B, hB, o, ho, y, -, ok, table, held, here⟩ := h
  refine ⟨y, ok, table, fun c w z s hb hz a b k => ?_, here⟩
  simp only [Holds, hb, Equiv.apply_symm_apply]
  refine ⟨B, hB, o, ho, z, hz, held _ _ ?_⟩
  rw [out_eq, if_pos k, ne_eq, Option.map_eq_none_iff]
  exact (if_pos a).trans_ne b

variable {y : J.D.Order} (ok : y.Ok) (table : y.Table Λ node) {x : Name} (has : Has books x.1 y)
include ok table has
/-- The wires of a test slot. -/
theorem seat_held {P : Part} {j : ℕ} (hi : x.2 < Batch.made y.r P) (hj : j < (J.D.lay P).slots) :
    (∃ t, (∀ h < P.height, Holds books .short (.a x P j h) t) ∧ ∀ i < P.width, Holds books .short (.b x P j i) t) ∧
    (∃ t, Holds books .short (.zeta x P j) t) ∧
    ∃ t, Holds books .two (.lam x P j) t ∧ (∀ h < 34, Holds books .two (.rows x P j h) t) ∧
      ∀ l < 32, Holds books .two (.columns x P j l) t := by
  have hl := seat_lt ok hi hj
  have e := below_eq hl
  have made : (J.D.lay P).slots * x.2 + j < J.D.count y.r (.mask P) :=
    (Nat.add_lt_add_left hj _).trans_le ((Nat.mul_succ ..).symm.trans_le (Nat.mul_le_mul_left _ hi))
  obtain ⟨⟨t, zeta⟩, lam, bits⟩ := table.masks P ⟨_, hl⟩
  refine ⟨⟨J.slot.symm (Λ.test y.r P (((J.D.lay P).slots * x.2 + j) / (J.D.lay P).slots) (((J.D.lay P).slots * x.2 + j) %
    (J.D.lay P).slots)), fun h hh => ?_, fun i hh => ?_⟩,
    ⟨_, has .short _ (.zeta P ⟨_, hl⟩) t rfl (by simp only [address, e]; rfl) made nofun zeta⟩,
    _, has .two _ (.lam P ⟨_, hl⟩) _ rfl (by simp only [address, e]; rfl) made nofun lam, fun h hh => ?_, fun l hh => ?_⟩
  · have he : h < 64 := hh.trans_le (by cases P <;> decide)
    exact has .short _ (.vector (P, true) ⟨_, hl⟩ ⟨h, he⟩) _ rfl (by simp only [address, e, below_eq he]; rfl) made nofun
      ((table.digits (P, true) ⟨_, hl⟩).2 _)
  · have he : i < 64 := hh.trans_le (by cases P <;> decide)
    exact has .short _ (.vector (P, false) ⟨_, hl⟩ ⟨i, he⟩) _ rfl (by simp only [address, e, below_eq he]; rfl) made nofun
      ((table.digits (P, false) ⟨_, hl⟩).2 _)
  · exact has .two _ (.table P ⟨_, hl⟩ true ⟨h, hh⟩) _ rfl (by simp only [address, e, below_eq hh]; rfl) made nofun (bits _ _)
  · have he : l < 34 := hh.trans (by decide)
    exact has .two _ (.table P ⟨_, hl⟩ false ⟨l, he⟩) _ rfl (by simp only [address, e, below_eq he]; rfl) made nofun (bits _ _)
/-- The bits of `w₁` and the places of `x`. -/
theorem low_held (hi : x.2 < y.r.attempts.length) (k : Fin (6 * 256)) :
    (∀ i, ∃ t, Holds books .two (.top x k i) t ∧ ∀ z ∈ Λ.top, J.slot t = z k i) ∧
    ∀ z ∈ Λ.spread, Holds books .long (.scaled x k) (J.slot.symm (z.1 k)) := by
  have hk : k.val < 1536 := k.2
  have made : 1536 * x.2 + k.val < J.D.count y.r .round := by change _ < 1536 * _; omega
  have hl := made.trans_le (ok.fits.1 .round).1
  have e := below_eq hl
  have d : (1536 * x.2 + k.val) % 1536 = k := (seat_div hk).2
  refine ⟨fun i => ?_, fun z hz => has .long _ (.scaled ⟨_, hl⟩) _ rfl (by simp only [address, e]; rfl) made nofun
    (by simpa only [d] using ((table.spread z hz).1 ⟨_, hl⟩).1)⟩
  have top (s) := has .two (.top x k i) (.w1 ⟨_, hl⟩ i) s rfl (by simp only [address, e]; rfl) made nofun
  rcases hz : Λ.top with _ | z
  · exact ⟨_, top _ (table.tops ⟨_, hl⟩ i).1, nofun⟩
  · refine ⟨_, top _ ((table.tops ⟨_, hl⟩ i).2 z hz), fun z' hz' => ?_⟩
    rw [Equiv.apply_symm_apply, d, Option.some.inj hz']
theorem kept_held (hi : x.2 < y.r.kept) : ∀ z ∈ Λ.spread, ∀ i, Holds books .long (.kept x i) (J.slot.symm (z.2 i)) := fun z hz i =>
  have hl : x.2 < J.D.n := hi.trans_le (ok.fits.2.2.1 .kept)
  has .long _ (.part false ⟨_, hl⟩ i) _ rfl (by simp only [address, below_eq hl]; rfl) hi nofun ((table.spread z hz).2 false _ i)
theorem fresh_held (hi : x.2 < y.r.fresh) : ∀ z ∈ Λ.spread, ∀ i, Holds books .long (.fresh x i) (J.slot.symm (z.2 (768 + i))) :=
  fun z hz i =>
  have hl : x.2 < J.D.n := hi.trans_le (ok.fits.2.2.1 .fresh)
  have ht : i.val < 512 := i.2
  have ht' : i.val < 768 := by omega
  has .long _ (.part true ⟨_, hl⟩ ⟨i, ht'⟩) _ rfl (by simp only [address, below_eq hl, below_eq ht']; rfl) ⟨hi, ht⟩ nofun
    ((table.spread z hz).2 true _ ⟨i, ht'⟩)
theorem gate_held (hi : x.2 < y.r.gates) (k : Fin (6 * 256)) :
    (∃ t, Holds books .long (.gate x k) t) ∧ ∀ z ∈ Λ.spread, Holds books .long (.gate x k) (J.slot.symm (z.1 k)) := by
  have hk : k.val < 1536 := k.2
  have made : 1536 * x.2 + k.val < 1536 * y.r.gates := by omega
  have hl := made.trans_le ok.fits.2.1
  have d : (1536 * x.2 + k.val) % 1536 = k := (seat_div hk).2
  have gate (s) := has .long (.gate x k) (.gate ⟨_, hl⟩) s rfl (by simp only [address, below_eq hl]; rfl) made
    ((if_pos made).trans_ne nofun)
  exact ⟨⟨_, gate _ (table.gates ⟨_, hl⟩).2⟩, fun z hz => gate _ (by simpa only [d] using ((table.spread z hz).1 ⟨_, hl⟩).2)⟩
omit ok table has

variable (Λ books) in
/-- The layout names slots in which the party holds the wires of an attempt with these names. -/
structure Serves (own : Part → Name) (L : Layout G.Sl) : Prop where
  top : ∀ k i, Holds books .two (.top (own .low) k i) (L.top k i) ∧ ∀ z ∈ Λ.top, J.slot (L.top k i) = z k i
  short : ∀ x : Seat Γ.σ, (∀ h < x.1.height, Holds books .short (.a (own x.1) x.1 x.2 h) (L.short x.1 x.2)) ∧
    ∀ i < x.1.width, Holds books .short (.b (own x.1) x.1 x.2 i) (L.short x.1 x.2)
  zeta : ∀ x : Seat Γ.σ, Holds books .short (.zeta (own x.1) x.1 x.2) (L.zeta x.1 x.2)
  lam : L.lam = L.table
  table : ∀ x : Seat Γ.σ, Holds books .two (.lam (own x.1) x.1 x.2) (L.table x.1 x.2) ∧
    (∀ h < 34, Holds books .two (.rows (own x.1) x.1 x.2 h) (L.table x.1 x.2)) ∧
    ∀ l < 32, Holds books .two (.columns (own x.1) x.1 x.2 l) (L.table x.1 x.2)
  nonce : ∃ t, L.nonce = (fun _ => t) ∧ (∀ i, Holds books .long (.kept (own .kept) i) t) ∧ ∀ i, Holds books .long (.fresh (own .fresh) i) t
  spread : ∀ z ∈ Λ.spread, (∀ k, L.low k = J.slot.symm (z.1 k) ∧ Holds books .long (.scaled (own .low) k) (L.low k)) ∧
    (∀ i, L.release i = J.slot.symm (z.2 i)) ∧ (∀ i, Holds books .long (.kept (own .kept) i) (J.slot.symm (z.2 i))) ∧
    ∀ i, Holds books .long (.fresh (own .fresh) i) (J.slot.symm (z.2 (768 + i)))

/-- Under such a layout the party holds each wire that a place touches, in the slot in which the place reads it. -/
theorem Serves.holds (V : G.Valid) (row : J.KeyRow Λ) {s : G.Seen} (h : Serves Λ books s.owner s.lay.1)
    (gate : ∀ k, Holds books .long (.gate s.gate k) (s.gateAt k) ∧
      ∀ z ∈ Λ.spread, Holds books .long (.gate s.gate k) (J.slot.symm (z.1 k))) :
    ∀ c x w, s.Touches c x w → Holds books c w (s.slot c x c w) := by
  have fetch {x : Seat Γ.σ} {w} (r : s.Fetches x w) : s.apart .short w = none ∧ Holds books .short w (s.lay.1.short x.1 x.2) := by
    rcases r with ⟨i, l, rfl⟩ | r
    · exact ⟨rfl, (h.short x).2 i l⟩
    · split_ifs at r <;> obtain ⟨k, rfl⟩ := r
      exacts [⟨rfl, (row.short _).2 k⟩, ⟨rfl, (row.short _).1 k⟩]
  have home {c x w} (n : s.apart c w = none) : s.slot c x c w = s.home c x := by rw [Seen.slot, n]; exact ite_self _
  obtain ⟨t, et, kept, fresh⟩ := h.nonce
  have nonce (i) : s.apart .long (s.nonceWire i) = some t ∧ Holds books .long (s.nonceWire i) t ∧
      ∀ z ∈ Λ.spread, Holds books .long (s.nonceWire i) (J.slot.symm (z.2 i)) := by
    unfold Seen.nonceWire
    split_ifs with l
    · exact ⟨by simp only [Seen.apart, et], kept _, fun z hz => (h.spread z hz).2.2.1 ⟨i, l⟩⟩
    · refine ⟨by simp only [Seen.apart, et], fresh _, fun z hz => ?_⟩
      have := (h.spread z hz).2.2.2 ⟨i - 768, by have := i.2; omega⟩
      rwa [show 768 + (i.val - 768) = i by omega] at this
  have lever {x} (p : G.packs .long x) := Option.ne_none_iff_exists'.1 (row.lever.1 (.inr ⟨x, p⟩))
  intro c x w r
  rcases c with _ | _ | _ <;> cases x
  case two.top k i => obtain rfl := r; rw [home rfl]; exact (h.top k i).1
  case two.mark x =>
    rcases r with rfl | ⟨n, l, rfl⟩ | ⟨n, l, rfl⟩
    · rw [Seen.slot, if_neg fun p => ((V.packs .two (.mark x) p).2 : False)]
      simpa only [Seen.apart, h.lam, Option.getD_some] using (h.table x).1
    · rw [home rfl]; exact (h.table x).2.1 n l
    · rw [home rfl]; exact (h.table x).2.2 n l
  case short.fetch x n => rw [home (fetch r).1]; exact (fetch r).2
  case short.shift x =>
    rcases r with rfl | ⟨n, l, rfl⟩ | r
    · rw [Seen.slot, if_neg fun p => ((V.packs .short (.shift x) p).2 : False)]; exact h.zeta x
    · rw [home rfl]; exact (h.short x).1 n l
    · rw [home (fetch r).1]; exact (fetch r).2
  case long.low k =>
    rcases r with r | rfl | ⟨k', e, rfl⟩
    · split_ifs at r with d
      · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (row.lever.1 (.inl d))
        subst r
        rw [home rfl]; exact ((h.spread z hz).1 k).2
      · obtain ⟨i, rfl⟩ := r
        rw [Seen.slot, if_neg (mt (row.lever.2.1 k) d), (nonce i).1]; exact (nonce i).2.1
    · unfold Seen.slot
      split_ifs with p
      · obtain ⟨z, hz⟩ := lever p
        rw [show s.home .long (.low k) = _ from ((h.spread z hz).1 k).1]; exact (gate k).2 z hz
      · exact (gate k).1
    · unfold Seen.slot
      split_ifs with p
      · obtain ⟨z, hz⟩ := lever p
        rw [show s.home .long (.low k) = _ from ((h.spread z hz).1 k).1]; exact (row.spread z hz).1 k k' e
      · exact row.long.2 k'
  case long.band k =>
    obtain rfl := r
    rw [Seen.slot, if_neg (row.lever.2.2 k)]; exact (gate k).1
  case long.release i =>
    unfold Seen.slot
    split_ifs with p
    · obtain ⟨z, hz⟩ := lever p
      rw [show s.home .long (.release i) = _ from (h.spread z hz).2.1 i]
      rcases r with rfl | ⟨i', e, rfl⟩
      exacts [(nonce i).2.2 z hz, (row.spread z hz).2 i i' e]
    · rcases r with rfl | ⟨i', e, rfl⟩
      · rw [(nonce i).1]; exact (nonce i).2.1
      · exact row.long.1 i'

theorem admitted : Admitted := by
  intro Γ G J Λ node books r V slots all row gates attempts
  have count (P : Part) : Γ.σ.count P = (J.D.lay P).slots := by rw [← slots]; cases P <;> rfl
  let parts (x : Name) : Name × Name := ((books[x.1]?).bind (·.req.attempts[x.2]?)).getD default
  let own (x : Name) : Part → Name | .low => x | .kept => (parts x).1 | .fresh => (parts x).2
  have layout : ∀ x ∈ r.attempts, ∃ L, Serves Λ books (own x) L := fun x hx => by
    obtain ⟨y, ok, table, has, a, -, lt, p, hp, k₁, k₂, kept, fresh⟩ := has_of (attempts x hx)
    obtain rfl : parts x = p := by simp only [parts, show _ = some p from hp, Option.getD_some]
    obtain ⟨y₁, ok₁, table₁, has₁, lt₁⟩ := has_of k₁
    obtain ⟨y₂, ok₂, table₂, has₂, lt₂⟩ := has_of k₂
    have seat (P : Part) (j : ℕ) (hj : j < Γ.σ.count P) := (show ∃ y : J.D.Order, y.Ok ∧ y.Table Λ node ∧ Has books (own x P).1 y ∧
        (own x P).2 < Batch.made y.r P by
      cases P
      exacts [⟨y, ok, table, has, lt⟩, ⟨y₁, ok₁, table₁, has₁, lt₁⟩, ⟨y₂, ok₂, table₂, has₂, lt₂⟩]).elim
        fun _ h => seat_held h.1 h.2.1 h.2.2.1 h.2.2.2 (count P ▸ hj)
    have : Inhabited G.Sl := ⟨G.base⟩
    choose! short hs using fun P j hj => (seat P j hj).1
    choose! zeta hz using fun P j hj => (seat P j hj).2.1
    choose! bits hb using fun P j hj => (seat P j hj).2.2
    choose top ht using fun k => (low_held ok table has lt k).1
    refine ⟨⟨top, short, zeta, bits, bits, fun _ => J.slot.symm (y.slots.carried a),
      fun k => Λ.spread.elim G.base fun z => J.slot.symm (z.1 k), fun i => Λ.spread.elim G.base fun z => J.slot.symm (z.2 i)⟩,
      ht, fun z => hs _ _ z.2.2, fun z => hz _ _ z.2.2, rfl, fun z => hb _ _ z.2.2, ⟨_, rfl, kept, fresh⟩, fun z hz => ?_⟩
    have e : Λ.spread = some z := hz
    simp only [e, Option.elim_some]
    exact ⟨fun k => ⟨trivial, (low_held ok table has lt k).2 z hz⟩, fun _ => trivial, kept_held ok₁ table₁ has₁ lt₁ z hz,
      fresh_held ok₂ table₂ has₂ lt₂ z hz⟩
  have gate : ∀ x ∈ r.gates, ∀ k, (∃ t, Holds books .long (.gate x k) t) ∧
      ∀ z ∈ Λ.spread, Holds books .long (.gate x k) (J.slot.symm (z.1 k)) := fun x hx k =>
    let ⟨_, ok, table, has, lt⟩ := has_of (gates x hx); gate_held ok table has lt k
  have : Inhabited G.Sl := ⟨G.base⟩
  have : Nonempty (Layout G.Sl) := G.laid.elim fun L => ⟨L.1⟩
  choose! lay hl using layout
  choose! at' ha using fun x hx k => (gate x hx k).1
  refine ⟨⟨r.attempts.map fun x => ⟨lay x, all _⟩, r.gates.map at'⟩, fun c w t ⟨a, la, g, lg, x, touch, e⟩ => ?_, List.length_map _,
    fun z hz L hL k i => ?_⟩
  · replace la : a < r.attempts.length := la
    replace lg : g < r.gates.length := lg
    refine e ▸ Serves.holds V row ?_ (fun k => ?_) c x w touch
    · convert hl _ (List.getElem_mem la) using 1
      · funext P
        cases P <;> simp [Seen.owner, Mem.first, own, parts, List.getElem?_eq_getElem la, Option.bind_map, comp_def]
      · simp [Mem.first, List.getElem?_eq_getElem la]
    · have m := List.getElem_mem lg
      simp only [Mem.first, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lg, Option.map_some,
        Option.getD_some]
      exact ⟨ha _ m k, (gate _ m k).2⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hL
    exact ((hl x hx).top k i).2 z hz
end ExactSeeds.SlotBatch.Joined.Proof
