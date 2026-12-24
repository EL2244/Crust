import Refine.Yedoma.Proof.Batch.FollowNear
import Refine.Yedoma.Proof.Layout.Facts
/-! # The slots of a part have their shape -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

/-- The run has passed, so all that the net names stands. -/
structure Past (x : Seen) : Prop where (stage : x.stage = .passed) (last : x.net.last ≤ x.done) (valid : SeedEngine.Valid x.net.terms)
/-- The replies of a run, which stand. -/
def Heard (x : Seen) (y : Replies) : Prop := ∃ f g, y = .of f g ∧ (Replies.of f g).Stand x.net x.done
/-- The points of one-hot vectors, by slot and size. -/
def Hot (p : Profile) (counts : ℕ → ℕ → ℕ) (hot : List (List ℕ)) : Prop :=
  hot.length = 3 * p.slots ∧ ∀ r < p.slots, ∀ k < 3, Residues 1021 (2 ^ (k + 4) * counts r k) hot[3 * r + k]!
omit X in
theorem flatten_residues {α : Type} {m n : ℕ} {l : List α} {all : List (List ℕ)} (h : List.Forall₂ (fun _ z => Residues m n z) l all) :
    Residues m (l.length * n) all.flatten := by
  induction h with
  | nil => exact ⟨by simp, by simp⟩
  | cons h _ ih => exact ⟨by simp [h.1, ih.1]; ring, fun x hx => (List.mem_append.1 hx).elim (h.2 x) (ih.2 x)⟩
omit X in
theorem degree_small (t) : 0 < SeedEngine.degreeOf t ∧ SeedEngine.degreeOf t ≤ 8 := by
  unfold SeedEngine.degreeOf SeedEngine.degree; split_ifs <;> simp
theorem strided_some {m c first step count : ℕ} {all : List (List U64)} (hm : 0 < m ∧ m ≤ 8) (hc : all.length * count < lanes)
    (hv : ∀ v ∈ all, v.length = m * ((c + 63) / 64)) (hi : ∀ i < count, first + i * step < c) :
    ∃ l ∈ strided m all first step count, l.length = m * upTo (count * all.length) 64 := by
  have : strided m all first step count = some _ := given_eq.2 ⟨⟨hm.1, hm.2, hc, fun v h i h' => by
    rw [hv v h, Nat.mul_div_cancel_left _ hm.1]; have := hi i h'; omega⟩, rfl⟩
  exact ⟨_, this, strided_length this⟩
omit X in
theorem start_le {p o s} {l : List Lot} (h : l.map Lot.bare = (lotsIn p o s).1) {x : Lot} (hx : x ∈ l) : x.start + x.lanes ≤ (lotsIn p o s).2 := by
  obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨h1, h2⟩ := lotsIn_start (p := p) (o := o) (s := s)
  have := h2 g (by rw [← h]; simpa)
  rw [h1, ← h] at *
  have e : (l.map Lot.bare)[g]! = l[g].bare := by simp [hg]
  rw [e] at this
  have hs := List.sum_take_add_sum_drop ((l.map Lot.bare).map (·.lanes)) g
  rw [List.drop_eq_getElem_cons (by simpa), List.sum_cons, ← List.map_take, ← this] at hs
  simp only [List.getElem_map] at hs
  exact le_of_le_of_eq (by simp only [Lot.bare, Lot.lanes]; omega) hs

variable {E : Sight} {x : Seen} {b : Mind} {U : U32} {carried : List New} (G : Ground E x b U carried) (P : Past x)
include G P
theorem heard_stays : Stays E x shown (Heard x) := fun r hr =>
  ⟨_, r, rfl, hr, _, _, rfl, (G.laws.serves.state r x hr).2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [P.stage])⟩
theorem out_stays {c w} (h : x.net.Out c w) : Stays E x (bits w) (·.length = SeedEngine.degreeOf x.net.terms * ((c + 63) / 64)) := by
  obtain ⟨⟨y, e, h1, rfl, h3, h4⟩, y', e', h5⟩ := h
  obtain rfl : y = y' := Option.some.inj (e.symm.trans e')
  have := degree_small x.net.terms
  have : SeedEngine.degreeOf x.net.terms * ((y.count + 63) / 64) ≤ 8 * ((y.count + 63) / 64) := Nat.mul_le_mul_right _ this.2
  exact .reads fun r hr => ((G.laws.serves.points r x w y hr e h3).2 ⟨by simp [P.stage], .inr ⟨h4.trans P.last, .inr P.stage⟩⟩).2 h1 h5
    (by simp only [lanes] at *; omega)
theorem outs_stay {c} {l : List seed_engine.program.Wire} (h : ∀ w ∈ l, x.net.Out c w) : Stays E x (l.mapM bits) fun all =>
    all.length = l.length ∧ ∀ v ∈ all, v.length = SeedEngine.degreeOf x.net.terms * ((c + 63) / 64) :=
  (Stays.mapM _ fun w hw => out_stays G P (h w hw)).mono fun all h => ⟨h.length_eq.symm, fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact (List.forall₂_iff_get.1 h).2 i (h.length_eq ▸ hi) hi⟩
theorem short_stays {c k made w} (h : x.net.Is .Short c k made w) (hk : k ≤ x.net.last) : Stays E x (residues 1021 w) (Residues 1021 c) := by
  obtain ⟨y, e, h1, rfl, h3, rfl, -⟩ := h
  refine .reads fun r hr => ?_
  obtain ⟨l, el, hl⟩ := ((G.laws.serves.points r x w y hr e h3).2 ⟨by simp [P.stage], .inr ⟨hk.trans P.last, .inr P.stage⟩⟩).1 (.inr h1)
  rw [h1] at el
  refine ⟨l, el, hl, ?_⟩
  obtain ⟨s, -, g, -⟩ := run_reads.1 el
  unfold someUnder at g
  split at g
  · next h => cases g; simpa [nats, modulus] using h.2
  · cases g
omit P in
theorem degree_eq : SeedEngine.degreeOf x.net.terms = b.p.degree := by
  obtain ⟨-, h1, -, h2⟩ := G.stands.formed.2.1
  rw [SeedEngine.degreeOf, h1, h2]; rfl
omit P in
theorem origin_stays (i : ℕ) : Stays E x (b.origin i) fun o => o.index = i ∧ o.preparers = U ∧ o.online = b.o.online :=
  (Stays.reads fun r hr => (G.laws.serves.state r x hr).2.2.2.2.2.2.2.2.2.1).bind fun _ _ =>
    (Stays.reads fun r hr => (G.laws.serves.state r x hr).2.2.2.2.2.2.2.2.2.2.2.2.1).bind fun _ h =>
      .pure ⟨rfl, h.trans G.stands.formed.2.2.2.2.1, rfl⟩
omit P in
theorem terms_stays : Stays E x terms (· = x.net.terms) := .reads fun r hr => (G.laws.serves.state r x hr).2.2.2.2.2.2.2.2.2.2.2.1
theorem hot_stays {counts} (hl : b.layout.powers.length = b.p.slots) (h : ∀ r < b.p.slots, b.layout.powers[r]!.length = 3 ∧
    ∀ k < 3, PowersStand x.net (k + 4) (counts r k) b.layout.rounds[3]! (b.layout.powers[r]!)[k]!) : Stays E x b.hot (Hot b.p counts) := by
  refine (Stays.mapM (fun i z => Residues 1021 (2 ^ (i % 3 + 4) * counts (i / 3) (i % 3)) z) fun i hi => ?_).mono fun hot hh => ?_
  swap
  · obtain ⟨h1, h2⟩ := at_range hh
    refine ⟨h1, fun r hr k hk => ?_⟩
    have := h2 (3 * r + k) (by omega)
    rwa [show (3 * r + k) % 3 = k by omega, show (3 * r + k) / 3 = r by omega, ← getElem!_pos hot] at this
  simp only [List.mem_range] at hi
  obtain ⟨h1, h2⟩ := h (i / 3) (by omega)
  have h3 := h2 (i % 3) (by omega)
  rw [getElem!_pos b.layout.powers (i / 3) (by omega)] at h1 h3
  rw [getElem!_pos (b.layout.powers[i / 3]'(by omega)) (i % 3) (by omega)] at h3
  generalize counts (i / 3) (i % 3) = n at h3
  refine Stays.bind (mid := fun y => y = ((b.layout.powers[i / 3]'(by omega))[i % 3]'(by omega), n)) ?_ ?_
  · refine (Stays.entry (by omega)).bind ?_
    rintro _ rfl
    refine (Stays.entry (by omega)).bind ?_
    rintro _ rfl
    refine Stays.bind (mid := (· = n)) ?_ (by rintro _ rfl; exact .pure rfl)
    unfold PowersStand at h3
    split at h3
    · next e => rw [h3, e]; exact .pure rfl
    · obtain ⟨h4, -, h5, -⟩ := h3
      cases hh : ((b.layout.powers[i / 3]'(by omega))[i % 3]'(by omega)).head? with
      | none =>
        rw [List.head?_eq_none_iff.1 hh, pow_add] at h4
        have := Nat.two_pow_pos (i % 3)
        simp at h4; omega
      | some w =>
        obtain ⟨y, e, -, rfl, h6, -⟩ := h5 w hh
        exact .reads fun r hr => (G.laws.serves.points r x w y hr e h6).1
  rintro _ rfl
  dsimp only
  generalize (b.layout.powers[i / 3]'(by omega))[i % 3]'(by omega) = l at h3
  have size : 16 * 2 ^ (i % 3) = 2 ^ (i % 3 + 4) := by ring
  have le : 2 ^ (i % 3 + 4) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by simp) (by omega)
  have pos := Nat.two_pow_pos (i % 3 + 4)
  have key : l.length < 2 ^ (i % 3 + 4) ∧ ∀ w ∈ l, Stays E x (residues 1021 w) (Residues 1021 n) := by
    unfold PowersStand at h3
    split at h3
    · rw [h3]; exact ⟨pos, nofun⟩
    · obtain ⟨h4, h5, h6, h7⟩ := h3
      refine ⟨by omega, fun w hw => ?_⟩
      cases l with
      | nil => cases hw
      | cons a l =>
        rcases List.mem_cons.1 hw with rfl | hw
        · exact short_stays G P (h6 _ rfl) h5
        · obtain ⟨k, hk, h8⟩ := h7 w hw
          exact short_stays G P h8 hk
  refine (Stays.mapM _ key.2).bind fun points hp => .may ?_
  obtain ⟨hl', hw⟩ := lagrange_facts (16 * 2 ^ (i % 3))
  obtain ⟨m, e, hm⟩ := some_all (g := (evaluate points · n)) (P := fun _ z => Residues 1021 n z) (l := lagrange (16 * 2 ^ (i % 3))) fun w hw' => by
    have := hw w hw'
    have e : evaluate points w n = some _ := given_eq.2 ⟨⟨by rw [this.1, ← hp.length_eq]; omega, by rw [this.1]; omega, this.2, fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have := (List.forall₂_iff_get.1 hp).2 j (hp.length_eq ▸ hj) hj
      exact ⟨this.1.ge, this.2⟩⟩, rfl⟩
    exact ⟨_, e, evaluate_facts e⟩
  exact ⟨m.flatten, by rw [Option.mem_def.1 e]; rfl, by have := flatten_residues hm; rwa [hl', size] at this⟩
theorem vectors_some {counts hot y z a i size} (hf : b.layout.Fills x.net counts z) (hh : Hot b.p counts hot) (hy : Heard x y)
    (ha : a < z.count) (hi : i < 2) (hs : size ≤ 2 ^ if i = 0 then (shape z.kind).inner else (shape z.kind).outer) :
    ∃ v ∈ b.vectors y z a i size hot, Residues 1021 ((shape z.kind).slots * size) v := by
  obtain ⟨f, g, ey, hy⟩ := hy
  obtain ⟨-, -, h2, h3⟩ := hf
  obtain ⟨⟨hb, -⟩, ht, hr, hp, hc⟩ := h3 i hi
  rw [getElem!_pos z.digits i (by omega)] at hb ht hr hp hc
  rw [← hb] at hs
  generalize hd : z.digits[i]'(by omega) = d at hb ht hr hp hc hs
  have hb' : 4 ≤ d.bits ∧ d.bits ≤ 6 := by rw [hb]; split <;> cases z.kind <;> simp [shape]
  have pos := (slots_le G.stands.formed.1.1).1
  obtain ⟨m, e, hm⟩ := some_all (P := fun _ v => Residues 1021 size v) (l := List.range (shape z.kind).slots) (g := fun j => do
      let lane := j * z.count + a
      let table ← hot[b.vectorOf z d lane]?
      entries table (← Pieces.number y d.theta lane) (← d.place[lane]?) (table.length / 2 ^ d.bits) size) fun j hj => by
    have hlane : j * z.count + a < z.lanes := by
      have := Nat.mul_le_mul_right z.count (Nat.succ_le_of_lt (List.mem_range.1 hj))
      simp only [Lot.lanes, Nat.succ_mul] at *; omega
    generalize j * z.count + a = lane at hlane
    have hrr : z.shortSlot b.p b.o lane < b.p.slots := Nat.mod_lt _ pos
    have ht' := hh.2 _ hrr (d.bits - 4) (by omega)
    have hk : b.vectorOf z d lane = 3 * z.shortSlot b.p b.o lane + (d.bits - 4) := by unfold Mind.vectorOf; omega
    have hk' : b.vectorOf z d lane < hot.length := by rw [hk, hh.1]; omega
    rw [← hk, getElem!_pos hot _ hk', Nat.sub_add_cancel hb'.1] at ht'
    obtain ⟨θ, eθ, hθ⟩ := ((G.below.pieces E ⟨0, 0, 0, 0, 0, 0, 0⟩ G.laws.builds G.laws.serves).2.2.2 f g x.net x.done hy).2 d.theta lane (by omega) fun u hu =>
      let ⟨v, e, h1, h2, h3, h4, h5⟩ := hr u hu
      ⟨v, e, h1, h4, h5.trans P.last, h2 ▸ hlane, h2 ▸ h3⟩
    rw [← ey] at eθ
    have hc' := hc lane hlane
    rw [getElem!_pos d.place lane (by omega)] at hc'
    simp only [List.getElem?_eq_getElem hk', Option.mem_def.1 eθ, List.getElem?_eq_getElem (hp ▸ hlane), Option.bind_eq_bind, Option.bind_some,
      ht'.1, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    obtain ⟨v, ev, hv⟩ := some_all (P := fun _ u => u < 1021) (l := List.range size) (g := fun k => hot[b.vectorOf z d lane][(k ^^^ θ) *
        counts (z.shortSlot b.p b.o lane) (d.bits - 4) + d.place[lane]'(hp ▸ hlane)]?) fun k hk => by
      have h1 : k ^^^ θ < 2 ^ d.bits := Nat.xor_lt_two_pow (lt_of_lt_of_le (List.mem_range.1 hk) hs) (ht ▸ hθ)
      have h2 := Nat.mul_le_mul_right (counts (z.shortSlot b.p b.o lane) (d.bits - 4)) (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul, ← ht'.1] at h2
      exact ⟨_, List.getElem?_eq_getElem (lt_of_lt_of_le (Nat.add_lt_add_left hc' _) h2), ht'.2 _ (List.getElem_mem _)⟩
    obtain ⟨h1, h2⟩ := at_range hv
    exact ⟨v, ev, h1, fun u hu => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu; exact h2 j hj⟩
  refine ⟨m.flatten, ?_, by simpa using flatten_residues hm⟩
  simp only [Mind.vectors, List.getElem?_eq_getElem (show i < z.digits.length by omega), hd, Option.bind_eq_bind, Option.bind_some,
    given_eq.2 ⟨hb', rfl⟩, Option.mem_def]
  exact congrArg (List.flatten <$> ·) (Option.mem_def.1 e)
theorem near_stays {turns counts hot zeta s l z a} (hs : s < b.p.slots) (H : b.layout.Holds x.net turns counts s l) (hz : z ∈ l.lots)
    (hh : Hot b.p counts hot) (hζ : Residues 1021 l.masks.count zeta) (ha : a < z.count) :
    Stays E x (b.near s l z a hot zeta) (·.Fits b.p z.kind) := by
  have hf := H.lots.2 z hz
  have hst := start_le H.lots.1 hz
  have hsm := (lotsIn_small (p := b.p) (s := s) G.stands.formed.1.2.1).1
  have hm := degree_small x.net.terms
  have ⟨k1, _, _⟩ := shape_small z.kind
  obtain ⟨t1, t2, t3, t4, t5⟩ := H.tables
  have lane : ∀ i < (shape z.kind).slots, a + i * z.count < z.lanes := fun i hi => by
    have := Nat.mul_le_mul_right z.count (Nat.succ_le_of_lt hi)
    simp only [Lot.lanes, Nat.succ_mul] at *; omega
  refine (terms_stays G).bind ?_
  rintro _ rfl
  refine (heard_stays G P).bind fun y hy => ?_
  refine (Stays.need ⟨P.valid, hζ.2, by simp only [lanes, Mind.p, Mind.o] at *; omega⟩).bind fun _ _ => ?_
  obtain ⟨w, hw, ho⟩ := hf.2.1
  rw [Option.mem_def.1 hw]
  refine Stays.bind (mid := (·.length = SeedEngine.degreeOf x.net.terms * upTo ((shape z.kind).slots * 1) 64)) ((out_stays G P ho).bind
    fun v hv => .may (strided_some (all := [v]) hm (by simp only [lanes, List.length_singleton]; omega) (by simpa using hv) lane)) fun lam hlam => ?_
  refine (outs_stay G P fun w h => t5 w (by simp [h])).bind fun high ⟨a1, a2⟩ => (outs_stay G P fun w h => t5 w (by simp [h])).bind
    fun low ⟨b1, b2⟩ => .may ?_
  obtain ⟨va, ea, ha'⟩ := vectors_some G P hf hh hy ha (i := 1) (size := (shape z.kind).places / 2 ^ (shape z.kind).inner) (by simp)
    (by cases z.kind <;> simp [shape])
  obtain ⟨vb, eb, hb'⟩ := vectors_some G P hf hh hy ha (i := 0) (size := 2 ^ (shape z.kind).inner) (by simp) (by simp)
  obtain ⟨vh, eh, hh'⟩ := strided_some (first := z.start + a) (step := z.count) (count := (shape z.kind).slots) hm (by rw [a1, t3]; simp only [lanes]; omega) a2
    fun i hi => by have := lane i hi; omega
  obtain ⟨vl, el, hl'⟩ := strided_some (first := z.start + a) (step := z.count) (count := (shape z.kind).slots) hm (by rw [b1, t4]; simp only [lanes]; omega) b2
    fun i hi => by have := lane i hi; omega
  obtain ⟨vz, ez, hz'⟩ := some_all (P := fun _ u => u < 1021) (l := List.range (shape z.kind).slots) (g := fun j => do
      pure ((1021 - ((← zeta[← l.maskOf[z.start + j * z.count + a]?]?) + (b.p.codeOf.shortConstant + maskConstant z.kind) % 1021) % 1021) % 1021))
    fun j hj => by
      have h1 : z.start + j * z.count + a < l.maskOf.length := by have := lane j (List.mem_range.1 hj); omega
      have h2 := t2 _ (List.getElem_mem h1)
      simp only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (hζ.1 ▸ h2), Option.bind_eq_bind, Option.bind_some]
      exact ⟨_, rfl, Nat.mod_lt _ (by simp)⟩
  obtain ⟨z1, z2⟩ := at_range hz'
  refine ⟨⟨s, va, vb, vz, lam, vh, vl⟩, ?_, hs, ha', hb', ⟨z1, fun u hu => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu; exact z2 j hj⟩,
    by simpa [Profile.Planes, degree_eq G] using hlam, by simpa [Profile.Planes, degree_eq G, a1, t3] using hh',
    by simpa [Profile.Planes, degree_eq G, b1, t4] using hl'⟩
  simp only [Option.mem_def] at *
  rw [ea, eb, ez, eh, el]; rfl
theorem top_stays {r : Rounding} {count a : ℕ} (h4 : r.tops.length = 4) (ha : a < count)
    (h : ∀ y ∈ r.tops, List.Forall₂ (fun w run => x.net.Out run.2 w) y (topRuns b.p count r.lines.count)) :
    Stays E x (b.top r a) fun w => w.length = b.p.slots ∧ ∀ s < b.p.slots, b.p.Planes (4 * (b.p.top s).2) w[s]! := by
  refine (terms_stays G).bind ?_
  rintro _ rfl
  refine (Stays.need P.valid).bind fun _ _ => (Stays.mapM (fun s w => b.p.Planes (4 * (b.p.top s).2) w) fun s hs => ?_).mono fun w hw =>
    let ⟨h1, h2⟩ := at_range hw; ⟨h1, fun s hs => by rw [getElem!_pos _ _ (h1 ▸ hs)]; exact h2 _ _⟩
  simp only [List.mem_range] at hs
  refine (Stays.mapM (fun _ v => v.length = SeedEngine.degreeOf x.net.terms * ((count * (b.p.top s).2 + 63) / 64)) fun i hi => ?_).bind
    fun all hall => .may ?_
  · refine (Stays.entry (by simpa [h4] using hi)).bind ?_
    rintro _ rfl
    have hy := h _ (List.getElem_mem (show i < r.tops.length by simpa [h4] using hi))
    have hl : s < (topRuns b.p count r.lines.count).length := by simp [topRuns]; omega
    refine (Stays.entry (hy.length_eq ▸ hl)).bind ?_
    rintro _ rfl
    have := (List.forall₂_iff_get.1 hy).2 s (hy.length_eq ▸ hl) hl
    simp only [List.get_eq_getElem, topRuns, List.getElem_append_left (show s < ((List.range b.p.slots).map _).length by simpa),
      List.getElem_map, List.getElem_range] at this
    exact out_stays G P this
  · obtain ⟨h1, h2⟩ := at_range hall
    have : (b.p.top s).2 ≤ 1536 := by
      simp only [Profile.top]; split
      · next h => rw [Nat.mul_succ] at h; omega
      · omega
    obtain ⟨v, e, hv⟩ := strided_some (all := all) (first := a * (b.p.top s).2) (step := 1) (count := (b.p.top s).2) (degree_small _)
      (by rw [h1]; simp only [lanes]; omega) (fun v hv => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv; exact h2 j hj) fun i hi => by
        have := Nat.mul_le_mul_right (b.p.top s).2 (Nat.succ_le_of_lt ha)
        rw [Nat.succ_mul] at this; omega
    exact ⟨v, e, by rw [Profile.Planes, hv, h1, degree_eq G, Nat.mul_comm _ 4]⟩

end Refine.Yedoma.Proof.Batch
