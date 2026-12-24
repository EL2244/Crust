import Refine.SeedEngineFirm.Proof.Vectors.CoverStreams
/-! # The cover of a bundle of bits or residues -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open seed_engine.firm.pads (Label)
open seed_engine.firm.crew (Crew)
variable {t : keys.Terms} {c : Crew} {L : Label}

theorem xor_spec (held b : Slice U8) (h : b.val.length = held.val.length) :
    bundle.firm.add_held_loop ⟨0#usize, held.len⟩ held b ⦃ r => bytes r.val = xorBytes (bytes held.val) (bytes b.val) ⦄ := by
  unfold bundle.firm.add_held_loop
  refine index_loop _ (fun k (r : Slice U8) => r.val.length = held.val.length ∧ ∀ i < held.val.length,
    (r.val[i]!).val = if i < k then (held.val[i]!).val ^^^ (b.val[i]!).val else (held.val[i]!).val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨g1, g2⟩
    have hi : i.val < held.val.length := by simpa using hi
    simp only [bundle.firm.add_held_loop.body, e, bind_tc_ok, lift]
    step with Residue.slice_at_spec b i (by omega) as ⟨x, hx⟩
    step with Residue.slice_at_spec r i (by omega) as ⟨y, hy⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, g1], fun j hj => ?_⟩
    rw [hs, Slice.set_val_eq]
    by_cases q : j = i.val
    · subst q
      have := g2 _ hj
      rw [if_neg (by omega)] at this
      rw [if_pos (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_set_self, UScalar.val_xor, hy, hx, this]
    · rw [show (r.val.set i.val (y ^^^ x))[j]! = r.val[j]! by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)], g2 j hj]
      exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨g1, g2⟩
    simp only [bundle.firm.add_held_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [xorBytes, g1, h]) fun i h1 h2 => Fin.ext ?_⟩
    have hi : i < held.val.length := by simpa [g1] using h1
    have := g2 i hi
    rw [if_pos (by simpa using hi), getElem!_pos r.val i (by omega), getElem!_pos held.val i hi, getElem!_pos b.val i (by omega)] at this
    have lt : held.val[i].val ^^^ (b.val[i]'(by omega)).val < 2 ^ 8 := Nat.xor_lt_two_pow held.val[i].hBounds (b.val[i]'(by omega)).hBounds
    simp only [bytes, xorBytes, List.getElem_map, List.getElem_zipWith, Fin.val_ofNat, byte_val, this]
    exact (Nat.mod_eq_of_lt lt).symm

theorem add_held_spec (W : Words64) (ht : Valid t) (n : Usize) (hn : n.val < cap) (held b : Slice U8) (a : U32) (last : Bool) {sum w} {f : ℕ → K}
    (hb : b.val.length = held.val.length) (hl : held.val.length = (degreeOf t * n.val + 7) / 8)
    (hs : IsPoints (degreeOf t) .Bit n.val sum (.k ((List.range n.val).map f))) (ha : IsFactor (degreeOf t) .Bits a w) :
    bundle.firm.add_held (t, n) (b, a, last) held sum ⦃ h s => h.val.length = held.val.length ∧ ∃ g : ℕ → K,
      IsPoints (degreeOf t) .Bit n.val s (.k ((List.range n.val).map g)) ∧ ∀ i, ∀ z : K, (last = false → z = w.k) →
        g i + z * planePoint (degreeOf t) n.val (bytes h.val) i =
          f i + w.k * (planePoint (degreeOf t) n.val (bytes held.val) i + planePoint (degreeOf t) n.val (bytes b.val) i) ⦄ := by
  have m8 := (degree_of ht).1.bounds.2.1
  have := Nat.mul_le_mul m8 hn.le
  rw [cap_eq] at hn this
  unfold bundle.firm.add_held
  step with xor_spec held b hb as ⟨y, hy⟩
  have ly : y.val.length = held.val.length := by simpa [xorBytes, hb] using congrArg List.length hy
  have two := fun i => Cover.planePoint_xor (a := bytes held.val) (b := bytes b.val) (by simp [hb]) (degreeOf t) n.val i
  rw [← hy] at two
  split
  · rename_i q
    step with small_spec t ht as ⟨e, he⟩
    step with planes_spec W e.m y n (he.2.1 ▸ m8) (by omega) (by rw [he.2.1]; omega) (by omega) as ⟨v, hv⟩
    rw [he.2.1] at hv
    refine spec_bind (lanesK.scaled W ht (n := n.val) (by rw [cap_eq]; omega) hs (x := .Words v) ⟨⟨rfl, hv⟩, nofun⟩ ha) fun s hs' => ?_
    step with core.slice.Slice.fill.spec core.clone.CloneU8 _ 0#u8 ((spec_ok _).2 rfl) as ⟨y0, y1, y2⟩
    refine ⟨y1.trans ly, _, hs', fun i z _ => ?_⟩
    rw [Cover.planePoint_zero y2, mul_zero, add_zero, ← two]
    rfl
  · exact (spec_ok _).2 ⟨ly, f, hs, fun i z hz => by rw [hz (by simpa using ‹¬ last = true›), two]⟩

/-- The point in lane i that the bytes x 0, x 1, ... give. -/
def rowK (m n : ℕ) (x : ℕ → ℕ) (i : ℕ) : K := ∑ c ∈ range m, bitK ((x ((c * n + i) / 8)).testBit ((c * n + i) % 8)) * zeta m ^ c
theorem row_point {m n B i : ℕ} {b : List U8} {x : ℕ → ℕ} (h : nats b = (List.range B).map x) (hB : m * n ≤ 8 * B) (hi : i < n) :
    planePoint m n (bytes b) i = rowK m n x i := by
  have l : b.length = B := by simpa using congrArg List.length h
  refine Finset.sum_congr rfl fun c hc => ?_
  have : (c + 1) * n ≤ m * n := Nat.mul_le_mul_right _ (Finset.mem_range.1 hc)
  rw [Nat.add_mul, one_mul] at this
  have lt : (c * n + i) / 8 < b.length := by omega
  have e : x ((c * n + i) / 8) = b[(c * n + i) / 8].val := by simpa [nats, lt, l ▸ lt] using (congrArg (·[(c * n + i) / 8]?) h).symm
  rw [e, number_bit b _ _ lt (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod]
  rfl

/-- After u keys, the points of the sum and the streams that wait for their weight add up to the first u terms. -/
def Held (m n N : ℕ) (w : ℕ → K) (base : ℕ → K) (row : ℕ → ℕ → K) (u : ℕ) (held : List U8) (sum : store.Data) : Prop :=
  held.length = (m * n + 7) / 8 ∧ ∃ f : ℕ → K, IsPoints m .Bit n sum (.k ((List.range n).map f)) ∧ ∀ i < n,
    f i + (if u < N then w u else 0) * planePoint m n (bytes held) i = base i + ∑ a ∈ range u, w a * row a i

theorem bits_spec (W : Words64) (ht : Valid t) (ask : firm.words.Ask) (hc : ask.class = .Bits) (hn : ask.count.val < cap)
    (order : Slice Usize) (ws : Slice U32) {w : ℕ → Weights} {base : ℕ → K} {x : ℕ → ℕ → ℕ}
    (ho : ∀ b ∈ order.val, b.val < ws.val.length ∧ IsFactor (degreeOf t) .Bits ws.val[b.val]! (w b.val))
    (first : Usize) (b : Slice (alloc.vec.Vec U8)) (v : Slice (alloc.vec.Vec U32)) (held : Slice U8) (sum)
    (hf : first.val + b.val.length ≤ order.val.length) (hb : ∀ k < b.val.length,
      nats (b.val[k]!).val = (List.range ((degreeOf t * ask.count.val + 7) / 8)).map (x (nats order.val)[first.val + k]!))
    (h0 : Held (degreeOf t) ask.count.val order.val.length (fun u => (w (nats order.val)[u]!).k) base
      (fun u => rowK (degreeOf t) ask.count.val (x (nats order.val)[u]!)) first.val held.val sum) :
    bundle.firm.add_streams (t, ask) (order, ws, first) (b, v) held sum ⦃ h s =>
      Held (degreeOf t) ask.count.val order.val.length (fun u => (w (nats order.val)[u]!).k) base
        (fun u => rowK (degreeOf t) ask.count.val (x (nats order.val)[u]!)) (first.val + b.val.length) h.val s ⦄ := by
  have big : order.val.length ≤ Usize.max := order.property
  have at' : ∀ u (h : u < order.val.length), (nats order.val)[u]! = order.val[u].val := fun u h => by
    rw [Residue.nats_get, getElem!_pos order.val u h]
  unfold bundle.firm.add_streams bundle.firm.add_streams_loop
  simp only [uncurry_apply_pair, class_eq, hc, decide_true, bind_tc_ok, if_true]
  refine index_loop _ (fun k (z : Slice U8 × store.Data × Bool) => z.2.2 = true ∧ Held (degreeOf t) ask.count.val order.val.length
    (fun u => (w (nats order.val)[u]!).k) base (fun u => rowK (degreeOf t) ask.count.val (x (nats order.val)[u]!)) (first.val + k) z.1.val z.2.1)
    _ _ _ _ (by simp) ⟨rfl, h0⟩ ?_ ?_
  · rintro k it it' ⟨h, s, z⟩ hk e ⟨rfl, g1, f, g2, g3⟩
    have hk : k.val < b.val.length := by simpa using hk
    dsimp only at g1 g2 g3
    simp only [bundle.firm.add_streams_loop.body, e, bind_tc_ok, if_true]
    step as ⟨p, ep⟩
    step as ⟨p1, ep1⟩
    step as ⟨i2, e2⟩
    obtain ⟨o1, o2⟩ := ho i2 (e2 ▸ List.getElem_mem _)
    step with Residue.slice_at_spec ws i2 o1 as ⟨a, ea⟩
    have key : (nats order.val)[first.val + k.val]! = i2.val := by rw [← ep1, at' _ (by omega), e2]
    step as ⟨i3, e3⟩
    apply spec_bind (Pₘ := fun q : Bool => q = false → first.val + k.val + 1 < order.val.length ∧
      (w (nats order.val)[first.val + k.val + 1]!).k = (w i2.val).k)
    · split
      · simp
      · rename_i ne
        have ne : first.val + k.val + 1 ≠ order.val.length := fun c => ne (by scalar_tac)
        step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        obtain ⟨u1, u2⟩ := ho i6 (e6 ▸ List.getElem_mem _)
        step with Residue.slice_at_spec ws i6 u1 as ⟨i7, e7⟩
        intro q
        have q : i7 = a := by simpa using q
        refine ⟨by omega, ?_⟩
        rw [show first.val + k.val + 1 = i5.val by omega, at' _ (by omega), ← e6, ← u2.2, ← o2.2, ← e7, ← ea, q]
    intro last hl
    step with Residue.slice_at_spec b k hk as ⟨r, er⟩
    have row := hb _ hk
    rw [← er, key] at row
    have lr : r.val.length = h.val.length := by simpa [g1] using congrArg List.length row
    step with add_held_spec W ht ask.count hn h r.deref a last (by simpa using lr) g1 g2 (ea ▸ o2) as ⟨h', s', l', g, g4, g5⟩
    refine ⟨_, rfl, rfl, l'.trans g1, g, g4, fun i hi => ?_⟩
    dsimp only
    have old := g3 i hi
    rw [if_pos (by omega), key] at old
    rw [g5 i _ fun q => by rw [← Nat.add_assoc, if_pos (hl q).1, (hl q).2], ← Nat.add_assoc, Finset.sum_range_succ, ← add_assoc, ← old, key,
      deref_val, row_point row (by omega) hi]
    ring
  · rintro it it' ⟨h, s, z⟩ e ⟨-, g⟩
    simp only [bundle.firm.add_streams_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩

section
variable {ring : Batch.Ring} {R : Type} [CommRing R] {wrap : List R → Vec} {wt : Weights → R} {get : Vec → List R}
theorem residues_spec (La : Lanes ring wrap wt get) (hr : ring ≠ .Bit) (W : Words64) (ht : Valid t) (ask : firm.words.Ask)
    (hc : ask.class = classAt ring) {n : ℕ} (hn : n < cap) (order : Slice Usize) (ws : Slice U32) {w : ℕ → Weights} {base : ℕ → R} {g : ℕ → ℕ → R}
    (ho : ∀ b ∈ order.val, b.val < ws.val.length ∧ IsFactor (degreeOf t) (classAt ring) ws.val[b.val]! (w b.val))
    (first : Usize) (b : Slice (alloc.vec.Vec U8)) (v : Slice (alloc.vec.Vec U32)) (held : Slice U8) (sum)
    (hf : first.val + v.val.length ≤ order.val.length) (hv : ∀ k < v.val.length,
      IsPoints (degreeOf t) ring n (.Residues v.val[k]!) (wrap ((List.range n).map (g (nats order.val)[first.val + k]!))))
    (h0 : IsPoints (degreeOf t) ring n sum (wrap ((List.range n).map fun i =>
      base i + ∑ u ∈ range first.val, wt (w (nats order.val)[u]!) * g (nats order.val)[u]! i))) :
    bundle.firm.add_streams (t, ask) (order, ws, first) (b, v) held sum ⦃ _ s => IsPoints (degreeOf t) ring n s (wrap ((List.range n).map fun i =>
      base i + ∑ u ∈ range (first.val + v.val.length), wt (w (nats order.val)[u]!) * g (nats order.val)[u]! i)) ⦄ := by
  have big : order.val.length ≤ Usize.max := order.property
  have nb : classAt ring ≠ .Bits := by rcases La.lane with e | e | e <;> simp_all [classAt, classOf]
  unfold bundle.firm.add_streams bundle.firm.add_streams_loop
  simp only [uncurry_apply_pair, class_eq, hc, decide_eq_false nb, bind_tc_ok, Bool.false_eq_true, if_false]
  refine index_loop _ (fun k (z : Slice U8 × store.Data × Bool) => z.2.2 = false ∧ IsPoints (degreeOf t) ring n z.2.1 (wrap ((List.range n).map
    fun i => base i + ∑ u ∈ range (first.val + k), wt (w (nats order.val)[u]!) * g (nats order.val)[u]! i))) _ _ _ _ (by simp) ⟨rfl, h0⟩ ?_ ?_
  · rintro k it it' ⟨h, s, z⟩ hk e ⟨rfl, g1⟩
    have hk : k.val < v.val.length := by simpa using hk
    dsimp only at g1
    simp only [bundle.firm.add_streams_loop.body, e, bind_tc_ok, Bool.false_eq_true, if_false, class_eq]
    step as ⟨p, ep⟩
    step as ⟨p1, ep1⟩
    step as ⟨i2, e2⟩
    obtain ⟨o1, o2⟩ := ho i2 (e2 ▸ List.getElem_mem _)
    step with Residue.slice_at_spec ws i2 o1 as ⟨a, ea⟩
    have key : (nats order.val)[first.val + k.val]! = i2.val := by rw [← ep1, Residue.nats_get, getElem!_pos order.val _ (by omega), e2]
    step with Residue.slice_at_spec v k hk as ⟨r, er⟩
    have row := hv _ hk
    rw [← er, key] at row
    have same : bundle.firm.add_residues ⟨decide (classAt ring = .Short)⟩ s r.deref a =
        bundle.firm.add_scaled t (classAt ring) s (.Residues r) a := by
      cases s <;> try rfl
      · rcases La.lane with q | q | q <;> subst q
        · exact (hr rfl).elim
        all_goals generalize wrap _ = y at g1; cases y <;> simp [IsPoints, IsVec] at g1
      · simp only [bundle.firm.add_residues, bundle.firm.add_scaled, class_eq, store.Data.residues, bind_tc_ok]
    rw [same]
    step with La.scaled W ht hn g1 row (ea ▸ o2) as ⟨s', hs'⟩
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [← Nat.add_assoc, Finset.sum_range_succ, key]
    simpa only [add_assoc] using hs'
  · rintro it it' ⟨h, s, z⟩ e ⟨-, g⟩
    simp only [bundle.firm.add_streams_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩
end

variable {P : Plan} {r : ℕ} {l : Load} {a : program.firm.Load}
theorem load_fields (h : IsLoad a l) : l.ring = a.ring ∧ l.count = a.ask.count.val ∧ l.slots = (a.ask.slots.1.val, a.ask.slots.2.val) ∧
    l.bytes = a.bytes.val ∧ l.carry = carryOf a.carry := by
  rw [h.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem upto_lt {most m : ℕ} (h : most < cap) (hm : 2 ≤ m) (h0 : 0 < most) : Check.upto most m < cap ∧ m * Check.upto most m < most + m := by
  have := Nat.mul_div_le (most + m - 1) m
  have := Nat.mul_le_mul_right ((most + m - 1) / m) hm
  have : (most + m - 1) / m ≤ most := Nat.div_le_of_le_mul (by
    obtain ⟨k, rfl⟩ : ∃ k, most = k + 1 := ⟨most - 1, by omega⟩
    have := Nat.mul_le_mul_right k (show 1 ≤ m by omega)
    rw [Nat.mul_add]; omega)
  unfold Check.upto
  omega

/-- **cover** adds the cover of a holder to a bundle of bits or residues. -/
theorem cover_spec (W : Words64) (S : PadStreams) (h : Spaced P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) (ha : IsLoad a l)
    (c : Crew) (j : Usize) (L : Label) (d : store.Data) (v : Vec) (hc : Manned P.terms c) (hj : j.val < P.terms.n.val) (hp : l.Packed)
    (lane : LaneRing l.ring) (hL : L.«class» = classAt l.ring) (hd : IsPoints (deg P) l.ring l.count d v) :
    bundle.firm.cover P.terms c j L a d ⦃ d' => IsPoints (deg P) l.ring l.count d'
      (v.add (coverOf P c (bytes L.setup.val) L.round.val (bytes L.view.val) l 0 j.val)) ⦄ := by
  obtain ⟨s, most, B⟩ := packed_is h h1 h2 hl hp
  obtain ⟨-, f2, f3, f4, -⟩ := load_fields ha
  have ht := h.terms.1
  have cl := class_of ha
  have m28 := (degree_of ht).1.bounds
  have sl := B.slots
  rw [f3] at sl
  have up := upto_lt B.full.2 m28.1 B.full.1
  have small : l.count < cap := by rcases lane with e | e | e <;> simp only [B.count, e, wordCount] <;> first | exact up.1 | exact B.full.2
  have total : coverOf P c (bytes L.setup.val) L.round.val (bytes L.view.val) l 0 j.val = combine l.ring l.count (range c.sets.val.length)
      (keyWeight P.terms c (a.ask.slots.1.val, a.ask.slots.2.val) j.val) fun b => coverRow P l 0 (keyValue c L b) := by
    rw [coverOf, f3, ← hL]; rfl
  rw [total]
  unfold bundle.firm.cover
  simp only [class_eq, bind_tc_ok]
  refine spec_bind (ordered_spec W ht hc j hj a.ask sl) ?_
  rintro ⟨order, ws⟩ ⟨o1, o2, o3⟩
  have lo : order.val.length = c.sets.val.length := by simpa using o1.length_eq
  have mem : ∀ b ∈ order.val, b.val < c.sets.val.length := fun b hb => List.mem_range.1 (o1.subset (List.mem_map_of_mem hb))
  have ho : ∀ b ∈ order.deref.val, b.val < ws.deref.val.length ∧ IsFactor (degreeOf P.terms) (classAt l.ring) ws.deref.val[b.val]!
      (keyWeight P.terms c (a.ask.slots.1.val, a.ask.slots.2.val) j.val b.val) := fun b hb => by
    rw [deref_val] at hb ⊢
    exact ⟨o2 ▸ mem b hb, cl ▸ o3 _ (mem b hb)⟩
  have large : L.«class» ≠ .Large := by rcases lane with e | e | e <;> simp [hL, e, classAt, classOf]
  have L4 := lanes4
  have cp := small
  rw [cap_eq] at cp
  by_cases e : l.ring = .Bit
  · have cb : a.ask.class = .Bits := by rw [cl, e]; rfl
    have by' : a.bytes.val = (degreeOf P.terms * a.ask.count.val + 7) / 8 := by rw [← f4, B.bytes, if_pos (.inl e), e, f2]; rfl
    have := Nat.mul_le_mul m28.2.1 cp.le
    rw [e] at hd ho ⊢
    rw [f2] at hd small this ⊢
    obtain ⟨f, rfl⟩ := lanesK.shape hd
    simp only [cb, decide_true, if_true, bind_tc_ok, uncurry_apply_pair]
    step with fromElem_spec core.clone.CloneU8 0#u8 rfl as ⟨held, hh⟩
    step as ⟨n, hn⟩
    step with groups_spec W S hc large a order ws a.bytes n (by omega) mem (by rw [hn, L4]; simp) (Held (degreeOf P.terms) a.ask.count.val
      order.val.length (fun u => (keyWeight P.terms c (a.ask.slots.1.val, a.ask.slots.2.val) j.val (nats order.val)[u]!).k) f
      fun u => rowK (degreeOf P.terms) a.ask.count.val (keyValue c L (nats order.val)[u]!)) (fun first here b v held sum q1 q2 q3 => by
        obtain ⟨lb, rows⟩ := q2.at.1 (by rw [hL, e]; rfl)
        have := bits_spec (x := keyValue c L) (base := f) W ht a.ask cb small order.deref ws.deref ho first b v held sum
        simp only [deref_val, lb] at this
        exact this q1 (by' ▸ rows) q3) held d _ _
      ⟨by simp [hh, by'], f, hd, fun i _ => by rw [Cover.planePoint_zero hh]; simp⟩ as ⟨d', keys, x, g0⟩
    obtain ⟨-, g, g1, g2⟩ := g0
    refine spec_bind (wipe_keys keys) fun _ _ => (spec_ok _).2 ?_
    rw [← lanesK.total o1 f _ _ (fun b => rowK (degreeOf P.terms) a.ask.count.val (keyValue c L b)) fun b => by
      rw [coverRow, e, f2]; rfl, ← lo, ← List.map_congr_left fun i hi => g2 i (List.mem_range.1 hi)]
    simp only [lt_irrefl, if_false, zero_mul, add_zero]
    exact g1
  · have all {R : Type} [CommRing R] {wrap : List R → Vec} {wt get} (La : Lanes l.ring wrap wt get)
        (row : ∀ x, coverRow P l 0 x = wrap ((List.range l.count).map fun i => (x i : R)))
        (pts : ∀ b (y : alloc.vec.Vec U32), nats y.val = (List.range l.count).map (keyValue c L b) →
          IsPoints (deg P) l.ring l.count (.Residues y) (wrap ((List.range l.count).map fun i => (keyValue c L b i : R)))) :
        (do let held ← alloc.vec.from_elem core.clone.CloneU8 0#u8 0#usize
            let i1 ← core.num.Usize.div_ceil order.len lanes.LANES
            let (sum1, keys2) ← bundle.firm.cover_loop0 a ⟨0#usize, i1⟩ P.terms c L d order ws a.ask.count held
              (Array.repeat 4#usize (Array.repeat 32#usize 0#u8)) (Array.repeat 4#usize 0#u32)
            let _ ← Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) keys2
            ok sum1) ⦃ d' => IsPoints (deg P) l.ring l.count d' (v.add (combine l.ring l.count (range c.sets.val.length)
          (keyWeight P.terms c (a.ask.slots.1.val, a.ask.slots.2.val) j.val) fun b => coverRow P l 0 (keyValue c L b))) ⦄ := by
      obtain ⟨f, rfl⟩ := La.shape hd
      step with fromElem_spec core.clone.CloneU8 0#u8 rfl as ⟨held, hh⟩
      step as ⟨n, hn⟩
      step with groups_spec W S hc large a order ws a.ask.count n (by omega) mem (by rw [hn, L4]; simp) (fun u _ s =>
        IsPoints (deg P) l.ring l.count s (wrap ((List.range l.count).map fun i => f i + ∑ z ∈ range u,
          wt (keyWeight P.terms c (a.ask.slots.1.val, a.ask.slots.2.val) j.val (nats order.val)[z]!) * (keyValue c L (nats order.val)[z]! i : R))))
        (fun first here b v held sum q1 q2 q3 => by
          obtain ⟨lb, rows⟩ := q2.at.2 (by rcases lane with z | z | z <;> simp_all [classAt, classOf])
          have := residues_spec (g := fun b i => (keyValue c L b i : R)) (base := f) La e W ht a.ask cl small order.deref ws.deref ho
            first b v held sum
          simp only [deref_val, lb] at this
          exact this q1 (fun k hk => pts _ _ (f2 ▸ rows k hk)) q3) held d _ _ (by simpa using hd) as ⟨d', keys, x, g⟩
      refine spec_bind (wipe_keys keys) fun _ _ => (spec_ok _).2 ?_
      rwa [← La.total o1 f _ _ (fun b i => (keyValue c L b i : R)) fun b => row _, ← lo]
    have nb : a.ask.class ≠ .Bits := by rcases lane with z | z | z <;> simp_all [classAt, classOf]
    simp only [decide_eq_false nb, Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair]
    have words {M : ℕ} {b} {y : alloc.vec.Vec U32} (e : nats y.val = (List.range l.count).map (keyValue c L b)) (lt : ∀ i, keyValue c L b i < M) :
        y.val.length = l.count ∧ (∀ z ∈ y.val, z.val < M) ∧ ∀ (R : Type) [NatCast R],
          y.val.map (fun z => (z.val : R)) = (List.range l.count).map fun i => (keyValue c L b i : R) := by
      refine ⟨by simpa using congrArg List.length e, fun z hz => ?_, fun R _ => ?_⟩
      · have hz : z.val ∈ nats y.val := List.mem_map_of_mem hz
        rw [e] at hz
        obtain ⟨i, -, q⟩ := List.mem_map.1 hz
        exact q ▸ lt i
      · simpa [nats, Function.comp_def] using congrArg (List.map (Nat.cast : ℕ → R)) e
    rcases lane with z | z | z
    · exact (e z).elim
    · refine all (z ▸ lanesQ) (fun x => by rw [coverRow, z]) fun b y q => ?_
      obtain ⟨u1, u2, u3⟩ := words q fun i => (padValue_lt _ _ _ i).1 (by rw [hL, z]; rfl)
      rw [z]; exact ⟨⟨rfl, u1, u2, u3 _⟩, nofun⟩
    · refine all (z ▸ lanesS) (fun x => by rw [coverRow, z]) fun b y q => ?_
      obtain ⟨u1, u2, u3⟩ := words q fun i => (padValue_lt _ _ _ i).2.1 (by rw [hL, z]; rfl)
      rw [z]; exact ⟨⟨rfl, u1, u2, u3 _⟩, nofun⟩

end Refine.SeedEngineFirm.Proof.Vectors
