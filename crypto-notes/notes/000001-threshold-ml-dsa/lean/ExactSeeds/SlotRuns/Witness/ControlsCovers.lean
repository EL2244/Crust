import ExactSeeds.SlotRuns.Witness.ControlsCoversLead
/-! # Control: covers are left out

A bundle of Fetch holds forms less masks on the slots. Off the slots its polynomial has higher coefficients, which only covers hide.
With no cover, the points of `2f + κ` parties give the whole polynomial. Its top coefficient reads no stream, and in the two cases below it
is an entry of `c s₂` or `c s₁` modulo `p` times a public unit. The ideal engine shows nothing at Fetch. With covers the first `n_h - κ` honest
points are uniform. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open SeedEngine (Points Sets)
open SeedEngine.Proof
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight} {c : Rg}
  {n : Fin G.room} {T : Finset G.H} {a : Fin G.most} {x : Seat Γ.σ} {h : Fin x.1.height} {ι : ℕ}

/-- The streams if parties add no cover. -/
def uncovered (t : G.Streams) : G.Streams := { t with cover := 0 }
theorem point_uncovered (j : G.H) : point A t₀ d (uncovered t) u c n j = bare A t₀ (d.at (some j)) t u j c n :=
  (congrArg (_ + ·) (Cover.cover_zero ..)).trans (add_zero _)
/-- With no cover, the points of any `2f + κ` holders fix the point of each other holder. -/
theorem uncovered_whole (p : ∀ x, G.packs c x → Packable Γ c x) (l : 2 * Γ.f + G.kappa ≤ #T) (i : G.H) :
    ∑ j ∈ T, (G.pts c).weight ((G.pts c).x i) T j * point A t₀ d (uncovered t) u c n j = point A t₀ d (uncovered t) u c n i := by
  have := kappa_pos (G := G)
  simp only [point_uncovered]
  exact (bare_shares (lies_joined_two p) G.base).interpolate_point (Set.subset_univ _) (by omega) trivial
/-- **Control.** With no cover, the messages of `2f + κ` online parties for a bundle of Fetch give its top coefficient. The right side
reads the values and the named points, and no stream. -/
theorem covers_dropped (f : 1 ≤ Γ.f) (p : ∀ x, G.packs .short x → Packable Γ .short x) (b : (u.bundle t₀ .short n).Nonempty)
    (o : T ⊆ u.req.O) (l : #T = 2 * Γ.f + G.kappa) :
    topOf T (fun j => (speech A t₀ d (uncovered t) u j).2.2 .short n) = leadForm t₀ d u n :=
  (sum_congr rfl fun j hj => congrArg (_ * ·) ((speech_point (o hj) b).trans (point_uncovered j))).trans (top_bare (A := A) (t := t) f p l)

/-! ## What the top coefficient shows -/

/-- The values of all wires, with no mask. -/
def Dealt.plain (d : Dealt G) : G.Hand := ⟨fun c w => G.up c (d.val c w), 0⟩
/-- The top coefficient of the sharing of 1 in the slot `s` whose points at `C⁺` are zero. -/
def plusLead (G : Engine Γ) (c : Rg) (s : G.Sl) : G.P c := ∏ l ∈ G.plus.1, Ring.inverse ((G.slots c).a s - (G.pts c).x l)
theorem plusLead_unit (c : Rg) (s : G.Sl) : IsUnit (plusLead G c s) := IsUnit.prod_iff.2 fun l _ => ((G.slots c).slot s l).ringInverse
theorem lead_zero {w s} (z : ∀ l, d.named l c w s = 0) : d.lead c w s = plusLead G c s * d.plain.wire c w := by
  simp only [Dealt.lead, lead, z, zero_mul, sum_const_zero, add_zero]; rfl
theorem shifts_mul (s : G.Seen) {v v' : G.Hand} (φ : Fp) (e : ∀ k, v.wire .short (.key₁ k) = φ * v'.wire .short (.key₁ k))
    (e' : ∀ k, v.wire .short (.key₂ k) = φ * v'.wire .short (.key₂ k)) (P h i) : s.shifts v P h i = φ * s.shifts v' P h i := by
  have one : (fun k => v.wire .short (.key₁ k) : Vec 5 Fp) = φ • fun k => v'.wire .short (.key₁ k) := funext e
  have two : (fun k => v.wire .short (.key₂ k) : Vec 6 Fp) = φ • fun k => v'.wire .short (.key₂ k) := funext e'
  cases P <;> simp only [Seen.shifts, one, two, scale_smul, pick] <;> split_ifs <;> rfl
/-- On the true wires the shifts are the entries of `c s₂` and `c s₁` modulo `p`. -/
theorem shifts_true (s : G.Seen) (key : Pair) (held : Held ρ) (named P h i) :
    s.shifts (Dealt.plain ⟨Wire.value A key held, named⟩) P h i = shiftsOf key s.c P h i := by
  have one : (fun k => (Dealt.plain (G := G) ⟨Wire.value A key held, named⟩).wire .short (.key₁ k)) = fun k => (key.1 k : Fp) := rfl
  have two : (fun k => (Dealt.plain (G := G) ⟨Wire.value A key held, named⟩).wire .short (.key₂ k)) = fun k => (key.2 k : Fp) := rfl
  cases P <;> simp only [Seen.shifts, one, two, shiftsOf, pick, entry, keptOf, freshOf, cast_scale]
/-- A test slot whose vector `b` has its 1 at `ι` fetches entry `(h, ι)`. -/
theorem inner_unit (s : G.Seen) (v : G.Hand) (φ : Fp) (i : ι < x.1.width)
    (b : ∀ k, v.wire .short (.b (s.owner x.1) x.1 x.2 k) = if k = ι then φ else 0) (h) : s.inner v x h = φ * s.shifts v x.1 h ι := by
  simp only [Seen.inner, b, ite_mul, zero_mul, sum_ite_eq', mem_range, i, if_true]
theorem joined_single {y} (e : u.bundle t₀ .short n = {y}) (F : Fin G.most → Place Γ.σ .short → Fp) (s : G.Sl) :
    u.joined t₀ .short n F s = if u.home .short y = s then F y.1 y.2 else 0 := by
  rw [Sight.joined, e, sum_filter, sum_singleton]; exact if_congr Iff.rfl (one_mul _) rfl
/-- **Beside fill.** Let the bundle hold one place, at a test slot whose vector `b` has its 1 at `ι`, and let the named points be zero. The
top coefficient is entry `(h, ι)` of the shifts times a public unit. -/
theorem leadForm_fill (e : u.bundle t₀ .short n = {(a, .fetch x h)}) (i : ι < x.1.width) : ∃ β : Fp, IsUnit β ∧
    ∀ (A : Mat) (key : Pair) (held : Held ρ), (held.slot ((u.seen a).owner x.1) x.1 x.2).b = unit (some ι) →
      leadForm t₀ ⟨Wire.value A key held, 0⟩ u n = β * shiftsOf key (u.seen a).c x.1 h ι := by
  let s := u.home .short (a, .fetch x h)
  refine ⟨slotLead G .short s * (plusLead G .short s * plusLead G .short s),
    (slotLead_unit ..).mul ((plusLead_unit ..).mul (plusLead_unit ..)), fun A key held b => ?_⟩
  simp only [leadForm, joined_single e, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, Seen.cross]
  have z (k) : plusLead G .short s * (held.slot ((u.seen a).owner x.1) x.1 x.2).b k = if k = ι then plusLead G .short s else 0 := by
    simp only [b, unit, Option.some.injEq, eq_comm, mul_ite, mul_one, mul_zero]
  rw [inner_unit _ _ (plusLead G .short s) i fun k => (lead_zero fun _ => rfl).trans (z k),
    shifts_mul _ (plusLead G .short s) (fun _ => lead_zero fun _ => rfl) fun _ => lead_zero fun _ => rfl, shifts_true]
  simp only [mul_assoc]; rfl
/-- Named points that are zero but for a 1 of the holder `l` on the wire `w` in the slot `s`. -/
def aimed (l : G.H) (w : ShortWire) (s : G.Sl) : G.H → G.Wires := fun l' => fun
  | .short => fun w' s' => if l' = l ∧ w' = w ∧ s' = s then 1 else 0
  | _ => 0
theorem lead_aimed {l : G.H} (hl : l ∈ G.plus.1) (val w s w' s') : Dealt.lead ⟨val, aimed l w s⟩ .short w' s' =
    plusLead G .short s' * val .short w' +
      if w' = w ∧ s' = s then Ring.inverse (G.ptsP.x l - G.slotsP.a s) * Across.top G.ptsP G.plus.1 l else 0 := by
  refine congrArg (_ + ·) ((sum_eq_single_of_mem l hl fun _ _ ne => by simp [aimed, ne]).trans ?_)
  simp only [aimed, true_and]
  split_ifs with k
  exacts [by rw [← k.2, one_mul]; rfl, zero_mul _]
/-- **At empty test slots.** Let all places of the bundle stand at test slots whose vector `b` is zero, and let a member of `C⁺` name the
point 1 on entry `ι` of `b` at one of them. The top coefficient is entry `(h, ι)` of the shifts times a public unit. -/
theorem leadForm_empty (p : ∀ x, G.packs .short x → Packable Γ .short x)
    (po : ∀ D h, ∀ y ∈ D, (G.pos .short D h y).2 < G.width .short ∧
      ∀ y' ∈ D, h y = h y' → G.pos .short D h y = G.pos .short D h y' → y = y')
    (hy : (a, .fetch x h) ∈ u.bundle t₀ .short n) (i : ι < x.1.width) {l : G.H} (hl : l ∈ G.plus.1) : ∃ β : Fp, IsUnit β ∧
    ∀ (A : Mat) (key : Pair) (held : Held ρ),
      (∀ a x h, (a, .fetch x h) ∈ u.bundle t₀ .short n → (held.slot ((u.seen a).owner x.1) x.1 x.2).b = 0) →
      leadForm t₀ ⟨Wire.value A key held, aimed l (.b ((u.seen a).owner x.1) x.1 x.2 ι) (u.home .short (a, .fetch x h))⟩ u n =
        β * shiftsOf key (u.seen a).c x.1 h ι := by
  generalize hs : u.home .short (a, .fetch x h) = s
  let γ := Ring.inverse (G.ptsP.x l - G.slotsP.a s) * Across.top G.ptsP G.plus.1 l
  refine ⟨slotLead G .short s * (γ * plusLead G .short s), (slotLead_unit ..).mul ((((G.slotsP.slot s).symm l).ringInverse.mul
    (IsUnit.prod_iff.2 fun i hi => (G.ptsP.apart _ _ fun e => by simp [e] at hi).ringInverse)).mul (plusLead_unit ..)),
    fun A key held b => ?_⟩
  generalize hd : (⟨Wire.value A key held, aimed l (.b ((u.seen a).owner x.1) x.1 x.2 ι) s⟩ : Dealt G) = d
  have lb (a' : Fin G.most) (x' : Seat Γ.σ) (h') (hy : (a', .fetch x' h') ∈ u.bundle t₀ .short n) (k s') :
      d.lead .short (.b ((u.seen a').owner x'.1) x'.1 x'.2 k) s' = if (Shares.ShortWire.b ((u.seen a').owner x'.1) x'.1 x'.2 k =
        .b ((u.seen a).owner x.1) x.1 x.2 ι) ∧ s' = s then γ else 0 := by
    rw [← hd, lead_aimed hl, show Wire.value A key held .short (.b _ _ _ k) = 0 from congrFun (b a' x' h' hy) k, mul_zero, zero_add]
  have lk (w) (ne : w ≠ .b ((u.seen a).owner x.1) x.1 x.2 ι) :
      d.lead .short w s = plusLead G .short s * (Dealt.plain (G := G) ⟨Wire.value A key held, 0⟩).wire .short w := by
    rw [← hd, lead_aimed hl, if_neg fun e => ne e.1, add_zero]; rfl
  rw [leadForm, mul_assoc]
  refine (sum_eq_single_of_mem s (mem_univ _) fun s' _ ne => mul_eq_zero_of_right _ (sum_eq_zero fun y hy => ?_)).trans ?_
  swap
  · refine congrArg _ ((sum_eq_single_of_mem ((a, .fetch x h) : _ × Place Γ.σ .short) ?_ fun y hy' ne => (ne ?_).elim).trans ?_)
    · exact mem_filter.2 ⟨hy, hs⟩
    · obtain ⟨hy', e⟩ := mem_filter.1 hy'
      obtain ⟨k, e'⟩ := mem_filter.1 hy
      obtain ⟨k', e''⟩ := mem_filter.1 hy'
      exact (po _ _ y k').2 _ k (e.trans hs.symm) (Prod.ext (e''.trans e'.symm)
        ((Nat.lt_one_iff.1 (po _ _ y k').1).trans (Nat.lt_one_iff.1 (po _ _ _ k).1).symm))
    · refine (one_mul _).trans ((inner_unit (u.seen a) ⟨(d.lead · · s), 0⟩ γ i (fun k => (lb a x h hy k s).trans (by simp)) h).trans ?_)
      rw [shifts_mul _ (plusLead G .short s) (fun k => lk (.key₁ k) nofun) fun k => lk (.key₂ k) nofun, shifts_true, ← mul_assoc]
  · obtain ⟨hy, -⟩ := mem_filter.1 hy
    obtain ⟨a', x'⟩ := y
    match x', p _ (mem_bundle.1 hy).1.2 with
    | .fetch x' h', _ =>
      exact mul_eq_zero_of_right _ (sum_eq_zero (s := range x'.1.width) fun k _ =>
        mul_eq_zero_of_left ((lb a' x' h' hy k s').trans (if_neg fun e => ne e.2)) _)
section Key
variable (f : 1 ≤ Γ.f) (p : ∀ x, G.packs .short x → Packable Γ .short x) (o : T ⊆ u.req.O) (l : #T = 2 * Γ.f + G.kappa)
  (i : ι < x.1.width)
include f p o l i
/-- **The control on the key, beside fill.** With no cover and named points of zero, a bundle with one place shows the entry of `c s₂` or
`c s₁` that this place fetches, times a public unit, whatever the streams are. -/
theorem covers_dropped_fill (e : u.bundle t₀ .short n = {(a, .fetch x h)}) : ∃ β : Fp, IsUnit β ∧
    ∀ (A : Mat) (key : Pair) (held : Held ρ) (t : G.Streams), (held.slot ((u.seen a).owner x.1) x.1 x.2).b = unit (some ι) →
      topOf T (fun j => (speech A t₀ ⟨Wire.value A key held, 0⟩ (uncovered t) u j).2.2 .short n) =
        β * shiftsOf key (u.seen a).c x.1 h ι :=
  let ⟨β, k, s⟩ := leadForm_fill (ρ := ρ) e i
  ⟨β, k, fun A key held _ b => (covers_dropped f p (e ▸ singleton_nonempty _) o l).trans (s A key held b)⟩
/-- **The control on the key, at empty test slots.** With no cover, a bundle whose places stand at test slots with `b = 0` shows any
entry `(h, ι)` in the row of one of its places, which a member of `C⁺` picks by one named point. -/
theorem covers_dropped_empty (po : ∀ D h, ∀ y ∈ D, (G.pos .short D h y).2 < G.width .short ∧
      ∀ y' ∈ D, h y = h y' → G.pos .short D h y = G.pos .short D h y' → y = y')
    (hy : (a, .fetch x h) ∈ u.bundle t₀ .short n) {k : G.H} (hk : k ∈ G.plus.1) : ∃ β : Fp, IsUnit β ∧
    ∀ (A : Mat) (key : Pair) (held : Held ρ) (t : G.Streams),
      (∀ a x h, (a, .fetch x h) ∈ u.bundle t₀ .short n → (held.slot ((u.seen a).owner x.1) x.1 x.2).b = 0) →
      topOf T (fun j => (speech A t₀ ⟨Wire.value A key held, aimed k (.b ((u.seen a).owner x.1) x.1 x.2 ι)
        (u.home .short (a, .fetch x h))⟩ (uncovered t) u j).2.2 .short n) = β * shiftsOf key (u.seen a).c x.1 h ι :=
  let ⟨β, z, s⟩ := leadForm_empty (ρ := ρ) p po hy i hk
  ⟨β, z, fun A key held _ b => (covers_dropped f p ⟨_, hy⟩ o l).trans (s A key held b)⟩
end Key
/-- A test slot beyond the near places of its part has the vector `b` that the rule names, which may be zero. -/
theorem empty_exists {m : ℕ} (σ : Sorting m) (width : ℕ) (y : Vec m (Kind × ℤ)) {j : ℕ} (ζ : Fp) (o : Option ℕ) (k : Fin 1088)
    (far : #{i | (y i).1 ≠ .far} ≤ j) : (slotOf σ width y j ζ ((o, none), k)).b = 0 := by
  simp only [slotOf]
  rw [List.getElem?_eq_none (by rwa [length_sort])]
  split_ifs <;> rfl
/-- An entry of `c s₂` reads the key: if `c` is not zero modulo `p`, a vector of zeros and ones gives another entry than the zero vector. -/
theorem entry_reads (c : Chal) {e : Fin 256} (he : (c e : Fp) ≠ 0) (h : Fin 24) (i : ι < 64) :
    ∃ s : Vec 6 ℤ, (∀ k, s k = 0 ∨ s k = 1) ∧ entry (scale c s) 64 h ι ≠ entry (scale c (0 : Vec 6 ℤ)) 64 h ι := by
  have lt : 64 * h.val + ι < 6 * 256 := by omega
  generalize hk : (⟨_, lt⟩ : Fin (6 * 256)) = k
  refine ⟨Pi.single (finProdFinEquiv (k.divNat, k.modNat - e)) 1, fun k' => by simp only [Pi.single_apply]; split_ifs <;> simp, ?_⟩
  simp only [entry, dif_pos lt, hk, scale_zero, Pi.zero_apply, Int.cast_zero]
  rw [scale, ringMul, sum_eq_single_of_mem (k.modNat - e) (mem_univ _) fun e' _ ne => mul_eq_zero_of_right _
    (Pi.single_eq_of_ne (fun z => ne (Prod.mk.inj (finProdFinEquiv.injective z)).2) _), Pi.single_eq_same, mul_one, sub_sub_cancel]
  split_ifs <;> simpa using he

/-! ## The contrast -/

/-- With an honest anchor among the online parties, the points of at most `n_h - κ` honest online parties are uniform. -/
theorem anchored {C O E : Finset G.H} (key : ∀ B ∈ G.family, #B = G.kappa + 1) (hO : O ⊆ u.req.O \ C) (cO : #O = G.kappa)
    (an : ∀ j ∈ u.req.O \ C, j ∉ O → insert j O ∈ G.family) (hE : E ⊆ u.req.O \ C) (few : #E + G.kappa ≤ #(u.req.O \ C))
    (known : G.Streams) :
    (unif G.Streams).map (fun hid (j : E) => point A t₀ d (hid.mix C known) u c n j) = unif (E → G.P c) := by
  have := kappa_pos (G := G)
  have span (y : E → G.P c) : ∃ e : Finset G.H → G.P c, ∀ j : E,
      (G.slots c).cover u.req.O {B ∈ keys u | Disjoint B C} e j = y j := by
    let N := (univ : Finset G.Sl).disjSum (u.req.O ∩ C ∪ E)
    let g := SeedEngine.Interp.through (Sum.elim (G.slots c).a (G.pts c).x) N (Sum.elim 0 fun j => if h : j ∈ E then y ⟨j, h⟩ else 0)
    have node {i} (hi : i ∈ N) := SeedEngine.Interp.eval_through_node (Sum.elim (G.slots c).a (G.pts c).x) N (by
      rintro (i | i) - (k | k) - ne
      exacts [(G.slots c).apart i k fun e => ne (e ▸ rfl), (G.slots c).slot i k, ((G.slots c).slot k).symm i,
        (G.pts c).apart i k fun e => ne (e ▸ rfl)]) (Sum.elim 0 fun j => if h : j ∈ E then y ⟨j, h⟩ else 0) hi
    have deg : g.natDegree < #u.req.O := by
      refine (SeedEngine.Interp.natDegree_through ..).trans_lt ?_
      have := card_union_le (u.req.O ∩ C) E
      have := card_inter_add_card_sdiff u.req.O C
      rw [card_disjSum, card_univ]
      change G.kappa + _ - 1 < _
      omega
    obtain ⟨e, he⟩ := hidden_span (u := u) (c := c) key hO cO an (z := fun j => g.eval ((G.pts c).x j))
      (funext fun s => Packing.decode_eq _ ⟨g, le_rfl, node (i := .inl s) (by simp [N]), fun _ _ => rfl⟩ deg) fun j hj =>
      (node (i := .inr j) (inr_mem_disjSum.2 (mem_union_left _ hj))).trans
        (dif_neg fun k => (mem_sdiff.1 (hE k)).2 (mem_inter.1 hj).2)
    exact ⟨e, fun j => (he j (mem_sdiff.1 (hE j.2)).1).trans
      ((node (i := .inr j) (inr_mem_disjSum.2 (mem_union_right _ j.2))).trans (dif_pos j.2))⟩
  choose e he using span
  exact unif_of_shift _ (fun y => shift (oneCover u c n (e y))) fun y hid => funext fun j => by
    rw [point_shift, if_pos rfl, he]; rfl
/-- **Contrast.** Under the rules for packed places, with `T` online parties and at most `f` corrupt holders, the messages of at most
`n_h - κ` honest online parties for a bundle are uniform over the hidden streams, whatever the values are. -/
theorem covers_kept (sp : G.Spare) {C E : Finset G.H} (hC : #C ≤ Γ.f) (o : #u.req.O = Γ.T) (b : (u.bundle t₀ c n).Nonempty)
    (hE : E ⊆ u.req.O \ C) (few : #E + G.kappa ≤ #(u.req.O \ C)) (known : G.Streams) :
    (unif G.Streams).map (fun hid (j : E) => (speech A t₀ d (hid.mix C known) u j).2.2 c n) = unif (E → G.P c) := by
  obtain ⟨O, hO, cO, an⟩ := sp.anchors (u.req.O \ C) (by have := le_card_sdiff C u.req.O; have := sp.all; omega)
  rw [← anchored (A := A) (t₀ := t₀) (d := d) (c := c) (n := n) sp.keys hO cO (fun j _ => an j) hE few known]
  exact congrArg (PMF.map · _) (funext fun hid => funext fun j => speech_point (mem_sdiff.1 (hE j.2)).1 b)
end ExactSeeds.SlotRuns.Witness
