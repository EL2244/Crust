import Gyre.Async.Proof.Model.PlanLine

set_option linter.unusedSectionVars false

namespace Gyre.Async.Plan

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]

def spanOf (K : Type) [CommRing K] [Algebra K A] (β : ℕ → A) (n : ℕ) : Submodule K A :=
  Submodule.span K (β '' Set.Iio n)

def Coords (K : Type) [CommRing K] [Algebra K A] (β : ℕ → A) (n : ℕ) : Prop :=
  ∃ co : A →ₗ[K] (ℕ → K), ∀ i < n, ∀ i' < n, co (β i) i' = if i = i' then 1 else 0

def Use1.Own : Use1 → Prop
  | .attemptNo _ | .head | .bits => True
  | _ => False

def Reads (z : Sizes P A) (s : Sid P A) (η : Shape) (φ : Form K A Wire) (u : Use1) : Prop :=
  ∀ x y : Wire → A, (∀ k, x (.key k) = y (.key k)) → (∀ q ∈ z.places1 s η u, x (wireAt q) = y (wireAt q)) →
    φ.lin x = φ.lin y

structure Fits (c : Ctx K A P) (z : Sizes P A) (W : Ways K A) (base : Circ K A P) : Prop where
  circ : c.circ = circ z W base
  sc_one : W.sc 1 = 1
  basis : ∀ s, 1 ≤ z.e s ∧ Coords K (W.basis (z.e s)) (z.e s)
  units : ∀ k < 3, 1 ≤ z.clen k ∧ Coords K W.unit (z.clen k)
  steps : ∀ s η k, k < base.npre s η → base.mode s η k = .mul → k < z.nsteps s ∧ z.isMul s k = true
  len : ∀ s η vals k, base.mode s η k = .mul → (base.prods s η vals k).length ≤ z.len s (z.tau s η) k
  scalars : ∀ s η vals k, base.mode s η k = .mul → ∀ p ∈ base.prods s η vals k, ∀ x,
    p.1.ev x ∈ Set.range (algebraMap K A) ∧ p.2.1.ev x ∈ Set.range (algebraMap K A) ∧
      p.2.2.ev x ∈ Set.range (algebraMap K A)
  digestW : ∀ dg q, c.digestW dg q ∈ spanOf K (W.basis (z.e dg.sid)) (z.e dg.sid)
  weight : ∀ s ds st j hs q, c.weight s ds st j hs q ∈ spanOf K (W.basis (z.e s)) (z.e s)
  chunk : ∀ s η vals k x, s.hd.kind = .keygen → (base.secret s η vals k).ev x ∈ spanOf K W.unit (z.clen k)
  prods : ∀ s η vals k, Allowed s η → k < base.npre s η → base.mode s η k = .mul → ∀ p ∈ base.prods s η vals k,
    ∃ u : Use1, u.Own ∧ z.Live1 s (z.tau s η) η.proved u ∧
      Reads z s η p.1 u ∧ Reads z s η p.2.1 u ∧ Reads z s η p.2.2 u
  forms : ∀ s η vals k, Allowed s η → k < base.npre s η → base.mode s η k ≠ .mul →
    ∀ φ ∈ base.forms s η none vals (.pre k), ∃ u : Use1, u.Own ∧ z.Live1 s (z.tau s η) η.proved u ∧ Reads z s η φ u
  secret : ∀ s η vals k, s.hd.kind = .keygen → Reads z s η (base.secret s η vals k) .head
  attempts : ∀ s η m vals st r, st.attemptNo = some r → ∀ φ ∈ base.forms s η m vals st, Reads z s η φ (.attemptNo r)
  half : 2 * W.half = 1
  apart : ∀ y < z.obits, ∀ y' < z.obits, W.unit y * W.unit y' = if y = y' then W.unit y else 0
  squares : ∀ s η vals, s.hd.kind ≠ .sign → Allowed s η → base.mode s η 0 = .mul ∧ ∀ q < z.nbits s,
    ∃ p, (base.prods s η vals 0)[(if s.hd.kind = .keygen then z.slots else 0) + q]? = some p ∧ ∀ x,
      p.1.ev x * p.2.1.ev x - p.2.2.ev x = algebraMap K A
        (W.sc (x (wireAt (placeIn 1 η.eta (z.start1 s (z.tau s η) η.proved .bits + q)))) ^ 2)

theorem zipIdx_range {α : Type} (F : ℕ → α) (n : ℕ) :
    ((List.range n).map F).zipIdx = (List.range n).map fun i => (F i, i) :=
  List.ext_getElem (by simp) fun i _ _ => by simp

theorem sum_range (F : ℕ → A) : ∀ n, ((List.range n).map F).sum = ∑ i ∈ Finset.range n, F i
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_range F n, Finset.sum_range_succ]; simp

theorem wireAt_inj {q q' : ℕ × ℕ × ℕ} (h : wireAt q = wireAt q') : q = q' := by
  simp only [wireAt, Wire.a.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem fill_inTurn {c : Ctx K A P} {W : Ways K A} (hc : c.circ.pack = W.pack) (x : Wire → A) (k : ℕ)
    (place : ℕ → ℕ × ℕ × ℕ) (a n : ℕ) : c.fill x (.pk k (inTurn place a n)) =
      ∑ i ∈ Finset.range n, W.sc (x (wireAt (place (a + i)))) • W.coeff k i := by
  simp only [Ctx.fill, inTurn, zipIdx_range, List.map_map, Function.comp_def, sum_range, hc, Ways.pack,
    LinearMap.smulRight_apply, wireAt]

theorem onto_inTurn {c : Ctx K A P} {W : Ways K A} (hc : c.circ.pack = W.pack) (h1 : W.sc 1 = 1) {k n : ℕ}
    (hco : Coords K (W.coeff k) n) {place : ℕ → ℕ × ℕ × ℕ} (hp : ∀ p p', place p = place p' → p = p') (a : ℕ) :
    ∃ σ : A →ₗ[K] (Wire → A), (∀ v, ∀ w ∉ (Wire.pk k (inTurn place a n)).supp, σ v w = 0) ∧
      (∀ v ∈ spanOf K (W.coeff k) n, c.fill (σ v) (.pk k (inTurn place a n)) = v) ∧
      ∀ v w, σ v w ∈ Set.range (algebraMap K A) := by
  obtain ⟨co, hco⟩ := hco
  let τ : A →ₗ[K] (Wire → K) := LinearMap.pi fun w => ∑ i ∈ Finset.range n,
    if w = wireAt (place (a + i)) then LinearMap.proj i ∘ₗ co else 0
  have hτ : ∀ v w, τ v w = ∑ i ∈ Finset.range n, if w = wireAt (place (a + i)) then co v i else 0 := fun v w => by
    simp only [τ, LinearMap.pi_apply, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
  have hat : ∀ v, ∀ i < n, τ v (wireAt (place (a + i))) = co v i := fun v i hi => by
    rw [hτ, Finset.sum_eq_single i, if_pos rfl]
    · exact fun i' _ hne => if_neg fun e => hne (by have := hp _ _ (wireAt_inj e); omega)
    · exact fun h => absurd (Finset.mem_range.2 hi) h
  refine ⟨(Algebra.linearMap K A).compLeft Wire ∘ₗ τ, fun v w hw => ?_, fun v hv => ?_, fun v w => ⟨τ v w, rfl⟩⟩
  · show algebraMap K A (τ v w) = 0
    rw [hτ, Finset.sum_eq_zero, map_zero]
    exact fun i hi => if_neg fun e => hw (List.mem_map.2
      ⟨place (a + i), mem_inTurn.2 ⟨a + i, ⟨by omega, by have := Finset.mem_range.1 hi; omega⟩, rfl⟩, e.symm⟩)
  · have hs : ∀ r : K, W.sc (algebraMap K A r) = r := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]
    rw [fill_inTurn hc, Finset.sum_congr rfl (g := fun i => co v i • W.coeff k i) fun i hi => by
      show W.sc (algebraMap K A (τ v _)) • _ = _
      rw [hs, hat v i (Finset.mem_range.1 hi)]]
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, hi, rfl⟩ := h
      rw [Finset.sum_eq_single i, hco i hi i hi, if_pos rfl, one_smul]
      · exact fun i' hi' hne => by rw [hco i hi i' (Finset.mem_range.1 hi'), if_neg hne.symm, zero_smul]
      · exact fun h => absurd (Finset.mem_range.2 hi) h
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
    | smul r x _ hx => simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]

variable {c : Ctx K A P} {z : Sizes P A} {W : Ways K A} {base : Circ K A P} {s : Sid P A} {η : Shape}
  {ys : List Shape} {vals : List (Step × List A)}

def places (z : Sizes P A) (s : Sid P A) (ys : List Shape) : Use1 ⊕ Use2 → List (ℕ × ℕ × ℕ)
  | .inl u => z.places1 s (.first ys) u
  | .inr u => z.places2 s ys u

def Live (z : Sizes P A) (s : Sid P A) (ys : List Shape) : Use1 ⊕ Use2 → Prop
  | .inl u => z.Live1 s (z.tau s (.first ys)) (Shape.first ys).proved u
  | .inr u => z.Live2 s (z.tau s (.first ys)) u

theorem places1_apart {u u' : Use1} (hu : z.Live1 s (z.tau s η) η.proved u) (hu' : z.Live1 s (z.tau s η) η.proved u')
    {q : ℕ × ℕ × ℕ} (hq : q ∈ z.places1 s η u) (hq' : q ∈ z.places1 s η u') : u = u' := by
  obtain ⟨p, hp, rfl⟩ := mem_inTurn.1 hq
  obtain ⟨p', hp', e⟩ := mem_inTurn.1 hq'
  obtain rfl := placeIn_inj e
  exact Sizes.apart1 hu hu' hp hp'

theorem one_use {u u' : Use1 ⊕ Use2} (hu : Live z s ys u) (hu' : Live z s ys u') {q : ℕ × ℕ × ℕ}
    (hq : q ∈ places z s ys u) (hq' : q ∈ places z s ys u') : u = u' := by
  have cross : ∀ {u : Use1} {u' : Use2}, q ∈ z.places1 s (.first ys) u → q ∉ z.places2 s ys u' := fun hq hq' => by
    obtain ⟨p, -, rfl⟩ := mem_inTurn.1 hq
    obtain ⟨p', -, e⟩ := mem_inTurn.1 hq'
    have h2 : 2 ≤ (z.later s ys p').1 := placeLater_ge _ _ _ p'
    rw [e] at h2
    simp [placeIn] at h2
  rcases u with u | u <;> rcases u' with u' | u'
  · exact congrArg _ (places1_apart hu hu' hq hq')
  · exact absurd hq' (cross hq)
  · exact absurd hq (cross hq')
  · obtain ⟨p, hp, rfl⟩ := mem_inTurn.1 hq
    obtain ⟨p', hp', e⟩ := mem_inTurn.1 hq'
    obtain rfl := placeLater_inj e
    exact congrArg _ (Sizes.apart2 hu hu' hp hp')

theorem meets_pk {k k' : ℕ} {ps ps' : List (ℕ × ℕ × ℕ)} (h : (Wire.pk k ps).Meets (.pk k' ps')) :
    ∃ q ∈ ps, q ∈ ps' := by
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h1
  obtain ⟨q', hq', e⟩ := List.mem_map.1 h2
  exact ⟨q, hq, wireAt_inj (q := q') (q' := q) e ▸ hq'⟩

theorem inRows_placeIn {b p : ℕ} {y : Shape} (hb : 1 ≤ b) (hy : ys[b - 1]? = some y)
    (hp : p < c.circ.rows s (ys.take (b - 1)) * y.eta) : c.InRows s ys b (wireAt (placeIn b y.eta p)) := by
  have h0 : 0 < y.eta := Nat.pos_of_ne_zero fun e => by simp [e] at hp
  exact ⟨_, _, y, rfl, hb, hy, (Nat.div_lt_iff_lt_mul h0).2 hp, Nat.mod_lt _ h0⟩

variable (h : Fits c z W base)
include h

theorem inRows1 {rest : List Shape} (ha : Allowed s η) {u : Use1} (hu : z.Live1 s (z.tau s η) η.proved u)
    {q : ℕ × ℕ × ℕ} (hq : q ∈ z.places1 s η u) : c.InRows s (η :: rest) 1 (wireAt q) := by
  obtain ⟨p, hp, rfl⟩ := mem_inTurn.1 hq
  refine inRows_placeIn le_rfl rfl ?_
  rw [h.circ]
  exact (Sizes.below1 hu hp).trans_le (Sizes.need1_le ha)

theorem inRows2 (ha : Allowed s (.first ys)) (hy : ∀ y ∈ ys, s.t - s.f ≤ y.eta) (hM : c.readsM s ys = true)
    {u : Use2} (hu : z.Live2 s (z.tau s (.first ys)) u) {q : ℕ × ℕ × ℕ} (hq : q ∈ z.places2 s ys u) :
    ∃ b, 2 ≤ b ∧ c.InRows s ys b (wireAt q) := by
  obtain ⟨p, hp, rfl⟩ := mem_inTurn.1 hq
  have hlt := Sizes.below2 hu hp
  have h0 := (Sizes.allowed_yield ha).1
  simp only [Ctx.readsM, decide_eq_true_eq] at hM
  obtain ⟨y1, y2, rest, rfl⟩ : ∃ y1 y2 rest, ys = y1 :: y2 :: rest := by
    match ys, hM with
    | y1 :: y2 :: rest, _ => exact ⟨y1, y2, rest, rfl⟩
    | [], hM | [_], hM => split_ifs at hM <;> simp at hM
  have e2 : c.circ.rows s [y1] = z.rows2 s y1 := by rw [h.circ]; rfl
  have e3 : c.circ.rows s [y1, y2] = z.rows3 s y1 y2 := by rw [h.circ]; rfl
  simp only [Sizes.later, placeLater, Shape.first, List.headD_cons, List.drop_succ_cons, List.drop_zero] at hlt ⊢
  split_ifs with hp2
  · exact ⟨2, le_rfl, inRows_placeIn (y := y2) (by omega) rfl (e2 ▸ hp2)⟩
  · simp only [List.take_succ_cons, List.take_zero, e3] at hM
    split_ifs at hM with h3
    · have := Sizes.rest_le (z := z) (y1 := y1) (y2 := y2) h0 le_rfl
      rw [h3, Nat.zero_mul] at this
      omega
    · obtain ⟨y3, rfl⟩ : ∃ y3, rest = [y3] := List.length_eq_one_iff.1 (by simpa using hM)
      have := Sizes.rest_le (z := z) (y1 := y1) (y2 := y2) h0 (hy y3 (by simp))
      exact ⟨3, by omega, inRows_placeIn (y := y3) (by omega) rfl (by
        show _ < c.circ.rows s [y1, y2] * y3.eta
        rw [e3]
        omega)⟩

theorem allowed_of_runs {st : Step} (hr : c.circ.runs s η vals st = true) :
    Allowed s η ∧ mayRun z W s vals st = true ∧ base.runs s η vals st = true := by
  rw [h.circ] at hr
  simpa [Plan.circ, and_assoc] using hr

theorem mulOn {k : ℕ} (hM : c.MulOn s ys vals k) :
    Allowed s (.first ys) ∧ k < z.nsteps s ∧ z.isMul s k = true := by
  obtain ⟨h1, h2, h3, -⟩ := hM
  have ha := (allowed_of_runs h h3).1
  rw [h.circ] at h1 h2
  exact ⟨ha, h.steps s _ k h1 h2⟩

theorem onto_of_span {k n : ℕ} (hco : Coords K (W.coeff k) n) {place : ℕ → ℕ × ℕ × ℕ}
    (hp : ∀ p p', place p = place p' → p = p') (a : ℕ) {M : Set A} (hM : M ⊆ spanOf K (W.coeff k) n) :
    c.Onto (.pk k (inTurn place a n)) M := by
  obtain ⟨σ, h1, h2, -⟩ := onto_inTurn (c := c) (by rw [h.circ]; rfl) h.sc_one hco hp a
  exact ⟨σ, h1, fun v hv => h2 v (hM hv)⟩

omit h in
theorem coeff_basis (W : Ways K A) (e : ℕ) : W.coeff (2 + e) = W.basis e := by
  funext n
  rw [Ways.coeff, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem onto_K {place : ℕ → ℕ × ℕ × ℕ} (hp : ∀ p p', place p = place p' → p = p') (a : ℕ) {M : Set A}
    (hM : M ⊆ spanOf K (W.basis (z.e s)) (z.e s)) : c.Onto (.pk (2 + z.e s) (inTurn place a (z.e s))) M :=
  onto_of_span h (coeff_basis W _ ▸ (h.basis s).2) hp a (coeff_basis W _ ▸ hM)

theorem listVals_scalar {k : ℕ} (hm : c.circ.mode s η k = .mul) {v : A} (hv : v ∈ c.listVals s η vals k) :
    ∃ r : K, v = r • (1 : A) := by
  obtain ⟨x, hv⟩ := hv
  rw [Ctx.preVals, if_pos hm, h.circ] at hv
  rw [h.circ] at hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, l, hl⟩ := h.scalars s η vals k hm p hp (onFirst x)
  exact ⟨a * b - l, by rw [← ha, ← hb, ← hl, ← map_mul, ← map_sub, Algebra.algebraMap_eq_smul_one]⟩

def ofMul : MulUse → Use1 ⊕ Use2
  | .zero k u g i => .inr (.zero k u g i)
  | .mu k j g => .inr (.mu k j g)
  | .nu k i => .inl (.nu k i)

theorem useIn {u : MulUse} (hu : c.UseIn s ys vals u) :
    Live z s ys (ofMul u) ∧ ∃ k, c.useWire s ys u = .pk k (places z s ys (ofMul u)) := by
  cases u with
  | zero k col g i =>
    obtain ⟨-, h1, h2⟩ := mulOn h hu.1
    refine ⟨⟨h1, h2, hu.2.2.1.trans_le ?_, hu.2.2.2⟩, 0, by simp only [Ctx.useWire, h.circ]; rfl⟩
    have hm := hu.1.2.1
    rw [h.circ] at hm ⊢
    exact Nat.div_le_div_right (Nat.add_le_add_right (h.len s _ vals k hm) _)
  | mu k j g => exact ⟨⟨(mulOn h hu.1).2.1, (mulOn h hu.1).2.2, hu.2.2⟩, _, by simp only [Ctx.useWire, h.circ]; rfl⟩
  | nu k i => exact ⟨⟨(mulOn h hu.1).2.1, (mulOn h hu.1).2.2, hu.2⟩, _, by simp only [Ctx.useWire, h.circ]; rfl⟩

theorem mulFresh : ∀ s ys vals vals' u u', c.UseIn s ys vals u → c.UseIn s ys vals' u' →
    c.Takes s ys (Ctx.UseFrom u) (c.useWire s ys u) (c.hidden s ys vals u) ∧
      ((c.useWire s ys u).Meets (c.useWire s ys u') → u = u') := by
  intro s ys vals vals' u u' hu hu'
  obtain ⟨hl, -⟩ := useIn h hu
  refine ⟨?_, fun hm => ?_⟩
  · have mul : ∀ {k w v}, c.MulOn s ys vals k → w ∈ spanOf K (W.basis (z.e s)) (z.e s) →
        v ∈ c.listVals s (.first ys) vals k → w * v ∈ spanOf K (W.basis (z.e s)) (z.e s) := fun hM hw hv => by
      obtain ⟨r, rfl⟩ := listVals_scalar h hM.2.1 hv
      rw [mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ _ hw
    cases u with
    | zero k col g i =>
      rw [show c.useWire s ys (.zero k col g i) = .pk 0 (z.places2 s ys (.zero k col g i)) by
        simp only [Ctx.useWire, h.circ]; rfl]
      refine ⟨fun v hv => ?_, onto_of_span h ⟨LinearMap.pi fun _ => W.sc, fun i hi i' hi' => ?_⟩
        (fun _ _ => placeLater_inj) _ fun v hv => ?_⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
        exact inRows2 h (mulOn h hu.1).1 hu.1.2.2.2.2 hu.2.1 (u := .zero k col g i) hl hq
      · simp only [Sizes.count2] at hi hi'
        rw [if_pos (by omega)]
        exact h.sc_one
      · obtain ⟨r, rfl⟩ := listVals_scalar h hu.1.2.1 hv
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Nat.one_pos, rfl⟩)
    | mu k j g =>
      rw [show c.useWire s ys (.mu k j g) = .pk (2 + z.e s) (z.places2 s ys (.mu k j g)) by
        simp only [Ctx.useWire, h.circ]; rfl]
      refine ⟨fun v hv => ?_, onto_K h (fun _ _ => placeLater_inj) _ ?_⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
        exact inRows2 h (mulOn h hu.1).1 hu.1.2.2.2.2 hu.2.1 (u := .mu k j g) hl hq
      · rintro _ ⟨ds, hs, q, v, hv, rfl⟩
        exact mul hu.1 (h.weight s ds _ j hs q) hv
    | nu k i =>
      rw [show c.useWire s ys (.nu k i) = .pk (2 + z.e s) (z.places1 s (.first ys) (.nu k i)) by
        simp only [Ctx.useWire, h.circ]; rfl]
      refine ⟨fun v hv => ?_, onto_K h (fun _ _ => placeIn_inj) _ ?_⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
        obtain ⟨y, rest, rfl⟩ := List.exists_cons_of_ne_nil hu.1.2.2.2.1
        exact ⟨1, rfl, inRows1 h (mulOn h hu.1).1 (u := .nu k i) hl hq⟩
      · rintro _ ⟨dg, q, rfl, v, hv, rfl⟩
        exact mul hu.1 (h.digestW dg q) hv
  · obtain ⟨-, k, e⟩ := useIn h hu
    obtain ⟨hl', k', e'⟩ := useIn h hu'
    rw [e, e'] at hm
    obtain ⟨q, hq, hq'⟩ := meets_pk hm
    have := one_use hl hl' hq hq'
    cases u <;> cases u' <;> simp_all [ofMul]

theorem coefWire (k g : ℕ) : c.coefWire s η k g = .pk 1 (z.places1 s η (.coef k g)) := by
  simp only [Ctx.coefWire, h.circ]
  rfl

omit h in
theorem chunks_le (s : Sid P A) : s.chunks' ≤ 3 := by
  unfold Sid.chunks'
  split_ifs <;> omega

theorem coefFresh : ∀ s η vals, s.hd.kind ≠ .sign → c.circ.runs s η vals .give = true →
    ∀ k < s.chunks', ∀ g ∈ List.range' 1 s.d', c.Takes s [η] (· = 1) (c.coefWire s η k g) (c.chunkVals k) ∧
      ∀ k' < s.chunks', ∀ g' ∈ List.range' 1 s.d', (c.coefWire s η k g).Meets (c.coefWire s η k' g') →
        k = k' ∧ g = g' := by
  intro s η vals hk hr k h1 g h2
  have live : ∀ {k g}, k < s.chunks' → g ∈ List.range' 1 s.d' → z.Live1 s (z.tau s η) η.proved (.coef k g) :=
    fun h1 h2 => ⟨hk, h1, (List.mem_range'_1.1 h2).1, by have := (List.mem_range'_1.1 h2).2; omega⟩
  rw [coefWire h]
  refine ⟨⟨fun v hv => ?_, onto_of_span h (k := 1) (h.units k (h1.trans_le (chunks_le s))).2 (fun _ _ => placeIn_inj) _ ?_⟩,
    fun k' h1' g' h2' hm => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
    exact ⟨1, rfl, inRows1 h (allowed_of_runs h hr).1 (live h1 h2) hq⟩
  · rintro _ ⟨s', η', vals', x, hg, rfl⟩
    rw [h.circ]
    exact h.chunk s' η' vals' k _ hg
  · rw [coefWire h] at hm
    obtain ⟨q, hq, hq'⟩ := meets_pk hm
    simpa using places1_apart (live h1 h2) (live h1' h2') hq hq'

omit h in
theorem of_lt_tau {r : ℕ} (hr : r < z.tau s η) : s.hd.kind = .sign ∧ Allowed s η := by
  by_contra hn
  rw [Sizes.tau, if_neg hn] at hr
  omega

theorem attemptIn : ∀ s η r, r < c.circ.nattempts s η → ∀ w ∈ c.circ.attemptWires s η r, c.InRows s [η] 1 w := by
  intro s η r hr w hw
  rw [h.circ] at hr hw
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
  exact inRows1 h (of_lt_tau hr).2 (u := .attemptNo r) ⟨(of_lt_tau hr).1, hr⟩ hq

theorem attemptFresh : ∀ s η r r', r ≠ r' → ∀ w ∈ c.circ.attemptWires s η r, w ∉ c.circ.attemptWires s η r' := by
  intro s η r r' hne w hw hw'
  rw [h.circ] at hw hw'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
  obtain ⟨q', hq', e⟩ := List.mem_map.1 hw'
  obtain rfl := wireAt_inj e
  obtain ⟨p, hp, rfl⟩ := mem_inTurn.1 hq
  obtain ⟨p', hp', e⟩ := mem_inTurn.1 hq'
  obtain rfl := placeIn_inj e
  exact hne (turn_inj (a := 0) (by simpa [Sizes.start1, Sizes.count1] using hp)
    (by simpa [Sizes.start1, Sizes.count1] using hp'))

theorem attemptOnly : ∀ s η m vals st r (x y : Wire → A), st.attemptNo = some r → (∀ k, x (.key k) = y (.key k)) →
    (∀ w ∈ c.circ.attemptWires s η r, x w = y w) → ∀ φ ∈ c.circ.forms s η m vals st, φ.lin x = φ.lin y := by
  intro s η m vals st r x y hst hk hw φ hφ
  rw [h.circ] at hw hφ
  exact h.attempts s η m vals st r hst φ hφ x y hk fun q hq => hw _ (List.mem_map_of_mem hq)

theorem attempts_max : ∀ s η, c.circ.nattempts s η ≤ c.circ.maxAttempts s := fun s η => by
  rw [h.circ]
  exact z.tau_le s η

end Gyre.Async.Plan
