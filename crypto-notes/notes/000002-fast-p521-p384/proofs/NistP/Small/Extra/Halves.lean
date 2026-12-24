import NistP.Small.Extra.Teeth
/-! # The programs of public.h on combs of several points -/
namespace NistP.Small
variable [rt : Routines]
open NistP.SmallBase Expect
open NistP.SmallBase.Trace (real)
variable {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

/-- Four inputs from h on are the state of P in the slope plane. -/
def Stashed (ι : ℕ → List ℕ) (h : ℕ) (P : C.Point) : Prop := ∃ σ η t H, Entered P σ η t H ∧ Paired ι h (σ, η) ∧ Paired ι (h + 2) (t, H)

/-- The values r: entries, start and scale, which are those of the teeth T and the start A unless the scale is zero -/
def Dealt (T : ℕ → C.Point) (A : C.Point) (r : List (List ℕ)) : Prop := ∃ (Z : C.F) (l : List (C.F × C.F)) (q : C.F × C.F), l.length = 32 ∧ r = listed (l ++ [q, (Z ^ 2, Z ^ 3)]) ∧
  (Z ≠ 0 → List.Forall₂ (fun e x => Over Z (tableF T (T 5) 5 e) x) sixPlaces l ∧ Over Z A q)

/-- The values r are the states of the points l, four each. -/
def States : List C.Point → List (List ℕ) → Prop
  | [], r => r = []
  | P :: l, r => ∃ σ η t H r', Entered P σ η t H ∧ r = [σ.val] :: [η.val] :: [t.val] :: [H.val] :: r' ∧ States l r'

/-- The points whose states the piece for a point B keeps: n teeth, and behind those of the first point the start, twice -/
def shareOf (c n : ℕ) (first : Bool) (B : C.Point) : List C.Point := (List.range n).map (fun v => 2 ^ (c * v) • B) ++ if first then [2 • B, 2 • B] else []

omit rt in
theorem entered_iff {P : C.Point} {σ η t H} : Entered P σ η t H ↔ InPlane P ((ops C).plane σ η t H).sixth := Iff.rfl

theorem stashed_real {i} {P : C.Point} (h : Stashed ι (40 + 4 * i) P) : InPlane P (stashed (S) i).sixth := by
  obtain ⟨σ, η, t, H, e, a, b⟩ := h
  have : stashed (S) i = (ops C).plane σ η t H := by
    simp only [stashed, Expect.state, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, inp_real, ← add_assoc, add_zero, a.1, a.2, b.1,
      show 40 + 4 * i + 3 = 40 + 4 * i + 2 + 1 from rfl, b.2, cast_real, ZMod.natCast_zmod_val]
    rfl
  rw [this]; exact e

/-- STATUS: BASES gives the table of six teeth and the start, from their states, unless the scale is zero.  When that happens is not stated: the calls then take the complete path. -/
theorem bases_real {T : ℕ → C.Point} {A : C.Point} (h : ∀ i < 6, Stashed ι (40 + 4 * i) (T (sixOrder.getD i 0))) (a : Stashed ι (40 + 4 * 6) A) (hF : Factor C ι 2) :
    ∃ r, Dealt T A r ∧ (bases (S)).Holds (D) ([0] :: r) := by
  obtain ⟨f, ef, f0, f1⟩ := hF le_rfl
  have fz : (f : C.F) ≠ 0 := fun e => absurd (Nat.le_of_dvd f0 ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by omega)
  obtain ⟨Z, l, z, o⟩ := from_spec (T := T) (A := A) (ps := (List.range 7).map (stashed (S)))
    (.cons (stashed_real (h 0 (by decide))) (.cons (stashed_real (h 1 (by decide))) (.cons (stashed_real (h 2 (by decide))) (.cons (stashed_real (h 3 (by decide)))
      (.cons (stashed_real (h 4 (by decide))) (.cons (stashed_real (h 5 (by decide))) (.cons (stashed_real a) .nil))))))) fz
  refine ⟨_, ⟨Z, _, _, l, rfl, o⟩, List.forall_mem_cons.2 ⟨by simp [inp_real, ef, pre_set, f1], fine_real⟩, ?_⟩
  simp only [fine_status, inp_real, ef, set_real, ← z]
  rfl

theorem states_of : ∀ {l : List C.Point} {ps : List (Plane C.F)}, List.Forall₂ (fun P p => InPlane P p.sixth) l ps →
    States l (ps.flatMap fun q => [(S).get q.σ, (S).get q.η, (S).get q.t, (S).get ((S).add q.w q.σ)])
  | _, _, .nil => rfl
  | _, _, .cons (b := p) h r => ⟨_, _, _, _, _, by
      have w : p.w = p.e + p.t := h.1
      have : (ops C).plane p.σ p.η p.t (p.w + p.σ) = p := by
        cases p; simp only [Ops.plane, ops, ringOps, Plane.mk.injEq, add_sub_cancel_right, and_true] at w ⊢; rw [w]; ring
      exact entered_iff.2 (this.symm ▸ h), rfl, states_of r⟩

omit rt in
theorem share_spec {c n} (hc : 1 ≤ c) (hn : 1 ≤ n) (first) {B : C.Point} (hB : B ≠ 0) {p} (h : InPlane B p.sixth) :
    List.Forall₂ (fun P q => InPlane P q.sixth) (shareOf c n first B) ((ops C).share c n first p) := by
  have chain (m) {P : C.Point} {q : Plane C.F} (i : InPlane P q.sixth) (L : Long P) : List.Forall₂ (fun P q => InPlane P q.sixth) ((List.range m).map fun v => 2 ^ (c * v) • P) ((ops C).chain c m q) := by
    obtain ⟨l, k⟩ := InPlane.chain two_ne three_ne c m i L
    simp only [← chain_sixth, List.length_map, List.getElem_map] at l k
    exact List.forall₂_of_length_eq_of_get (by simp [l]) fun v _ hv => by simpa using k v hv
  cases first
  · simpa [shareOf, Ops.share] using chain n h (long hB)
  have d := h.double two_ne three_ne (long hB)
  have e := chain (n - 1) (q := (ops C).doubles (c - 1) ((ops C).double p)) (by rw [doubles_sixth, double_sixth]; exact d.doubles two_ne three_ne (c - 1) ((long hB).pow 1)) (((long hB).pow 1).pow _)
  rw [← double_sixth, pow_one] at d
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [shareOf, Ops.share, if_true, List.range_succ_eq_map, List.map_cons, List.map_map, mul_zero, pow_zero, one_smul, List.cons_append]
  refine .cons h (List.rel_append ?_ (.cons d (.cons d .nil)))
  rw [List.map_congr_left (g := fun v => 2 ^ (c * v) • 2 ^ (c - 1) • 2 ^ 1 • B) fun v _ => ?_]
  · exact e
  simp only [Function.comp, smul_smul, ← pow_add]
  rw [← add_assoc, show c * v.succ = c * v + (c - 1) + 1 by rw [Nat.succ_eq_add_one, mul_add]; omega]

variable (k : K.Of C R)
include k

/-- STATUS: a piece of `bases` keeps the states of the teeth of its point. -/
theorem piece_real {count j} (hc : 1 ≤ 6 / count) {B : C.Point} (hB : B ≠ 0) {σ η t H} (e : Opened K B σ η t H) (e0 : Paired ι 40 (σ, η)) (e1 : Paired ι 42 (t, H)) :
    ∃ r, States (shareOf K.across (6 / count) (j == 0) B) r ∧ (piece (S) K count j).Holds (D) ([0] :: r) := by
  have c1 : 1 ≤ K.across := by have := C.bits_large; unfold Consts.across; rw [k.bits]; omega
  refine ⟨_, states_of (R := R) (ι := ι) (share_spec c1 hc _ hB ?_), fine_real, by rw [fine_status]; rfl⟩
  simp only [List.map_cons, List.map_nil, inp_real, e0.1, e0.2, e1.1, e1.2, cast_real, ZMod.natCast_zmod_val]
  unfold Opened at e
  split at e <;> rename_i w
  · rw [if_pos w]; exact e
  · obtain ⟨x, y, i, z⟩ := e
    obtain ⟨a, b, c, d, u, v⟩ := entry6_spec i
    obtain ⟨rfl, rfl⟩ : σ = x ∧ η = y + y := by simpa [two_mul] using z
    simp only [List.getD_cons_zero, List.getD_cons_succ, ops_real, u, if_neg w]
    exact v

/-- STATUS: HALVES gives the digits of u, for a sum without the start. -/
theorem halves_real {u : ℕ} (e : ι 12 = [u]) (h : u < C.n) : (halves (S) K).Holds (D) ([0] :: (digitsOf C (K.shape 0) (u + 2 ^ (K.shape 0).columns) ++ [0]).map ([·])) :=
  ⟨fine_real, by simp [fine_status, digits_real k e (bare_real k h), nought_real]⟩

omit k in
theorem spans_real {F : C.F} {t : List (C.F × C.F)} (l : t.length = 32) (d : Describes 1 ι [t]) {u} (e : ι 11 = [u]) (hu : u < 2 ^ 576) :
    points (S) K (spans (S) K) = (List.range K.across).map (fun j => (ops C).entry t ((wide K.across).mark u 0 j)) ∧ ∀ x ∈ found (S) K (spans (S) K), (D).pre x.1 x.2 := by
  have dg {j} (hj : j < K.across) : digit (S) ⟨across K, 6, 1, 0, 0⟩ [u] 0 j = [(wide K.across).mark u 0 j] := by
    show (((List.range K.across).map fun j => [digitAt K.across ((wide K.across).first 0) ((wide K.across).first (0 + 1) - 1) u j]) ++ [[0], [1]]).getD j [] = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj)]
    simp [List.getElem?_range hj, digitAt, Shape.mark, wide, Shape.first, ← index_eq ⟨K.across, 6, 1, 0, 0⟩]
  have all (j) := look_real (R := R) (K := K) d (m := 0) (v := (wide K.across).mark u 0 j) one_pos (l ▸ (mark_teeth (fun _ => C.G) ..).1)
  have s : spans (S) K = (List.range K.across).map fun j => (0, [(wide K.across).mark u 0 j]) :=
    List.map_congr_left fun j hj => by rw [inp_real, e, num_real, add_real, add_zero, Nat.mod_eq_of_lt hu, dg (List.mem_range.1 hj)]
  rw [s]
  constructor
  · simp only [points, List.map_map]
    exact List.map_congr_left fun j _ => List.head_eq_of_cons_eq (all j).1
  · simp only [found, List.flatMap_map, List.forall_mem_flatMap]
    exact fun j _ x hx => (all j).2 x (by simpa [found] using hx)

/-- STATUS: HALVES_SUM gives [2 k₁] P and the sum of the teeth with the bits of u as signs, unless F is zero. -/
theorem halvesSum_real (lt : (K.shape 0).columns < K.across) {P : C.Point} {t} (ht : Scaled 1 (K.shape 0) P t) {T A} (hc : HasTeeth ι T A) {k₁ u : ℕ} (h₁ : k₁ < C.n) (e : ι 11 = [u]) (hu : u < 2 ^ 576)
    (h : Picked ι (rowsFor C (K.shape 0) 1 t t (k₁ + 2 ^ (K.shape 0).columns) (k₁ + 2 ^ (K.shape 0).columns))) :
    ∃ (E : C.F) (r : C.F × C.F), (halvesSum (S) K).Holds (D) [[0], [(E ^ 2).val], [r.1.val], [r.2.val], [(E ^ 2).val], [(E ^ 3).val]] ∧
      Arrived ((2 * k₁ : C.S) • P + (2 ^ K.across • A + spanned T K.across u)) E r := by
  obtain ⟨F, t', q, l, d, z, s, o⟩ := hc
  obtain ⟨f, a⟩ := (k.fits 0 (by decide)).1
  obtain ⟨E, r, es, g⟩ := halves_spec f a k.both.1 lt ht h₁ F t' q u
  obtain ⟨p1, p2⟩ := spans_real (R := R) (K := K) (F := F) l d e hu
  refine ⟨E, r, ?_, g T A o⟩
  simp only [halvesSum, fine_status, given_real h, pair_real z, pair_real s, p1, ops_real, rowsFor, es, get_real]
  exact ⟨List.forall_mem_append.2 ⟨fine_real, p2⟩, rfl⟩

omit k in
/-- STATUS: EQUAL gives (x·F² − X)² + (2y·F³ − N)² and F². -/
theorem equal_real {x y : ℕ} {r z : C.F × C.F} (ex : ι 10 = [x]) (ey : ι 11 = [y]) (hx : x < C.p) (hy : y < C.p) (i0 : Paired ι 20 r) (i2 : Paired ι 22 z) :
    (equal (S)).Holds (D) [[0], [((x * z.1 - r.1) ^ 2 + (2 * y * z.2 - r.2) ^ 2).val], [z.1.val]] := by
  simp only [equal, inp_real, ex, ey, i0.1, i0.2, i2.1, i2.2, cast_real, set_real, ZMod.natCast_zmod_val, fine_status, get_real]
  refine ⟨List.forall_mem_cons.2 ⟨hx, List.forall_mem_cons.2 ⟨hy, fine_real⟩⟩, ?_⟩
  simp only [Ops.dbl, ops_real, ops, ringOps, sq, two_mul]

end NistP.Small
