import NistP.Small.End
/-! # What the comb writers give -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real Ideal RTree)
variable {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

def listed (l : List (C.F × C.F)) : List (List ℕ) := l.flatMap fun q => [[q.1.val], [q.2.val]]

/-- Combs 2 and 3 are given a random scale as input 12. -/
def Factor (C : Curve) (ι : ℕ → List ℕ) (i : ℕ) : Prop := 2 ≤ i → ∃ f, ι 12 = [f] ∧ 0 < f ∧ f < C.p
def factorOf (C : Curve) (ι : ℕ → List ℕ) (i : ℕ) : C.F := if i = 3 then ((ι 12).headD 0 : ℕ) else 1

theorem factor_real {f} (e : ι 12 = [f]) : factor (S) = ((f : C.F) ^ 2, (f : C.F) ^ 3) := by
  simp only [factor, inp_real, e, set_real, ops_real, ops, ringOps, Prod.mk.injEq]; constructor <;> ring
omit rt in
theorem over_raise {Z F : C.F} {P : C.Point} {q} (h : Over Z P q) : Over (Z * F) P ((ops C).raise q (F ^ 2, F ^ 3)) := by
  obtain ⟨x, y, a, rfl⟩ := h
  exact ⟨x, y, a, by simp only [Ops.raise, ops, ringOps, Prod.mk.injEq]; constructor <;> ring⟩

/-- What the test on the curve leaves in T3. -/
def offBy (C : Curve) (x y : ℕ) : C.F := 4 * ((y : C.F) ^ 2 - (x ^ 3 + -3 * x + C.b))

omit rt in
theorem offBy_zero {x y : ℕ} : offBy C x y = 0 ↔ (y : C.F) ^ 2 = x ^ 3 + -3 * x + C.b := by
  rw [offBy, show (4 : C.F) = 2 * 2 by norm_num, mul_eq_zero, mul_self_eq_zero, or_iff_right two_ne, sub_eq_zero]

/-- The values l: the entries at the places, at scale Z, and for a point seen once the start, Z² and Z³ behind them. -/
def Lists (s : Shape) (once : Bool) (P : C.Point) (Z : C.F) (r : List (List ℕ)) : Prop :=
  ∃ l, List.Forall₂ (fun a q => Over Z (entryOf s P a) q) (places s once ++ if once then [(s.count, 0)] else []) l ∧ r = listed (l ++ if once then [(Z ^ 2, Z ^ 3)] else [])

/-- What ON_CURVE leaves of P: its state in the slope plane, or by windows x and 2y -/
def Opened (K : Consts) (P : C.Point) (σ η t H : C.F) : Prop := if K.windows = 0 then Entered P σ η t H else Over 1 P (σ, η)

theorem once_real (k : K.Of C R) (w : Writable (K.shape 2) true) {P : C.Point} (hP : P ≠ 0) {σ η t H : C.F} (e : Opened K P σ η t H) {f} (ef : ι 12 = [f]) (f0 : 0 < f) (f1 : f < C.p) :
    ∃ Z, Z ≠ 0 ∧ Lists (K.shape 2) true P Z (once (S) K [σ, η, t, H]) := by
  have fz : (f : C.F) ≠ 0 := fun e => absurd (Nat.le_of_dvd f0 ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by omega)
  have all {r : List (C.F × C.F) × (C.F × C.F) × C.F × C.F} : (∃ Z, Z ≠ 0 ∧ List.Forall₂ (fun e q => Over Z (entryOf (K.shape 2) P (0, e)) q) sixPlaces r.1 ∧ Over Z (2 • P) r.2.1 ∧ r.2.2 = (Z ^ 2, Z ^ 3)) →
      ∃ Z, Z ≠ 0 ∧ Lists (K.shape 2) true P Z (coordinates (S) (r.1 ++ [r.2.1, r.2.2])) := fun ⟨Z, z0, a, b, c⟩ =>
    ⟨Z, z0, _, List.rel_append (R := fun a q => Over Z (entryOf (K.shape 2) P a) q) (List.forall₂_map_left_iff.2 a) (.cons (by simpa [entryOf] using b) .nil), by simp only [if_true, ← c, List.append_assoc]; rfl⟩
  simp only [once, inp_real, ef, set_real]
  unfold Opened at e
  split at e <;> rename_i c
  · rw [if_pos c]; exact all (onceComb_spec (k.fits 2 (by decide)).1.1 w hP e fz)
  · rw [if_neg c]; exact all ((k.wide c).1 ▸ windowComb_spec (k.wide c).2.1 hP e fz)

section
variable {x y : ℕ} (hx : x < C.p) (hy : y < C.p) (e0 : ι 10 = [x]) (e1 : ι 11 = [y]) (e3 : ι 13 = [(4 * C.b : C.F).val])
include e0 e1
theorem entered_real : entered (S) = (ops C).entry6 (x : C.F) (y + y) := by simp only [entered, inp_real, e0, e1, set_real, ops_real]; rfl
theorem left_real : ∃ σ η t H : C.F, left (S) K = [σ, η, t, H] ∧ ∀ P : C.Point, IsAff P (x : C.F) y → Opened K P σ η t H := by
  unfold left Opened
  split
  · obtain ⟨σ, η, t, H, e⟩ : ∃ σ η t H, ((ops C).entry6 (x : C.F) (y + y)).1 = [σ, η, t, H] := ⟨_, _, _, _, rfl⟩
    refine ⟨σ, η, t, H, by rw [entered_real e0 e1, e], fun P hP => ?_⟩
    obtain ⟨_, _, _, _, e', h⟩ := entry6_spec hP
    cases e.symm.trans e'; exact h
  · exact ⟨_, _, _, _, rfl, fun P hP => ⟨_, _, hP, by simp [inp_real, e0, e1, set_real, ops_real, ops, ringOps, two_mul]⟩⟩
include e3
theorem off_real : off (S) = offBy C x y := by
  simp only [off, entered_real e0 e1, entry6_off, inp_real, e3, set_real, ZMod.natCast_zmod_val, ops_real, offBy]
  simp only [ops, ringOps]; ring

include hx hy
theorem offNeeds_real : ∀ a ∈ offNeeds (S), (D).pre a.1 a.2 := by
  simp only [offNeeds, List.forall_mem_append]
  exact ⟨⟨by simp [inp_real, e0, e1, e3, pre_set, hx, hy, ZMod.val_lt], opening_real⟩, fine_real⟩

/-- STATUS: in the model, the first run of a writer leaves `offBy` in T3, which is zero exactly on the curve (`offBy_zero`). -/
theorem onCurve_real : (onCurve (S)).Holds (D) [[(offBy C x y).val]] :=
  ⟨offNeeds_real hx hy e0 e1 e3, by rw [off_real e0 e1 e3]; rfl⟩

theorem curveTest_real : ∃ σ η t H : C.F, (curveTest (S) K).Holds (D) [[0], [(offBy C x y).val], [0], [1], [σ.val], [η.val], [t.val], [H.val]] ∧
    ∀ P : C.Point, IsAff P (x : C.F) y → Opened K P σ η t H := by
  haveI := Fact.mk C.p_prime.one_lt
  obtain ⟨σ, η, t, H, e, o⟩ := left_real (R := R) (K := K) e0 e1
  refine ⟨σ, η, t, H, ⟨offNeeds_real hx hy e0 e1 e3, ?_⟩, o⟩
  simp only [off_real e0 e1 e3, e, all_real, status_real, if_neg (show ones ≠ 0 by decide), get_real]
  simp [ops_real, ops, ringOps, ZMod.val_one, get_real]

/-- STATUS: the writer gives the start and the entries of all tables: affine, at one scale Z (i = 2), or at the random scale (i = 3). -/
theorem writer_real (k : K.Of C R) {i} (hi : i < 4) (w : Writable (K.shape i) (i == 2)) {P : C.Point} (hP : IsAff P (x : C.F) y) (hF : Factor C ι i) :
    ∃ (Z : C.F) (r : List (List ℕ)), Z ≠ 0 ∧ (i ≠ 2 → Z = factorOf C ι i) ∧ Lists (K.shape i) (i == 2) P Z r ∧ (writer (S) K i).Holds (D) ([0] :: r) := by
  obtain ⟨σ, η, t, H, en, e⟩ := entry6_spec hP
  have z : (S).get (off (S)) = [0] := by rw [off_real e0 e1 e3, offBy, hP.eqn, sub_self, mul_zero, get_real, ZMod.val_zero]
  have on := offNeeds_real (R := R) hx hy e0 e1 e3
  have fn : ∀ a ∈ factorNeeds (S) (2 ≤ i), (D).pre a.1 a.2 := by
    by_cases h2 : 2 ≤ i
    · obtain ⟨f, ef, -, f1⟩ := hF h2; simp [factorNeeds, inp_real, ef, pre_set, f1]
    · simp [factorNeeds, h2]
  simp only [writer, z, entered_real e0 e1, en]
  split <;> rename_i n2
  · subst n2
    obtain ⟨f, ef, f0, f1⟩ := hF le_rfl
    obtain ⟨_, _, _, _, el, o⟩ := left_real (R := R) (K := K) e0 e1
    obtain ⟨Z, z0, l⟩ := once_real k w hP.ne_zero (o P hP) ef f0 f1
    exact ⟨Z, _, z0, nofun, el ▸ l, by simpa only [List.append_nil] using List.forall_mem_append.2 ⟨on, fn⟩, rfl⟩
  rw [show (i == 2) = false by simpa using n2] at w ⊢
  have hl := keptComb_spec (k.room i hi) w hP.ne_zero e
  have inv (L : List (List (C.F × C.F) × C.F × C.F)) : ∀ a ∈ L.flatMap fun c => [("inverse", [[K.p], [c.2.2.val]]), ("set", [[c.2.2⁻¹.val]])], (D).pre a.1 a.2 := by
    simp only [List.forall_mem_flatMap, List.forall_mem_cons]; exact fun _ _ => by simp [pre_inverse, pre_set, k.p, ZMod.val_lt]
  have co (l) : coordinates (S) l = listed l := rfl
  simp only [set_real, ops_real, co, inverse_real k.p, ZMod.natCast_zmod_val, get_real, num_real, Lists, places, Bool.false_eq_true, if_false, List.append_nil, factorOf]
  have N := List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨on, fn⟩, inv ((ops C).keptComb (K.shape i) ((ops C).plane σ η t H))⟩
  split <;> rename_i n3
  · obtain ⟨f, ef, f0, f1⟩ := hF (by omega)
    refine ⟨1 * f, _, mul_ne_zero one_ne_zero fun e => absurd (Nat.le_of_dvd f0 ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by omega), fun _ => by simp [ef],
      ⟨_, List.forall₂_map_right_iff.2 (hl.imp fun _ _ => over_raise), rfl⟩, N, ?_⟩
    simp only [factor_real ef, listed, List.map_flatMap, List.flatMap_assoc]; rfl
  · exact ⟨1, _, one_ne_zero, fun _ => rfl, ⟨_, hl, rfl⟩, N, by simp only [listed, List.flatMap_assoc]; rfl⟩
end

/-- STATUS: ONCE_COMB gives the entries and the start of the comb of a point seen once, at one scale Z that is not zero. -/
theorem onceComb_real (k : K.Of C R) (w : Writable (K.shape 2) true) {P : C.Point} (hP : P ≠ 0) {σ η t H : C.F} (e : Opened K P σ η t H) (e0 : Paired ι 40 (σ, η)) (e1 : Paired ι 42 (t, H)) (hF : Factor C ι 2) :
    ∃ (Z : C.F) (r : List (List ℕ)), Z ≠ 0 ∧ Lists (K.shape 2) true P Z r ∧ (onceComb (S) K).Holds (D) ([0] :: r) := by
  obtain ⟨f, ef, f0, f1⟩ := hF le_rfl
  obtain ⟨Z, z0, l⟩ := once_real k w hP e ef f0 f1
  refine ⟨Z, _, z0, l, List.forall_mem_cons.2 ⟨by simp [inp_real, ef, pre_set, f1], fine_real⟩, ?_⟩
  simp only [all_real, status_real, if_neg (show ones ≠ 0 by decide), List.map_cons, List.map_nil, inp_real, e0.1, e0.2, e1.1, e1.2, cast_real, ZMod.natCast_zmod_val]

end NistP.Small
