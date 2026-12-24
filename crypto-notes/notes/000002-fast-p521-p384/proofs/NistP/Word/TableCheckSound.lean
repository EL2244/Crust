import NistP.Word.TableCheck
import NistP.Spec.CombThm
/-! # Soundness of the check of stored multiples -/
namespace NistP.Word
open Isa NistP.Arith NistP.Curve

variable {C : Curve}

def Scale.x (s : Scale) (C : Curve) (X : C.F) : C.F := s.ax * X + s.bx
def Scale.y (s : Scale) (C : Curve) (Y : C.F) : C.F := s.ay * Y + s.by'

theorem cast_toNat_emod (a : ℤ) : (((a % (C.p : ℤ)).toNat : ℕ) : C.F) = (a : C.F) := by
  have hp : (C.p : ℤ) ≠ 0 := by exact_mod_cast C.p_prime.ne_zero
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg a hp), ZMod.intCast_mod]

theorem Scale.point_cast (s : Scale) (e : ℤ × ℤ) :
    (((s.point C.p e).1 : ℕ) : C.F) = s.x C e.1 ∧ (((s.point C.p e).2 : ℕ) : C.F) = s.y C e.2 := by
  simp only [Scale.point, cast_toNat_emod, Scale.x, Scale.y]
  push_cast
  exact ⟨rfl, rfl⟩

theorem isRoot_sound {d : ℕ} {h : ℕ × ℕ} (e : isRoot C.toParams d h = true) :
    ∃ H : C.Point, IsAff H (h.1 : C.F) (h.2 : C.F) ∧ (d : ℤ) • H = C.G := by
  simp only [isRoot, Bool.and_eq_true] at e
  obtain ⟨H, hH⟩ := onCurve_iff.1 e.1
  have a := isAff_of_toExec (E := h) hH
  exact ⟨H, a, by rw [natCast_zsmul]; exact (Curve.isMul_sound a e.2).point_eq C.G_isAff⟩

/-- STATUS: if `areCombs` accepts, each stored pair stands for the multiple of `H` that its table names. -/
theorem areCombs_sound {s : Scale} {h : ℕ × ℕ} {H : C.Point} (hH : IsAff H (h.1 : C.F) (h.2 : C.F)) :
    ∀ {ts : List Sched.Table} {ls : List (List (ℤ × ℤ))}, areCombs C.toParams s h ts ls = true →
      ∀ tab, tab < ts.length → (ls.getD tab []).length = 2 ^ (ts.getD tab default).low.length ∧
        ∀ i E, (ls.getD tab [])[i]? = some E →
          IsAff ((ts.getD tab default).entry i • H) (s.x C E.1) (s.y C E.2)
  | [], _, _, _, ht => by simp at ht
  | _ :: _, [], e, _, _ => by simp [areCombs] at e
  | t :: ts, l :: ls, e, 0, _ => by
    simp only [areCombs, Bool.and_eq_true] at e
    obtain ⟨h1, h2⟩ := isComb_sound hH e.1
    refine ⟨by simpa using h1, fun i E hi => ?_⟩
    have := isAff_of_toExec (h2 i (s.point C.p E) (by simpa using ⟨E.1, E.2, by simpa using hi, rfl⟩))
    rwa [(s.point_cast E).1, (s.point_cast E).2] at this
  | t :: ts, l :: ls, e, tab + 1, ht => by
    simp only [areCombs, Bool.and_eq_true] at e
    simpa using areCombs_sound hH e.2 tab (by simpa using ht)

/-- The points of a schedule's tables. -/
def tablePoints (S : Sched.Schedule) (H : C.Point) (tab i : ℕ) : C.Point := (S.tables.getD tab default).entry i • H

theorem tablePoints_ok (S : Sched.Schedule) (H : C.Point) : S.TablesOk H (tablePoints S H) := fun _ _ _ _ => rfl

/-- STATUS: checked tables over a checked root of the base point meet the assumptions of a fixed-base schedule. -/
theorem tables_sound {S : Sched.Schedule} {s : Scale} {d : ℕ} {h : ℕ × ℕ} {ls : List (List (ℤ × ℤ))}
    (r : isRoot C.toParams d h = true) (e : areCombs C.toParams s h S.tables ls = true) :
    ∃ H : C.Point, (d : ℤ) • H = C.G ∧ S.TablesOk H (tablePoints S H) ∧
      ∀ tab, tab < S.tables.length → ∀ i, i < 2 ^ (S.tables.getD tab default).low.length →
        IsAff (tablePoints S H tab i) (s.x C ((ls.getD tab []).getD i (0, 0)).1)
          (s.y C ((ls.getD tab []).getD i (0, 0)).2) := by
  obtain ⟨H, hH, hG⟩ := isRoot_sound r
  refine ⟨H, hG, tablePoints_ok S H, fun tab ht i hi => ?_⟩
  obtain ⟨h1, h2⟩ := areCombs_sound hH e tab ht
  rw [← h1] at hi
  exact h2 i _ (by rw [List.getD_eq_getElem?_getD (l := ls.getD tab []), List.getElem?_eq_getElem hi]; rfl)

/-- `L` lists the affine coordinates of the tables `ts`, as multiples of a point `H` with `d H = G`. -/
def TablePoints (C : Curve) (ts : List Sched.Table) (d : ℤ) (L : List (List (ℤ × ℤ))) : Prop :=
  ∃ H : C.Point, d • H = C.G ∧ ∀ tab, tab < ts.length → ∀ i, i < 2 ^ (ts.getD tab default).low.length →
    IsAff ((ts.getD tab default).entry i • H) (((L.getD tab []).getD i (0, 0)).1 : C.F)
      (((L.getD tab []).getD i (0, 0)).2 : C.F)

theorem TablePoints.of_check {ts : List Sched.Table} {d : ℕ} {h : ℕ × ℕ} {L : List (List (ℤ × ℤ))}
    (r : isRoot C.toParams d h = true) (e : areCombs C.toParams {} h ts L = true) : TablePoints C ts d L := by
  obtain ⟨H, hG, -, hT⟩ := tables_sound (S := ⟨ts, [], 0⟩) r e
  exact ⟨H, hG, by simpa [tablePoints, Scale.x, Scale.y] using hT⟩

/-- The form that `Sched.FixedBase` asks for. -/
theorem TablePoints.schedule {S : Sched.Schedule} {d : ℤ} {L : List (List (ℤ × ℤ))} (h : TablePoints C S.tables d L) :
    ∃ H : C.Point, d • H = C.G ∧ S.TablesOk H (tablePoints S H) ∧
      ∀ tab, tab < S.tables.length → ∀ i, i < 2 ^ (S.tables.getD tab default).low.length →
        IsAff (tablePoints S H tab i) (((L.getD tab []).getD i (0, 0)).1 : C.F)
          (((L.getD tab []).getD i (0, 0)).2 : C.F) :=
  h.imp fun H h => ⟨h.1, tablePoints_ok S H, h.2⟩

end NistP.Word
