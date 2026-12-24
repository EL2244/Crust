import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceInv
/-! # The places of a host fall in turn -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup} {k : Kit G} {g : Fixed} {z : Stand G} {P : List (Party G)}

/-- What the places show, in turn. -/
def helds : List (Party G) → Stand G → List (Party G × Held G) | [], _ => [] | j :: P, z => (j, held z j) :: helds P (z.without j)
/-- The same with the rows of the tables T. -/
def rowed (T : Tabs G) (R : List (Link G)) (l : List (Party G × Held G)) : List (Party G × Held G) :=
  l.map fun y => (y.1, { y.2 with rows := rowsOf T y.1, pads := Linking.padsOf T R y.1 })
/-- The state after the falls. -/
def fell (P : List (Party G)) (z : Stand G) : Stand G := P.foldl Stand.without z
/-- Each fall is served. -/
def Mays : List (Party G) → Stand G → Prop | [], _ => True | j :: P, z => z.May j ∧ Mays P (z.without j)
theorem mays_of (nd : P.Nodup) (new : ∀ j ∈ P, j ∉ z.fallen) (b : G.Bears (z.fallen ∪ P.toFinset)) : Mays P z := by
  induction P generalizing z with
  | nil => trivial
  | cons j P ih =>
    have f := (without_kept z j).2.1
    obtain ⟨n, nd⟩ := List.nodup_cons.1 nd
    refine ⟨⟨new j (by simp), fun ρ => (card_le_card (inter_subset_inter_left ?_)).trans (b ρ)⟩, ih nd (fun i m => ?_) ?_⟩
    · intro i m
      rcases mem_insert.1 m with rfl | m
      exacts [by simp, mem_union_left _ m]
    · rw [f, mem_insert]
      rintro (rfl | q)
      exacts [n m, new i (by simp [m]) q]
    · have : (z.without j).fallen ∪ P.toFinset = z.fallen ∪ (j :: P).toFinset := by rw [f]; ext i; simp
      rw [this]; exact b
theorem fell_kept (P : List (Party G)) (z : Stand G) : Kept' z (fell P z) ∧ (fell P z).fallen = z.fallen ∪ P.toFinset := by
  induction P generalizing z with
  | nil => exact ⟨.refl z, by simp [fell]⟩
  | cons j P ih =>
    obtain ⟨a, b⟩ := ih (z.without j)
    refine ⟨(without_kept z j).1.trans a, b.trans ?_⟩
    rw [(without_kept z j).2.1]; ext i; simp
theorem helds_keys (P : List (Party G)) (z : Stand G) : (helds P z).map (·.1) = P := by
  induction P generalizing z with
  | nil => rfl
  | cons j P ih => simp only [helds, List.map_cons, ih]
theorem helds_at {j y} (h : (helds P z).lookup j = some y) : (∀ (e : ℕ) a, z.w.runs[e]? = some a → a.party = j → y.dither e = a.own.2) ∧
    ∀ (e : ℕ) a, z.s.runs[e]? = some a → a.party = j → y.wide e = a.own.2 .wideMask := by
  induction P generalizing z with
  | nil => cases h
  | cons i P ih =>
    by_cases q : j = i
    · subst q
      simp only [helds, List.lookup_cons_self, Option.some.injEq] at h
      subst h
      exact ⟨fun e a ha p => by simp [held, ha, Option.filter, p], fun e a ha p => by simp [held, ha, Option.filter, p]⟩
    · have n : (j == i) = false := by simpa using q
      simp only [helds, List.lookup_cons, n] at h
      obtain ⟨u, v⟩ := ih h
      obtain ⟨kz, -, w⟩ := without_kept z i
      refine ⟨fun e a ha p => ?_, fun e a ha p => ?_⟩
      · have := w e
        rw [ha] at this
        obtain ⟨a', ha', x⟩ := Option.map_eq_some_iff.1 this
        simp only [Prod.mk.injEq] at x
        rw [u e a' ha' (x.1.trans p), x.2.2]
      · obtain ⟨a', ha', x, x'⟩ := kz.2.2.1 e a ha
        rw [v e a' ha' (x.trans p), x']
theorem rl_falls (m : Mays P z) (σ F) : rl k g (P.mapM fun j => (j, ·) <$> bare (.fall j)) (z, σ) F = F (helds P z, fell P z, σ) := by
  induction P generalizing z F with
  | nil => exact rl_pure ..
  | cons j P ih =>
    have one (H) : rl k g (bare (.fall j)) (z, σ) H = H (held z j, z.without j, σ) := by
      rw [rl_bare]; simp only [StepCall.answer, if_pos m.1, fixed_pure, avg_pure]
    simp only [List.mapM_cons, map_eq_pure_bind, rl_bind, rl_pure]
    erw [one]
    have := ih m.2 fun r => F ((j, held z j) :: r.1, r.2)
    simp only [map_eq_pure_bind] at this
    exact this
theorem rr_falls (m : Mays P z) (x s T F) : rr k g x (P.mapM fun j => (j, ·) <$> bare (.fall j)) (z, s, T) F =
    F (rowed T (roundsOf x) (helds P z), fell P z, s, T) := by
  induction P generalizing z F with
  | nil => exact rr_pure ..
  | cons j P ih =>
    have one (H) : rr k g x (bare (.fall j)) (z, s, T) H = H ({ held z j with rows := rowsOf T j, pads := Linking.padsOf T (roundsOf x) j }, z.without j, s, T) := by
      unfold rr bare; rw [serve_one]
      simp only [filled, fixed_map, fixed_onOra, avg_map, StepCall.answer, if_pos m.1, fixed_pure, avg_pure]
    simp only [List.mapM_cons, map_eq_pure_bind, rr_bind, rr_pure]
    erw [one]
    have := ih m.2 fun r => F ((j, { held z j with rows := rowsOf T j, pads := Linking.padsOf T (roundsOf x) j }) :: r.1, r.2)
    simp only [map_eq_pure_bind] at this
    exact this
end MoulinHelped.Adaptive.OnBytes.Linking.Place
