import RimeCapped.Proof.Any.Rejection.Facts
import RimeCapped.Proof.Any.Rejection.Local
/-! # Coins, values of H and sums may be drawn early -/
noncomputable section
namespace RimeCapped.Any.Teams
open Classical Finset Function Common Row
open scoped ENNReal
namespace Toss
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {γ : Type}

abbrev Early (G : Sharing) := (Party G → Bool) × Option Out × Option Pair
abbrev Late := Option (PMF Pair)
/-- The law of the coins and of the value of H, which is used up once the team is aimed. -/
def front (T : Crew G) : PMF ((Party G → Bool) × Option Out) := (coins G).bind fun b =>
  if T.aim = none ∧ ∀ l ∈ T.S.honest, b l then (unif Out).map fun o => (b, some o) else .pure (b, none)
def sumGiven (p : Late) : PMF (Option Pair) := p.elim (.pure none) (·.map some)
/-- The law of the early value of a team, given its record and the late value. -/
def post (T : Option (Crew G)) (p : Late) : PMF (Early G) :=
  T.elim (.pure (fun _ => false, none, none)) fun T => (front T).bind fun x => (sumGiven p).map fun z => (x.1, x.2, z)
def cells (s : Known G × (Name G → Late)) : PMF (Name G → Early G) :=
  spread (fun _ => false, none, none) (fun m => post (s.1.1.log.teams m) (s.2 m)) (names G).toList
theorem mean_post (T : Crew G) (p : Late) (φ : Early G → ℝ≥0∞) :
    mean (post (some T) p) φ = mean (front T) fun x => mean (sumGiven p) fun z => φ (x.1, x.2, z) := by
  simp only [post, Option.elim_some, mean_bind, mean_map]
theorem mean_aimed {T : Crew G} (h : T.aim ≠ none) (φ : (Party G → Bool) × Option Out → ℝ≥0∞) :
    mean (front T) φ = mean (coins G) fun b => φ (b, none) := by
  simp only [front, h, false_and, if_false, mean_bind, mean_pure]

/-! ## The five draws of a team -/
theorem join_law {T : Crew G} (h : T.aim = none) : post (some T) none = (coins G).bind fun b =>
    if ∀ l ∈ T.S.honest, b l then (unif Out).map fun o => ((b, some o, none) : Early G) else .pure (b, none, none) := ext_mean fun φ => by
  simp only [mean_post, front, h, true_and, sumGiven, Option.elim_none, mean_bind, mean_pure]
  refine congrArg _ (funext fun b => ?_)
  split_ifs <;> simp only [mean_map, mean_pure]
theorem aim_law (T : Crew G) {T' : Crew G} (h' : T'.aim ≠ none) (p : Late) (φ : Out × Early G → ℝ≥0∞) :
    mean (post (some T) p) (fun v => mean (v.2.1.elim (unif Out) .pure) fun o => φ (o, v.1, none, v.2.2)) =
      mean (unif Out) fun o => mean (post (some T') p) fun v => φ (o, v) := by
  simp only [mean_post, mean_aimed h']
  rw [mean_comm (unif Out), front, mean_bind]
  refine congrArg _ (funext fun b => ?_)
  split_ifs
  · simp only [mean_map, Option.elim_some, mean_pure]
  · simp only [mean_pure, Option.elim_none]; exact mean_comm ..
theorem flag_law {T : Crew G} (h : T.aim ≠ none) (p : Late) (l : Party G) (φ : Bool × Early G → ℝ≥0∞) :
    mean (post (some T) p) (fun v => mean (coin (1 / G.ρ.M)) fun c => φ (v.1 l, update v.1 l c, v.2)) =
      mean (coin (1 / G.ρ.M)) fun c => mean (post (some T) p) fun v => φ (c, v) := by
  have again (ψ : (Party G → Bool) → ℝ≥0∞) :
      mean (coins G) ψ = mean (coin (1 / G.ρ.M)) fun c => mean (coins G) fun b => ψ (update b l c) := by
    rw [coins, mean_each_update _ l]
  simp only [mean_post, mean_aimed h]
  rw [again]
  refine congrArg _ (funext fun c => ?_)
  simp only [update_self, update_idem, mean_comm (sumGiven p)]
  rw [again fun b => mean (sumGiven p) fun z => φ (c, b, none, z), mean_comm]
theorem lead_law (T : Crew G) (p : Late) (law : PMF Pair) (φ : Early G → ℝ≥0∞) :
    mean (post (some T) p) (fun v => mean law fun z => φ (v.1, v.2.1, some z)) = mean (post (some T) (some law)) φ := by
  simp only [mean_post, mean_const]
  simp only [sumGiven, Option.elim_some, mean_map]
theorem last_law (T : Crew G) (p : Late) (law : PMF Pair) (φ : Pair × Early G → ℝ≥0∞) :
    mean (post (some T) p) (fun v => mean (v.2.2.elim law .pure) fun z => φ (z, v.1, v.2.1, none)) =
      mean (p.getD law) fun z => mean (post (some T) none) fun v => φ (z, v) := by
  simp only [mean_post]
  rw [mean_comm (p.getD law)]
  cases p <;> simp only [sumGiven, Option.elim_none, Option.elim_some, Option.getD_none, Option.getD_some, mean_pure, mean_map]

/-! ## Steps on the hidden values -/
variable {t : Shared G} {a : Name G → Held G.ρ} {b : Name G → Late} {R : Type}
/-- A step that leaves the teams and the hidden values alone. -/
theorem still (K : PMF γ) (f : γ → R × Known G) (same : ∀ r, (f r).2.1.log.teams = t.log.teams) (φ : R × Known G × (Name G → Early G) → ℝ≥0∞) :
    mean (cells ((t, a), b)) (fun s => mean (K.map fun r => ((f r).1, (f r).2, s)) φ) =
      mean (K.map fun r => ((f r).1, (f r).2, b)) fun r => mean (cells r.2) fun s => φ (r.1, r.2.1, s) := by
  simp only [mean_map]; rw [mean_comm]; simp only [cells, same]
/-- A step that touches the team j alone. -/
theorem one {j : Name G} (hj : j ∈ names G) (K : Early G → PMF (γ × Early G)) (K' : PMF (γ × Late)) (f : γ → R × Known G)
    (comm : ∀ φ, mean (post (t.log.teams j) (b j)) (fun v => mean (K v) φ) =
      mean K' fun r => mean (post ((f r.1).2.1.log.teams j) r.2) fun v => φ (r.1, v))
    (others : ∀ r i, i ≠ j → (f r).2.1.log.teams i = t.log.teams i) (φ : R × Known G × (Name G → Early G) → ℝ≥0∞) :
    mean (cells ((t, a), b)) (fun s => mean ((K (s j)).map fun r => ((f r.1).1, (f r.1).2, update s j r.2)) φ) =
      mean (K'.map fun r => ((f r.1).1, (f r.1).2, update b j r.2)) fun r => mean (cells r.2) fun s => φ (r.1, r.2.1, s) := by
  have := spread_one (nil := ((fun _ => false, none, none) : Early G)) (P := fun m => post (t.log.teams m) (b m)) (mem_toList.2 hj) K K' Prod.fst
    (fun r m => post ((f r.1).2.1.log.teams m) (update b j r.2 m))
    (ext_mean fun ψ => by simp only [mean_bind, mean_map, update_self]; exact comm ψ)
    (fun r _ i hi => by rw [others r.1 i hi, update_of_ne hi]) fun r s => φ ((f r).1, (f r).2, s)
  have e (s : Name G → Early G) (v) : @update _ (fun _ => Early G) (fun a b => propDecidable (a = b)) s j v = update s j v := by congr!
  simpa only [e, cells, mean_map] using this
/-- The index, the keys and the first value of a team. -/
def first (E : Toss G) (join : Option (Join G)) : PMF ((G.ρ.Index × G.ρ.Keys) × E.H) :=
  (unif G.ρ.Index).bind fun k => (unif G.ρ.Keys).bind fun keys => (join.elim (.pure E.nil) (E.join ·.S)).map ((k, keys), ·)
theorem mean_first (E : Toss G) (join : Option (Join G)) (φ) : mean (E.first join) φ =
    mean (unif G.ρ.Index) fun k => mean (unif G.ρ.Keys) fun keys => mean (join.elim (.pure E.nil) (E.join ·.S)) fun h => φ ((k, keys), h) := by
  simp only [first, mean_bind, mean_map]
theorem act_draw (E : Toss G) (s : Name G → E.H) (i ℓ join) : E.act κ A g key t a s (.draw i ℓ join) = (E.first join).map fun r : (G.ρ.Index × G.ρ.Keys) × E.H =>
    (some (Row.low r.1.1, r.1.2), (t.drawn κ i ℓ join (Row.low r.1.1) r.1.2, update a (t.next i) (r.1.1, 0)), update s (t.next i) r.2) :=
  ext_mean fun φ => by simp only [Toss.act, mean_first, mean_bind, mean_map]
theorem act_lead (E : Toss G) (s : Name G → E.H) {n u} (T I) (h : u.team = some n) : E.act κ A g key t a s (.answer n u T I) =
    ((E.lead (summedLaw A key t T I) (s n)).map ((), ·)).map fun r => (some none, (t.answered n u T I, a), update s n r.2) := by
  rw [Toss.act, if_pos h, PMF.map_comp]; rfl
end Toss
end RimeCapped.Any.Teams
