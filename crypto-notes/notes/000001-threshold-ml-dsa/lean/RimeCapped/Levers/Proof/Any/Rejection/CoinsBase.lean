import RimeCapped.Levers.Proof.Any.Rejection.Facts
import RimeCapped.Levers.Proof.Any.Rejection.Picks
import RimeCapped.Proof.Any.Rejection.Local
import Common.Tools.GaussVec
/-! # Arms, coins and sums may be drawn early -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open RimeCapped.Reject (chal)
open RimeCapped.Any.Teams (spread_one)
open Reject (Deal planted planted_full planted_short planting_bias)
open scoped ENNReal
namespace Toss
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {γ : Type} {q : PMF (Option Out)}

abbrev Late := Option (PMF Pair)
/-- The law of the arm up to the aim, and of the coins after it. -/
def front (q : PMF (Option Out)) (T : Crew G) : PMF ((Party G → Bool) × Option Out) :=
  if T.aim = none then (arming T.S q).map (fun _ => false, ·) else (coins G).map (·, none)
def sumGiven (p : Late) : PMF (Option Pair) := p.elim (.pure none) (·.map some)
/-- The law of the early value of a team, given its record and the late value. -/
def post (q : PMF (Option Out)) (T : Option (Crew G)) (p : Late) : PMF (Cell G) :=
  T.elim (.pure (fun _ => false, none, none)) fun T => (front q T).bind fun x => (sumGiven p).map fun z => (x.1, x.2, z)
def cells (q : PMF (Option Out)) (s : Known G × (Name G → Late)) : PMF (Name G → Cell G) :=
  RimeCapped.Any.Teams.spread (fun _ => false, none, none) (fun m => post q (s.1.1.log.teams m) (s.2 m)) (names G).toList
theorem mean_post (T : Crew G) (p : Late) (φ : Cell G → ℝ≥0∞) :
    mean (post q (some T) p) φ = mean (front q T) fun x => mean (sumGiven p) fun z => φ (x.1, x.2, z) := by
  simp only [post, Option.elim_some, mean_bind, mean_map]
theorem mean_aimed {T : Crew G} (h : T.aim ≠ none) (φ : (Party G → Bool) × Option Out → ℝ≥0∞) :
    mean (front q T) φ = mean (coins G) fun b => φ (b, none) := by
  simp only [front, h, if_false, mean_map]

/-! ## The five draws of a team -/
theorem join_law {T : Crew G} (h : T.aim = none) : post q (some T) none = (arming T.S q).map fun o => ((fun _ => false, o, none) : Cell G) :=
  ext_mean fun φ => by simp only [mean_post, front, h, if_true, sumGiven, Option.elim_none, mean_map, mean_pure]
/-- The coins of all parties, split by whether all honest signers have a 1. -/
theorem coins_split (M : 1 < G.ρ.M) (S : Signers G) (f : (Party G → Bool) → ℝ≥0∞) :
    mean (coin (1 / G.ρ.M ^ #S.honest)) (fun b => mean (coinsIf S b) f) = mean (coins G) f := by
  have M0 : 0 ≤ 1 / G.ρ.M := by positivity
  have M1 : 1 / G.ρ.M ≤ 1 := (div_le_one (by linarith)).2 M.le
  have p1 : 1 / G.ρ.M ^ #S.honest ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ M.le)
  have all : (coins G).toOuterMeasure {b | ∀ l ∈ S.honest, b l} = .ofReal (1 / G.ρ.M ^ #S.honest) := by
    have e (b : Party G → Bool) : ind (∀ l ∈ S.honest, b l = true) = ∏ l, if l ∈ S.honest then ind (b l = true) else 1 := by
      rw [prod_ite_mem, univ_inter]
      by_cases c : ∀ l ∈ S.honest, b l
      · rw [ind_pos c, prod_eq_one fun l hl => ind_pos (c l hl)]
      · obtain ⟨l, hl, c'⟩ := not_forall₂.1 c
        rw [ind_neg c, prod_eq_zero hl (ind_neg c')]
    rw [← mean_ind, funext e, coins, Gauss.mean_each_prod (fun _ => coin (1 / G.ρ.M)) fun l b => if l ∈ S.honest then ind (b = true) else 1,
      prod_congr rfl (g := fun l => if l ∈ S.honest then .ofReal (1 / G.ρ.M) else 1) fun l _ => by
        split_ifs; exacts [by simp [mean_coin M0 M1, ind, - one_div], mean_const ..], prod_ite_mem, univ_inter, prod_const, ← ENNReal.ofReal_pow M0, one_div_pow]
  have rest : (coins G).toOuterMeasure {b | ¬ ∀ l ∈ S.honest, b l} = .ofReal (1 - 1 / G.ρ.M ^ #S.honest) := by
    have e := mean_ind_add_not (coins G) fun b => ∀ l ∈ S.honest, b l
    rw [mean_ind, mean_ind, all] at e
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ← e, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  rw [mean_coin (by positivity) p1, ← all, ← rest]
  refine (congrArg₂ (· + ·) (mul_mean_given ..) (mul_mean_given ..)).trans ((mean_add ..).symm.trans (congrArg _ (funext fun b => ?_)))
  by_cases c : ∀ l ∈ S.honest, b l
  · rw [if_pos c, if_neg (not_not.2 c), add_zero]
  · rw [if_neg c, if_pos c, zero_add]
theorem aim_law {ℓ} (F : Fit G κ ℓ) (h : ∃ o, G.ρ.Fits (chal g o)) {T : Crew G} (no : T.aim = none) {T' : Deal G.ρ → Crew G}
    (h' : ∀ d, if #(firsts (chal g ∘ d.1)) = G.ρ.g then (T' d).aim ≠ none else T' d = T) (s) (p : Late) (φ : Deal G.ρ × Cell G → ℝ≥0∞) :
    mean (post ((fitLaw G.ρ (chal g)).map some) (some T) p) (fun v => mean ((planting g s v.2.1).bind (spend g T.S v)) φ) =
      mean (unif (Deal G.ρ)) fun d => mean (post ((fitLaw G.ρ (chal g)).map some) (some (T' d)) p) fun v => φ (d, v) := by
  set q := (fitLaw G.ρ (chal g)).map some with hq
  have M := F.row.1.orders.1
  have one := (mem_Icc.1 (card_honest F T.S)).1
  let ψ (w : Deal G.ρ × Bool) := mean (coinsIf T.S w.2) fun b => mean (sumGiven p) fun z => φ (w.1, b, none, z)
  have fit : ∀ arm ∈ (arming T.S q).support, ∀ o ∈ arm, G.ρ.Fits (chal g o) := fun arm ha o e => by
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 ha
    split_ifs at hb
    · obtain ⟨o', ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
      obtain rfl : o' = o := Option.some.inj e
      obtain ⟨o₀, h₀⟩ := h
      exact given_passes (p := unif Out) (test := fun o => G.ρ.Fits (chal g o)) (event_ne_zero_iff.2 ⟨o₀, h₀, PMF.mem_support_uniformOfFintype _⟩) ho
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hb; cases e
  have split (arm) (ha : arm ∈ (arming T.S q).support) : (mean (sumGiven p) fun z => mean ((planting g s arm).bind (spend g T.S (fun _ => false, arm, z))) φ) =
      (mean (unif (Deal G.ρ)) fun d => mean (unif (Fin G.ρ.g)) fun i => if #(firsts (chal g ∘ d.1)) = G.ρ.g then ψ (planted g s arm d i false) else 0) +
      mean (unif (Deal G.ρ)) fun d => if #(firsts (chal g ∘ d.1)) = G.ρ.g then 0 else mean (sumGiven p) fun z => φ (d, fun _ => false, arm, z) := by
    simp only [planting, mean_bind, mean_map]
    rw [← mean_add, mean_comm]
    refine congrArg _ (funext fun d => ?_)
    rw [mean_comm]
    split_ifs with c
    · rw [add_zero]
      refine congrArg _ (funext fun i => ?_)
      simp only [spend, if_pos ((planted_full (fit arm ha) d i false).2 c), mean_map]
      exact mean_comm ..
    · simp only [planted_short c, spend, if_neg c, mean_pure, mean_const, zero_add]
  simp only [mean_post, front, no, if_true, mean_map]
  rw [mean_congr _ split, mean_add, arming, planting_bias F.row.1.pick.1 (F.row.1.pick.2.2.1.trans (le_self_pow₀ M.le (by omega))) (one_lt_pow₀ M (by omega)) h s ψ,
    mean_comm, ← mean_add]
  refine congrArg _ (funext fun d => ?_)
  have := h' d
  split_ifs at this ⊢ with c a a
  · exact absurd a this
  · rw [mean_const, add_zero, mean_map]; exact coins_split M T.S fun b => mean (sumGiven p) fun z => φ (d, b, none, z)
  · rw [zero_add, mean_map, this]; rfl
  · exact absurd (this ▸ no) a
theorem flag_law {T : Crew G} (h : T.aim ≠ none) (p : Late) (l : Party G) (φ : Bool × Cell G → ℝ≥0∞) :
    mean (post q (some T) p) (fun v => mean (coin (1 / G.ρ.M)) fun c => φ (v.1 l, update v.1 l c, v.2)) =
      mean (coin (1 / G.ρ.M)) fun c => mean (post q (some T) p) fun v => φ (c, v) := by
  have again (ψ : (Party G → Bool) → ℝ≥0∞) :
      mean (coins G) ψ = mean (coin (1 / G.ρ.M)) fun c => mean (coins G) fun b => ψ (update b l c) := by
    rw [coins, mean_each_update _ l]
  simp only [mean_post, mean_aimed h]
  rw [again]
  refine congrArg _ (funext fun c => ?_)
  simp only [update_self, update_idem, mean_comm (sumGiven p)]
  rw [again fun b => mean (sumGiven p) fun z => φ (c, b, none, z), mean_comm]
theorem lead_law (T : Crew G) (p : Late) (law : PMF Pair) (φ : Cell G → ℝ≥0∞) :
    mean (post q (some T) p) (fun v => mean law fun z => φ (v.1, v.2.1, some z)) = mean (post q (some T) (some law)) φ := by
  simp only [mean_post, mean_const]
  simp only [sumGiven, Option.elim_some, mean_map]
theorem last_law (T : Crew G) (p : Late) (law : PMF Pair) (φ : Pair × Cell G → ℝ≥0∞) :
    mean (post q (some T) p) (fun v => mean (v.2.2.elim law .pure) fun z => φ (z, v.1, v.2.1, none)) =
      mean (p.getD law) fun z => mean (post q (some T) none) fun v => φ (z, v) := by
  simp only [mean_post]
  rw [mean_comm (p.getD law)]
  cases p <;> simp only [sumGiven, Option.elim_none, Option.elim_some, Option.getD_none, Option.getD_some, mean_pure, mean_map]

/-! ## Steps on the hidden values -/
variable {t : Shared G} {a : Name G → Held G.ρ} {b : Name G → Late} {R : Type}
/-- A step that leaves the teams and the hidden values alone. -/
theorem still (K : PMF γ) (f : γ → R × Known G) (same : ∀ r, (f r).2.1.log.teams = t.log.teams) (φ : R × Known G × (Name G → Cell G) → ℝ≥0∞) :
    mean (cells q ((t, a), b)) (fun s => mean (K.map fun r => ((f r).1, (f r).2, s)) φ) =
      mean (K.map fun r => ((f r).1, (f r).2, b)) fun r => mean (cells q r.2) fun s => φ (r.1, r.2.1, s) := by
  simp only [mean_map]; rw [mean_comm]; simp only [cells, same]
/-- A step that touches the team j alone. -/
theorem one {j : Name G} (hj : j ∈ names G) (K : Cell G → PMF (γ × Cell G)) (K' : PMF (γ × Late)) (f : γ → R × Known G)
    (comm : ∀ φ, mean (post q (t.log.teams j) (b j)) (fun v => mean (K v) φ) =
      mean K' fun r => mean (post q ((f r.1).2.1.log.teams j) r.2) fun v => φ (r.1, v))
    (others : ∀ r i, i ≠ j → (f r).2.1.log.teams i = t.log.teams i) (φ : R × Known G × (Name G → Cell G) → ℝ≥0∞) :
    mean (cells q ((t, a), b)) (fun s => mean ((K (s j)).map fun r => ((f r.1).1, (f r.1).2, update s j r.2)) φ) =
      mean (K'.map fun r => ((f r.1).1, (f r.1).2, update b j r.2)) fun r => mean (cells q r.2) fun s => φ (r.1, r.2.1, s) := by
  have := spread_one (nil := ((fun _ => false, none, none) : Cell G)) (P := fun m => post q (t.log.teams m) (b m)) (mem_toList.2 hj) K K' Prod.fst
    (fun r m => post q ((f r.1).2.1.log.teams m) (update b j r.2 m))
    (ext_mean fun ψ => by simp only [mean_bind, mean_map, update_self]; exact comm ψ)
    (fun r _ i hi => by rw [others r.1 i hi, update_of_ne hi]) fun r s => φ ((f r).1, (f r).2, s)
  have e (s : Name G → Cell G) (v) : @update _ (fun _ => Cell G) (fun a b => propDecidable (a = b)) s j v = update s j v := by congr!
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
end RimeCapped.Levers.Any.Teams
