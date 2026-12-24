import Refine.RangeKeys.Proof.Drawn.Setting
/-! # From the draws and the bounds to the run -/
noncomputable section
namespace Refine.RangeKeys.Drawn
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Code Witness Honest Classical
open Refine.Nilas (label first used weights inUse drawnVec)
open Refine.Nilas.Witness (firstRow)
open Refine.Nilas.Signs (take_real)

theorem weights_in {w : Std.Array I32 6#usize} {u : List ℤ} (h : inUse w = u) (hu : used (fun m : Fin 6 => u.getD m.val 0) = u.length) :
    used (weights w) = u.length ∧ ∀ n x a, drawnVec n (weights w) x a = drawnVec n (fun m => u.getD m.val 0) x a := by
  have e : List.ofFn (weights w) = w.val.map (·.val) := List.ext_getElem (by simp) fun i a b => by
    have : i < w.val.length := by simpa using b
    rw [List.getElem_ofFn, List.getElem_map, weights, getElem!_pos w.val i this]
  have l : used (weights w) = u.length := by rw [used, e, ← h, inUse]
  have pre : u <+: List.ofFn (weights w) := by rw [e, ← h, inUse]; exact List.takeWhile_prefix _
  have six : u.length ≤ 6 := by simpa using pre.length_le
  refine ⟨l, fun n x a => funext fun i => ?_⟩
  simp only [drawnVec, Refine.Nilas.drawn, l, hu]
  refine Finset.sum_congr rfl fun m hm => congrArg (· * _) ?_
  have hm := Finset.mem_range.1 hm
  have := pre.getElem hm
  rw [List.getElem_ofFn] at this
  simp only [Nat.mod_eq_of_lt (show m < 6 by omega), List.getD_eq_getElem _ _ hm, this]
theorem draw_sampled {w₁ w₂ : Std.Array I32 6#usize} {u₁ u₂ : List ℤ} (h₁ : inUse w₁ = u₁) (h₂ : inUse w₂ = u₂) (i a : ℕ) (σ : Bytes)
    (c₁ : used (fun m : Fin 6 => u₁.getD m.val 0) = u₁.length) (c₂ : used (fun m : Fin 6 => u₂.getD m.val 0) = u₂.length) :
    (draw oracles sid i a σ (weights w₁) (weights w₂)).2 = sampled (stem sid i a σ) u₁ u₂ := by
  obtain ⟨a1, b1⟩ := weights_in h₁ c₁
  obtain ⟨a2, b2⟩ := weights_in h₂ c₂
  simp only [draw, sampled, a1, a2, b1, b2]
  rfl
theorem lot_eq {i j k : ℕ} (h : run.rest i = [j, k]) (c : seeds i j k = true) :
    (run.lot i 0).x = sampled (stem sid i 0 (seedOf i 0)) [1, 7] [1, 5] ∧
    (run.lot i 1).x = sampled (stem sid i 1 (seedOf i 1)) [1, 7, 49, 346, 949] [1, 7, 49, 277] := by
  obtain ⟨-, s1, s2, y1, y2, -⟩ := first_is.2
  have kl : run.sh.keyLots = 1 := rfl
  constructor
  · rw [Run.lot, form, if_pos (by rw [kl]; omega), seed_eq h c (by omega), sid_eq]
    exact draw_sampled s1 s2 _ _ _ (by decide) (by decide)
  · rw [Run.lot, form, if_neg (by rw [kl]; omega), seed_eq h c (by omega), sid_eq]
    exact draw_sampled y1 y2 _ _ _ (by decide) (by decide)
theorem places_eq (L : run.Lays) : run.keyPlaces = [(2, 0), (3, 0)] ∧ run.places = [(2, 1), (3, 1)] := by
  have f : run.g.f = 1 := rfl
  constructor
  · have m : run.makers = [2, 3] := by rw [Run.makers, order_eq, f]; rfl
    have k : ∀ i, run.keyLot i = 0 := fun i => Nat.mod_one _
    rw [Run.keyPlaces, m, List.map_cons, List.map_singleton, k, k]; rfl
  · obtain ⟨x, y, pl⟩ : ∃ x y, run.places = [(2, x), (3, y)] := by
      simp only [Run.places, Layout.lots, Run.layout, layout, order_eq, f, show run.v = 0 from rfl]
      exact ⟨_, _, rfl⟩
    have one : ∀ e ∈ run.places, e.2 = 1 := fun e he => by
      have a : e.2 < 2 := (L.nonce.1.2 e he).2
      have b : 1 ≤ e.2 := L.nonce.2 e he
      omega
    rw [pl, show x = 1 from one (2, x) (by simp [pl]), show y = 1 from one (3, y) (by simp [pl])]

theorem quiet_run (D : Draws) (B : Bounds) (L : run.Lays) : run.Quiet := by
  obtain ⟨A, hA, B⟩ := B
  obtain ⟨d1, d2, d3, d4⟩ := D
  obtain ⟨k2, n2⟩ := lot_eq (i := 2) rfl two_check
  obtain ⟨k3, n3⟩ := lot_eq (i := 3) rfl three_check
  obtain ⟨pk, pn⟩ := places_eq L
  have a : run.g.a = (fix 32 rho, Fips204.toMat A) := Prod.ext rfl (standard hA).2
  have s : run.s = pairOf 512 10 key2 + pairOf 512 10 key3 := by
    simp only [Run.s, Run.total, pk, List.map_cons, List.map_nil, k2, k3, d1, d2, List.sum_cons, List.sum_nil, add_zero]
  have y : run.y = pairOf 131072 18 nonce2 + pairOf 131072 18 nonce3 := by
    simp only [Run.y, Run.total, pn, List.map_cons, List.map_nil, n2, n3, d3, d4, List.sum_cons, List.sum_nil, add_zero]
  have b : run.g.b = 9 := first_is.2.2.2.2.2.2.1
  have r : (run.g.row.radius.val : ℤ) = 46818 := first_is.2.2.2.2.2.2.2.2.2
  have w : ShortLived.dec run.w = ShortLived.dec (ShortLived.enc 9 (image (Fips204.toMat A) (pairOf 131072 18 nonce2)) +
      ShortLived.enc 9 (image (Fips204.toMat A) (pairOf 131072 18 nonce3))) := by
    simp only [Run.w, pn, List.map_cons, List.map_nil, n2, n3, d3, d4, List.sum_cons, List.sum_nil, add_zero, a]
    generalize run.g.b = n at b
    subst b; rfl
  have nil : Refine.Nilas.Signs.none8.val = [] := Slice.from_val ..
  have H : Refine.Nilas.RealH run.O.toOracles := fun _ _ => rfl
  have c1 : run.c.1 = Fips204.real.h (Fips204.real.h (Fips204.real.h run.pk 64 ++ [0, 0]) 64 ++
      w1Encode (ShortLived.steered 46818 run.g.a.2 (ShortLived.dec run.w))) 48 := by
    simp only [Run.c, Spec.challenge, r, Run.mu, show run.ctx = [] from congrArg bytes nil, show run.M = [] from congrArg bytes nil]
    rw [take_real H _ (by norm_num), take_real H _ (by norm_num), take_real H _ (by norm_num)]; rfl
  have c2 : run.c.2 = sampleInBall (Fips204.real.out run.c.1) := by
    have : ∀ R : Run, R.O.h = Fips204.real.out → R.c.2 = sampleInBall (Fips204.real.out R.c.1) := fun R e => by
      simp only [Run.c, Spec.challenge, e]
    exact this run rfl
  simp only [Run.Quiet, r, c2, c1, Run.pk, a, s, y, w]
  exact B

theorem joined (D : Draws) (B : Bounds) (lays : ∀ R : Run, R.Fair → R.Lays) (invites : ∀ R : Run, R.Joins → R.Invites) :
    Honest.Drawn := fun h => by
  obtain ⟨list, grp, e, is⟩ := made h
  have st := (standard B.choose_spec.1).1
  have fair : run.Fair := fair_of is.ok st honest
  have joins : run.Joins := ⟨fair, fun _ _ => rfl, fun _ _ => rfl⟩
  have bud : firstRow.budget.val = 227400 := first_is.2.2.2.2.2.2.2.1
  refine ⟨_, _, _, list, grp, _, inputs, e, ⟨h, calls_run _ oracles_lengths, is⟩, st, hashed, honest, rfl, rfl, rfl, rfl,
    by show (0 + 1) * 2402 ≤ firstRow.budget.val; omega, ⟨⟨joins, fun _ _ => rfl, fun i hi l hl => ?_⟩, fun _ _ => rfl⟩,
    quiet_run D B (lays _ fair), trivial⟩
  have k := (dealing_ok ((invites _ joins).draws i hi)).1
  unfold sealAll at k
  split at k
  swap; · cases k
  rw [Run.secret, ← Except.ok.inj k, parties_at _ (rising_mem fair.rising (Run.mem_rest.1 hl).1), sealFor, if_pos hl]
  simp only [runOf, oracles, Option.getD_some, filled_twice (show 32 ≤ 1568 by norm_num)]

end Refine.RangeKeys.Drawn
