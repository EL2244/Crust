import MoulinMajority.Adaptive.Witness.Midway
import MoulinMajority.Adaptive.Witness.SharpRun
import MoulinMajority.Adaptive.Witness.Three
/-! # The thief needs the last fall -/
noncomputable section
namespace MoulinMajority.Adaptive.Witness.Sharp
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X Finds)
open Moulin.Engine (nth)
open MoulinMajority.Witness.Sharp (key_tilted curve_one)

/-- A guess out of range loses. -/
theorem loses {G : Setup} (g : Correct.Tables) (z : Stand G) (no : ℕ) {k : Pair} (h : ¬ InRange k) (onMu : Bool) :
    fixed g (stock true onMu (.key no k) z) = .pure false := by
  simp only [stock, Stand.wins, Up.fixed_map]
  split
  · simp only [adversaryWins]
    rcases z.s.stored[no]? with _ | ⟨j, key, v⟩
    · simp only [Option.elim_none, Up.fixed_pure, PMF.pure_map, Bool.false_and]
    · simp only [Option.elim_some, Up.fixed_map, Up.fixed_call, PMF.pure_map]
      rw [decide_eq_false fun u => h u.1, Bool.false_and]
  · simp only [Up.fixed_pure, PMF.pure_map, Bool.false_and]
theorem thief_needs_last_fall : ThiefNeedsLastFall := ⟨three, three_fit, fun g s rng hb => by
  obtain ⟨xs₀, z₀, key, c, hp, h, c₁, p₁, p₂⟩ := key_tilted g s rng hb
  obtain ⟨xs, z, path, h0, st, calm, o⟩ := reach_three hp
  have hk : Holds g z key.up s c := holds_up h (congrArg (·.2.stored) st)
  have m : three.members key.up.committee = univ := (show key.up.committee = 0 from h.home) ▸ three_members
  obtain ⟨no, hno⟩ := List.getElem?_of_mem ((hk.2.2 0 (m ▸ mem_univ _) _).2 rfl)
  have cap : Stand.Capped { z with falls := [2, 1] } := by
    refine capped_congr (z := afterAll z [2, 1]) (by simp only [Stand.fallen, afterAll_falls, h0, List.nil_append]) (afterAll_opened _ z).symm
      (afterAll_runs _ z).symm (capped_fall (z := z.without 2) (fun a ma => ?_) (by simp [Stand.without, o]) (capped_three h0 calm o (by decide)))
    obtain ⟨b, mb, e⟩ := List.mem_map.1 (without_runs z 2 ▸ List.mem_map_of_mem (f := fun a : PrepRun three => (a.party, a.transcript.task)) ma)
    exact three_leader (by simp [Stand.fallen, h0]) ((Prod.mk.inj e).2 ▸ (calm.prep b mb).2) (by decide)
  obtain ⟨⟨y, e, -, wins⟩, -⟩ := thief_wins three g z key.up s c [2, 1] no three_fit h0 hk (by decide) (by rw [three_f]; rfl) (m ▸ subset_univ _)
    ⟨_, hno, by simp, rfl⟩ cap
  have apart : ∀ i j : Party three, i ≠ j → ((three.point i : ℕ) : Moulin.Fp) ≠ (three.point j : ℕ) ∧ ((three.point i : ℕ) : Fq) ≠ (three.point j : ℕ) := by
    decide +kernel
  have some' : ∀ j : Party three, ((three.point j : ℕ) : Moulin.Fp) ≠ 0 ∧ ((three.point j : ℕ) : Fq) ≠ 0 := by decide +kernel
  have at' (j k) : curve (three.f key.up.committee) c (three.point j) k =
      ((c 0 k).1 + (three.point j : ℕ) * (c 1 k).1, (c 0 k).2 + (three.point j : ℕ) * (c 1 k).2) := by rw [three_f, curve_one]; rfl
  refine ⟨xs, z, key.up, c, [2, 1], no, path, h0, hk, fun j _ => ⟨fun k l e => ?_, fun k l e => ?_, fun place ⟨⟨i, key', v⟩, hy, e⟩ o ho onMu => ?_⟩,
    by decide, by rw [three_f]; rfl, m ▸ subset_univ _, ⟨_, hno, by simp, rfl⟩,
    fun j hj => capped_three h0 calm o (by rintro rfl; simp at hj),
    capped_congr (z := z.without 2) (by simp [Stand.fallen, Stand.without, h0]) rfl (without_runs z 2).symm (capped_three h0 calm o (by decide)),
    fun onMu => ⟨by rw [e]; exact wins onMu, ?_⟩⟩
  · rw [at'] at e; exact mul_ne_zero (some' j).1 (p₁ k l) (add_eq_left.1 e)
  · rw [at'] at e; exact mul_ne_zero (some' j).2 (p₂ k l) (add_eq_left.1 e)
  · obtain rfl : key' = key.up := e
    have hy : (z.without j).s.stored[place]? = some (i, key.up, v) := hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    by_cases u : i = j
    · rw [stock, Up.fixed_map, (signed_is_no_win three (z.without j) g place _ hy).2 (by simp [u, without_fallen]) onMu o
        (by rcases ho with rfl | rfl <;> rfl), PMF.pure_map]
      rfl
    obtain rfl := (hk.2.2 i (m ▸ mem_univ _) v).1 (List.mem_of_getElem? hy)
    simp only [stock, Stand.wins, Up.fixed_map]
    split
    · rcases ho with rfl | rfl <;> simp only [adversaryWins, hy, Up.fixed_pure, PMF.pure_map] <;> rw [decide_eq_false, Bool.false_and]
      · rintro ⟨_, ⟨⟩, e⟩
        have e : (curve _ c (three.point j) 0).1 = (curve _ c (three.point i) 0).1 := congrFun (congrArg Prod.fst e) 0
        rw [at', at'] at e
        exact (apart i j u).1 (mul_right_cancel₀ (p₁ 0 (by norm_num)) (add_left_cancel e)).symm
      · rintro ⟨_, ⟨⟩, e⟩
        have e : (curve _ c (three.point j) 0).2 = (curve _ c (three.point i) 0).2 := e 0
        rw [at', at'] at e
        exact (apart i j u).2 (mul_right_cancel₀ (p₂ 0 (by norm_num)) (add_left_cancel e)).symm
    · simp only [Up.fixed_pure, PMF.pure_map, Bool.false_and]
  · have r := serve_refused (z := z) (l := [2]) (j := 1) (by rw [h0]; decide) (fun ρ => (card_le_card inter_subset_right).trans (by rw [h0, three_f]; rfl))
      (by rw [h0, three_home, three_members, three_f]; rfl)
    rw [thief, Up.serve_bind, show fallAll [2, 1] = fallAll ([2] ++ [1]) from rfl, r]
    refine loses g _ no (fun u => ?_) onMu
    have two (v) : (key.up, v) ∈ (z.history 2).stored ↔ v = _ := ((shows_any three z 2).1 _ v).trans (hk.2.2 2 (m ▸ mem_univ _) v)
    have lo := lookup_unique ((two _).2 rfl) fun v => (two v).1
    have u := (le_sup (f := fun i => ((_ : Fin (5 * 256) → ℤ) i).natAbs) (mem_univ 0)).trans u.1
    have s0 := (le_sup (f := fun i => (s.1 i).natAbs) (mem_univ 0)).trans rng.1
    have c0 : (c 0 0).1 = (s.1 0 : ℤ) := by rw [hk.2.1]; simp [keyAndGram, cut, flat, nth]
    have w : (weight three.point {2, 1} 2 0).1 = -2 := by
      rw [weight, prod_eq_single_of_mem (1 : Party three) (by simp) fun b m ne => by simp only [mem_erase, mem_insert, mem_singleton] at m; tauto]
      show (((0 : ℕ) : Twin) - (2 : ℕ)).1 * ((((3 : ℕ) : Twin) - (2 : ℕ)).1)⁻¹ = _
      norm_num
    have e : (through three.point ([2, 1] : List (Party three)).toFinset (fun j => (((([2, 1] : List (Party three)).zip (showsAll z [2] ++ [none])).lookup j).join.bind
        fun y => y.stored.lookup key.up).getD 0) 0 0).1 = ((-2 * (s.1 0 + 300) : ℤ) : Moulin.Fp) := by
      rw [show ([2, 1] : List (Party three)).toFinset = {2, 1} by decide, through, sum_pair (by decide)]
      simp only [showsAll, List.cons_append, List.nil_append, List.zip_cons_cons, List.lookup_cons_self, Option.join_some, Option.bind_some, lo, Option.getD_some,
        List.lookup_cons, show ((1 : Party three) == 2) = false by decide, Option.bind_none, Option.getD_none, smul_zero, Pi.zero_apply, add_zero,
        three_f, curve_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.fst_mul, w, c0, c₁, Prod.fst_natCast]
      show (-2 : Moulin.Fp) * (_ + ((3 : ℕ) : Moulin.Fp) * 100) = _
      push_cast; ring
    simp only [both, Fin.val_zero] at u
    rw [e, MoulinMajority.Witness.Keyed.small_cast (by rw [abs_le]; omega)] at u
    omega⟩
end MoulinMajority.Adaptive.Witness.Sharp
