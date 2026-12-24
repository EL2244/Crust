import Refine.Serac.Proof.Keygen.Lists
import Refine.SeedEngine.Proof.Galois
/-! # The planes of s₁ modulo 2^17 -/
noncomputable section
namespace Refine.Serac.Proof.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Wire Public)
open Refine.Serac.Keygen Turn
variable {r r' : run.Run}

theorem coords_less {m : ℕ} (hm : Degree m) (a : ℤ) (x : ℕ → ℕ) (hx : ∀ c, x c < 2 ^ 64) {c : ℕ} (hc : c < m) :
    (coordsG m 17 (a - along (genG m 17) m x))[c]! = ((if c = 0 then (a % 2 ^ 64).toNat else 0) + (2 ^ 64 - x c)) % 2 ^ 17 := by
  have z : (2 : GR m 17) ^ 64 = 0 := two_pow_G m (by norm_num)
  have e : (a : GR m 17) - along (genG m 17) m x = along (genG m 17) m fun c => (if c = 0 then (a % 2 ^ 64).toNat else 0) + (2 ^ 64 - x c) := by
    have one : (((a % 2 ^ 64).toNat : ℕ) : GR m 17) = a := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num)), Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, z]; ring
    have t (c : ℕ) : (((if c = 0 then (a % 2 ^ 64).toNat else 0) + (2 ^ 64 - x c) : ℕ) : GR m 17) * genG m 17 ^ c =
        (if c = 0 then (a : GR m 17) else 0) - x c * genG m 17 ^ c := by
      rw [Nat.cast_add, Nat.cast_sub (hx c).le, Nat.cast_pow, Nat.cast_ofNat, z]
      split
      · subst c; rw [one]; ring
      · simp
    simp only [along, t, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range, show 0 < m by omega, if_true]
  rw [e]
  exact coordsOn_get (monic_G hm 17) (degree_G hm (by norm_num)) _ hc
theorem moved_spec (e : Slice I64) (v : Slice U64) {m : ℕ} {a : List ℤ} (hm : Degree m) (he : e.val.map (fun x : I64 => x.val) = a) (la : a.length = 1280)
    (lv : v.val.length = m * 1280) : keygen.moved e v ⦃ o => o.val.length = m * 1280 ∧ Under 17 o.val ∧ nats o.val =
      (List.range m).flatMap fun c => List.zipWith (fun (a : ℤ) b => (coordsG m 17 (a - b))[c]!) a (pointsG m 17 1280 v.val) ⦄ := by
  have := nonce_val
  have le : e.val.length = 1280 := by rw [← la, ← he, List.length_map]
  let g (i : ℕ) := ((if i < 1280 then (a[i]! % 2 ^ 64).toNat else 0) + (2 ^ 64 - (nats v.val)[i]!)) % 2 ^ 17
  unfold keygen.moved keygen.moved_loop
  refine spec_bind (to_vec' _ (fun _ => rfl) _) fun o ho => ?_
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => x.val.length = m * 1280 ∧ ∀ i < m * 1280,
    (x.val[i]!).val = if i < k then g i else (nats v.val)[i]!) _ _ _ _ (by simp)
    ⟨ho ▸ lv, fun i hi => by rw [ho, nats, map_get _ (lv ▸ hi)]; rfl⟩ ?_ ?_
  · rintro i it it' x hi en ⟨I, J⟩
    have hi : i.val < m * 1280 := by simpa [ho, lv] using hi
    simp only [keygen.moved_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (Pₘ := fun y => y.val = if i.val < 1280 then (a[i.val]! % 2 ^ 64).toNat else 0) ?_ fun y hy => ?_
    · split
      · have : i.val < 1280 := by scalar_tac
        rw [slice_at e i (by omega), bind_tc_ok, spec_ok, IScalar.hcast_val_eq, if_pos this, ← he, map_get _ (by omega), getElem!_pos e.val _ (by omega)]
        rfl
      · rw [spec_ok, if_neg (by scalar_tac)]; rfl
    step as ⟨u, hu⟩
    refine spec_bind (maskG' (by decide)) fun k hk => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, I], fun j hj => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    have := J i.val hi
    rw [if_neg (lt_irrefl _), getElem!_pos x.val _ (by omega), ← hu] at this
    split
    · subst j
      rw [if_pos (by omega), UScalar.val_and, hk, core.num.U64.wrapping_sub_val_eq, hy, this, show (17#usize).val = 17 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, show UScalar.size .U64 = 2 ^ 64 by simp [U64.size_eq], Nat.mod_mod_of_dvd _ (by norm_num)]
    · rw [J j hj]; congr 1; simp; omega
  · rintro it it' x en ⟨I, J⟩
    simp only [keygen.moved_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    have J (i) (hi : i < m * 1280) : (x.val[i]!).val = g i := by rw [J i hi, if_pos (by simpa [ho, lv] using hi)]
    refine ⟨_, rfl, I, fun y hy => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      rw [← getElem!_pos x.val i hi, J i (I ▸ hi)]
      exact Nat.mod_lt _ (by norm_num)
    · have u : ∀ l ∈ (List.range m).map fun c => List.zipWith (fun (a : ℤ) b => (coordsG m 17 (a - b))[c]!) a (pointsG m 17 1280 v.val),
          l.length = 1280 := by
        intro l hl
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
        simp [pointsG, la]
      rw [List.flatMap_def]
      refine List.ext_getElem (by rw [(flat_get u).1]; simp [I]) fun i h1 h2 => ?_
      have hi : i < m * 1280 := by simpa [I] using h1
      obtain ⟨d1, d2, -⟩ := div_lt_of hi
      rw [← getElem!_pos (List.flatten _) i h2, flat_at u (by simpa using hi), get_map_range _ d1, getElem!_pos _ _ (by simp [pointsG, la, d2]), List.getElem_zipWith]
      simp only [pointsG, List.getElem_map, List.getElem_range, laneG, nats]
      rw [coords_less hm _ _ (fun c => ?_) d1, ← getElem!_pos x.val i (I ▸ hi), J i hi, ← getElem!_pos a _ (la ▸ d2), mul_comm (i / 1280), Nat.div_add_mod]
      · simp only [g, nats]
        congr 2
        split
        · rw [if_pos (by omega), Nat.mod_eq_of_lt ‹_›]
        · rw [if_neg (by omega)]
      · by_cases c' : c * 1280 + i % 1280 < v.val.length
        · rw [map_get _ c']; exact (v.val[c * 1280 + i % 1280]!).bv.isLt
        · rw [getElem!_neg _ _ (by simpa using c')]; decide

theorem reads_moved (L) : Reads (moved L) := (reads_joined fun _ => (reads_told _).then reads_primes).map _
theorem moved_some {L : keygen.program.Layout} {a} (e : moved L r = some (.ok a, r')) :
    a.length = 1280 ∧ keygen.lifted r L.moves.deref ⦃ x => x.val.map (fun x : I64 => x.val) = a ⦄ := by
  obtain ⟨y, e1, rfl⟩ := map_value e
  obtain ⟨all, c, h, n⟩ := joined_cat (call := fun x => run.Run.public_wide r x.2) (good := (·.val < wideP)) (g := resP)
    (fun _ => (reads_told _).then reads_primes) (fun _ _ h => (told_primes h).imp fun _ h => ⟨h.1, h.2.1⟩) e1
  refine ⟨(List.length_map _).trans (h.2 ▸ (List.length_map _).trans n), spec_mono (lifted_spec _ (by simpa using c) (by omega) h.1) fun x hx => ?_⟩
  rw [hx, ← h.2]; exact (List.map_map (g := MoulinCores.unwrapped) (f := resP)).symm
theorem rings_spec (L : keygen.program.Layout) {m a out} (hm : Degree m) (ha : moved L r = some (.ok a, r)) (hn : out.length ≤ 16)
    (h : List.Forall₂ (fun w y => (do
      let r ← ring m 17 (← point w)
      need (r.length = 1280)
      pure ((List.range m).flatMap fun c => List.zipWith (fun (a : ℤ) b => (coordsG m 17 (a - b))[c]!) a r) : Turn _) r = some (.ok y, r)) L.mask.2.2.val out) :
    keygen.rings r L ⦃ v => v.val.map (nats ·.val) = out ∧ ∀ x ∈ v.val, x.val.length = m * 1280 ∧ Under 17 x.val ⦄ := by
  obtain ⟨la, sp⟩ := moved_some ha
  have := @usize_big
  have ll := h.length_eq
  unfold keygen.rings
  refine spec_bind sp fun e he => ?_
  simp only [Std.uncurry]
  unfold keygen.rings_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U64)) => v.val.map (nats ·.val) = out.take k ∧
    ∀ x ∈ v.val, x.val.length = m * 1280 ∧ Under 17 x.val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' v hi en ⟨I, J⟩
    have hi : i.val < L.mask.2.2.val.length := by simpa using hi
    have lv : v.val.length = i.val := by simpa [ll ▸ hi.le] using congrArg List.length I
    obtain ⟨x, e1, e2⟩ := (reads_point _).bind (List.forall₂_iff_get.1 h |>.2 i.val hi (ll ▸ hi))
    obtain ⟨y, e3, e2⟩ := (reads_ring _ _ _).bind e2
    obtain ⟨n, e2⟩ := need_bind e2
    obtain ⟨s, a1, a2, -, -, rfl⟩ := ring_some e3
    have n : x.2 = 1280 := by simpa [pointsG] using n
    simp only [keygen.rings_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, vec_at _ i hi]
    erw [wide_eq e1 a1, bind_tc_ok]
    refine spec_bind (moved_spec _ _ hm (by simpa using he) la (by simpa [n] using a2)) fun o ⟨o1, o2, o3⟩ => ?_
    step as ⟨v', hv⟩
    refine ⟨_, rfl, ?_, by rw [hv]; exact fun z hz => (List.mem_append.1 hz).elim (J z) fun c => List.mem_singleton.1 c ▸ ⟨o1, o2⟩⟩
    rw [hv, List.map_append, I, List.take_add_one, List.getElem?_eq_getElem (ll ▸ hi)]
    have := pure_some e2
    simp only [Prod.mk.injEq, Except.ok.injEq, and_true, List.get_eq_getElem] at this
    rw [this, n]
    simpa using o3
  · rintro it it' v en ⟨I, J⟩
    simp only [keygen.rings_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at I, J⟩

end Refine.Serac.Proof.Keygen
