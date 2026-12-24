import Refine.GlazeLevers.Proof.Carries
/-! # What the replies move -/
noncomputable section
namespace Refine.GlazeLevers.Carried
open Rust Classical Refine Refine.GlazeLevers.Session Refine.GlazeLevers.Sums
open Common (Bytes)
open Refine.GlazeLasting (ZQ Q Go need due)
open Refine.GlazeLasting.Ring (slotsOf each)
open Refine.GlazeSamples.Session (go_inv)
open Refine.MoulinUnaided.Wire (pack unpack)

theorem formed : Formed := by
  intro s Xs h cy
  have e : (Xs.map fun X => (X.map (Ring.top · (cb s))).sum).map (fun x => (2 * x + s + 2 ^ cb s) / 2 ^ (cb s + 1)) = Xs.map fun X => carry (cb s) (X.map ZMod.val) := by
    rw [List.map_map]
    refine List.map_congr_left fun X m => ?_
    simp only [Function.comp, carry, Ring.top, List.map_map, List.length_map, h X m]
    rfl
  simp only [closeCarries, e, cy]
theorem cut_sb (p : Plan) : (kind p.cls).cut + p.sb = 132 := by unfold Plan.sb; cases p.cls <;> decide
theorem moved [glaze_lasting_levers.Ext] : Moved := by
  intro σ su fit two few pl l hv ph
  have w := widths two few; have f := fits_small fit
  have p : 0 < 2 ^ σ.plan.sb := by positivity
  have lt : ∀ v ∈ su, v < σ.size * 2 ^ σ.plan.sb := fun v m => (hv v m).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have l1 : ((su.take (256 * σ.plan.last)).map (· % 2 ^ σ.plan.sb)).length = 256 * σ.plan.last := by simp; omega
  have l2 : (su.drop (256 * σ.plan.last)).length = 256 * (σ.plan.samples - σ.plan.last) := by simp; omega
  have b1 : (pack σ.plan.sb ((su.take (256 * σ.plan.last)).map (· % 2 ^ σ.plan.sb))).length = 32 * σ.plan.last * σ.plan.sb := by
    rw [Refine.MoulinUnaided.Wire.length_pack, l1, mul_assoc, mul_assoc]; omega
  have b2 : (pack (σ.plan.sb + qb σ.size) (su.drop (256 * σ.plan.last))).length = 32 * (σ.plan.samples - σ.plan.last) * (σ.plan.sb + qb σ.size) := by
    rw [Refine.MoulinUnaided.Wire.length_pack, l2, mul_assoc, mul_assoc]; omega
  have u1 := Refine.MoulinUnaided.Wire.unpack_pack (bits := σ.plan.sb) (l := (su.take (256 * σ.plan.last)).map (· % 2 ^ σ.plan.sb)) fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ p
  have u2 := Refine.MoulinUnaided.Wire.unpack_pack (bits := σ.plan.sb + qb σ.size) (l := su.drop (256 * σ.plan.last)) fun x hx =>
    (lt x (List.mem_of_mem_drop hx)).trans_le (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ w.2.2.2.1)
  rw [l1] at u1; rw [l2] at u2
  have lq : ((su.take (256 * σ.plan.last)).map (· / 2 ^ σ.plan.sb)).length = 256 * σ.plan.last := by simp; omega
  obtain ⟨qu, o, hq⟩ := Carried.read.1 σ ((su.take (256 * σ.plan.last)).map (· / 2 ^ σ.plan.sb)) σ.plan.last (qb σ.size) σ.size pl lq
    (fun x hx => by obtain ⟨y, m, rfl⟩ := List.mem_map.1 hx; exact (Nat.div_lt_iff_lt_mul p).2 (lt y (List.mem_of_mem_take m))) w.2.2.2.1
  have r : ∀ x ∈ (su.take (256 * σ.plan.last)).map (· % 2 ^ σ.plan.sb) ++ su.drop (256 * σ.plan.last), x < σ.size * 2 ^ σ.plan.sb := fun x hx => by
    rcases List.mem_append.1 hx with a | a
    · obtain ⟨y, m, rfl⟩ := List.mem_map.1 a; exact (Nat.mod_le _ _).trans_lt (lt y (List.mem_of_mem_take m))
    · exact lt x (List.mem_of_mem_drop a)
  have su_k : ∀ k < σ.plan.n, ((su.take (256 * σ.plan.last)).map (· % 2 ^ σ.plan.sb) ++ su.drop (256 * σ.plan.last))[k]? =
      some (if k / 256 < σ.plan.last then su[k]! % 2 ^ σ.plan.sb else su[k]!) := by
    intro k hk
    have hk' : k < su.length := l ▸ hk
    by_cases c : k < 256 * σ.plan.last
    · rw [List.getElem?_append_left (by rw [l1]; exact c), if_pos (by omega), List.getElem?_map, List.getElem?_take_of_lt c, List.getElem?_eq_getElem hk', getElem!_pos su k hk']; rfl
    · rw [List.getElem?_append_right (by rw [l1]; omega), if_neg (by omega), l1, List.getElem?_drop, show 256 * σ.plan.last + (k - 256 * σ.plan.last) = k by omega,
        List.getElem?_eq_getElem hk', getElem!_pos su k hk']
  unfold takeSums Plan.closeSums
  simp only [List.length_append, b1, b2, List.take_left' b1, List.drop_left' b1, u1, u2, o, need, Plan.summed, if_true, if_pos r]
  refine ⟨_, rfl, fun k hk => ⟨?_, ?_⟩⟩
  · show (List.map _ _)[k]! = _
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, su_k k hk]
    have q := quotient_right σ.kind.cut σ.plan.sb su[k]! (cut_sb σ.plan)
    split
    · simp only [Option.map_some, Option.getD_some, Nat.cast_add, q]; ring
    · simp
  · show (List.mapIdx _ _)[k]! = _
    have hk' : k < σ.phase.length := ph ▸ hk
    have hs : k < su.length := l ▸ hk
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hk', getElem!_pos σ.phase k hk']
    simp only [Option.map_some, Option.getD_some]
    split
    · rename_i own
      have c : k < 256 * σ.plan.last := by have := own.1; omega
      rw [hq k own, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt c, List.getElem?_eq_getElem hs, getElem!_pos su k hs]; rfl
    · simp
theorem slots_at (x y : List Moulin.Fp) (a b i : ℕ) (hi : i < 256) (ha : 256 * a + i < x.length) (hb : 256 * b + i < y.length) (h : ∀ t < 256, x[256 * a + t]! = y[256 * b + t]!) :
    (slotsOf x)[256 * a + i]! = (slotsOf y)[256 * b + i]! := by
  have f : (fun u : Fin 256 => x[256 * a + u.val]!) = fun u : Fin 256 => y[256 * b + u.val]! := funext fun u => h u.val u.2
  unfold slotsOf each
  rw [getElem!_pos _ _ (by simpa using ha), getElem!_pos _ _ (by simpa using hb), List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range,
    show (256 * a + i) / 256 = a by omega, show (256 * b + i) / 256 = b by omega, show (256 * a + i) % 256 = i by omega, show (256 * b + i) % 256 = i by omega]
  exact congrArg (fun g => Moulin.Proof.ntt g (.ofNat 256 i)) f
theorem mapQ (w : List ℕ) (j : ℕ) : (w.map fun c : ℕ => (Q : Moulin.Fp) * c)[j]! = (Q : Moulin.Fp) * (w[j]! : ℕ) := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => show (0 : Moulin.Fp) = _ * ((0 : ℕ) : Moulin.Fp); simp
  | some z => rfl
theorem taken [glaze_lasting_levers.Ext] : Taken := by
  intro σ c two few pl st l hv pr
  have w := widths two few
  have lc : (c.map fun x => (2 * x + σ.size + 2 ^ cb σ.size) / 2 ^ (cb σ.size + 1)).length = 256 * σ.plan.products.length := by simpa using l
  have o := ownRank_byRank σ _ σ.plan.products.length (yb σ.size) (σ.size + 1) pl lc
    (fun x hx => by obtain ⟨v, m, rfl⟩ := List.mem_map.1 hx; exact (ranges σ.size 0 _ v (by omega)).2 (hv v m)) (by omega)
  have fl := flat_length _ σ.plan.products.length σ.size σ.pairs.place lc
  have hq := fun k hk => (Session.meaning.2.2.2 σ _ σ.plan.products.length pl k hk).resolve_right (by rw [lc]; omega)
  unfold multiplied Sess.turn closeCarries
  rw [o, need, if_pos st]
  refine ⟨_, rfl, fun k hk => ?_⟩
  show (List.mapIdx _ _)[k]! = _
  have hk' : k < σ.products.length := pr ▸ hk
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hk', getElem!_pos σ.products k hk']
  simp only [Option.map_some, Option.getD_some]
  split
  · rename_i own
    rw [sub_right_inj]
    generalize hcy : (c.map fun x => (2 * x + σ.size + 2 ^ cb σ.size) / 2 ^ (cb σ.size + 1)) = cy at *
    have e : k = 256 * (k / 256) + k % 256 := by omega
    have few' : k / 256 / σ.size < (ranked σ.plan.products.length σ.size σ.pairs.place).length := by
      by_contra n
      have one := (Session.meaning.2.2.2 σ (List.replicate (256 * σ.plan.products.length) 1) σ.plan.products.length pl k own).resolve_right (by simp)
      have fl1 := flat_length (List.replicate (256 * σ.plan.products.length) 1) σ.plan.products.length σ.size σ.pairs.place (by simp)
      rw [getElem!_neg _ _ (by rw [fl1]; unfold Sess.within; omega), getElem!_pos _ k (by simp; omega)] at one
      simp at one
    unfold Ring.carried Sess.within
    conv_rhs => rw [e]
    refine slots_at _ _ _ _ _ (Nat.mod_lt _ (by norm_num)) (by rw [List.length_map, fl]; omega) (by rw [List.length_map, lc]; omega) fun t ht => ?_
    rw [mapQ, mapQ]
    have own' : σ.Owns σ.plan.products.length (256 * (k / 256) + t) := by
      unfold Sess.Owns at *; rw [show (256 * (k / 256) + t) / 256 = k / 256 by omega]; exact own
    have := hq _ own'
    unfold Sess.within at this
    rw [show (256 * (k / 256) + t) / 256 = k / 256 by omega, show (256 * (k / 256) + t) % 256 = t by omega] at this
    rw [this]
  · simp

end Refine.GlazeLevers.Carried
