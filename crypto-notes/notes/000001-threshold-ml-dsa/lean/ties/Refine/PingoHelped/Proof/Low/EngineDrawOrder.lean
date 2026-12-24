import Refine.Pingo.Proof.Engine.Draw.Order
import Refine.PingoHelped.Proof.Low.EngineDefs
import Refine.PingoHelped.Proof.Low.Rows
import Refine.PingoHelped.Statement.Engine
/-! # The order of the sets -/
noncomputable section
namespace Refine.PingoHelped.Eng
open Refine.Pingo Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Dr
open Refine.Pingo.Eng.Dr
variable (τ : Tower)

end Dr
open Dr
variable {Γ : Family} {R : Rig Γ} {p : Parts}
theorem order_new_spec (hw : Words64) (hp : IsParts p R) : draw.Order.new p ⦃ IsOrder R p ⦄ := by
  obtain ⟨ht, -, -, -, hT, -⟩ := hp.seeds
  have hj := R.K.j.2
  have pl := hp.place
  have c : (UScalar.cast .U8 p.place).val = p.place.val := by simp; omega
  have big := p.seeds.sets.property
  unfold draw.Order.new
  simp only [lift, bind_tc_ok]
  step as ⟨me, hme⟩
  step as ⟨v, hv⟩
  step with ratio_loop R.τ p.seeds.t (by omega) me R.K.j (by omega) v (by simp [hv]) as ⟨r, r1, r2⟩
  step with alloc.vec.from_elem_spec _ _ 256#usize clone_new as ⟨b, hb, _⟩
  step with sort_loop R.τ p.seeds.t (by omega) R.K.j p.seeds.sets r r1 r2 b hb as ⟨y, hy⟩
  step with core.num.Usize.div_ceil_spec p.seeds.sets.len stream.LANES (by rw [lanes4]; omega) as ⟨S, hS⟩
  rw [lanes4] at hS
  have hS : S.val = (p.seeds.sets.val.length + 3) / 4 := by simpa using hS
  step with alloc.vec.from_elem_spec _ _ S (clone_arr core.clone.CloneUsize (fun _ => rfl) _) as ⟨u, hu, _⟩
  step with alloc.vec.from_elem_spec _ _ S (clone_arr core.clone.CloneU8 (fun _ => rfl) _) as ⟨w, hw', _⟩
  have z1 (s) (hs : s < S.val) (l) (hl : l < 4) : ent u.val s l = 0 := by rw [ent, hu, rep_bang _ _ _ hs, Sq.rep_get _ _ (by simpa using hl)]; rfl
  have z2 (s) (hs : s < S.val) (l) (hl : l < 4) : ent w.val s l = 0 := by rw [ent, hw', rep_bang _ _ _ hs, Sq.rep_get _ _ (by simpa using hl)]; rfl
  step with lay_all R.τ _ y S _ (by omega) big hy u w ⟨by simp [hu], by simp [hw'], fun s hs l hl => ⟨by rw [z1 s hs l hl]; omega, fun _ => z2 s hs l hl⟩,
    fun g => Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun l hl => by
      rw [z2 s (by simpa using hs) l (by simpa using hl), byte_zero, zero_mul]⟩ as ⟨u', w', a, g⟩
  obtain ⟨g1, g2, g3, g4⟩ := g
  dsimp only at g1 g2 g3 g4
  refine ⟨g2.trans g1.symm, fun s hs l hl => (g3 s (g1 ▸ hs) l hl).1, fun g => ?_⟩
  rw [ht] at g4
  rw [← g4, g1]
  exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun l _ => by rw [wt, if_pos (by simpa [g1] using hs)]; rfl
namespace Dr
open Refine.Pingo.Eng.Dr
/-- The grid sums values of the streams to the point of the signer. -/
theorem order_point (hp : IsParts p R) {o} (ho : IsOrder R p o) (l : String) (x : Bytes) (G : ℕ → Flow → R.τ.E) :
    ∑ s ∈ range o.sets.val.length, ∑ m ∈ range 4, R.τ.byte (wt o s m) * G (p.seeds.sets.val[ent o.sets.val s m]!).val (Sd.flowOf p.seeds l x (ent o.sets.val s m)) =
      R.π.point (fun U => G (word U.1) (R.K.ofSet l x U)) R.K.j := by
  obtain ⟨-, -, -, -, hT, ls, nd, mem, h1, h2, h3, -⟩ := hp.seeds
  have len : p.seeds.sets.val.length = ls.length := by simpa using congrArg List.length h1
  have l2 : p.seeds.groups.val.length = ls.length := by simpa using congrArg List.length h2
  have l3 : p.seeds.seeds.val.length = ls.length := by simpa using congrArg List.length h3
  have phi (U : Finset (Fin Γ.row.T)) : phiOf R.τ Γ.row.T R.K.j (word U) = R.π.phi U (R.π.x R.K.j) := by
    rw [phiOf, Finset.prod_range, Places.phi, ← Finset.prod_filter]
    refine Finset.prod_congr (Finset.ext fun k => by simp [Sd.testBit_word]) fun k _ => ?_
    rw [ratioOf, byte_xor, R.counts, R.counts, div_eq_mul_inv, CharTwo.sub_eq_add, add_comm]
  rw [ho.2.2 fun i => G (p.seeds.sets.val[i]!).val (Sd.flowOf p.seeds l x i), Places.point, len, Finset.sum_range,
    show Finset.univ.filter (fun U : Sets Γ.row.T Γ.row.f => R.K.j ∉ U.1) = ls.toFinset from Finset.ext fun U => by simp [mem],
    List.sum_toFinset _ nd, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i a b => ?_
  have hi : i < ls.length := by simpa using a
  have e1 : (p.seeds.sets.val[i]!).val = word ls[i].1 := by
    rw [getElem!_pos _ _ (by omega), ← Sd.nats_bang _ _ (by omega), h1, getElem!_pos _ _ (by simpa using hi), List.getElem_map]
  have e2 : (p.seeds.groups.val[i]!).val = word (Seeds.group R.K.S ls[i]) := by
    rw [getElem!_pos _ _ (by omega), ← Sd.nats_bang _ _ (by omega), h2, getElem!_pos _ _ (by simpa using hi), List.getElem_map]
  have e3 : bytes (p.seeds.seeds.val[i]!).val = R.K.seed ls[i] := by
    have := List.getElem_of_eq h3 (i := i) (by simpa [l3] using hi)
    rw [getElem!_pos _ _ (by omega)]; simpa using this
  simp only [List.getElem_ofFn, List.getElem_map, e1, phi, Sd.flowOf, e2, e3, Signer.ofSet]
theorem start_spec (hp : IsParts p R) {o} (ho : IsOrder R p o) (s : Usize) (hs : s.val < o.sets.val.length) {on l x} (h : Starts on l x) (four) :
    draw.Order.start o p s on four ⦃ y => Ahead y (fun m => Sd.flowOf p.seeds l x (ent o.sets.val s.val m)) 0 ⦄ := by
  obtain ⟨-, -, -, -, -, ls, -, -, h1, h2, h3, -⟩ := hp.seeds
  have l2 : p.seeds.groups.val.length = p.seeds.sets.val.length := by simpa using (congrArg List.length h2).trans (by simpa using (congrArg List.length h1).symm)
  have l3 : p.seeds.seeds.val.length = p.seeds.sets.val.length := by simpa using (congrArg List.length h3).trans (by simpa using (congrArg List.length h1).symm)
  have q := ho.2.1 _ hs
  unfold draw.Order.start
  step with vget o.sets s hs as ⟨a, ha⟩
  have g (k : Usize) (hk : k.val < 4) : Array.index_usize a k ⦃ i => i.val = ent o.sets.val s.val k.val ∧ i.val < p.seeds.sets.val.length ⦄ :=
    spec_mono (Sq.get_spec a k (by simpa using hk)) fun i hi => by rw [hi, ha]; exact ⟨rfl, q _ hk⟩
  step with g 0#usize (by simp) as ⟨i0, a0, b0⟩
  step with vget p.seeds.seeds i0 (by omega) as ⟨s0, c0⟩
  step with g 1#usize (by simp) as ⟨i1, a1, b1⟩
  step with vget p.seeds.seeds i1 (by omega) as ⟨s1, c1⟩
  step with g 2#usize (by simp) as ⟨i2, a2, b2⟩
  step with vget p.seeds.seeds i2 (by omega) as ⟨s2, c2⟩
  step with g 3#usize (by simp) as ⟨i3, a3, b3⟩
  step with vget p.seeds.seeds i3 (by omega) as ⟨s3, c3⟩
  step with g 0#usize (by simp) as ⟨j0, d0, e0⟩
  step with vget p.seeds.groups j0 (by omega) as ⟨g0, f0⟩
  step with g 1#usize (by simp) as ⟨j1, d1, e1⟩
  step with vget p.seeds.groups j1 (by omega) as ⟨g1, f1⟩
  step with g 2#usize (by simp) as ⟨j2, d2, e2⟩
  step with vget p.seeds.groups j2 (by omega) as ⟨g2, f2⟩
  step with g 3#usize (by simp) as ⟨j3, d3, e3⟩
  step with vget p.seeds.groups j3 (by omega) as ⟨g3, f3⟩
  refine spec_mono (Bd.start_spec four on _ _) fun y hy => h.ahead (seed := fun m => bytes (p.seeds.seeds.val[ent o.sets.val s.val m]!).val)
    (group := fun m => (p.seeds.groups.val[ent o.sets.val s.val m]!).val) (fun _ _ => by simp) fun m hm => ?_
  rw [hy m hm]
  rw [a0] at c0; rw [a1] at c1; rw [a2] at c2; rw [a3] at c3; rw [d0] at f0; rw [d1] at f1; rw [d2] at f2; rw [d3] at f3
  subst c0 c1 c2 c3 f0 f1 f2 f3
  interval_cases m <;> rfl

end Dr
end Refine.PingoHelped.Eng
