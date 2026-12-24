import Refine.Pingo.Proof.Engine.Draw.Planes
import Refine.PingoHelped.Proof.Low.EngineDrawOrder
import Refine.PingoHelped.Statement.Engine
/-! # Planes from streams -/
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
variable {Γ : Family} {R : Rig Γ} {p : Parts} (hw : Words64)
include hw
theorem planes_draw_spec (hp : IsParts p R) {o} (ho : IsOrder R p o) {t l} (h : Named t l) (x : Slice U8) (hx : x.length ≤ 95) (words : Usize) (hl : words.val < 2 ^ 32) :
    draw.Planes.draw p o t x words ⦃ r => IsPlanes R r (R.K.ofSet l (bytes x.val)) words.val ⦄ := by
  have big := hw.max
  unfold draw.Planes.draw
  step with label_on h as ⟨a, ha⟩
  step with ha x hx as ⟨on, hon⟩
  simp only [stream.Four.idle, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ _ words (clone_arr core.clone.CloneU64 (fun _ => rfl) _) as ⟨v, hv, _⟩
  step as ⟨n, hn⟩
  step as ⟨q, hq, _⟩
  have run (four) : draw.Planes.draw_loop0 ⟨0#usize, o.sets.len⟩ p.d p.set p.place p.seeds p.pairs o.sets o.weights words on four v q ⦃ _ r =>
      r.val.length = 8 * words.val ∧ ∀ i < 64 * words.val, wireAt R.τ r.val words.val i =
        R.π.point (fun U => ((bitsOf (R.K.ofSet l (bytes x.val) U) i).toNat : R.τ.E)) R.K.j ⦄ := by
    unfold draw.Planes.draw_loop0
    refine index_loop _ (fun k (y : stream.Four × alloc.vec.Vec Lanes × alloc.vec.Vec U64) => y.2.1.val.length = words.val ∧ y.2.2.val.length = 8 * words.val ∧
      ∀ i < 64 * words.val, held R.τ o k y.2.1.val y.2.2.val i = ∑ s ∈ range k, ∑ m ∈ range 4, R.τ.byte (wt o s m) *
        ((bitsOf (Sd.flowOf p.seeds l (bytes x.val) (ent o.sets.val s m)) i).toNat : R.τ.E)) _ _ _ _ (by simp)
      ⟨by simp [hv], by simp [hq, hn], fun i hi => by rw [hv, hq, hn]; exact held_zero _ _ _ _ _ hi⟩ ?_ ?_
    · rintro k it it' ⟨f0, u, y⟩ hk e ⟨h1, h2, h3⟩
      have hk : k.val < o.sets.val.length := by simpa using hk
      dsimp only at h1 h2 h3
      simp only [draw.Planes.draw_loop0.body, e, bind_tc_ok]
      step with start_spec hp ho k hk hon f0 as ⟨f1, hf⟩
      simp only [core.iter.traits.iterator.Iterator.step_by.trait_default, core.iter.traits.iterator.Iterator.step_by.default]
      rw [if_neg (by have := words17; scalar_tac), bind_tc_ok]
      step with add_stream hw words u h1 hf as ⟨f2, u', g1, g2⟩
      simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
      step with flush_spec R.τ o ho.1 k hk u'.slice y.slice (by show y.val.length = 8 * u'.val.length; omega) as ⟨u2, y2, c1, c2, c3⟩
      refine ⟨_, rfl, c1.trans g1, c2.trans h2, fun i hi => ?_⟩
      refine (c3 i (by show i < 64 * u'.val.length; omega)).trans ?_
      refine (held_add R.τ o _ u.val u'.val y.val (g1.trans h1.symm) (fun m => wordOf (Sd.flowOf p.seeds l (bytes x.val) (ent o.sets.val k.val m))) i
        fun m hm => g2 _ (by omega) m hm).trans ?_
      rw [h3 i hi, Finset.sum_range_succ _ k.val]
      exact congrArg _ (Finset.sum_congr rfl fun m _ => by rw [bitE, word_bit _ _ _ (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod])
    · rintro it it' ⟨f0, u, y⟩ e ⟨h1, h2, h3⟩
      simp only [draw.Planes.draw_loop0.body, e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, h2, fun i hi => ?_⟩
      have := h3 i hi
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
      rw [held_end, h1, order_point hp ho l (bytes x.val) fun _ f => ((bitsOf f i).toNat : R.τ.E)] at this
      exact this
  step with run as ⟨u, r, r1, r2⟩
  step with wipe_lanes u
  exact ⟨rfl, r1, r2⟩
end Refine.PingoHelped.Eng
