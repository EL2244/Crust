import Refine.Ogive.Proof.Stage.Tools
import Refine.Ogive.Proof.Halves.Response
import Refine.Ogive.Proof.Sets.Parts
/-! # The coded half of two responses -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}

omit X in
theorem below_at {l : List U32} {v : List ℕ} (h : nats l = v) (hv : ∀ y ∈ v, y < P) {i : ℕ} (hi : i < v.length) :
    (l[i]!).val = v[i]! ∧ (l[i]!).val < P := by
  have e : (l[i]!).val = v[i]! := by rw [← nats_at, h]
  exact ⟨e, by rw [e, getElem!_pos v i hi]; exact hv _ (List.getElem_mem hi)⟩
theorem addP (a b : U32) (ha : a.val < P) (hb : b.val < P) : halves.add a b params.P ⦃ r => r.val = (a.val + b.val) % P ∧ r.val < P ⦄ :=
  spec_mono (add_spec a b _ (by rw [p_val]; omega) (by rw [p_val]; decide)) fun r hr => by
    rw [p_val] at hr; exact ⟨hr, hr ▸ Nat.mod_lt _ (by decide)⟩
theorem subP (a b : U32) (ha : a.val < P) (hb : b.val < P) : halves.sub a b params.P ⦃ r => r.val = subMod a.val b.val P ∧ r.val < P ⦄ :=
  spec_mono (sub_spec a b _ (by rwa [p_val]) (by rwa [p_val]) (by rw [p_val]; decide)) fun r hr => by
    rw [p_val] at hr; exact ⟨hr, hr ▸ Nat.mod_lt _ (by decide)⟩
theorem coded_loop_spec (p n : Usize) (hn : n.val = 640) (led held m : alloc.vec.Vec U32) {z₀ z₁ R : List ℕ} (h0 : nats led.val = z₀)
    (h1 : nats held.val = z₁) (hR : nats m.val = R) (s0 : z₀.length = 1280 ∧ ∀ v ∈ z₀, v < P) (s1 : z₁.length = 1280 ∧ ∀ v ∈ z₁, v < P)
    (sR : R.length = 640 ∧ ∀ v ∈ R, v < P) : stage.coded_loop ⟨0#usize, n⟩ p led held m ⦃ r => (nats r.val = upTo 640 fun i =>
      if p.val = 0 then (subMod ((z₀[i]! + z₁[i]!) % P) z₁[i + 640]! P + R[i]!) % P
      else if p.val = 1 then (subMod ((z₁[i + 640]! + z₀[i + 640]!) % P) z₀[i]! P + R[i]!) % P
      else subMod ((z₁[i]! + z₀[i + 640]!) % P) R[i]! P) ⦄ := by
  have l0 : led.val.length = 1280 := by rw [← nats_length, h0, s0.1]
  have l1 : held.val.length = 1280 := by rw [← nats_length, h1, s1.1]
  have lm : m.val.length = 640 := by rw [← nats_length, hR, sR.1]
  generalize hF : (fun i => if p.val = 0 then (subMod ((z₀[i]! + z₁[i]!) % P) z₁[i + 640]! P + R[i]!) % P
      else if p.val = 1 then (subMod ((z₁[i + 640]! + z₀[i + 640]!) % P) z₀[i]! P + R[i]!) % P
      else subMod ((z₁[i]! + z₀[i + 640]!) % P) R[i]! P) = F
  unfold stage.coded_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32) => y.1 = led ∧ y.2.1 = held ∧
    y.2.2.val.length = 640 ∧ (∀ j < k, (y.2.2.val[j]!).val = F j) ∧ ∀ j, k ≤ j → y.2.2.val[j]! = m.val[j]!) _ _ _ _ (by simp)
    ⟨rfl, rfl, lm, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, _, v⟩ hi e ⟨rfl, rfl, h2, h3, h4⟩
    dsimp only at h2 h3 h4 l0 l1 h0 h1
    rw [hn] at hi
    simp only [stage.coded_loop.body, e, bind_tc_ok]
    refine spec_bind half_z_spec fun c hc => spec_bind (size_add _ _ (by omega)) fun j hj => ?_
    rw [hc] at hj
    have a0 := below_at h0 s0.2 (i := i.val) (by omega)
    have a1 := below_at h0 s0.2 (i := j.val) (by omega)
    have b0 := below_at h1 s1.2 (i := i.val) (by omega)
    have b1 := below_at h1 s1.2 (i := j.val) (by omega)
    have r0 := below_at hR sR.2 (i := i.val) (by omega)
    rw [← h4 _ le_rfl] at r0
    rename_i led held
    refine spec_bind (Pₘ := fun y => ∃ w : U32, y = (led, held, v, it', w) ∧ w.val = F i.val) ?_ ?_
    · have f := congrFun hF i.val
      split
      · rename_i c
        refine spec_bind (vec_at _ _ (by omega)) fun _ e1 => spec_bind (vec_at _ _ (by omega)) fun _ e2 => ?_
        subst e1 e2
        refine spec_bind (addP _ _ a0.2 b0.2) fun x1 k1 => spec_bind (vec_at _ _ (by omega)) fun _ e3 => ?_
        subst e3
        refine spec_bind (subP _ _ k1.2 b1.2) fun x2 k2 => spec_bind (vec_at _ _ (by omega)) fun _ e4 => ?_
        subst e4
        refine spec_bind (addP _ _ k2.2 r0.2) fun x3 k3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [k3.1, k2.1, k1.1, a0.1, b0.1, b1.1, r0.1, hj, ← f, if_pos (by rw [c]; rfl)]
      · rename_i c
        have c : ¬ p.val = 0 := fun n => c (UScalar.eq_of_val_eq n)
        refine spec_bind (Pₘ := fun w => w.val = F i.val) ?_ fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
        split
        · rename_i d
          refine spec_bind (vec_at _ _ (by omega)) fun _ e1 => spec_bind (vec_at _ _ (by omega)) fun _ e2 => ?_
          subst e1 e2
          refine spec_bind (addP _ _ b1.2 a1.2) fun x1 k1 => spec_bind (vec_at _ _ (by omega)) fun _ e3 => ?_
          subst e3
          refine spec_bind (subP _ _ k1.2 a0.2) fun x2 k2 => spec_bind (vec_at _ _ (by omega)) fun _ e4 => ?_
          subst e4
          refine spec_mono (addP _ _ k2.2 r0.2) fun x3 k3 => ?_
          rw [k3.1, k2.1, k1.1, a0.1, a1.1, b1.1, r0.1, hj, ← f, if_neg c, if_pos (by rw [d]; rfl)]
        · rename_i d
          have d : ¬ p.val = 1 := fun n => d (UScalar.eq_of_val_eq n)
          refine spec_bind (vec_at _ _ (by omega)) fun _ e1 => spec_bind (vec_at _ _ (by omega)) fun _ e2 => ?_
          subst e1 e2
          refine spec_bind (addP _ _ b0.2 a1.2) fun x1 k1 => spec_bind (vec_at _ _ (by omega)) fun _ e3 => ?_
          subst e3
          refine spec_mono (subP _ _ k1.2 r0.2) fun x3 k3 => ?_
          rw [k3.1, k1.1, a1.1, b0.1, r0.1, hj, ← f, if_neg c, if_neg d]
    rintro _ ⟨w, rfl, hw⟩
    refine spec_bind (vec_put _ _ (by omega)) fun ⟨_, back⟩ ⟨_, hb⟩ => (spec_ok _).2 ⟨_, rfl, rfl, rfl, by simp [hb, h2], fun k hk => ?_,
      fun k hk => ?_⟩
    · dsimp only
      rw [hb, set_at _ _ _ (by omega)]
      split
      · rename_i c; rw [hw, c]
      · exact h3 k (by omega)
    · dsimp only
      rw [hb, set_at _ _ _ (by omega), if_neg (by omega)]; exact h4 k (by omega)
  · rintro it it' ⟨_, _, v⟩ e ⟨-, -, h2, h3, -⟩
    simp only [stage.coded_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, nats_upTo h2 (hn ▸ h3)⟩
omit X in
theorem coded_shape (a l k lb) : (coded φ a l k lb).length = 640 ∧ ∀ v ∈ coded φ a l k lb, v < P := by
  refine ⟨by simp [coded], fun v hv => ?_⟩
  simp only [coded, upTo, List.mem_map] at hv
  obtain ⟨i, -, rfl⟩ := hv
  split_ifs <;> exact Nat.mod_lt _ (by decide)
theorem coded_spec (hX : Computes φ) {τ : Terms} {y a x l} (hf : τ.form = .three) (ha : IsPool τ y a) (hl : IsListing τ x l)
    (k : Usize) (hk : k.val < l.stage.places.length) (lb : Array U8 64#usize) :
    stage.coded y x k lb ⦃ r => nats r.val = coded φ a l k.val (bytes lb.val) ⦄ := by
  have hs := hl.stage.1
  have lp : x.stage.places.val.length = l.stage.places.length := by rw [← hs.places.1, nats_length]
  have pk : l.stage.places[k.val]! < l.attempts.length := by
    rw [getElem!_pos l.stage.places k.val hk]; exact (hl.stage.2.1 _ (List.getElem_mem hk)).trans_le hl.done.2
  have l2 : a.shares.length = 2 := by rw [ha.shares.2.1, ha.links.2.1, if_pos hf]
  unfold stage.coded
  refine spec_bind (vec_at _ _ (by omega)) fun i hi => ?_
  have ei : i.val = l.stage.places[k.val]! := by rw [hi, ← nats_at, hs.places.1]
  refine spec_bind (vec_rel hl.attempts.1 _ ei pk) fun t at1 => ?_
  have d2 : (l.attempts[l.stage.places[k.val]!]!).drawn.length = 2 := by rw [at1.drawn.2, Terms.own, if_pos hf]
  refine spec_bind (vec_rel hs.picks.1 _ rfl (by rw [hs.picks.2]; exact hk)) fun c pc => ?_
  have one (m : Usize) (hm : m.val < 2) {β : Type} {k' : alloc.vec.Vec U32 → Result β} {post : β → Prop}
      (h : ∀ r : alloc.vec.Vec U32, nats r.val = respond ((l.attempts[l.stage.places[k.val]!]!).drawn[m.val]!).y
        (AllLive.shift (l.stage.picks[k.val]!).c a.shares[m.val]!) 699049 → k' r ⦃ post ⦄) :
      (do let d ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keeper.Drawn) t.drawn m
          let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice rime.parts.Vector) y.shares m
          let v1 ← rime.parts.times 65#u8 c.c v
          let z ← response.respond d.y v1 response.THIRD
          k' z) ⦃ post ⦄ := by
    refine spec_bind (vec_rel at1.drawn.1 _ rfl (by omega)) fun d q1 => spec_bind (vec_rel ha.shares.1 _ rfl (by omega)) fun v q2 => ?_
    refine spec_bind (times_spec _ _ pc.c.2 q2 (by decide)) fun w hw => spec_bind (respond_spec _ _ _ q1.y hw (by rw [third_val]; decide)) fun z hz => ?_
    exact h z (by rw [hz, third_val, pc.c.1])
  refine one 0#usize (by decide) fun z₀ h0 => one 1#usize (by decide) fun z₁ h1 => ?_
  simp only [lift, bind_tc_ok, full_at]
  refine spec_bind (h_lit hX .Three "blind") fun f hf => spec_bind (part_spec hX hf _) fun f1 h1 => spec_bind (part_spec hX h1 _) fun f2 h2 => ?_
  refine spec_bind (mask_spec hX _ h2) fun m hm => spec_bind half_z_spec fun n hn => ?_
  rw [to_slice_val, to_slice_val, ha.names.2.2.2.1] at hm
  refine spec_mono (coded_loop_spec _ n hn _ _ _ h0 ‹_› hm (respond_shape ..) (respond_shape ..) (mask_shape _)) fun r hr => ?_
  rw [hr, ha.places.2.2.1]; rfl
end Refine.Ogive
