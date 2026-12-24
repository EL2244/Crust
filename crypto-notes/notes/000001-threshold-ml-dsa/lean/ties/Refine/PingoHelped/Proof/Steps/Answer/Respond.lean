import Refine.Pingo.Proof.Steps.Answer.Respond
import Refine.PingoHelped.Proof.Steps.Answer.Read
/-! # Answer: the response -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo hiding First dig Stage pairs Block nodeOf Named blocking folding Pick Roots Masked Weighs Pool
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes entryWidths)
open Mldsa (AllRed Red Poly rq)
variable {Γ : Family}
namespace An
open Refine.Pingo.An

theorem five_eq : params.L = ok 5#usize := by
  simp [params.L, params.FORMAT, glaze.params.Format.l, glaze.params.Format.set, mldsa.params.Set.params]

variable [X : glaze_helped.Ext] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem sum_actives {G : Type} [AddCommGroup G] (b : ℕ) (g : Place Γ → G) : ∑ l ∈ Γ.actives (K.turn b), g l = ∑ a, g (K.seat b a) := by
  rw [← Finset.sum_image (s := Finset.univ) fun a _ a' _ h => c.seat_inj b h]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Family.actives, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, h⟩⟩
/-- The stream of the pair with the place p. -/
theorem pair_stream (l : String) (h : l ∈ ["pingo/mask", "pingo/pad"]) (p : Place Γ) (x : Usize) (hx : x.val = p) (vw : Digest)
    {β : Type} (f : mldsa.keccak.Stream → Result β) (Q : β → Prop) (hf : ∀ s, Gives s (K.ofPair l (bytes vw.val) p) 0 → f s ⦃ Q ⦄) :
    (do let a ← key.pairs.index_usize x
        let i ← glaze_helped.key.Key.pair key x
        let s ← stream.one (Rust.toStr l) a i vw.to_slice
        f s) ⦃ Q ⦄ := by
  have hp := c.isKey.pairs.1
  have pl : key.pairs.val.length = Γ.row.T := by simpa using congrArg List.length hp
  have := p.2
  step as ⟨a, ha⟩
  step with pair_spec c p x hx as ⟨i, hi⟩
  step with one_spec (label_of l h) a i vw.to_slice as ⟨s, hs⟩
  refine hf s ?_
  have := congrArg (·[p.val]!) hp
  simp only [getElem!_pos (key.pairs.val.map (bytes ·.val)) p.val (by simp [pl]), ofFn_bang, List.getElem_map] at this
  rw [hi, to_slice_val, ha] at hs
  simp only [hx] at hs
  rwa [this] at hs

theorem respond_spec {call b k ct hash o} (hc : CallIs Γ call b k ct hash o) (p : glaze_helped.session.Proved) (y) (hp : Five p.nonce.val.val y) (vw : Digest)
    (lock : Option field.Fe) (hk : ∀ v ∈ lock, Canon v) (out : alloc.vec.Vec U8) (ho : out.length < 2 ^ 40) :
    glaze_helped.session.respond key call p vw lock out ⦃ r out' => match K.part (K.turn b) with
      | none => r = .Err .Refused
      | some part => r = .Ok () ∧ bytes out'.val = bytes out.val ++ putBits (.replicate 1280 23) (List.ofFn fun i : Fin (5 * 256) =>
          ((y + Common.scale (Common.sampleInBall fun i => Fips204.real.H hash i.val) part.1 +
            Seeds.pads (Γ.actives (K.turn b)) (across K.j fun l => vector (K.ofPair "pingo/mask" (bytes vw.val) l) 0) K.j +
            (lock.map fe).elim 0 fun v => vector (lockOf (bytes vw.val) (K.party K.j) v) 0 : Common.Vec 5 Fq) i).val) ⦄ := by
  have big := @usize_big
  unfold glaze_helped.session.respond
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift]
  step with turn_of_spec c call.b as ⟨r, hr⟩
  rw [hc.hb] at hr
  have tn := c.isKey.turns.2 (K.turn b) (c.group.turn_lt b)
  rcases e : K.part (K.turn b) with _ | part <;> rw [e] at hr tn <;> rcases r with t | err <;> simp only [Res, Option.elim] at hr
  · subst hr; simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  rw [show key.turns.val[K.turn b]! = some t by rw [List.getElem!_eq_getElem?_getD, hr]; rfl] at tn
  obtain ⟨t1, t2, t3, -⟩ := tn
  simp only [branch_ok, bind_tc_ok]
  step with c.actives_spec call.b as ⟨v, hv⟩
  rw [hc.hb] at hv
  have vl : v.val.length = Γ.row.active := by simpa using congrArg List.length hv
  step with challenge_spec call.hash.to_slice (by simp) as ⟨ch, _, c1, c2, _⟩
  rw [to_slice_val, hc.hh, List.take_of_length_le (by rw [← hc.hh]; simp)] at c2
  generalize (Common.sampleInBall fun i => Fips204.real.H hash i.val) = cy at c2 ⊢
  simp only [zeroize.Zeroizing.new, five_eq, bind_tc_ok]
  have L0 : glaze_helped.session.respond_loop0 ⟨0#usize, 5#usize⟩ p t ch ⟨alloc.vec.Vec.with_capacity _ 5#usize⟩ ⦃ z =>
      Five z.val.val (y + Common.scale cy part.1) ⦄ := by
    unfold glaze_helped.session.respond_loop0
    refine index_loop _ (fun n (z : zeroize.Zeroizing (alloc.vec.Vec Poly)) => z.val.val.length = n ∧ ∀ m : Fin 5, m.val < n → Red z.val.val[m.val]! ∧
      ∀ k : Fin 256, (((z.val.val[m.val]!).val[k.val]!).val : Fq) = (y + Common.scale cy part.1 : Common.Vec 5 Fq) (finProdFinEquiv (m, k)))
      _ _ _ _ (by simp) ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero _)⟩ ?_ ?_
    · rintro i it it' ⟨z⟩ hi e ⟨h1, h2⟩
      have hi : i.val < 5 := hi
      have := hp.1
      dsimp only at h1 h2
      simp only [glaze_helped.session.respond_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨a, ha⟩
      rw [Nm.bang_eq] at ha
      step with Mldsa.multiply_spec ch a c1 (ha ▸ t2.2 _ hi) as ⟨a1, r1, e1⟩
      step as ⟨v1, hv1⟩
      step as ⟨a2, back, ha2, hb⟩
      have ea : a2 = a1 := by rw [ha2]; simp [hv1, ← h1]
      step as ⟨a3, ha3⟩
      rw [Nm.bang_eq] at ha3
      step with Mldsa.add_assign_spec a2 a3 (ea ▸ r1) (ha3 ▸ hp.2.1.2 _ hi) as ⟨a4, r4, e4⟩
      have ez : (back a4).val = z.val ++ [a4] := by rw [hb]; simp [hv1, ← h1]
      refine ⟨_, rfl, by simp [ez, h1], fun m hm => ?_⟩
      rw [ez]
      rcases Nat.lt_or_ge m.val i.val with lt | ge
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), Nm.bang_eq]; exact h2 m lt
      · obtain rfl : m = ⟨i.val, hi⟩ := Fin.ext (by dsimp only; omega)
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
        simp only [h1, Nat.sub_self, List.getElem_cons_zero]
        refine ⟨r4, fun k => ?_⟩
        have := congrArg (·.get k) e4
        simp only [Mldsa.rq_get] at this
        rw [Pi.add_apply, ← hp.2.2, flat_at, ← t3, ← product_at ch a cy c2 _ ⟨i.val, hi⟩ ha k, ← e1, ← ea, ← ha3, add_comm]
        refine this.trans ?_
        show (Vector.zipWith _ _ _)[k.val] = _
        rw [Vector.getElem_zipWith, Mldsa.rq_get, rq, rq, Vector.getElem_ofFn, Vector.getElem_ofFn]; rfl
    · rintro it it' z e ⟨h1, h2⟩
      simp only [glaze_helped.session.respond_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, five_of h1 fun m => h2 m m.2⟩
  step with L0 as ⟨z1, hz1⟩
  have shift (z : zeroize.Zeroizing (alloc.vec.Vec Poly)) (T) (hz : Five z.val.val T) (s f) (hs : Gives s f 0) (up : Bool) :
      names.shift s up z.val.slice ⦃ _ s4 => Five s4.val (if up then T + vector f 0 else T - vector f 0) ⦄ := by
    refine spec_mono (shift_spec s up _ hs hz.1 hz.2.1) ?_
    rintro ⟨_, s4⟩ ⟨-, g1, g2, g3⟩
    exact ⟨g1, g2, by rw [← hz.2.2]; exact g3⟩
  set mask := fun l => vector (K.ofPair "pingo/mask" (bytes vw.val) l) 0 with hmask
  have L1 : glaze_helped.session.respond_loop1 ⟨0#usize, v.len⟩ key.group key.set key.active key.order key.place key.seeds key.pairs key.links key.turns vw v z1 ⦃ z =>
      Five z.val.val (y + Common.scale cy part.1 + Seeds.pads (Γ.actives (K.turn b)) (across K.j mask) K.j) ⦄ := by
    unfold glaze_helped.session.respond_loop1
    let g (a : ℕ) : Common.Vec 5 Fq := if h : a < Γ.row.active then Refine.Pingo.An.signed K.j mask (K.seat b ⟨a, h⟩) else 0
    refine index_loop _ (fun n (z : zeroize.Zeroizing (alloc.vec.Vec Poly)) =>
      Five z.val.val (y + Common.scale cy part.1 + ∑ a ∈ Finset.range n, g a)) _ _ _ _ (by simp) (by simpa using hz1) ?_ ?_
    · intro i it it' z hi e h
      have hi : i.val < Γ.row.active := by simpa [vl] using hi
      simp only [glaze_helped.session.respond_loop1.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift]
      step as ⟨x, hx⟩
      have vx : x.val = K.seat b ⟨i.val, hi⟩ := by rw [hx]; exact seat_at hv ⟨i.val, hi⟩ (by dsimp only; omega)
      have pl := c.isKey.set.2.2.2
      rw [Finset.sum_range_succ, ← add_assoc]
      simp only [g, dif_pos hi, Refine.Pingo.An.signed]
      split
      · rename_i ne
        have ne : x.val ≠ key.place.val := fun q => by simp [UScalar.eq_of_val_eq q] at ne
        refine pair_stream c _ (by simp) _ x vx vw _ _ fun s hs => ?_
        simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
        step with shift z _ h s _ hs (decide (x > key.place)) as ⟨_, s4, h4⟩
        refine ⟨_, rfl, ?_⟩
        by_cases up : x > key.place
        · rw [if_pos (show K.j < _ from by rw [Fin.lt_def, ← vx, ← pl]; exact up)]
          simp only [up, decide_true, if_true] at h4
          exact h4
        · have : ¬ key.place.val < x.val := up
          rw [if_neg (show ¬ K.j < _ from by rw [Fin.lt_def, ← vx, ← pl]; exact up), if_pos (by rw [Fin.lt_def, ← vx, ← pl]; omega), ← sub_eq_add_neg]
          simp only [up, decide_false, Bool.false_eq_true, if_false] at h4
          exact h4
      · rename_i eq
        have eq : K.seat b ⟨i.val, hi⟩ = K.j := Fin.ext (by rw [← vx, ← pl]; simpa using eq)
        rw [eq, if_neg (lt_irrefl _), if_neg (lt_irrefl _), add_zero]
        exact (spec_ok _).2 ⟨_, rfl, h⟩
    · intro it it' z e h
      simp only [glaze_helped.session.respond_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [pads_eq, sum_actives c]
      rw [show v.len.val = Γ.row.active by simp [vl], Finset.sum_range] at h
      simpa only [g, Fin.is_lt, dif_pos] using h
  step with L1 as ⟨z2, hz2⟩
  generalize y + Common.scale cy part.1 + Seeds.pads (Γ.actives (K.turn b)) (across K.j mask) K.j = T at hz2 ⊢
  have L2 (z : zeroize.Zeroizing (alloc.vec.Vec Poly)) (T) (hz : Five z.val.val T) : glaze_helped.session.respond_loop2 ⟨0#usize, 5#usize⟩ out z ⦃ w =>
      bytes w.val = bytes out.val ++ putBits (.replicate 1280 23) (List.ofFn fun i : Fin (5 * 256) => (T i).val) ⦄ := by
    let g (i : ℕ) : ℕ := ((z.val.val[i / 256]!).val[i % 256]!).val
    have gq (i) (hi : i < 1280) : g i < Fips204.q := hz.2.1.2 _ (by omega) _ (Nat.mod_lt _ (by norm_num))
    have g23 (i) (hi : i < 1280) : g i < 2 ^ 23 := (gq i hi).trans (by decide)
    unfold glaze_helped.session.respond_loop2
    refine index_loop _ (fun n (w : alloc.vec.Vec U8) => bytes w.val = bytes out.val ++ le (736 * n) (packed g (256 * n))) _ _ _ _ (by simp)
      (by simp [le]) ?_ ?_
    · intro i it it' w hi e h
      have hi : i.val < 5 := hi
      have := hz.1
      have wl : w.val.length = out.val.length + 736 * i.val := by simpa using congrArg List.length h
      simp only [glaze_helped.session.respond_loop2.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
      step as ⟨a, ha⟩
      rw [Nm.bang_eq] at ha
      have ga (k) (hk : k < 256) : (a.val[k]!).val = g (256 * i.val + k) := by
        simp only [g]; rw [show (256 * i.val + k) / 256 = i.val by omega, show (256 * i.val + k) % 256 = k by omega, ha]
      step with pack_spec c.words 23#u32 (by simp) a.to_slice w (fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        have hk' : k < 256 := by simpa using hk
        have := g23 (256 * i.val + k) (by omega)
        rw [← ga k hk'] at this
        simpa [Nm.bang_eq] using this) (by simp; scalar_tac) as ⟨w1, h1⟩
      refine ⟨_, rfl, ?_⟩
      rw [h1, h, packed_step g _ fun j hj => g23 j (by omega), List.append_assoc, show a.to_slice.length = 256 by simp,
        putBits_packed (fun k => g (256 * i.val + k)) 256 _ fun k hk => by
          rw [← ga k hk, to_slice_val, getElem!_pos (nats a.val) k (by simpa using hk), getElem!_pos a.val k (by simpa using hk)]; simp [nats]]
    · intro it it' w e h
      simp only [glaze_helped.session.respond_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [h, putBits_packed g 1280 _ fun i hi => by
        rw [ofFn_bang _ (⟨i, hi⟩ : Fin (5 * 256)), ← hz.2.2]; exact ZMod.val_cast_of_lt (gq i hi)]
      rfl
  rcases lock with _ | v
  · simp only [bind_tc_ok, Option.map_none, Option.elim, add_zero]
    step with L2 z2 T hz2 as ⟨w, hw⟩
    exact hw
  · simp only [bind_assoc, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, Option.map_some, Option.elim]
    step with (Ctx.party_spec c) as ⟨pa, hpa⟩
    step with lock_spec c.laws vw pa v (hk v rfl) as ⟨s, hs⟩
    rw [hpa] at hs
    simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    obtain ⟨⟨s5, s4⟩, e4, h4⟩ := spec_imp_exists (shift z2 T hz2 s _ hs true)
    simp only [e4, bind_tc_ok, uncurry_apply_pair]
    step with L2 ⟨⟨s4⟩⟩ _ h4 as ⟨w, hw⟩
    exact hw

end An

end Refine.PingoHelped
