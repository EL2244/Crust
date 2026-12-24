import Refine.Ogive.Proof.Session.Base
import Refine.Ogive.Proof.Desk.Back
import Refine.Mldsa.Proof.Verify
/-! # The sum of the parts, Combine and Verify -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}
open Refine.Mldsa (Poly SignedPoly AllRed vq vi rq ri)
open AllLive.Tie (polys word)
open Rime.Tie (coef In)

omit X in
theorem Parts.get {v l w} (h : Parts v l w) {p i : ℕ} (hp : p < w) (hi : i < 640) :
    p < v.length ∧ i < (v[p]!).val.length ∧ ((v[p]!).val[i]!).val = (l[p]!)[i]! ∧ (l[p]!)[i]! < P := by
  obtain ⟨rfl, h2, h3⟩ := h
  rw [List.length_map] at h2
  have e : (v.map (nats ·.val))[p]! = nats (v[p]!).val := by
    rw [getElem!_pos v p (by omega), getElem!_pos _ p (by simp; omega)]; simp
  obtain ⟨k1, k2⟩ := h3 (nats (v[p]!).val) (by rw [← e, getElem!_pos _ p (by simp; omega)]; exact List.getElem_mem _)
  rw [nats_length] at k1
  refine ⟨by omega, by omega, by rw [e, nats_get _ (by omega)], ?_⟩
  rw [e]; exact k2 _ (by rw [getElem!_pos _ i (by rw [nats_length]; omega)]; exact List.getElem_mem _)
/-- Value p of the sum of the parts a and b of each half, the shift and the offset. -/
def total (l : List (List ℕ)) (b : ℕ) (u : ℕ → ℤ) (p : ℕ) : ℤ :=
  ((((l[if p < 640 then 0 else 1]!)[p % 640]! + (l[if p < 640 then 2 else b]!)[p % 640]!) % P : ℕ) + u p) % P
def long (v : ℤ) : Prop := P / 4 < v ∧ v < P - P / 4
theorem from_signed_spec (a : I32) (h : a.val.natAbs < q) : mldsa.ring.from_signed a ⦃ r => r.val < q ∧ (r.val : Fq) = (a.val : Fq) ⦄ :=
  spec_mono (Mldsa.from_signed_spec a h) fun r hr => ⟨by have := Int.emod_lt_of_pos a.val (show (0 : ℤ) < q by decide); omega,
    by rw [← Int.cast_natCast, hr]; exact ZMod.intCast_mod _ _⟩
theorem finish_loop_spec (parts : Slice (alloc.vec.Vec U32)) {l w b} (hp : Parts parts.val l w) (hb : 2 ≤ b ∧ b < w)
    (sh off : alloc.vec.Vec SignedPoly) (l1 : sh.val.length = 5) (l2 : off.val.length = 5) (i1 : In (-4) 5 sh.val) (i2 : In (-1) 2 off.val)
    (src : Array (Array Usize 2#usize) 2#usize) (hs : src.val.map (nats ·.val) = [[0, 2], [1, b]]) (z : alloc.vec.Vec Poly)
    (hz : z.val.length = 5) (n : Usize) (hn : n.val = 1280) :
    session.Session.finish_loop ⟨0#usize, n⟩ parts sh src off z 0#usize ⦃ z' k => z'.val.length = 5 ∧
      (∀ p < 1280, word z'.val p < q ∧ (word z'.val p : Fq) = modpm (total l b (fun p => coef sh.val p + coef off.val p) p) P) ∧
      k.val = ((List.range 1280).filter fun p => long (total l b (fun p => coef sh.val p + coef off.val p) p)).length ⦄ := by
  have := usize_big
  generalize hT : total l b (fun p => coef sh.val p + coef off.val p) = T
  unfold session.Session.finish_loop
  refine index_loop _ (fun m (u : alloc.vec.Vec Poly × Usize) => u.1.val.length = 5 ∧
    (∀ p < m, word u.1.val p < q ∧ (word u.1.val p : Fq) = modpm (T p) P) ∧ u.2.val = ((List.range m).filter fun p => long (T p)).length)
    _ _ _ _ (by simp) ⟨hz, by simp, rfl⟩ ?_ ?_
  · rintro i it it' ⟨z, k⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi : i.val < 1280 := hn ▸ hi
    unfold session.Session.finish_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨m, hm⟩
    step as ⟨j, hj⟩
    rw [hm] at hj
    refine spec_bind (Pₘ := fun a : Array Usize 2#usize => nats a.val = [if i.val < 640 then 0 else 1, if i.val < 640 then 2 else b]) ?_
      fun pair hpair => ?_
    · step as ⟨a, ha⟩
      have := congrArg (·[j.val]?) hs
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show j.val < src.val.length by simp; omega), Option.map_some, ← ha] at this
      split_ifs with d
      · rw [show j.val = 0 by omega] at this; exact Option.some.inj this
      · rw [show j.val = 1 by omega] at this; exact Option.some.inj this
    have pr (t : Usize) (ht : t.val < 2) : pair.index_usize t ⦃ r => r.val = (nats pair.val)[t.val]! ⦄ :=
      spec_mono (Rime.Tie.array_index pair t (by simpa using ht)) fun r hr => by rw [hr, nats_get _ (by simpa using ht)]
    step as ⟨a, ha⟩
    step as ⟨t, ht⟩
    refine spec_bind (pr 0#usize (by decide)) fun p0 e0 => ?_
    rw [hpair] at e0
    have e0 : p0.val = if i.val < 640 then 0 else 1 := e0
    obtain ⟨g1, g2, g3, g4⟩ := hp.get (p := p0.val) (i := i.val % 640) (by split_ifs at e0 <;> omega) (by omega)
    refine spec_bind (slice_index parts p0 g1) fun v1 hv1 => ?_
    step as ⟨m1, hm1⟩
    step as ⟨r1, hr1⟩
    rw [hm1] at hr1
    refine spec_bind (vec_index v1 r1 (by rw [hv1, hr1]; exact g2)) fun x1 hx1 => spec_bind (pr 1#usize (by decide)) fun p1 e1 => ?_
    rw [hpair] at e1
    have e1 : p1.val = if i.val < 640 then 2 else b := e1
    obtain ⟨f1, f2, f3, f4⟩ := hp.get (p := p1.val) (i := i.val % 640) (by split_ifs at e1 <;> omega) (by omega)
    refine spec_bind (slice_index parts p1 f1) fun v2 hv2 => ?_
    step as ⟨m2, hm2⟩
    step as ⟨r2, hr2⟩
    rw [hm2] at hr2
    refine spec_bind (vec_index v2 r2 (by rw [hv2, hr2]; exact f2)) fun x2 hx2 => ?_
    rw [hv1, hr1] at hx1
    rw [hv2, hr2] at hx2
    rw [← hx1] at g3
    rw [← hx2] at f3
    have pv : params.P.val = 1048573 := p_val
    have P1 : P = 1048573 := rfl
    have P2 : (P : ℤ) = 1048573 := rfl
    refine spec_bind (add_spec x1 x2 _ (by omega) (by omega)) fun sum hsum => ?_
    rw [pv] at hsum
    refine spec_bind (vec_index sh a (by omega)) fun s1 hs1 => spec_bind (Rime.Tie.array_index s1 t (by simp; omega)) fun c1 hc1 => ?_
    refine spec_bind (vec_index off a (by omega)) fun s2 hs2 => spec_bind (Rime.Tie.array_index s2 t (by simp; omega)) fun c2 hc2 => ?_
    have b1 := i1 s1 (by rw [hs1, getElem!_pos sh.val a.val (by omega)]; exact List.getElem_mem _) t.val (by omega)
    have b2 := i2 s2 (by rw [hs2, getElem!_pos off.val a.val (by omega)]; exact List.getElem_mem _) t.val (by omega)
    have d1 : c1.val = coef sh.val i.val := by rw [hc1, hs1, ha, ht]; rfl
    have d2 : c2.val = coef off.val i.val := by rw [hc2, hs2, ha, ht]; rfl
    rw [Rime.Tie.co1, ← hc1] at b1
    rw [Rime.Tie.co1, ← hc2] at b2
    step as ⟨c3, hc3⟩
    have e14 : (core.convert.num.FromI64I32.from c3).val = c3.val := by simp
    refine spec_bind (residue_spec _ (by rw [e14]; omega)) fun res hres => ?_
    rw [e14, P2] at hres
    refine spec_bind (add_spec sum res _ (by omega) (by omega)) fun v3 hv3 => ?_
    rw [pv] at hv3
    have eT : (v3.val : ℤ) = T i.val := by
      rw [← hT, total, ← e0, ← e1, ← g3, ← f3, ← d1, ← d2, P2, P1]
      omega
    have lt3 : v3.val < 1048573 := by omega
    step as ⟨q4, hq4⟩
    refine spec_bind (Pₘ := fun b : Bool => b = decide (long (T i.val))) ?_ fun bb hbb => ?_
    · unfold long
      rw [← eT, P2]
      split
      · step as ⟨u1, hu1⟩
        step as ⟨u2, hu2⟩
        rw [decide_eq_decide]; scalar_tac
      · rw [spec_ok, eq_comm, decide_eq_false_iff_not]; scalar_tac
    have lk : k.val ≤ i.val := by rw [h3]; exact (List.length_filter_le ..).trans (by simp)
    have eb : (core.convert.num.FromUsizeBool.from bb).val = if long (T i.val) then 1 else 0 := by
      rw [hbb]; split_ifs with d <;> simp [d, core.convert.num.FromUsizeBool.from]
    step as ⟨k1, hk1⟩
    · split_ifs at eb <;> omega
    step as ⟨q2, hq2⟩
    refine spec_bind (Pₘ := fun r : I32 => r.val = modpm (T i.val) P) ?_ fun c4 hc4 => ?_
    · have c5 : (UScalar.hcast .I32 v3).val = v3.val := by
        rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
      have c6 : (UScalar.hcast .I32 params.P).val = 1048573 := by unfold params.P; decide
      rw [← eT, modpm, P2]
      split
      · step as ⟨u1, hu1⟩
        rw [if_neg (by scalar_tac)]; scalar_tac
      · rw [spec_ok, if_pos (by scalar_tac)]; scalar_tac
    refine spec_bind (from_signed_spec c4 (by rw [hc4, ← eT, modpm, P2]; unfold q; split_ifs <;> omega)) fun c5 hc5 => ?_
    refine spec_bind (vec_mut z a (by omega)) ?_
    rintro ⟨a2, back⟩ ⟨ha2, hback⟩
    step as ⟨a3, ha3⟩
    refine ⟨_, rfl, by simp [hback, h1], fun p hp => ?_, ?_⟩
    · have w : word (back a3).val p = if p = i.val then c5.val else word z.val p := by
        rw [word, hback, get_set _ _ _ _ (by omega)]
        split_ifs with d d' d'
        · rw [ha3, Array.set_val_eq, get_set _ _ _ _ (by simp; omega), if_pos (by omega)]
        · rw [ha3, Array.set_val_eq, get_set _ _ _ _ (by simp; omega), if_neg (by omega), ha2, word, d]
        · omega
        · rfl
      rw [w]
      split_ifs with d
      · rw [d, ← hc4]; exact hc5
      · exact h2 p (by omega)
    · rw [List.range_succ, List.filter_append, List.length_append, ← h3, hk1, eb]
      split_ifs with d <;> simp [d]
  · rintro it it' ⟨z, k⟩ e h
    unfold session.Session.finish_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
omit X in
theorem total_eq (f : Form) {l : List (List ℕ)} {w : ℕ} {v} (hp : Parts v l w) (hw : w = if f = .three then 3 else 4) (u : ℕ → ℤ)
    (p : ℕ) (h : p < 1280) : (((((addHalves f P (l[·]!)).1 ++ (addHalves f P (l[·]!)).2)[p]! : ℕ) : ℤ) + u p) % P =
      total l (if f = .three then 2 else 3) u p := by
  have len (j : ℕ) (hj : j < w) : (l[j]!).length = 640 :=
    (hp.2.2 _ (by rw [getElem!_pos l j (by rw [hp.2.1]; exact hj)]; exact List.getElem_mem _)).1
  have pl (a b : List ℕ) (ha : a.length = 640) (hb : b.length = 640) : (plus P a b).length = 640 ∧
      ∀ i < 640, (plus P a b)[i]! = (a[i]! + b[i]!) % P := by
    refine ⟨by simp [plus, ha, hb], fun i hi => ?_⟩
    rw [getElem!_pos _ i (by simp [plus, ha, hb, hi]), getElem!_pos a i (by omega), getElem!_pos b i (by omega)]; simp [plus]
  have w3 : 3 ≤ w ∧ (if f = .three then 2 else 3) < w := by split_ifs at hw ⊢ <;> omega
  obtain ⟨a1, a2⟩ := pl _ _ (len 0 (by omega)) (len 2 (by omega))
  obtain ⟨b1, b2⟩ := pl _ _ (len 1 (by omega)) (len _ w3.2)
  unfold total addHalves
  congr 3
  dsimp only
  by_cases c : p < 640
  · rw [if_pos c, if_pos c, Nat.mod_eq_of_lt c, ← a2 p c]
    generalize plus P l[0]! l[2]! = A at a1 ⊢
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem!_eq_getElem?_getD]
  · rw [if_neg c, if_neg c, ← b2 _ (Nat.mod_lt _ (by decide))]
    generalize plus P l[0]! l[2]! = A at a1 ⊢
    generalize plus P l[1]! _ = B
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem!_eq_getElem?_getD, a1,
      show p - 640 = p % 640 by omega]
omit X in
theorem count_eq (f : ℕ → Prop) : (Finset.univ.filter fun p : Fin (5 * 256) => f p.val).card = ((List.range 1280).filter fun p => f p).length := by
  have (n : ℕ) : (Finset.univ.filter fun p : Fin n => f p.val).card = ((List.range n).filter fun p => f p).length := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map]
    simp [Finset.card, Finset.filter, Finset.univ, Fintype.elems, Function.comp_def, List.countP_eq_length_filter]
  exact this _
omit X in
theorem word_at (v : List Poly) {n : ℕ} (l : Fin n) (k : Fin 256) : word v (finProdFinEquiv (l, k)).val = ((v[l.val]!).val[k.val]!).val := by
  have := k.isLt
  rw [word, finProdFinEquiv_apply_val]
  dsimp only
  rw [show (k.val + 256 * l.val) / 256 = l.val by omega, show (k.val + 256 * l.val) % 256 = k.val by omega]
omit X in
theorem vq_eq (v : List Poly) {n : ℕ} (z : Vec n Fq) (h : ∀ p : Fin (n * 256), (word v p.val : Fq) = z p) : vq v n = polys z := by
  refine Vector.ext fun l hl => Vector.ext fun k hk => ?_
  simp only [vq, rq, polys, Vector.getElem_ofFn]
  rw [← h, word_at]
omit X in
theorem vi_eq (v : List Poly) {n : ℕ} (z : Vec n ℤ) (h : ∀ p : Fin (n * 256), (word v p.val : ℤ) = z p) : vi v n = polys z := by
  refine Vector.ext fun l hl => Vector.ext fun k hk => ?_
  simp only [vi, ri, polys, Vector.getElem_ofFn]
  rw [← h, word_at]
omit X in
theorem centred_small {a : ℤ} (h : -1 ≤ a ∧ a < 2) : (a : Fq).valMinAbs = a := by
  obtain rfl | rfl | rfl : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  all_goals decide
omit X in
theorem poly_clone (a : Poly) : core.array.CloneArray.clone core.clone.CloneU32 a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 a fun _ _ => rfl)
  exact e
theorem finish_spec (hX : Computes φ) (h : IsDesk y c) (hs : IsSession c.g.τ x s) (hc : s.called < s.stage.length) (hf : c.free.length ≤ cap)
    (parts : Slice (alloc.vec.Vec U32)) {l} (hp : Parts parts.val l c.g.τ.width) (showings : alloc.vec.Vec (alloc.vec.Vec U8)) :
    session.Session.finish x y parts showings ⦃ n y' => Goes c (.ok (s.finish c l (owned showings.val))) (.Ok n, y') ⦄ := by
  have := usize_big
  unfold session.Session.finish Session.finish
  refine spec_bind (vec_at _ _ (by rw [hs.stage.1.length_eq, hs.called.1]; exact hc)) fun z hz => ?_
  have rz := rel_get hs.stage.1 hz
  rw [hs.called.1] at rz
  have kz : (s.stage[s.called]!).k < s.attempts.length := hs.stage.2.2 _ (by rw [getElem!_pos s.stage s.called hc]; exact List.getElem_mem _)
  generalize s.stage[s.called]! = Z at rz kz ⊢
  simp only [group.Group.form, bind_tc_ok]
  refine spec_bind (sources_spec _) fun src hsrc => spec_bind (offset_spec _ rz.pick.offset) fun off ⟨o1, o2, o3⟩ => ?_
  rw [h.g.terms.form] at hsrc
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (poly_clone _)) fun z0 ⟨_, lz0⟩ => ?_
  step as ⟨m, hm⟩
  step as ⟨n, hn⟩
  refine spec_bind (finish_loop_spec parts hp (b := if c.g.τ.form = .three then 2 else 3) (by unfold Terms.width; split_ifs <;> omega) z.shift off
    rz.shift.1 o1 rz.shift.2.2 o2 src hsrc z0 (by simpa using lz0) n (by omega)) ?_
  rintro ⟨z1, lg⟩ ⟨l1, w1, el⟩
  have ev (p : Fin (5 * 256)) : (((((addHalves c.g.τ.form P (l[·]!)).1 ++ (addHalves c.g.τ.form P (l[·]!)).2)[p.val]! : ℕ) : ℤ) + Z.shift p +
      centred (Rime.shiftOf Z.pick.offset) p) % P =
      total l (if c.g.τ.form = .three then 2 else 3) (fun p => coef z.shift.val p + coef off.val p) p.val := by
    rw [← total_eq _ hp rfl _ _ p.isLt, ← rz.shift.2.1, ← o3, add_assoc]
    have := p.isLt
    congr 3
    exact centred_small (o2 _ (by rw [getElem!_pos off.val _ (by omega)]; exact List.getElem_mem _) _ (Nat.mod_lt _ (by decide)))
  simp only [ev]
  generalize total l (if c.g.τ.form = .three then 2 else 3) (fun p => coef z.shift.val p + coef off.val p) = T at w1 el ⊢
  rw [show (Finset.univ.filter fun p : Fin (5 * 256) => (P : ℤ) / 4 < T p.val ∧ T p.val < P - P / 4).card = lg.val by
    rw [el, ← count_eq]; congr]
  have tail : (do
      let i2 ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
      let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
      let s ← lift (Array.to_slice z.pick.ctilde)
      let s1 := alloc.vec.Vec.deref z1
      let s2 := alloc.vec.Vec.deref z.pick.w1
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
      let (made, s4) ← mldsa.verify.PublicKey.assemble y.g.public s s1 s2 s3
      let (sig1, good) ←
        if made
        then
          do
          let s5 := alloc.vec.Vec.deref y.g.pk
          let s6 := alloc.vec.Vec.deref x.ctx
          let s7 := alloc.vec.Vec.deref x.msg
          let sig2 := deref_mut_back s4
          let s8 := alloc.vec.Vec.deref sig2
          let good1 ← ext.verify_stock s5 s6 s7 s8
          ok (sig2, good1)
        else let sig2 := deref_mut_back s4
             ok (sig2, false)
      let b ← alloc.vec.Vec.is_empty Global showings
      let c1 ←
        if b
        then
          do
          let i3 ← z.k + 1#usize
          let (v, _) ← alloc.vec.Vec.split_off core.core.clone.CloneGlobal x.attempts i3
          coordinator.Coordinator.put_back y v
        else
          do
          let s5 := alloc.vec.Vec.deref x.attempts
          let b1 ← coordinator.Coordinator.keeps y s5
          if b1
          then
            let i3 ← z.k + 1#usize
            let (v, _) ← alloc.vec.Vec.split_off core.core.clone.CloneGlobal x.attempts i3
            coordinator.Coordinator.put_back y v
          else ok y
      if good
      then ok (session.Next.Released (some sig1) showings, c1)
      else ok (session.Next.Released none showings, c1)) ⦃ n y' => Goes c (.ok
        ({ c with free := s.freed c Z.k (owned showings.val) ++ c.free }, .released ((Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used c.g.pk
          Z.pick.ctilde (polys (modq fun p : Fin (5 * 256) => modpm (T p.val) P)) (polys fun p => ((Z.pick.w1 p).val : ℤ))).filter fun σ =>
            Fips204.verify Fips204.ml65 Fips204.real Mldsa.used c.g.pk s.msg σ s.ctx = some (some true)) (owned showings.val))) (.Ok n, y') ⦄ := by
    step as ⟨i2, hi2⟩
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun sig ⟨_, ls⟩ => ?_
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    refine spec_bind (Mldsa.assemble_total y.g.public _ _ _ _ h.g.key.2) ?_
    rintro ⟨made, out⟩ ⟨a1, -, a3⟩
    have red : AllRed z1.val 5 := ⟨l1.ge, fun i hi j hj => by
      have := (w1 (j + 256 * i) (by omega)).1
      rwa [word, show (j + 256 * i) / 256 = i by omega, show (j + 256 * i) % 256 = j by omega] at this⟩
    have lc : (bytes z.pick.ctilde.val).length = 48 := by simp
    have hset := h.g.key.1
    have e1 : vq z1.val 5 = polys (modq fun p : Fin (5 * 256) => modpm (T p.val) P) := vq_eq _ _ fun p => (w1 p.val p.isLt).2
    have e2 : vi z.pick.w1.val 6 = polys fun p => ((Z.pick.w1 p).val : ℤ) := vi_eq _ _ fun p => by rw [rz.pick.w1.2.2]
    generalize y.g.public.set = set at a1 a3 hset
    subst hset
    simp only [deref_val, vec_mk_val] at a1 a3
    change made = true ↔ 48 ≤ z.pick.ctilde.to_slice.val.length ∧ sig.val.length = (Mldsa.par .MlDsa65).sigLen ∧ AllRed z1.val 5 ∧
      6 ≤ z.pick.w1.val.length ∧ (Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used c.g.pk ((bytes z.pick.ctilde.to_slice.val).take 48)
        (vq z1.val 5) (vi z.pick.w1.val 6)).isSome at a1
    change made = true → Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used c.g.pk ((bytes z.pick.ctilde.to_slice.val).take 48)
        (vq z1.val 5) (vi z.pick.w1.val 6) = some (bytes out.val) at a3
    rw [Array.val_to_slice, List.take_of_length_le lc.le, rz.pick.ctilde, e1, e2] at a1 a3
    generalize Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used c.g.pk Z.pick.ctilde _ _ = σ at a1 a3 ⊢
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 × Bool => (if r.2 then some (bytes r.1.val) else none) = σ.filter fun σ =>
      Fips204.verify Fips204.ml65 Fips204.real Mldsa.used c.g.pk s.msg σ s.ctx = some (some true)) ?_ ?_
    · cases made
      · have : σ = none := by
          cases σ with
          | none => rfl
          | some _ => exact absurd (a1.2 ⟨by simp, ls.trans hi2, red, rz.pick.w1.1.ge, rfl⟩) nofun
        exact (spec_ok _).2 (by rw [this]; rfl)
      · refine spec_bind (verify_stock_spec hX _ _ _ _) fun good hg => (spec_ok _).2 ?_
        simp only [deref_val, vec_mk_val] at hg
        rw [h.g.names.2.2.2.1, hs.text.1, hs.text.2.1] at hg
        rw [a3 rfl, Option.filter_some]
        simp only [← hg, decide_eq_true_eq, vec_mk_val]
    rintro ⟨sig1, good⟩ hg
    have := hs.attempts.2
    have ek := rz.k
    have back : (do
        let i3 ← z.k + 1#usize
        let (v, _) ← alloc.vec.Vec.split_off core.core.clone.CloneGlobal x.attempts i3
        coordinator.Coordinator.put_back y v) ⦃ y' => IsDesk y' { c with free := (s.attempts.drop (Z.k + 1)).filter c.Keeps ++ c.free } ⦄ := by
      step as ⟨i3, hi3⟩
      refine spec_bind (split_off_spec _ _ i3 (by rw [hs.attempts.1.length_eq]; omega)) ?_
      rintro ⟨later, _⟩ ⟨hl, -⟩
      exact Desk.put_back_spec h later (by rw [show later.val = _ from hl, hi3, ek]; exact List.forall₂_drop _ hs.attempts.1)
        (by rw [List.length_drop]; unfold cap at hf; omega)
    step as ⟨b, hb⟩
    have eb : b = true ↔ owned showings.val = [] := by
      rw [hb, List.isEmpty_iff, ← List.length_eq_zero_iff, ← List.length_eq_zero_iff, owned_length]
    refine spec_bind (Pₘ := fun y' => IsDesk y' { c with free := s.freed c Z.k (owned showings.val) ++ c.free }) ?_ fun y' d => ?_
    · unfold Session.freed
      split
      · rename_i e
        rw [if_pos (.inl (eb.1 e))]
        exact back
      · rename_i e
        refine spec_bind (Desk.keeps_spec h _ (l := s.attempts) (by rw [deref_val]; exact hs.attempts.1)) fun b1 hb1 => ?_
        split
        · rename_i k
          rw [if_pos (.inr (hb1.1 k))]
          exact back
        · rename_i k
          rw [if_neg fun t => t.elim (fun t => e (eb.2 t)) fun t => k (hb1.2 t)]
          exact (spec_ok _).2 h
    cases good
    · exact (spec_ok _).2 ⟨⟨hg, rfl⟩, d⟩
    · exact (spec_ok _).2 ⟨⟨hg, rfl⟩, d⟩
  show (if lg ≥ 160#usize then _ else _) ⦃ _ ⦄
  split
  · rename_i c1
    step as ⟨b, hb⟩
    split
    · rename_i c2
      rw [if_neg fun k => k.2 (by rw [show showings.val = [] from List.isEmpty_iff.1 (hb ▸ c2)]; rfl)]
      exact tail
    · rename_i c2
      rw [if_pos ⟨by scalar_tac, fun k => c2 (by rw [hb, List.isEmpty_iff, ← List.length_eq_zero_iff, ← owned_length, k]; rfl)⟩]
      exact spec_bind (id_spec hs) fun a ha => (spec_ok _).2 ⟨ha, h⟩
  · rename_i c1
    rw [if_neg fun k => c1 (by scalar_tac)]
    exact tail
end Refine.Ogive.Sess
