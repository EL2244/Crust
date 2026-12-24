import Refine.PingoHelped.Proof.Ahead.DeskBase
import Refine.PingoHelped.Proof.Ahead.PowersRelay
import Refine.PingoHelped.Proof.Desk.Combine
/-! # Helpers ahead: Combine -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open glaze_helped.ahead.coordinator (Coordinator Committed Session)
open Common (q sampleInBall)
open _root_.JointTest (offsetVec)
open Refine.Mldsa (Poly Red rq used)
open Refine.Glaze.Ans (get_set)
open Fips204 (real ml65)
open Refine.Pingo.St Refine.Pingo.An
variable {Γ : Family} {H : Holder Γ} {B : fold.Basis → Prop} {co : Coordinator} {D : Desk H.τ}

/-- The reading of one reply to Answer. -/
def replyOf (τ : Tower) (n : ℕ) : P ((List F × List τ.E) × Common.Vec 5 Fq) := do
  let keys ← pair τ n n
  let v ← orElse .Malformed (getBits (.replicate 1280 23) (← take 3680))
  need (∀ x ∈ v, x < Common.q) .Malformed
  pure (keys, fun i : Fin (5 * 256) => (v[i.val]! : Fq))
theorem add_answer_spec (hw : Words64) (τ : Tower) (x : Slice U8) (a : Slice field.Fe) (b : Slice binary.Big) {A C n} (ha : Holds a.val A) (hb : HoldsL τ b.val C)
    (l1 : A.length = n) (l2 : C.length = n) (hn : n ≤ 17) (z : Slice Poly) {Z} (hz : Five z.val Z) : coordinator.add_answer x a b z ⦃ r a' b' z' =>
      Res (fun _ v => v.1.1.length = n ∧ v.1.2.length = n ∧ Holds a'.val (List.zipWith (· + ·) A v.1.1) ∧ HoldsL τ b'.val (List.zipWith (· + ·) C v.1.2) ∧
        Five z'.val (Z + v.2)) r (front (bytes x.val) (replyOf τ n)) ⦄ := by
  unfold coordinator.add_answer front replyOf
  step with reader_new_spec as ⟨r, _, l0⟩
  refine spec_bind (add_spec hw τ l0 a b ha hb (by omega) (by omega)) ?_
  rintro ⟨r1, r2, a', b'⟩ ⟨w, e, h⟩
  rw [l1, l2] at e h
  rw [run_bind, e]
  rcases r1 with _ | er <;> rcases w with e' | ⟨ks, t⟩ <;> try exact h.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; exact h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have resp : names.RESPONSE ⦃ i => i.val = 3680 ⦄ := by unfold names.RESPONSE; step*
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_take, run_orElse, run_need, run_pure, Option.bind_eq_bind, Option.bind_some]
  step with resp as ⟨i, hi⟩
  refine spec_bind (take_spec h1 i) ?_
  rintro ⟨r3, r4⟩ ⟨-, g⟩
  rw [hi] at g
  by_cases d : 3680 ≤ t.length <;> simp only [d, if_true, if_false] at g ⊢
  swap
  · obtain rfl : r3 = .Err .Malformed := g.1
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  rcases r3 with u | _ <;> try exact g.1.elim
  have eu : bytes u.val = t.take 3680 := g.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨i1, e1⟩
  refine spec_bind (unpack_spec hw 23#u32 (by simp) u i1 (by omega)) fun r5 g5 => ?_
  rw [e1, eu, show (23#u32).val = 23 from rfl] at g5
  rcases e : getBits (.replicate 1280 23) (t.take 3680) with _ | v <;> rw [e] at g5 <;> rcases r5 with y | e5 <;> try exact g5.elim
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact g5
  obtain rfl : nats y.val = v := g5
  have lu : y.val.length = 1280 := by have := (getBits_some e).2.1; rwa [List.length_replicate, nats, List.length_map] at this
  simp only [branch_ok, bind_tc_ok, Option.elim, Option.bind_some]
  refine spec_bind (show glaze_helped.coordinator.add_response y.deref z ⦃ _ ⦄ from response_spec y.deref (by rw [deref_val, lu]) z Z hz) ?_
  rintro ⟨r6, z1⟩ h6
  rw [deref_val] at h6
  split_ifs at h6 ⊢
  · obtain ⟨rfl, h7⟩ := h6
    exact (spec_ok _).2 ⟨h2, h3, h4, h5, h7⟩
  · subst h6
    exact (spec_ok _).2 rfl
theorem add_answers_spec (hw : Words64) (τ : Tower) (x : Slice (alloc.vec.Vec U8)) (a : Slice field.Fe) (b : Slice binary.Big) {n} (A : ℕ → F) (C : ℕ → τ.E)
    (ha : Holds a.val ((range n).map A)) (hb : HoldsL τ b.val ((range n).map C)) (hn : n ≤ 17) (z : Slice Poly) (hz : Five z.val 0) :
    coordinator.add_answers x a b z ⦃ r a' b' z' => Res (fun _ l => Holds a'.val ((range n).map fun i => A i + (l.map (·.1.1[i]!)).sum) ∧
      HoldsL τ b'.val ((range n).map fun i => C i + (l.map (·.1.2.getD i 0)).sum) ∧ Five z'.val (l.map (·.2)).sum) r ((owned x.val).mapM (front · (replyOf τ n))) ⦄ := by
  unfold coordinator.add_answers coordinator.add_answers_loop
  refine span_loop stepsSize _ (fun j (u : Slice field.Fe × Slice binary.Big × Slice Poly) => ∃ l, ((owned x.val).take j).mapM (front · (replyOf τ n)) = .ok l ∧
    Holds u.1.val ((range n).map fun i => A i + (l.map (·.1.1[i]!)).sum) ∧ HoldsL τ u.2.1.val ((range n).map fun i => C i + (l.map (·.1.2.getD i 0)).sum) ∧
    Five u.2.2.val (l.map (·.2)).sum) _ _ _ _ ⟨[], rfl, by simpa using ha, by simpa using hb, hz⟩ ?_ ?_
  · rintro j it it' ⟨a, b, z⟩ - hj e ⟨l, h1, h2, h3, h4⟩
    have hj : j.val < (owned x.val).length := by simpa using hj
    simp only [coordinator.add_answers_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    refine spec_bind (add_answer_spec hw τ v.deref a b h2 h3 (by simp) (by simp) hn z h4) ?_
    rintro ⟨r, a', b', z'⟩ hr
    rw [show bytes v.deref.val = (owned x.val)[j.val] by simp [owned, hv]] at hr
    rcases r with _ | er <;> rcases ey : front (owned x.val)[j.val] (replyOf τ n) with ez | w <;> rw [ey] at hr <;> try exact hr.elim
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hr
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, spec_ok]
      refine .inl ⟨_, rfl, _, mapM_snoc hj h1 ey, (congrArg _ (List.ext_getElem (by simp [g1]) fun i i1 i2 => ?_)).mp g3,
        g4.trans (List.ext_getElem (by simp [g2]) fun i i1 i2 => ?_), by simpa using g5⟩
      · have : i < w.1.1.length := by simp at i1; omega
        simp [this, add_assoc]
      · have : i < w.1.2.length := by simp at i1; omega
        simp [this, add_assoc]
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact .inr ⟨_, rfl, by rw [mapM_stop hj h1 ey]; exact hr⟩
  · rintro it it' ⟨a, b, z⟩ e ⟨l, h1, h2⟩
    simp only [coordinator.add_answers_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at h1
    exact ⟨_, rfl, by rw [h1]; exact h2⟩
theorem unlock_spec (hw : Words64) (τ : Tower) (n : Usize) (set : alloc.vec.Vec Usize) (ls : n.val ≤ set.val.length) (vw : Digest) (a : alloc.vec.Vec field.Fe)
    (b : alloc.vec.Vec binary.Big) (A : ℕ → F) (C : ℕ → τ.E) (ha : Holds a.val ((range n.val).map A)) (hb : HoldsL τ b.val ((range n.val).map C))
    (z : alloc.vec.Vec Poly) {Z} (hz : Five z.val Z) : Coordinator.answered_loop0 ⟨0#usize, n⟩ set vw a b z ⦃ r => Five r.val
      (Z - ∑ i ∈ Finset.range n.val, vector (lockOf τ (bytes vw.val) ((nats set.val).take n.val)[i]! (A i) (C i)) 0) ⦄ := by
  have la : a.val.length = n.val := by simpa using ha.length
  have lb : b.val.length = n.val := by simpa using congrArg List.length hb
  unfold Coordinator.answered_loop0
  refine index_loop _ (fun m (r : alloc.vec.Vec Poly) => Five r.val
    (Z - ∑ i ∈ Finset.range m, vector (lockOf τ (bytes vw.val) ((nats set.val).take n.val)[i]! (A i) (C i)) 0)) _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro m it it' r hm e h
    simp only [Coordinator.answered_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    step as ⟨i, hi⟩
    step as ⟨f, hf⟩
    step as ⟨y, hy⟩
    have e1 : Is f (A m.val) := by simpa [hf, hm] using ha.get m.val (by omega)
    have e2 : bigVal τ y = C m.val := by
      have := congrArg (·[m.val]?) hb; simpa [hy, hm, List.getElem?_eq_getElem (show m.val < b.val.length by omega)] using this
    have e3 : ((nats set.val).take n.val)[m.val]! = i.val := by
      rw [getElem!_pos _ _ (by simp; omega)]; simp [nats, hi]
    step with lock_spec hw τ vw i e1 y as ⟨s, hs⟩
    step with Pingo.shift_spec s false _ hs h.1 h.2.1 as ⟨_, u, _, u1, u2, u3⟩
    refine ⟨_, rfl, u1, u2, ?_⟩
    rw [Finset.sum_range_succ, ← sub_sub, ← h.2.2, e3, ← e2]
    exact u3
  · intro it it' r e h
    simp only [Coordinator.answered_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem last_spec (g : glaze_helped.key.Group) (z : alloc.vec.Vec Poly) (U Z) (hu : 5 ≤ g.fraction.val.length ∧ Mldsa.AllRed g.fraction.val 5 ∧ flat g.fraction.val = U) (hz : Five z.val Z) (c : Poly) (y : Fin 256 → ℤ) (hc : Red c)
    (ec : ∀ k : Fin 256, ((c.val[k.val]!).val : Fq) = y k) (s : alloc.vec.Vec (Std.Array I64 256#usize)) (O : Common.Vec 5 ℤ) (hO : ∀ i, |O i| ≤ 1)
    (hs : s.val.length = 5 ∧ ∀ (l : Fin 5) (i : Fin 256), ((s.val[l.val]!).val[i.val]!).val = O (finProdFinEquiv (l, i))) :
    Coordinator.answered_loop1 ⟨0#usize, 5#usize⟩ g z c s ⦃ g' r => g' = g ∧ r.val.length = 5 ∧ ∀ (l : Fin 5) (i : Fin 256),
      ((r.val[l.val]!).val[i.val]!).val = Common.modpm ((Common.modq O + Z - Common.scale y U : Common.Vec 5 Fq) (finProdFinEquiv (l, i))).val q ⦄ := by
  generalize hT : (Common.modq O + Z - Common.scale y U : Common.Vec 5 Fq) = T
  unfold Coordinator.answered_loop1
  refine index_loop _ (fun n (w : alloc.vec.Vec Poly × alloc.vec.Vec (Std.Array I64 256#usize)) => w.1.val.length = 5 ∧ (∀ l, n ≤ l → w.1.val[l]! = z.val[l]!) ∧
    w.2.val.length = 5 ∧ ∀ (l : Fin 5) (i : Fin 256), ((w.2.val[l.val]!).val[i.val]!).val =
      if l.val < n then Common.modpm (T (finProdFinEquiv (l, i))).val q else O (finProdFinEquiv (l, i))) _ _ _ _ (by simp) ⟨hz.1, fun _ _ => rfl, hs.1, by simpa using hs.2⟩ ?_ ?_
  · rintro l it it' ⟨w, t⟩ hl e ⟨a1, a2, a3, a4⟩
    have hl : l.val < 5 := hl
    dsimp only at a1 a2 a3 a4
    simp only [Coordinator.answered_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, back, ea, eb⟩
    rw [← getElem!_pos, a2 _ le_rfl] at ea
    have := hu.1
    step as ⟨f, ef⟩
    rw [← getElem!_pos] at ef
    step with Mldsa.multiply_spec c f hc (ef ▸ hu.2.1.2 _ hl) as ⟨p, p1, p2⟩
    step with Mldsa.sub_assign_spec a p (ea ▸ hz.2.1.2 _ hl) p1 as ⟨a', r1, r2⟩
    have ew : (back a').val[l.val]! = a' := by rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), if_pos rfl]
    have val (i : Fin 256) : ((a'.val[i.val]!).val : Fq) = (Z - Common.scale y U : Common.Vec 5 Fq) (finProdFinEquiv (⟨l.val, hl⟩, i)) := by
      have := congrArg (·.get i) r2
      simp only [Mldsa.rq_get] at this
      rw [Pi.sub_apply, ← hz.2.2, flat_at, ← hu.2.2, ← product_at c f y ec _ ⟨l.val, hl⟩ ef i, ← p2, ← ea]
      refine this.trans ?_
      show (Vector.zipWith _ _ _)[i.val] = _
      rw [Vector.getElem_zipWith, Mldsa.rq_get, rq, rq, Vector.getElem_ofFn, Vector.getElem_ofFn]; rfl
    have inner : Coordinator.answered_loop1_loop0 ⟨0#usize, 256#usize⟩ (back a') t l ⦃ v => v.val.length = 5 ∧ ∀ (m : Fin 5) (i : Fin 256),
        ((v.val[m.val]!).val[i.val]!).val = if m.val < l.val + 1 then Common.modpm (T (finProdFinEquiv (m, i))).val q else O (finProdFinEquiv (m, i)) ⦄ := by
      unfold Coordinator.answered_loop1_loop0
      refine index_loop _ (fun n (v : alloc.vec.Vec (Std.Array I64 256#usize)) => v.val.length = 5 ∧ ∀ (m : Fin 5) (i : Fin 256), ((v.val[m.val]!).val[i.val]!).val =
        if m.val < l.val ∨ m.val = l.val ∧ i.val < n then Common.modpm (T (finProdFinEquiv (m, i))).val q else O (finProdFinEquiv (m, i))) _ _ _ _ (by simp)
        ⟨a3, by simpa using a4⟩ ?_ ?_
      · rintro i it it' v hi e ⟨b1, b2⟩
        have hi : i.val < 256 := hi
        have g := b2 ⟨l.val, hl⟩ ⟨i.val, hi⟩
        rw [if_neg (by simp)] at g
        have g2 := val ⟨i.val, hi⟩
        have g3 := r1 i.val hi
        have g4 := abs_le.1 (hO (finProdFinEquiv (⟨l.val, hl⟩, ⟨i.val, hi⟩)))
        have g5 : T (finProdFinEquiv (⟨l.val, hl⟩, ⟨i.val, hi⟩)) = (O (finProdFinEquiv (⟨l.val, hl⟩, ⟨i.val, hi⟩)) : ℤ) + ((a'.val[i.val]!).val : Fq) := by
          rw [← hT, g2, add_sub_assoc]; rfl
        obtain ⟨bk, x1, y1⟩ := poke_vec v l (by omega)
        simp only [Coordinator.answered_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, rdv v l (by omega),
          rdv (back a') l (by simp [eb]; omega), ew, lift]
        rw [rd (N := 256#usize) _ i hi, bind_tc_ok, rd (N := 256#usize) _ i hi, bind_tc_ok]
        dsimp only at g
        generalize (v.val[l.val]!).val[i.val]! = s0 at g
        generalize a'.val[i.val]! = z0 at g3 g5
        have c0 := Glaze.Steer.hcast32 z0
        generalize UScalar.hcast .I64 z0 = z1 at c0
        have q0 : q = 8380417 := rfl
        step as ⟨s1, e1⟩
        step with Glaze.Steer.rem_euclid_spec s1 params.Q (by simp [params.Q]) as ⟨s2, e2⟩
        rw [show params.Q.val = 8380417 by simp [params.Q]] at e2
        have c2 : ((IScalar.hcast .U32 s2).val : ℤ) = s2.val := by rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
        generalize IScalar.hcast .U32 s2 = s3 at c2
        step with Mldsa.centre_spec s3 (by omega) as ⟨s4, e4⟩
        rw [x1, bind_tc_ok, uncurry_apply_pair, upd (N := 256#usize) _ i _ hi, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, by rw [y1, poked_length, b1], fun m k => ?_⟩
        rw [y1, poked_get (N := 256#usize) _ _ (by omega) hi]
        by_cases c : m.val = l.val ∧ k.val = i.val
        · obtain rfl : m = ⟨l.val, hl⟩ := Fin.ext c.1
          obtain rfl : k = ⟨i.val, hi⟩ := Fin.ext c.2
          rw [if_pos c, if_pos (.inr ⟨rfl, Nat.lt_succ_self _⟩), show (IScalar.cast .I64 s4).val = s4.val by scalar_tac, e4, g5, ← g, ← Int.cast_natCast (R := Fq) z0.val, ← Int.cast_add, Glaze.Play.cast_val, c2, e2, e1, c0]
          rfl
        · rw [if_neg c, b2]; congr 1; exact propext (by omega)
      · rintro it it' v e ⟨b1, b2⟩
        simp only [Coordinator.answered_loop1_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, b1, fun m k => ?_⟩
        rw [b2]; congr 1; have : k.val < (256#usize).val := k.2; exact propext (by omega)
    refine spec_bind inner fun v hv => (spec_ok _).2 ⟨_, rfl, by simp [eb, a1], fun k hk => ?_, hv⟩
    rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), if_neg (by omega)]; exact a2 k (by omega)
  · rintro it it' ⟨w, t⟩ e ⟨-, -, a3, a4⟩
    simp only [Coordinator.answered_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, a3, fun l i => (a4 l i).trans (if_pos l.2)⟩

theorem keys_cut {l v} (h : Holds l v) (a n : ℕ) (hn : a + n ≤ v.length) (u) (e : u = (l.drop a).take n) : Holds u ((range n).map fun i => v[a + i]!) := by
  subst e
  refine ⟨fun w m => h.1 w (List.mem_of_mem_drop (List.mem_of_mem_take m)), ?_⟩
  rw [List.map_take, List.map_drop, h.2]
  refine List.ext_getElem (by simp; omega) fun i a1 a2 => ?_
  have : i < n := by simpa using a2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [getElem!_pos v _ (by omega)]
theorem twins_cut {τ l v} (h : HoldsL τ l v) (a n : ℕ) (hn : a + n ≤ v.length) (u) (e : u = (l.drop a).take n) : HoldsL τ u ((range n).map fun i => v.getD (a + i) 0) := by
  subst e
  rw [HoldsL, List.map_take, List.map_drop, h]
  refine List.ext_getElem (by simp; omega) fun i a1 a2 => ?_
  have : i < n := by simpa using a2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by omega)]


end Refine.PingoHelped.Ahead
