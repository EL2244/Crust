import Refine.Pingo.Proof.Store.Shares
import Refine.Pingo.Proof.Store.Seeds
/-! # The turns and the key -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read Took AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Coin (Row)
open Finset
namespace Sto
/-- t holds the part x, with the shape of its rest. -/
def IsTurn (ρ : Row) (t : key.Turn) (x : Part) : Prop := t.share.length = 5 ∧ AllRed t.share.val 5 ∧ flat t.share.val = x.share ∧
  IntsAre t.shape.kappa.val (Relation.whole x.kappa) ∧ (∀ i, |x.kappa i| ≤ 2 ^ 18) ∧ IsShape t.shape ρ (shapeOf ρ (Scores.scaledRest (scaleOf ρ) x) x.kappa)

theorem turn_spec (hw : Words64) {ρ} (k : Keyed ρ) (g : key.Group) (h : OnRow g.d ρ) (hg : ramp.Ramp.new g.d.row = ok (some g.ramp)) (A) (hA : #A = ρ.active) (hi : k.i ∈ A)
    (o : Both) (ho : Shared k A o) : key.Turn.new g o.val.1.deref o.val.2.deref ⦃ r => if k.Passes A then ∃ t, r = .Ok t ∧ IsTurn ρ t (k.part A) else r = .Err .Own ⦄ := by
  obtain ⟨⟨l1, h1⟩, l2, h2, h3⟩ := ho
  obtain ⟨p1, p2, p3⟩ := part_eq k h.2 A hA hi
  have sz := Rp.sizes_of ρ h.2
  unfold key.Turn.new
  simp only [Dr.L_eq, Dr.K_eq, Dr.eleven, bind_tc_ok, lift]
  rw [if_neg (by simp [deref_val, l1, UScalar.eq_equiv]), if_neg (by simp [deref_val, l2, UScalar.eq_equiv])]
  step with scale_spec h hg as ⟨D, eD⟩
  have vD : ((IScalar.hcast .U32 D).val : ℤ) = scaleOf ρ := by
    rw [IScalar.hcast_val_eq, eD]; unfold scaleOf; simp only [UScalarTy.numBits]; omega
  step with inverse_spec (IScalar.hcast .U32 D) (by unfold scaleOf at vD; unfold Common.q; omega) (by unfold scaleOf at vD; omega) as ⟨w, w1, w2⟩
  rw [show ((IScalar.hcast .U32 D).val : Fq) = (scaleOf ρ : ℤ) by rw [← vD, Int.cast_natCast]] at w2
  step with (shapes hw g.d ρ h D _ eD).1 o.val.2.deref (by simpa [deref_val] using l2) (by simpa only [deref_val] using h2) as ⟨r, hr⟩
  unfold Keyed.Passes
  generalize hc : checked ρ (k.draw.rest k.i A) = c at hr
  rcases r with s | e <;> rcases c with e' | κ
  · exact hr.elim
  rotate_left
  · simp only [core.result.Result.map_err, key.Turn.new.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckAbort.call_once, bind_tc_ok, branch_err, residual_err]
    exact (spec_ok _).2 (by simp [Except.isOk, Except.toBool])
  · exact hr.elim
  have eκ : κ = (k.part A).kappa ∧ ∀ i, |κ i| ≤ 2 ^ 18 := by
    unfold checked at hc
    dsimp only at hc
    split_ifs at hc with a b
    cases hc
    exact ⟨p3.symm, fun i => not_lt.1 fun q => a (.inr ⟨i, q⟩)⟩
  simp only [core.result.Result.map_err, bind_tc_ok, branch_ok]
  step with grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 5#usize as ⟨v, lv, _⟩
  let P (j i : ℕ) (y : U32) : Prop := y.val < Common.q ∧ (y.val : Fq) = (scaleOf ρ : Fq)⁻¹ * ((cell o.val.1.val j i).val : ℤ)
  have loop : key.Turn.new_loop0 ⟨0#usize, 5#usize⟩ o.val.1.deref w v ⦃ v => v.val.length = 5 ∧ ∀ j < 5, ∀ i < 256, P j i (cell v.val j i) ⦄ := by
    unfold key.Turn.new_loop0
    refine index_loop _ (fun n (v : alloc.vec.Vec Mldsa.Poly) => v.val.length = 5 ∧ ∀ j < n, ∀ i < 256, P j i (cell v.val j i)) _ _ _ _ (by simp) ⟨lv, nofun⟩ ?_ ?_
    · rintro j it it' v hj e ⟨q1, q2⟩
      have hj' : j.val < 5 := hj
      simp only [key.Turn.new_loop0.body, e, bind_tc_ok]
      unfold key.Turn.new_loop0_loop0
      refine spec_bind (index_loop _ (fun n (v : alloc.vec.Vec Mldsa.Poly) => v.val.length = 5 ∧ ∀ l, ∀ i < 256, l < j.val ∨ l = j.val ∧ i < n → P l i (cell v.val l i))
        (fun v => v.val.length = 5 ∧ ∀ l < j.val + 1, ∀ i < 256, P l i (cell v.val l i)) _ _ _ (by simp) ⟨q1, fun l i hi c => q2 l (by simpa using c) i hi⟩ ?_ ?_)
        fun r h => (spec_ok _).2 ⟨_, rfl, h⟩
      · rintro i it it' v hi e ⟨q1, q2⟩
        have hi' : i.val < 256 := hi
        simp only [key.Turn.new_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
        step with sget o.val.1.deref j (by rw [deref_val]; omega) as ⟨a, ea⟩
        step with aget a i hi as ⟨x, ex⟩
        have vx : x = cell o.val.1.val j.val i.val := by rw [ex, ea, deref_val]; rfl
        step with Mldsa.reduce_signed_spec x (by have := h3 j.val (by omega) i.val hi'; rw [← vx, abs_lt] at this; omega) as ⟨y, y2⟩
        have y1 : y.val < Common.q := by unfold Common.q at *; omega
        step with Mldsa.mul_spec y w y1 w1 as ⟨u, u1, u2⟩
        step with umut v j (by omega) as ⟨b, back, eb, eback⟩
        step as ⟨b', eb'⟩
        refine ⟨_, rfl, by simpa [eback] using q1, fun l t ht c => ?_⟩
        rw [eback, eb', eb, cell_set _ _ _ (by omega) hi']
        split
        · next q =>
          obtain ⟨rfl, rfl⟩ := q
          refine ⟨u1, ?_⟩
          rw [u2, w2, ← vx, mul_comm, ← Int.cast_natCast y.val, y2]
          congr 1; exact ZMod.intCast_mod _ _
        · exact q2 l t ht (by omega)
      · rintro it it' v e ⟨q1, q2⟩
        simp only [key.Turn.new_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, q1, fun l hl i hi => q2 l i hi (by have : i < (256#usize).val := hi; omega)⟩
    · rintro it it' v e q
      simp only [key.Turn.new_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
  step with loop as ⟨v', q1, q2⟩
  rw [if_pos (by rfl)]
  refine ⟨_, rfl, q1, ⟨q1.ge, fun j hj i hi => (q2 j hj i hi).1⟩, funext fun c => ?_, eκ.1 ▸ hr.1, eκ.1 ▸ eκ.2, by rw [p2, ← eκ.1]; exact hr.2⟩
  have := c.2
  refine (q2 (c.val / 256) (by omega) (c.val % 256) (by omega)).2.trans ?_
  rw [p1, held_pair ⟨l1, h1⟩ (by omega) (by omega), co_fin _ ⟨_, by omega⟩ ⟨_, by omega⟩, Pieces.coeff, dif_pos (by show _ / 256 < 5; omega)]
  simp only [Nat.div_add_mod]; rfl

end Sto
open Sto
theorem stores : Stores := by
  intro hw Γ s x k set hπ st
  have h := st.1.row.1
  refine ⟨fun no => ?_, fun S j hs hj => ?_⟩
  · obtain ⟨r, e, hr⟩ := spec_imp_exists (place_spec set s h)
    rcases r with p | r
    · obtain ⟨⟨S, hS⟩, lp, q⟩ := hr
      obtain ⟨l, a⟩ := at_set set (S := S.toEmbedding) hS
      exact absurd ⟨S, ⟨p.val, l ▸ lp⟩, hS, Fin.ext ((a ⟨p.val, l ▸ lp⟩).symm.trans (by rw [q]; exact st.2.2.2.2.1))⟩ no
    · simp only [key.Store.key, e, hr.1, branch_err, residual_err, bind_tc_ok]
  intro A
  obtain ⟨l, a⟩ := at_set set (S := S.toEmbedding) hs
  have pi := st.2.2.2.2.1
  obtain ⟨r, e, hr⟩ := spec_imp_exists (place_spec set s h)
  rcases r with me | r
  swap; · exact absurd ⟨⟨S, hs⟩, j.val, by rw [l]; exact j.2, UScalar.eq_of_val_eq ((a j).trans (by rw [pi, ← hj]; rfl))⟩ hr.2
  have hm : me.val = j := congrArg Fin.val (S.injective (a₁ := ⟨me.val, l ▸ hr.2.1⟩) (Fin.ext ((a ⟨me.val, l ▸ hr.2.1⟩).symm.trans (by rw [hr.2.2, pi, hj]))))
  have bT := h.bounds.T; have tl := turns_le h; have := k.i.2
  let L (n : ℕ) := ((List.range n).filter (Γ.Active · j)).map A
  have Ls (n : ℕ) : L (n + 1) = L n ++ if Γ.Active n j then [A n] else [] := by
    simp only [L, List.range_succ, List.filter_append, List.map_append]; split <;> simp [*]
  have act (n : Usize) (hn : n.val < Γ.turns) {β} (f : U64 → U64 → Result β) (Q : β → Prop) (q : ∀ w y : U64, w.val = word (A n.val) → (y &&& 1#u64 = 1#u64 ↔ Γ.Active n.val j) → f w y ⦃ Q ⦄) :
      (do let w ← key.Group.active s.group.val set n; let y ← w >>> s.party; f w y) ⦃ Q ⦄ := by
    step with active_spec h set (S := S.toEmbedding) hs j n hn as ⟨w, ew⟩
    step with bit_spec w s.party (by omega) as ⟨y, ey⟩
    exact q w y ew (by rw [ey, ew, pi, ← hj]; exact team_bit ..)
  unfold key.Store.key
  simp only [e, branch_ok, bind_tc_ok]
  have own : key.Store.own_sets s set ⦃ v => nats v.val = (L Γ.turns).map word ⦄ := by
    unfold key.Store.own_sets key.Store.own_sets_loop
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step with turns_spec h as ⟨t, et⟩
    refine index_loop _ (fun n (v : alloc.vec.Vec U64) => nats v.val = (L n).map word ∧ v.val.length ≤ n) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro n it it' v hn e ⟨q1, q2⟩
      simp only [key.Store.own_sets_loop.body, e, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, lift]
      refine act n (et ▸ hn) _ _ fun _ y _ ey => ?_
      split
      · step with active_spec h set (S := S.toEmbedding) hs j n (et ▸ hn) as ⟨w, ew⟩
        step as ⟨v', ev⟩
        exact ⟨_, rfl, by rw [Ls, if_pos (ey.1 ‹_›), ev, List.map_append, ← q1]; simp [nats, ew, A], by simp [ev]; omega⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [Ls, if_neg (mt ey.2 ‹_›), List.append_nil, q1], by omega⟩
    · rintro it it' v e q
      simp only [key.Store.own_sets_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, et ▸ q.1⟩
  step with own as ⟨v, hv⟩
  have inA (n) (q : Γ.Active n j) : #(A n) = Γ.row.active ∧ k.i ∈ A n := ⟨team_card h _ j n, hj ▸ mem_map_of_mem _ ((mem_actives j j n).2 q)⟩
  have pre (n : ℕ) (hn : n ≤ Γ.turns) : L n <+: L Γ.turns := by
    have : List.range n <+: List.range Γ.turns := by rw [← min_eq_left hn, ← List.take_range]; exact List.take_prefix ..
    exact (this.filter _).map _
  step with shares_spec k hw s x st v.deref (L Γ.turns) (by rwa [deref_val]) (by
    have := List.length_filter_le (Γ.Active · j) (List.range Γ.turns); simp only [L, List.length_map, List.length_range] at this ⊢; omega)
    (fun B hB => by obtain ⟨n, q, rfl⟩ := List.mem_map.1 hB; exact inA n (by simpa using (List.mem_filter.1 q).2)) as ⟨r, hr'⟩
  by_cases gd : k.Good
  swap
  · rw [if_neg gd] at hr'; subst hr'
    simp only [branch_err, residual_err, bind_tc_ok, spec_ok]; rw [if_neg fun q => gd q.1]; trivial
  rw [if_pos gd] at hr'
  obtain ⟨sh, rfl, ls, hsh⟩ := hr'
  simp only [branch_ok, bind_tc_ok]
  let T (n : ℕ) (o : Option key.Turn) : Prop := if Γ.Active n j then k.Passes (A n) ∧ ∃ t, o = some t ∧ IsTurn Γ.row t (k.part (A n)) else o = none
  have turns : key.Store.turns_of s set sh.deref ⦃ r => match r with
      | .Ok v => v.val.length = Γ.turns ∧ ∀ n < Γ.turns, T n v.val[n]!
      | .Err e => e = .Own ∧ ∃ n, Γ.Active n j ∧ ¬ k.Passes (A n) ⦄ := by
    unfold key.Store.turns_of key.Store.turns_of_loop
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step with turns_spec h as ⟨t, et⟩
    step with turns_spec h as ⟨t', et'⟩
    refine span_loop stepsSize _ (fun n (y : alloc.vec.Vec (Option key.Turn) × Usize) => y.1.val.length = n ∧ y.2.val = (L n).length ∧ ∀ m < n, T m y.1.val[m]!) _ _ _ _ ⟨rfl, rfl, nofun⟩ ?_ ?_
    · rintro n it it' ⟨v, nx⟩ - hn e ⟨q1, q2, q3⟩
      have hn' : n.val < Γ.turns := et' ▸ hn
      dsimp only at q1 q2 q3
      simp only [key.Store.turns_of_loop.body, e, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      have push (o) (ho : T n.val o) (v' : alloc.vec.Vec (Option key.Turn)) (ev : v'.val = v.val ++ [o]) : v'.val.length = n.val + 1 ∧ ∀ m < n.val + 1, T m v'.val[m]! := by
        refine ⟨by simp [ev, q1], fun m hm => ?_⟩
        rw [ev]
        by_cases c : m = n.val
        · subst c; rw [getElem!_pos _ _ (by simp [q1]), List.getElem_append_right (by omega)]; simpa [q1] using ho
        · rw [getElem!_pos (v.val ++ _) m (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos v.val m (by omega)]; exact q3 m (by omega)
      refine act n hn' _ _ fun _ y _ ey => ?_
      split
      · have on := ey.1 ‹_›
        have p := pre (n.val + 1) hn'
        rw [Ls, if_pos on] at p
        have lt : nx.val < (L Γ.turns).length := by have := p.length_le; rw [List.length_append, List.length_singleton] at this; omega
        have eA : (L Γ.turns)[nx.val] = A n.val := by rw [← p.getElem (by simp [q2]), List.getElem_append_right (by omega)]; simp
        obtain ⟨o, eo, ho⟩ := spec_imp_exists (sget sh.deref nx (by rw [deref_val, ls]; exact lt))
        have so : Shared k (A n.val) o := by rw [ho, deref_val, ← eA]; exact hsh _ lt
        obtain ⟨⟨o1, o2⟩⟩ := o
        simp only [eo, bind_tc_ok, uncurry_apply_pair]
        step with turn_spec hw k _ h st.1.row.2 _ (inA _ on).1 (inA _ on).2 _ so as ⟨r, hr⟩
        split at hr
        · obtain ⟨t, rfl, ht⟩ := hr
          simp only [branch_ok, bind_tc_ok]
          step as ⟨v', ev⟩
          have : (L Γ.turns).length ≤ Usize.max := by rw [← ls]; scalar_tac
          step as ⟨nx', en⟩
          have := push _ (by simp only [T, if_pos on]; exact ⟨‹_›, t, rfl, ht⟩) v' ev
          exact .inl ⟨_, rfl, this.1, by rw [Ls, if_pos on]; simp [en, q2], this.2⟩
        · subst hr
          simp only [branch_err, residual_err, bind_tc_ok]
          exact (spec_ok _).2 (.inr ⟨_, rfl, rfl, _, on, ‹_›⟩)
      · have off := mt ey.2 ‹_›
        step as ⟨v', ev⟩
        have := push _ (by simp only [T, if_neg off]) v' ev
        exact .inl ⟨_, rfl, this.1, by rw [Ls, if_neg off, List.append_nil]; exact q2, this.2⟩
    · rintro it it' ⟨v, nx⟩ e ⟨q1, -, q3⟩
      simp only [key.Store.turns_of_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [et'] using q1, by simpa [et'] using q3⟩
  step with turns as ⟨r, hr'⟩
  rcases r with tv | r
  swap
  · obtain ⟨rfl, n, q1, q2⟩ := hr'
    simp only [branch_err, residual_err, bind_tc_ok, spec_ok]; rw [if_neg fun q => q2 (q.2 n q1)]; trivial
  obtain ⟨lt, ht⟩ := hr'
  simp only [branch_ok, bind_tc_ok]
  step with seeds_of_spec hw hπ s x k st set S j hs hj me hm e as ⟨r, sd, pr, er, h1, h2⟩
  subst er
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, core.mem.take, alloc.sync.Arc.Insts.CoreCloneClone.clone,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  step as ⟨sv, esv⟩
  have md (n : ℕ) : (Γ.Active (n % Γ.turns) j ↔ Γ.Active n j) ∧ A (n % Γ.turns) = A n := by
    have e (p) : Γ.Active (n % Γ.turns) p ↔ Γ.Active n p := by simp only [Family.Active, Family.seat, Nat.mod_mod]
    exact ⟨e j, congrArg (map S.toEmbedding) (ext fun p => by simp only [Family.actives, mem_filter, e])⟩
  rw [if_pos ⟨gd, fun n q => by
    have := ht _ (Nat.mod_lt n tl.1)
    rw [if_pos ((md n).1.2 q)] at this
    exact (congrArg k.Passes (md n).2).mp this.1⟩]
  refine ⟨_, rfl, rfl, ⟨⟨h, hπ⟩, ⟨st.2.2.2.1.symm, rfl⟩, ⟨by subst esv; exact hs, hm⟩, h1, h2, lt, fun n hn => ?_⟩, fun n t q => ?_⟩
  · have := ht n hn
    simp only [T, signerOf] at this ⊢
    split_ifs at this ⊢
    · obtain ⟨-, t, e, q⟩ := this
      rw [e]; exact ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1⟩
    · rw [this]; trivial
  · obtain ⟨hn, q⟩ := List.getElem?_eq_some_iff.1 q
    have := ht n (lt ▸ hn)
    rw [getElem!_pos tv.val n hn, q] at this
    split_ifs at this
    obtain ⟨-, t', e, q⟩ := this
    cases e; exact q.2.2.2.2.2
namespace Sto

end Sto

end Refine.Pingo
