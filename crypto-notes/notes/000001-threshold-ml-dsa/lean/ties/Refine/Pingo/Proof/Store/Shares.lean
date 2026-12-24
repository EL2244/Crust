import Refine.Pingo.Proof.Store.Model
/-! # Shares and rests in the listed sets -/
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
variable {ρ : Row} (k : Keyed ρ)
instance : Inhabited Both := ⟨⟨(alloc.vec.Vec.new _, alloc.vec.Vec.new _)⟩⟩
/-- o holds the share and the rest in A. -/
def Shared (A : Finset (Fin ρ.N)) (o : Both) : Prop := HoldsPair o.val.1.val (k.draw.share k.i A) ∧ o.val.2.val.length = 11 ∧
  (∀ j : Fin 11, IntsAre (o.val.2.val[j.val]!).val (k.draw.rest k.i A j)) ∧ ∀ j < 11, ∀ i < 256, |(cell o.val.1.val j i).val| < 2 ^ 50

omit k in
theorem sum_bang (l : List ℕ) (F : ℕ → Z64) : (l.map F).sum = ∑ u ∈ range l.length, F l[u]! := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.map_append, List.sum_append, ih, List.length_append, List.length_singleton, sum_range_succ]
    congr 1
    · exact sum_congr rfl fun u hu => by rw [getElem!_pos (l ++ _) u (by simp at hu ⊢; omega), List.getElem_append_left (mem_range.1 hu), getElem!_pos l u (mem_range.1 hu)]
    · simp

theorem shares_spec (hw : Words64) (s : key.Store) (x) (st : IsStore s ρ x k) (list : Slice U64) (L : List (Finset (Fin ρ.N))) (hL : nats list.val = L.map word)
    (l17 : L.length ≤ 17) (hA : ∀ A ∈ L, #A = ρ.active ∧ k.i ∈ A) : key.Store.shares_in s list ⦃ r =>
      if k.Good then ∃ v, r = .Ok v ∧ v.val.length = L.length ∧ ∀ a (ha : a < L.length), Shared k L[a] v.val[a]! else r = .Err .Own ⦄ := by
  obtain ⟨rc, sid, salt, -, pi, hh, hb, hl⟩ := st
  obtain ⟨h, hg⟩ := rc.row
  have sz := Rp.sizes_of ρ h.2
  have big := hw.max; have := k.i.2
  have ll : list.val.length = L.length := by simpa using congrArg List.length hL
  have gl (a : ℕ) (ha : a < L.length) : (list.val[a]!).val = word L[a] := (nats_at hL a (by simpa using ha)).trans (List.getElem_map ..)
  have lh : s.held.val.length = k.held.length := by rw [← hh]; simp
  have c9 : 0 < classes ρ ∧ classes ρ ≤ 9 := by unfold classes; omega
  unfold key.Store.shares_in key.Store.shares_in_loop0
  refine span_scan stepsSize _ (fun _ => True) _ _ _ trivial ?_ ?_
  · intro a it it' _ ha e _
    have ha' : a.val < L.length := ll ▸ ha
    obtain ⟨c, m⟩ := hA _ (List.getElem_mem ha')
    simp only [key.Store.shares_in_loop0.body, e, bind_tc_ok, lift, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
    obtain ⟨w, ew, hw'⟩ := spec_imp_exists (sget list a ha)
    have vw : w.val = word L[a.val] := hw' ▸ gl _ ha'
    have n := h.1.N
    simp only [ew, bind_tc_ok]
    step as ⟨y, ey, _⟩
    rw [if_pos (UScalar.eq_of_val_eq (by rw [ey, vw, n, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Sd.word_lt _)))]
    obtain ⟨b, eb, hb'⟩ := spec_imp_exists (bit_spec w s.party (by omega))
    simp only [eb, bind_tc_ok, hb'.2 (by rw [vw, pi, Sd.testBit_word]; exact m), decide_true, if_true]
    step with count_spec w as ⟨p, ep⟩
    rw [vw, pop_word (by omega), c, ← h.1.active] at ep
    rw [if_neg (by rw [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [cast_small _ (by scalar_tac) (.inl rfl), ep]))]
    exact (spec_ok _).2 (.inl rfl)
  intro it it' e _
  simp only [key.Store.shares_in_loop0.body, e, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, Dr.L_eq, Dr.K_eq, Dr.eleven, key.CHUNK]
  step with width_spec h hg as ⟨W, eW⟩
  have : list.val.length * W.val ≤ 17 * (9 * 2816) := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨n, en⟩
  step with Mem.room_spec core.clone.CloneI64 _ n 0#i64 rfl as ⟨sums, _, eqs, es⟩
  obtain ⟨sums⟩ := sums
  simp only [eqs, branch_ok, bind_tc_ok]
  step as ⟨n2, en2⟩
  step with Mem.room_spec (core.clone.CloneArray 256#usize core.clone.CloneI32) _ n2 _ (Rp.clone_array _ _ fun _ => rfl) as ⟨P, _, eqP, vP⟩
  obtain ⟨P⟩ := P
  have lP : P.val.length = n2.val := by simpa using congrArg List.length vP
  dsimp only at es
  simp only [eqP, branch_ok, bind_tc_ok]
  step with lanes_spec h hg as ⟨B, _, eB, lB⟩
  simp only [eB, branch_ok, bind_tc_ok]
  step with noises_spec h hg hw k _ _ (rc.names.1.trans sid.symm) (rc.names.2.1.trans salt.symm) (Array.make 2#usize [s.group.val.sid, s.group.val.salt]) rfl s.party pi s.held.deref s.seeds.deref
    (by rwa [deref_val]) (by rwa [deref_val]) hl as ⟨N, good, _, eN, hN, eg⟩
  simp only [eN, branch_ok, bind_tc_ok, uncurry_apply_pair, core.iter.traits.iterator.Iterator.step_by.trait_default, core.iter.traits.iterator.Iterator.step_by.default]
  rw [if_neg (by decide), bind_tc_ok]
  let F (m a c j i : ℕ) : Z64 := ((k.held.take m).map fun H => if c = pop (H &&& (list.val[a]!).val) - 1 then ((pc k H j i : ℤ) : Z64) else 0).sum
  let I (m : ℕ) (sm : alloc.vec.Vec I64) (gd : Bool) : Prop := sm.val.length = list.val.length * (classes ρ * 2816) ∧
    (gd = true ↔ good = true ∧ ∀ H ∈ k.held.take m, ∀ V : Sets ρ.N (ρ.active - 1), word V.1ᶜ = H → (k.piece V).isSome) ∧
    (gd = true → ∀ a < list.val.length, ∀ c < classes ρ, ∀ j < 11, ∀ i < 256, z sm.val[spot (classes ρ) a c j i]! = F m a c j i)
  have loop : key.Store.shares_in_loop0_loop0 ⟨⟨0#usize, s.held.len⟩, 32#usize⟩ s.held s.seeds list s.group ⟨sums⟩ ⟨P⟩ B good ⦃ sm gd => I k.held.length sm.val gd ⦄ := by
    unfold key.Store.shares_in_loop0_loop0
    refine Sq.step_loop _ (fun m (y : zeroize.Zeroizing _ × zeroize.Zeroizing (alloc.vec.Vec Row32) × Nc.Blocks × Bool) => m ≤ k.held.length ∧ I m y.1.val y.2.2.2 ∧
      y.2.1.val.val.length = 352 ∧ y.2.2.1.val.val.length = 1280) _ _ _ _ _ (by simp) (by simp)
      ⟨by simp, ⟨by simp [es, en, eW], by simp, fun _ a ha c hc j hj i hi => ?_⟩, by simpa [en2] using lP, lB⟩ ?_ ?_
    · have := spot_lt ha hc hj hi.le
      simp only [es, F, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
      split <;> simp [z] <;> rfl
    · rintro a it it' ⟨⟨sm⟩, ⟨P⟩, B, gd⟩ ha e ⟨-, ⟨q1, q2, q3⟩, q4, q5⟩
      have ha' : a.val < k.held.length := lh ▸ ha
      have lsd : s.seeds.val.length = 32 * k.held.length := by rw [← (Rp.seed_at _ _ hl _ ha').1, ← hb, bytes_length]
      have := s.seeds.property
      dsimp only at q1 q2 q3 q4 q5
      simp only [key.Store.shares_in_loop0_loop0.body, e, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, key.CHUNK, lift, uncurry_apply_pair,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut]
      step as ⟨b0, eb0⟩
      step as ⟨b, eb⟩
      have vb : b.val = min (a.val + 32) k.held.length := by rw [eb, core.cmp.impls.OrdUsize.min_val, eb0, min_comm]; simp [lh]
      have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64) s.held ⟨a, b⟩ ⦃ H => H.val = List.slice a.val b.val s.held.val ∧ H.length = b.val - a.val ⦄ := by
        step as ⟨H, eH, lH⟩; exact ⟨eH, lH⟩
      obtain ⟨H, eq, eH, lH⟩ := spec_imp_exists idx
      simp only [eq, bind_tc_ok]
      step as ⟨x2, e2⟩
      step as ⟨x3, e3⟩
      step as ⟨sd, esd, _⟩
      have nH : nats H.val = (k.held.drop a.val).take (b.val - a.val) := by rw [eH, ← hh, List.slice]; simp [nats, List.map_take, List.map_drop]
      have lH' : H.val.length = b.val - a.val := lH
      have sub (y : U64) (hy : y ∈ H.val) : y.val ∈ k.held := List.mem_of_mem_drop (List.mem_of_mem_take (by rw [← nH]; exact List.mem_map_of_mem hy))
      have tk : k.held.take b.val = k.held.take a.val ++ nats H.val := by rw [nH, ← List.take_add, Nat.add_sub_cancel' (by omega)]
      step with pieces_spec h hg hw k _ _ (rc.names.1.trans sid.symm) (rc.names.2.1.trans salt.symm) H sd B P.slice q5 sub (by
        have len (l : List ℕ) (q : ∀ H ∈ l, H ∈ k.held) : (l.flatMap k.seed).length = 32 * l.length := by
          rw [List.length_flatMap, List.map_congr_left (g := fun _ => 32) fun x hx => hl x (q x hx)]; simp [mul_comm]
        have e1 : k.held = k.held.take a.val ++ (nats H.val ++ k.held.drop b.val) := by rw [← List.append_assoc, ← tk, List.take_append_drop]
        have l1 := len _ fun H q => List.mem_of_mem_take (i := a.val) q
        have l2 := len (nats H.val) fun H q => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 q; exact sub y hy
        rw [List.length_take, min_eq_left ha'.le] at l1
        rw [nats_length, lH'] at l2
        rw [esd, List.slice, bytes, List.map_take, List.map_drop, ← bytes, hb, e1, List.flatMap_append, List.flatMap_append, e2, e3, ← l1, List.drop_left,
          l1, ← Nat.mul_sub, ← l2, List.take_left]) hl (by have : P.slice.length = 352 := q4; have : H.length = _ := lH; omega) as ⟨g1, B', P', p0, p1, p2, p3⟩
      have lp' : P'.val.length = 352 := p1.trans q4
      step with add_pieces_spec (width_spec h hg) c9.2 list H (by omega) (fun u hu y hy => by
        obtain ⟨V, v1, v2⟩ := (mem_held k h.2).1 (sub u hu)
        obtain ⟨A, a1, a2⟩ := List.mem_map.1 (show y.val ∈ L.map word by rw [← hL]; exact List.mem_map_of_mem hy)
        obtain ⟨c1, c2, c3⟩ := class_of k h.2 A (hA A a1).1 (hA A a1).2 V v1
        rw [← v2, ← a2, c1]; exact ⟨c2, c3⟩) hw (alloc.vec.Vec.deref ⟨P'⟩) (by rw [deref_val]; show _ ≤ P'.val.length; omega) sm.slice q1 as ⟨sm', r⟩
      obtain ⟨r1, r2⟩ := r
      rw [show min (a.val + (32#usize).val) s.held.len.val = b.val by rw [vb]; simp [lh]]
      refine ⟨_, rfl, by omega, ⟨r1.trans q1, ?_, fun gt c hc d hd j hj i hi => ?_⟩, lp', p0⟩
      · dsimp only
        rw [Bool.and_eq_true, q2, p2, tk, and_assoc]
        simp only [List.mem_append, or_imp, forall_and, nats, List.forall_mem_map]
      · rw [Bool.and_eq_true] at gt
        show z sm'.val[_]! = _
        rw [r2 c hc d hd j hj i hi, show sm.slice.val = sm.val from rfl, q3 gt.1 c hc d hd j hj i hi]
        simp only [F, tk, List.map_append, List.sum_append, deref_val]
        congr 1
        rw [sum_bang]
        refine sum_congr (by simp) fun u hu => ?_
        have hu : u < H.val.length := by simpa using hu
        obtain ⟨V, v1, v2⟩ := (mem_held k h.2).1 (sub _ (bang_mem hu))
        obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (p2.1 gt.2 _ (bang_mem hu) V v2)
        have := held_pair ((p3 u hu).2 V v2 y ey) hj hi
        rw [cell, getElem!_pos _ j (by simp; omega), List.getElem_take, List.getElem_drop, ← getElem!_pos P'.val _ (by omega)] at this
        rw [show (nats H.val)[u]! = (H.val[u]!).val by simp [nats, hu], cls, ← v2, pc_word]
        show (if _ then ((cell P'.val _ _).val : Z64) else 0) = _
        rw [cell, this, Keyed.draw]; simp only [ey, Option.getD_some]
    · rintro it it' ⟨sm, P, B, gd⟩ e ⟨-, q, -⟩
      simp only [key.Store.shares_in_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lh] using q⟩
  step with loop as ⟨sm, gd, q1, q2, q3⟩
  have GG : gd = true ↔ k.Good := by
    rw [q2, eg, List.take_length, Keyed.Good, and_comm]
    exact and_congr_left' ⟨fun q V v => q _ ((mem_held k h.2).2 ⟨V, v, rfl⟩) V rfl, fun q H m V e => by
      obtain ⟨U, u1, u2⟩ := (mem_held k h.2).1 m
      exact q V ((Subtype.ext (compl_injective (Sd.word_inj (u2.trans e.symm))) : U = V) ▸ u1)⟩
  split
  swap; · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (mt GG.2 ‹_›)]⟩
  rename_i gt
  have out : key.Store.shares_in_loop0_loop1 ⟨0#usize, list.len⟩ s.party list s.group W sm N (alloc.vec.Vec.with_capacity _ list.len) ⦃ v =>
      v.val.length = L.length ∧ ∀ a (ha : a < L.length), Shared k L[a] v.val[a]! ⦄ := by
    unfold key.Store.shares_in_loop0_loop1
    refine index_loop _ (fun m (v : alloc.vec.Vec Both) => v.val.length = m ∧ ∀ a (ha : a < L.length), a < m → Shared k L[a] v.val[a]!) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
    · rintro a it it' v ha e ⟨r1, r2⟩
      have ha' : a.val < L.length := ll ▸ ha
      obtain ⟨c, m⟩ := hA _ (List.getElem_mem ha')
      simp only [key.Store.shares_in_loop0_loop1.body, e, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step with sget list a ha as ⟨w, ew⟩
      have vw : w.val = word L[a.val] := ew ▸ gl _ ha'
      have : (a.val + 1) * W.val ≤ list.val.length * W.val := Nat.mul_le_mul_right _ ha
      have sm1 := Nat.add_one_mul a.val W.val
      step as ⟨x2, e2⟩
      step as ⟨x3, e3⟩
      step as ⟨x4, e4⟩
      rw [e3] at e4
      have b4 : x4.val ≤ sm.val.val.length := by rw [q1, ← eW]; omega
      step as ⟨t, et, lt⟩
      have lt' : t.val.length = classes ρ * 2816 := by have : t.val.length = _ := lt; omega
      have tz (c) (hc : c < classes ρ) (j) (hj : j < 11) (i) (hi : i < 256) : z t.val[c * 2816 + (256 * j + i)]! =
          (k.held.map fun H => if c = pop (H &&& word L[a.val]) - 1 then ((pc k H j i : ℤ) : Z64) else 0).sum := by
        have : (c + 1) * 2816 ≤ classes ρ * 2816 := Nat.mul_le_mul_right _ hc
        have q := q3 gt a.val ha c hc j hj i hi
        rw [et, List.getElem!_slice _ _ _ _ (by rw [q1, ← eW]; omega), e2, eW]
        simp only [F, List.take_length, gl _ ha'] at q
        rw [← q]; congr 2; unfold spot; omega
      have mN (y) (hy : y ∈ N.val.val) : ∃ G : Sets ρ.N (rampOf ρ).s, k.i ∈ G.1 ∧ y.1.val = word G.1 := by
        obtain ⟨q, b⟩ := List.mem_filter.1 (hN.1 ▸ List.mem_map_of_mem (f := fun y : U64 × alloc.vec.Vec Row32 => y.1.val) hy)
        obtain ⟨U, u1, u2⟩ := (mem_lex ..).1 q
        exact ⟨⟨U, u1⟩, (Sd.testBit_word ..).1 (u2 ▸ b), u2.symm⟩
      step with finish_spec h hg s.party (by omega) w t lt' N.val (fun y hy => by
          obtain ⟨G, g1, g2⟩ := mN y hy
          rw [g2, vw, word_and, pop_word (by omega), pi, Sd.testBit_word]
          exact ⟨(hN.2 G y hy g2).1, g1, card_pos.2 ⟨_, mem_inter.2 ⟨g1, m⟩⟩, (card_le_card inter_subset_left).trans (by rw [G.2]; omega)⟩)
        (fun j i => co j i (k.draw.share k.i L[a.val])) (fun j i => co j i (k.draw.acc k.i L[a.val]))
        (fun j hj i hi => by
          rw [sum_congr rfl fun c hc => by rw [tz c (mem_range.1 hc) j hj i hi]]
          exact (by_class k h.2 _ c m (Ramp.scale ρ / ·) j i).symm)
        (fun j hj i hi => by
          rw [sum_congr rfl fun c hc => by rw [tz c (mem_range.1 hc) j hj i hi], by_class k h.2 _ c m ((rampOf ρ).weight ρ) j i, Ramp.Draw.acc, map_add, Int.cast_add]
          congr 1
          let R (u : ℕ) : Z64 := ((rampOf ρ).beta.getD (pop (u &&& w.val) - 1) 0 : Z64) *
            (if q : ∃ G : Sets ρ.N (rampOf ρ).s, word G.1 = u then co j i (k.draw.noise q.choose) else 0 : ℤ)
          have eR (G : Sets ρ.N (rampOf ρ).s) : R (word G.1) = ((rampOf ρ).beta.getD (#(G.1 ∩ L[a.val]) - 1) 0 : Z64) * (co j i (k.draw.noise G) : ℤ) := by
            have q : ∃ U : Sets ρ.N (rampOf ρ).s, word U.1 = word G.1 := ⟨G, rfl⟩
            simp only [R]
            rw [dif_pos q, show q.choose = G from Subtype.ext (Sd.word_inj q.choose_spec), vw, word_and, pop_word (by omega)]
          rw [List.map_congr_left (g := fun y => R y.1.val) fun y hy => ?_, show (fun y : U64 × alloc.vec.Vec Row32 => R y.1.val) = R ∘ (·.1.val) from rfl, ← List.map_map, hN.1,
            sum_lex k.i (fun G : Sets ρ.N (rampOf ρ).s => G.1) Subtype.val_injective (fun U => ⟨fun c => ⟨⟨U, c⟩, rfl⟩, fun ⟨G, e⟩ => e ▸ G.2⟩) R]
          · simp only [eR, map_sum, map_nsmul]; simp only [nsmul_eq_mul]; push_cast; rfl
          · obtain ⟨G, g1, g2⟩ := mN y hy
            obtain ⟨n, en⟩ := Option.isSome_iff_exists.1 ((GG.1 gt).2 G g1)
            rw [g2, eR, vw, word_and, pop_word (by omega), held_pair ((hN.2 G y hy g2).2.2 n en) hj hi, noise_eq, en]; rfl)
        (fun j _ i _ => ⟨(sizes k h.2 _ c m j i).1.trans (by norm_num), (sizes k h.2 _ c m j i).2⟩) as ⟨o, ho⟩
      obtain ⟨o1, o2, o3⟩ := ho
      step as ⟨v', ev⟩
      refine ⟨_, rfl, by simp [ev, r1], fun b hb lt => ?_⟩
      rw [ev]
      by_cases q : b = a.val
      · subst q
        rw [getElem!_pos _ _ (by simp [r1]), List.getElem_append_right (by omega)]
        simp only [r1, Nat.sub_self, List.getElem_cons_zero]
        have s1 (j) (hj : j < 11) (i) (hi : i < 256) := z_val (o3 j hj i hi).1 ((sizes k h.2 _ c m j i).1.trans (by norm_num))
        refine ⟨⟨o1, fun j => Rp.ints_of (by simp) fun i => (s1 j j.2 i i.2).trans (co_fin ..)⟩, o2, fun j => Rp.ints_of (by simp) fun i => ?_,
          fun j hj i hi => s1 j hj i hi ▸ (sizes k h.2 _ c m j i).1⟩
        refine (z_val (o3 j j.2 i i.2).2 ?_).trans (by rw [co_fin, co_fin]; rfl)
        have := sizes k h.2 _ c m j i
        simp only [abs_lt] at this ⊢
        omega
      · rw [getElem!_pos (v.val ++ _) b (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos v.val b (by omega)]
        exact r2 b hb (by omega)
    · rintro it it' v e ⟨r1, r2⟩
      simp only [key.Store.shares_in_loop0_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, r1.trans ll, fun a ha => r2 a ha (by simpa [ll] using ha)⟩
  step with out as ⟨v, v1, v2⟩
  exact ⟨_, rfl, by rw [if_pos (GG.1 gt)]; exact ⟨v, rfl, v1, v2⟩⟩

end Sto

end Refine.Pingo
