import Refine.PingoHelped.Proof.Ahead.PowersSend
/-! # Helpers ahead: the coordinator's part of the engine for the powers -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead

theorem mapM_snoc {α β ε : Type} {f : α → Except ε β} {l : List α} {j : ℕ} (hj : j < l.length) {X y} (h : (l.take j).mapM f = .ok X) (e : f l[j] = .ok y) :
    (l.take (j + 1)).mapM f = .ok (X ++ [y]) := by
  rw [List.take_succ_eq_append_getElem hj, List.mapM_append, h, List.mapM_cons, e]; rfl
theorem mapM_stop {α β ε : Type} {f : α → Except ε β} {l : List α} {j : ℕ} (hj : j < l.length) {X a} (h : (l.take j).mapM f = .ok X) (e : f l[j] = .error a) :
    l.mapM f = .error a := by
  rw [← List.take_append_drop j l, List.mapM_append, h, List.drop_eq_getElem_cons hj, List.mapM_cons, e]; rfl
/-- What message j adds at a place. -/
def share (last : Bool) (j : ℕ) (v : List F) (i : ℕ) : F := if last then if i = j then 0 else v[if i < j then i else i - 1]! else v[i]!

theorem add_message (hw : Words64) (n j : Usize) (last : Bool) (hn : n.val < 2 ^ 32) (hj : last = true → j.val ≤ n.val) (x : alloc.vec.Vec field.Fe) {v} (hx : Holds x.val v)
    (lv : v.length = n.val) (s : Slice field.Fe) (S : ℕ → F) (hs : Holds s.val ((range (n.val + last.toNat)).map S)) :
    powers.add_all_loop0_loop0 ⟨0#usize, n⟩ last s j x ⦃ r => Holds r.val ((range (n.val + last.toNat)).map fun i => S i + share last j.val v i) ⦄ := by
  have := hw.max; have := hx.length
  unfold powers.add_all_loop0_loop0
  refine index_loop _ (fun k (u : Slice field.Fe) => Holds u.val ((range (n.val + last.toNat)).map fun i =>
    if (if last = true ∧ j.val < i then i - 1 else i) < k then S i + share last j.val v i else S i)) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · intro k it it' u hk e hu
    have lu : u.val.length = n.val + last.toNat := by simpa using hu.length
    simp only [powers.add_all_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have place : (if last = true then (do let i ← (if k ≥ j then k + 1#usize else ok k); ok (it', i)) else ok (it', k)) ⦃ r =>
        r.1 = it' ∧ r.2.val = if last = true ∧ j.val ≤ k.val then k.val + 1 else k.val ⦄ := by
      cases last
      · simp [spec_ok]
      · simp only [if_true, true_and]
        split
        · step as ⟨i, hi⟩; rw [if_pos (by scalar_tac)]; exact hi
        · rw [if_neg (by scalar_tac)]; simp [spec_ok]
    refine spec_bind place ?_
    rintro ⟨_, a⟩ ⟨rfl, ha⟩
    dsimp only at ha
    have la : a.val < u.val.length := by cases last <;> simp at ha lu <;> (try split at ha) <;> omega
    simp only [uncurry_apply_pair]
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step with add_is (holds_at hu la hf) (holds_at hx (by omega) hg) as ⟨w, hw'⟩
    step as ⟨u', hu'⟩
    refine ⟨_, rfl, holds_of (by rw [hu']; simp) (holds_set hu a.val hw') (List.ext_getElem (by simp) fun i i1 i2 => ?_)⟩
    have la' : a.val < n.val + last.toNat := lu ▸ la
    rw [List.getElem_set]
    simp only [List.getElem_map, List.getElem_range, share, List.getElem!_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range la',
      Option.map_some, Option.getD_some]
    cases last <;> simp only [Bool.false_eq_true, false_and, if_false, true_and, if_true] at ha ⊢ <;> split_ifs at ha ⊢ <;>
      first | rfl | omega | (congr 2 <;> omega) | simp
  · intro it it' u e hu
    simp only [powers.add_all_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, holds_of rfl hu (List.map_congr_left fun i hi => ?_)⟩
    have := List.mem_range.1 hi
    cases last <;> simp only [share, Bool.false_eq_true, false_and, if_false, true_and, if_true, Bool.toNat_true, Bool.toNat_false, forall_const] at * <;> split_ifs <;>
      first | rfl | omega | simp
theorem add_all_spec (hw : Words64) (x : Slice (alloc.vec.Vec U8)) (k n : Usize) (last : Bool) (hn : n.val < 2 ^ 32) (hj : last = true → x.length ≤ n.val + 1)
    (hk : ∀ v ∈ x.val, k.val ≤ v.length) (s : Slice field.Fe) (hs : Holds s.val (.replicate (n.val + last.toNat) 0)) :
    powers.add_all x k n last s ⦃ r u => Res (fun _ X => X.length = x.length ∧ Holds u.val ((range (n.val + last.toNat)).map fun i =>
      ∑ j ∈ Finset.range x.length, share last j X[j]! i)) r (((owned x.val).map (·.drop k.val)).mapM (getAll n.val)) ⦄ := by
  unfold powers.add_all powers.add_all_loop0
  set M := (owned x.val).map (·.drop k.val) with eM
  have lM : M.length = x.length := by simp [eM, owned]
  refine span_loop stepsSize _ (fun j (u : Slice field.Fe) => ∃ X, (M.take j).mapM (getAll n.val) = .ok X ∧ X.length = j ∧
    Holds u.val ((range (n.val + last.toNat)).map fun i => ∑ a ∈ Finset.range j, share last a X[a]! i)) _ _ _ _ ⟨[], rfl, rfl, by simpa using hs⟩ ?_ ?_
  · rintro j it it' u - hj' e ⟨X, h1, h2, h3⟩
    have hj' : j.val < x.val.length := by simpa using hj'
    simp only [powers.add_all_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    have := hk v (hv ▸ List.getElem_mem _)
    step as ⟨b, hb, _⟩
    have eb : bytes b.val = M[j.val]'(by rw [lM]; exact hj') := by rw [hb, hv]; simp [eM, owned, bytes]
    refine spec_bind (read_spec hw b n (by omega)) fun r hr => ?_
    rw [eb] at hr
    rcases r with y | er <;> rcases ey : getAll n.val (M[j.val]'(by rw [lM]; exact hj')) with ez | w <;> rw [ey] at hr <;> try exact hr.elim
    · simp only [branch_ok, bind_tc_ok]
      step with add_message hw n j last hn (fun h => by have := hj h; simp at this; omega) y hr.1 hr.2 u _ h3 as ⟨u', hu⟩
      refine .inl ⟨_, rfl, _, mapM_snoc _ h1 ey, by simp [h2], holds_of rfl hu (List.map_congr_left fun i _ => ?_)⟩
      rw [Finset.sum_range_succ, ← h2]
      congr 1
      · exact Finset.sum_congr rfl fun a ha => by have := Finset.mem_range.1 ha; simp [List.getElem?_append_left this]
      · simp
    · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      exact .inr ⟨_, rfl, by rw [mapM_stop _ h1 ey]; exact hr⟩
  · rintro it it' u e ⟨X, h1, h2, h3⟩
    simp only [powers.add_all_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have m : max (0#usize).val x.len.val = x.length := by simp
    rw [m] at h1 h2 h3
    rw [List.take_of_length_le lM.le] at h1
    exact ⟨_, rfl, by rw [h1]; exact ⟨h2, h3⟩⟩
theorem sent_len (hw : Words64) (t n r : Usize) (ht : 1 ≤ t.val ∧ t.val ≤ 17) (hn : n.val < 2 ^ 16) : powers.sent t n r ⦃ x => x.val = sent t.val n.val r.val ⦄ := by
  have := hw.max
  unfold powers.sent sent
  step with rounds32 as ⟨i, hi⟩
  split
  · rw [if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    scalar_tac
  · rw [if_neg (by scalar_tac)]; exact got_spec hw n r hn
theorem power_relay (hw : Words64) (t n r k : Usize) (ht : 1 ≤ t.val ∧ t.val ≤ 17) (hn : n.val < 2 ^ 16) (hr : r.val ≤ 32) (x : Slice (alloc.vec.Vec U8)) (hx : x.length = t.val)
    (hk : ∀ v ∈ x.val, k.val ≤ v.length) : powers.relay t n r x k ⦃ y => Res (fun a b => owned a.val = b ∧ b.length = t.val ∧ ∀ v ∈ b, v.length < 2 ^ 32) y
      (relayPowers t.val n.val r.val ((owned x.val).map (·.drop k.val))) ⦄ := by
  have := hw.max
  unfold powers.relay relayPowers powers.relay_loop
  step with sent_len hw t n r ht hn as ⟨i, hi⟩
  step as ⟨c, hc⟩
  step with rounds32 as ⟨i1, h1⟩
  rw [hi] at hc
  generalize el : decide (r = i1) = last
  have el : last = true ↔ r.val = 32 := by rw [← el, decide_eq_true_iff]; scalar_tac
  have ec : c.val = if last = true then t.val - 1 else got n.val r.val / 32 := by
    rw [hc, sent]; split <;> [rw [if_pos (el.2 ‹_›)]; rw [if_neg (mt el.1 ‹_›)]]; omega
  have c16 : c.val < 2 ^ 16 := by rw [ec, got]; split_ifs <;> omega
  have eb : (UScalar.cast_fromBool .Usize last).val = last.toNat := by
    have h2 : 1 < 2 ^ System.Platform.numBits := Nat.one_lt_two_pow (by rw [show System.Platform.numBits = 64 from hw]; decide)
    cases last
    · exact (BitVec.toNat_ofNat 0 _).trans (Nat.zero_mod _)
    · exact (BitVec.toNat_ofNat 1 _).trans (Nat.mod_eq_of_lt h2)
  have b1 : last.toNat ≤ 1 := Bool.toNat_le last
  simp only [lift, bind_tc_ok]
  step as ⟨i3, h3⟩
  rw [eb] at h3
  step with alloc.vec.from_elem_spec field.Fe.Insts.CoreCloneClone field.Fe.ZERO i3 rfl as ⟨z, hz, _⟩
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (add_all_spec hw x k c last (by omega) (fun h => by rw [ec, if_pos h]; omega) hk _
    (holds_of (l := .replicate _ _) (by rw [← h3]; exact hz) (holds_zeros _) rfl)) ?_
  rintro ⟨y, u⟩ hy
  rw [← hc]
  generalize List.mapM (getAll c.val) _ = w at hy ⊢
  rcases y with _ | er <;> rcases w with ez | X <;> try exact hy.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]; exact hy
  obtain ⟨lX, hu⟩ := hy
  rw [hx] at lX hu
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  set G := fun v => if r.val = 32 then putF (∑ j ∈ Finset.range t.val with j ≠ v, (X[j]!)[if v < j then v else v - 1]!)
    else (range (got n.val r.val / 32)).flatMap fun i => putF (X.map (·[i]!)).sum with eG
  have lu : u.val.length = c.val + last.toNat := by simpa using hu.length
  have one (v : Usize) (hv : v.val < t.val) : powers.toward (alloc.vec.Vec.deref ⟨u⟩) last v ⦃ o => bytes o.val = G v.val ∧ o.val.length < 2 ^ 32 ⦄ := by
    unfold powers.toward
    cases last
    · simp only [Bool.false_eq_true, if_false] at ec ⊢
      refine spec_mono (write_spec hw _ (holds_of (by simp) hu rfl) (by simp; omega)) fun o ho => ⟨?_, ?_⟩
      · rw [ho, eG]
        simp only [if_neg (mt el.2 (by simp)), ← ec, List.flatMap_map, share, Bool.false_eq_true, if_false, Bool.toNat_false, add_zero]
        refine List.flatMap_congr fun i _ => congrArg putF ?_
        rw [← lX, Finset.sum_range, ← List.sum_ofFn, ← List.ofFn_getElem_eq_map]; simp
      · have := congrArg List.length ho; rw [putF_all_length] at this; simp at this; omega
    · simp only [if_true, Bool.toNat_true] at ec lu hu ⊢
      step as ⟨a, ha⟩
      have lu' : (alloc.vec.Vec.deref (⟨u⟩ : alloc.vec.Vec field.Fe)).val.length = t.val := by simp; omega
      step as ⟨s, hs, _⟩
      have es : s.val = [u.val[v.val]'(by omega)] := by rw [hs, ha]; simp [List.slice]; rw [List.take_one_drop_eq_of_lt_length (by omega)]; rfl
      have iv := hu.get v.val (by omega)
      refine spec_mono (write_spec hw s (v := [_]) (holds_of es ⟨by simpa using iv.1, by rw [List.map_singleton, iv.2]⟩ rfl) (by simp)) fun o ho => ⟨?_, ?_⟩
      · rw [ho, eG, getElem!_pos _ _ (by simp; omega)]
        simp only [if_pos (el.1 rfl), List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem_map, List.getElem_range, share, if_true, Finset.sum_filter]
        exact congrArg putF (Finset.sum_congr rfl fun j _ => by
          by_cases h : v.val = j
          · rw [if_pos h, if_neg (not_not.2 h.symm)]
          · rw [if_neg h, if_pos (Ne.symm h)])
      · have := congrArg List.length ho; rw [putF_all_length] at this; simp at this; omega
  refine spec_bind (index_loop _ (fun j (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = (range j).map G ∧ ∀ v ∈ owned o.val, v.length < 2 ^ 32)
    (fun o : alloc.vec.Vec (alloc.vec.Vec U8) => owned o.val = (range t.val).map G ∧ ∀ v ∈ owned o.val, v.length < 2 ^ 32) _ _ _ (by simp)
    ⟨rfl, by simp [owned]⟩ ?_ ?_) fun o ho => (spec_ok _).2 ⟨ho.1, by simp, ho.1 ▸ ho.2⟩
  · rintro j it it' o hj e ⟨g1, g2⟩
    have lo : o.val.length = j.val := by simpa [owned] using congrArg List.length g1
    simp only [powers.relay_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with one j hj as ⟨a, a1, a2⟩
    step as ⟨o', ho⟩
    have eo : owned o'.val = owned o.val ++ [bytes a.val] := by simp [ho, owned]
    refine ⟨_, rfl, by rw [eo, g1, a1, List.range_succ, List.map_append]; rfl, fun v hv => ?_⟩
    rw [eo, List.mem_append, List.mem_singleton] at hv
    exact hv.elim (g2 v) fun h => by simpa [h] using a2
  · intro it it' o e h
    simp only [powers.relay_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

end Refine.PingoHelped.Ahead
