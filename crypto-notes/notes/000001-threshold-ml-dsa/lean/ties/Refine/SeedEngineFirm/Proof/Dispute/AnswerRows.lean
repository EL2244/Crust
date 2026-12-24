import Refine.SeedEngineFirm.Proof.Dispute.AnswerLevels
import Refine.SeedEngineFirm.Proof.Dispute.Asks
/-! # A preparer's answers on cuts -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}
variable {a : answer.Own T} {o : Own R} {known : asks.Public T} {H : Type} {J : Held H} {held : H}

theorem mapM_snoc {α β : Type} {f : α → Option β} {l : List α} {z : List β} (h : l.mapM f = some z) (x : α) :
    (l ++ [x]).mapM f = (f x).map fun y => z ++ [y] := by
  rw [List.mapM_append, h]
  cases e : f x <;> simp [e]
theorem mapM_none {α β : Type} {f : α → Option β} {l : List α} {x : α} (m : x ∈ l) (h : f x = none) : l.mapM f = none := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.1 m with rfl | m
    · simp [h]
    · rw [ih m]; cases f y <;> rfl
variable (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (hh : IsHeld C v.toSeen J held o.carried) {s : sums.Sum T} {y : Sum R} (hs : IsSum C s y)
  (ok : y.Ok C v.toSeen)
include h hc hh hs ok
theorem cut_parts (ends : Slice Usize) (h0 : ends.val ≠ []) (hl : ends.val.length ≤ 100) (hp : (nats ends.val).Pairwise (· ≤ ·))
    (he : ∀ n ∈ nats ends.val, n ≤ y.terms.length) : answer.parts I J u cache held s ends ⦃ r =>
      r.map (bytes ·.val) = ((between (nats ends.val)).mapM (part C v o y)).map (·.flatMap (C.put True)) ⦄ := by
  have pos := List.length_pos_iff.2 h0
  unfold answer.parts
  step as ⟨n, hn⟩
  have bl : (between (nats ends.val)).length = n.val := by simp [between] at hn ⊢; omega
  refine span_loop stepsSize _ (fun k r => ∃ z, ((between (nats ends.val)).take k).mapM (part C v o y) = some z ∧ z.length = k ∧ Put C r z) _ _ _ _
    ⟨[], rfl, rfl, put_new⟩ ?_ ?_
  · rintro k it it' r - lt e ⟨z, g1, g2, g3⟩
    simp at hn
    simp only [answer.parts_loop.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    step as ⟨k', e'⟩
    step as ⟨q', eq⟩
    have eb : (between (nats ends.val))[k.val]'(by omega) = (p.val, q'.val) := by simp [between, nats, ep, eq, e']
    have le : p.val ≤ q'.val := by
      have := List.pairwise_iff_getElem.1 hp k.val k'.val (by simp; omega) (by simp; omega) (by omega)
      simpa [nats, ep, eq] using this
    refine spec_bind (sum_part h.toOn h.stored hc hh hs ok p q' le (he _ (eq ▸ List.mem_map_of_mem (List.getElem_mem _)))) fun t ht => ?_
    generalize e2 : part C v o y (p.val, q'.val) = w at ht
    cases ht with
    | none =>
      simp only [branch_none, bind_tc_ok, from_residual_eq]
      exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [mapM_none (List.getElem_mem (show k.val < _ by omega)) (eb ▸ e2)]; rfl⟩)
    | some ht =>
      simp only [branch_some, bind_tc_ok]
      refine spec_bind (g3.one h.laws (by omega) ht) fun r' g4 => (spec_ok _).2 (.inl ⟨_, rfl, _, ?_, by simp [g2], g4⟩)
      rw [List.take_succ_eq_append_getElem (by omega), mapM_snoc g1, eb, e2]; rfl
  · rintro it it' r e ⟨z, g1, -, g3⟩
    simp only [answer.parts_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [bl])] at g1
    exact (spec_ok _).2 ⟨_, rfl, by rw [g1, Option.map_some, g3.1]; rfl⟩
omit hs ok in
theorem lane_spec (x : Read) (hx : Named C v.toSeen (atOf x)) (r : alloc.vec.Vec U8) (hr : r.val.length < 2 ^ 60) :
    answer.lane I J u cache held x r ⦃ p r' => match (value C v o (atOf x)).map (C.put (WholeAt v.P (atOf x))) with
      | none => p = false
      | some z => p = true ∧ bytes r'.val = bytes r.val ++ z ∧ z.length ≤ 1312 ⦄ := by
  have L := h.laws
  have T := h.framed.terms
  unfold answer.lane
  simp only [L.rings.1, L.rings.2, bind_tc_ok]
  refine spec_bind h.toOn.base fun base hb => ?_
  cases x with
  | Lane w i =>
    simp only [alloc.vec.Vec.index_slice_index, whole_eq, bind_tc_ok]
    refine spec_bind (point_spec h.toOn h.stored hc w i hx.1 hx.2.1 hx.2.2) fun z hz => spec_bind (h.sees.1 ▸ node_at w hx.1) fun n en => ?_
    rw [h.sees.1] at en
    subst en
    refine spec_bind (value_put L T hb (hz.near L T hb) _ (by simp) r hr) fun r' ⟨e1, e2⟩ => (spec_ok _).2 ⟨rfl, e1, ?_⟩
    exact e2 ▸ size_le L _
  | Carried n =>
    refine spec_bind (carried_spec h.toOn hh n hx.2) fun t ht => ?_
    simp only [atOf, value, WholeAt]
    generalize o.carried n.val = w at ht
    cases ht with
    | none => exact (spec_ok _).2 rfl
    | some ht => exact spec_bind ((L.smalls T base hb).put _ _ r ht hr) fun r' ⟨e1, e2⟩ => (spec_ok _).2 ⟨rfl, e1, e2 ▸ size_le L _⟩
theorem cut_lanes (p z : Usize) (h1 : p.val ≤ z.val) (h2 : z.val ≤ y.terms.length) (h3 : z.val - p.val ≤ 81) :
    answer.lanes I J u cache held s (p, z) ⦃ r => r.map (bytes ·.val) =
      ((range' y.terms p.val z.val).mapM fun x => (value C v o x.1).map (C.put (WholeAt v.P x.1))).map List.flatten ⦄ := by
  refine span_loop stepsSize _ (fun k r => ∃ l, ((range' y.terms p.val k).mapM fun x => (value C v o x.1).map (C.put (WholeAt v.P x.1))) = some l ∧
    bytes r.val = l.flatten ∧ r.val.length ≤ 1312 * (k - p.val)) _ _ _ _ ⟨[], by simp [range'], rfl, by simp⟩ ?_ ?_
  · rintro k it it' r le lt e ⟨l, g1, g2, g3⟩
    have hk : k.val < y.terms.length := by omega
    simp only [answer.lanes_loop.body, e, bind_tc_ok]
    refine spec_bind (sum_term h.words h.laws hs ok k hk) ?_
    rintro ⟨x, c⟩ ⟨ex, -⟩
    refine spec_bind (lane_spec h hc hh x (ex ▸ ok.2 _ (List.getElem_mem hk)) r (by omega)) ?_
    rintro ⟨f, r'⟩ g
    rw [ex] at g
    cases e2 : (value C v o y.terms[k.val].1).map (C.put (WholeAt v.P y.terms[k.val].1)) with
    | none =>
      rw [e2] at g
      obtain rfl : f = false := g
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [mapM_none (x := y.terms[k.val]) (by rw [range'_append _ (show p.val ≤ k.val + 1 by omega) lt, range'_succ _ le hk]; simp) e2]; rfl
    | some w =>
      rw [e2] at g
      obtain ⟨rfl, e3, e4⟩ : f = true ∧ bytes r'.val = bytes r.val ++ w ∧ w.length ≤ 1312 := g
      refine (spec_ok _).2 (.inl ⟨_, rfl, l ++ [w], by rw [range'_succ _ le hk, mapM_snoc g1, e2]; rfl, by rw [e3, g2]; simp, ?_⟩)
      rw [← bytes_length, e3, List.length_append, bytes_length]; omega
  · rintro it it' r e ⟨l, g1, g2, -⟩
    simp only [answer.lanes_loop.body, e, bind_tc_ok]
    rw [max_eq_right h1] at g1
    exact (spec_ok _).2 ⟨_, rfl, by rw [g1, Option.map_some, g2]; rfl⟩
omit h hc hh hs ok

theorem cut_spec [X : Ext] {aes} (A : Aes X aes) (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (hk : IsPublic C known v)
    (ho : IsOuter J.OuterInst held v.toSeen) (hh : IsHeld C v.toSeen J held o.carried) (n : Array Usize 5#usize) :
    answer.cut I J u cache held known n ⦃ r c k => let n (i : ℕ) := (nats n.val)[i]!
      r.map (bytes ·.val) = (sumOf C v (n 0) (n 1) (n 2)).bind (fun S => onCut C v o S (n 3) (n 4)) ∧ IsCache c v.toSeen ∧ IsPublic C k v ⦄ := by
  have P81 : asks.PARTS.val = 81 := by unfold asks.PARTS; rfl
  obtain ⟨m0, m1, m2, m3, m4, en⟩ : ∃ a b c d e, n.val = [a, b, c, d, e] := by
    have hl : n.val.length = 5 := n.property
    generalize n.val = l at hl
    match l, hl with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  unfold answer.cut
  step as ⟨n0, e0⟩
  step as ⟨n1, e1⟩
  step as ⟨n2, e2⟩
  step as ⟨p, e3⟩
  step as ⟨z, e4⟩
  simp only [en, List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2 e3 e4
  subst e0 e1 e2 e3 e4
  refine spec_bind (public_sum A h.toOnTest hk hc ho _) ?_
  rintro ⟨r, k, c⟩ ⟨g1, g2, g3, g4⟩
  rw [show (Array.make 3#usize [n0, n1, n2] : Array Usize 3#usize).val = [n0, n1, n2] by simp] at g1 g2
  simp only [en, nats, List.map_cons, List.map_nil, List.getElem!_cons_zero, List.getElem!_cons_succ] at g1 g2 ⊢
  generalize sumOf C v n0.val n1.val n2.val = S at g1 g2 ⊢
  cases g1 with
  | none =>
    simp only [uncurry_apply_pair, branch_none, bind_tc_ok, from_residual_eq]
    exact (spec_ok _).2 ⟨rfl, g4, g3⟩
  | @some s y g1 =>
  have ok := g2 y rfl
  simp only [uncurry_apply_pair, branch_some, bind_tc_ok, Option.bind_some, onCut]
  split
  · exact (spec_ok _).2 ⟨by rw [if_neg (by scalar_tac)]; rfl, g4, g3⟩
  refine spec_bind (sum_len h.words h.laws g1 ok.1) fun i hi => ?_
  split
  · exact (spec_ok _).2 ⟨by rw [if_neg (by scalar_tac)]; rfl, g4, g3⟩
  have lt : p.val < z.val := by scalar_tac
  have le : z.val ≤ y.terms.length := by scalar_tac
  rw [if_pos ⟨lt, le⟩]
  step as ⟨d, ed⟩
  split
  · rw [if_pos (by scalar_tac)]
    obtain ⟨c1, c2, -⟩ := cuts_facts lt
    have := ok.1
    refine spec_bind (cuts_spec h.words p z lt (by omega)) fun e he => ?_
    refine spec_bind (cut_parts h g4 hh g1 ok e.deref (by intro k; simp at k; simp [← he, k] at c2) (by rw [deref_val, ← nats_length, he]; omega)
      (by rw [deref_val, he]; exact c1.imp le_of_lt) (by rw [deref_val, he]; exact fun n m => (cuts_le lt n m).trans le)) fun r g => ?_
    rw [deref_val, he] at g
    exact (spec_ok _).2 ⟨g, g4, g3⟩
  · rw [if_neg (by scalar_tac)]
    exact spec_bind (cut_lanes h g4 hh g1 ok p z lt.le le (by scalar_tac)) fun r g => (spec_ok _).2 ⟨g, g4, g3⟩

end Refine.SeedEngineFirm.Dispute
