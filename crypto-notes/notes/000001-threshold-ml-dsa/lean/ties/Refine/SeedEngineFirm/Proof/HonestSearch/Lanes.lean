import Refine.SeedEngineFirm.Proof.HonestSearch.LanesBits
import Refine.SeedEngineFirm.Proof.HonestSearch.GapSums
import Refine.SeedEngineFirm.Proof.HonestSearch.Stood
import Refine.SeedEngineFirm.Proof.Trace.Claims
/-! # Each lane that a search cuts is its sum -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof.Safe Refine.SeedEngineFirm.Proof.Bridge
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset hiding fold
open Refine.SeedEngineFirm.Proof.Trace (lin affine_eq lin_set lin_zero)
variable {b : Seen} {s : store.Store} {m : Mem} {w i : ℕ} {g : Bytes} {χ : ℕ → Expo} {d : Dealer} {z : Linked}

/-! ## The tree -/
theorem stage_affine (c₀ : K) (coin : ℕ → K) (n : ℕ) : ∀ i, 2 * i ≤ n → ∃ u t, ∃ (f : ℕ → K) (c : K), ∀ v : List K,
    Stage.afterAt first c₀ (pair v) coin i = ⟨u, t, c + ∑ j ∈ range n, f j * v.getD j 0⟩
  | 0, _ => ⟨[], [], 0, c₀, fun v => by simp [Stage.afterAt]⟩
  | i + 1, h => by
    obtain ⟨u, t, f, c, e⟩ := stage_affine c₀ coin n i (by omega)
    have two (x y : K) (v : List K) : ∑ j ∈ range n, ((if j = 2 * i then x else 0) + if j = 2 * i + 1 then y else 0) * v.getD j 0 =
        x * v.getD (2 * i) 0 + y * v.getD (2 * i + 1) 0 := by
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range]
      rw [if_pos (by omega), if_pos (by omega)]
    by_cases k : u.length ≤ t.length
    · refine ⟨putAt first t (coin i), [], fun j => (if j = 2 * i then 1 + coin i else 0) + if j = 2 * i + 1 then coin i else 0, 0, fun v => ?_⟩
      rw [Stage.afterAt, e, Stage.stepAt, if_pos (by exact k), two]
      congr 1; simp only [pair]; ring
    · refine ⟨u, t ++ [coin i], fun j => f j + ((if j = 2 * i then u.getD t.length 0 + coin i else 0) +
        if j = 2 * i + 1 then u.getD t.length 0 + coin i ^ 2 else 0), c, fun v => ?_⟩
      rw [Stage.afterAt, e, Stage.stepAt, if_neg (by exact k)]
      congr 1
      rw [sum_congr rfl fun j _ => add_mul (f j) _ _, sum_add_distrib, two]; simp only [pair]; ring
theorem claim_at {P : Plan} {x : Mem} (h : 2 * i ≤ d.depth.val * (d.depth.val + 1)) (v : List K) : let c := Trace.claimAt P g χ x d i
    c.1.length = d.depth.val * (d.depth.val + 1) ∧ (Trace.stageOn P g χ x d v i).c = lin c.1 v + c.2 ∧
      (Trace.stageOn P g χ x d v i).u = (Trace.stageOn P g χ x d [] i).u := by
  obtain ⟨u, t, f, c, e⟩ := stage_affine (claimOf χ d (noteAt P x)) (linkCoin g d.owner.val (pair (replyAt P x d.list.val).ks)) _ i h
  have l : ∀ v, lin ((List.range (d.depth.val * (d.depth.val + 1))).map f) v = ∑ j ∈ range (d.depth.val * (d.depth.val + 1)), f j * v.getD j 0 :=
    fun v => by rw [lin, List.length_map, List.length_range]; exact sum_congr rfl fun j hj => by simp [mem_range.1 hj]
  rw [Trace.claimAt, affine_eq (F := (List.range (d.depth.val * (d.depth.val + 1))).map f) (c := c) (by simp) fun v => by rw [Trace.stageOn, e, l]]
  simp only [Trace.stageOn, e, l]
  exact ⟨by simp, add_comm .., trivial⟩
theorem two_parts (n : ℕ) : 2 * SeedEngine.parts n = n * (n + 1) := by
  unfold SeedEngine.parts; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
theorem ending_lt {k n : ℕ} (h : k < n) : 2 * ending k + 1 < n * (n + 1) := by
  have := two_parts k
  have := Nat.mul_le_mul (show k + 1 ≤ n from h) (show k + 2 ≤ n + 1 by omega)
  unfold ending; nlinarith
/-- A sum over the lanes of runs, run by run. -/
theorem run_cells {α β : Type} (l : List α) (f : α → List β) (F : ℕ → β → K) : ((l.flatMap f).mapIdx F).sum =
    (l.zipIdx.map fun r => ((f r.1).mapIdx fun a => F ((((l.take r.2).map fun a => (f a).length).sum) + a)).sum).sum := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.flatMap_append, List.mapIdx_append, List.sum_append, ih, List.zipIdx_append, List.map_append, List.sum_append]
    congr 1
    · exact congrArg List.sum (List.map_congr_left fun r hr => by rw [List.take_append_of_le_length (List.mem_zipIdx' hr).1.le])
    · simp [List.length_flatMap, Nat.add_comm]
theorem range_sumK (n : ℕ) (f : ℕ → K) : ((List.range n).map f).sum = ∑ a ∈ range n, f a := rfl
theorem idx_sum {β : Type} (n : ℕ) (f : ℕ → β) (F : ℕ → β → K) : (((List.range n).map f).mapIdx F).sum = ∑ a ∈ range n, F a (f a) := by
  rw [← range_sumK, show ((List.range n).map f).mapIdx F = (List.range n).map fun a => F a (f a) from
    List.ext_getElem (by simp) fun j _ _ => by simp]
theorem runs_facts {P : Plan} : List.Forall₂ (fun (r : ℕ × (ℕ → Expo)) (w : ℕ) => r.1 ∈ leafWires P d ∧ (w = 0 → ∀ a, r.2 a = 0))
    (runs P z χ d) (Trace.weights P d) := by
  refine List.rel_append ?_ ?_
  · refine List.rel_flatMap (R := fun a c => a = c ∧ a ∈ nats d.numbers.val) (List.forall₂_same.2 fun _ h => ⟨rfl, h⟩) ?_
    rintro a _ ⟨rfl, ha⟩
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun c hc => ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hc⟩), fun e _ => by simp [e]⟩
  · refine List.rel_flatMap (R := fun a c => a = c ∧ a ∈ d.sums.val) (List.forall₂_same.2 fun _ h => ⟨rfl, h⟩) ?_
    rintro a _ ⟨rfl, ha⟩
    exact .cons ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, by simp⟩), nofun⟩
      (.cons ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, by simp⟩), nofun⟩ .nil)
/-- The value of a spread on the points. -/
def spreadAt (b : Seen) (y : Trace.Spread) : K := (y.1.map fun a => ∑ k ∈ range a.2.length, a.2.getD k 0 * bitPoint b (a.1, k)).sum + y.2
theorem AllMoved.rows (E : AllMoved b s) (K' : LinkOk b.P) (o : OwnLate b.P) (R : Proof.Bridge.Rowed b.P z g χ b.x) (hi : i < (node b.P w).count.val) {y}
    (e : Trace.lane b.P z g χ b.x w i = some y) : bitPoint b (w, i) = spreadAt b y := by
  obtain ⟨d, ed, rfl⟩ := Option.map_eq_some_iff.1 e
  have hd := List.mem_of_find?_eq_some ed
  have hw : Late b.P w := ⟨d, hd, by simpa [nats] using List.find?_some ed⟩
  obtain ⟨m, L, r1, r2⟩ := R
  obtain ⟨t1, t2, t3⟩ := r1 d hd
  have D := K'.dealers d hd
  obtain ⟨a1, a2, a3, a4⟩ := Proof.Bridge.late_at o z g χ m hd
  have lw := list_wire E.plan.1.toFramed D
  have st : ∀ j, stage b.P g χ m d j = Trace.stageOn b.P g χ b.x d (m.points (listWire b.P d)).ks j := fun j => by
    rw [stage, Trace.stageOn, L.reply t1, claimOf, claimOf, List.map_congr_left fun u hu => by rw [noteAt, ← L.reply (t2 u hu)]]; rfl
  have list : ∀ F : List K, F.length = d.depth.val * (d.depth.val + 1) → ∑ k ∈ range F.length, F.getD k 0 * bitPoint b (listWire b.P d, k) =
      lin F (m.points (listWire b.P d)).ks := fun F l => sum_congr rfl fun k hk => by
    rw [E.val L (.inr lw.2.1) (t3 _ (.head _)).1 (t3 _ (.head _)).2 (by rw [lw.2.2, ← l]; exact mem_range.1 hk)]
  rw [pt_there (r2 w hw ▸ rows_there o _ _ _ _ hw), r2 w hw]
  have one := (List.nodup_flatMap.1 o).1 d hd
  simp only [nats, List.map, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at one
  have spike : ∀ j < d.depth.val * (d.depth.val + 1), spreadAt b ([(listWire b.P d, (List.replicate (d.depth.val * (d.depth.val + 1)) 0).set j 1)], 0) =
      (m.points (listWire b.P d)).ks.getD j 0 := fun j hj => by
    simp only [spreadAt, List.map_singleton, List.sum_singleton, add_zero]
    rw [list _ (by simp), lin_set _ _ (by simpa using hj) (by simp [hj]), lin_zero, zero_add, one_mul]
  split
  · next c =>
    rcases c with rfl | rfl
    · rw [D.rows.1.1.2.2] at hi
      rw [a1, if_neg one.1.1, spike _ (by have := ending_lt hi; omega)]; simp [Vec.ks, hi, Batch.partOf, pair]
    · rw [D.rows.2.1.1.2.2] at hi
      rw [a2, if_pos rfl, spike _ (ending_lt hi)]; simp [Vec.ks, hi, Batch.partOf, pair]
  split
  · next c =>
    subst c
    rw [D.rows.2.2.1.1.2.2] at hi
    obtain ⟨c1, c2, -⟩ := claim_at (P := b.P) (x := b.x) (g := g) (χ := χ) (d := d) (i := ending i) (by have := ending_lt hi; omega) (m.points (listWire b.P d)).ks
    simp only [spreadAt, List.map_singleton, List.sum_singleton]
    rw [a3, list _ c1, ← c2, ← st]; simp [Vec.ks, hi]
  next c1 c2 =>
  obtain rfl : w = d.last.val := by have := List.find?_some ed; simp [nats] at this; tauto
  rw [D.rows.2.2.2.1.2.2] at hi
  obtain ⟨k1, k2, k3⟩ := claim_at (P := b.P) (x := b.x) (g := g) (χ := χ) (d := d) (two_parts _).le (m.points (listWire b.P d)).ks
  have leaves : ((leafCells b.P z χ d).mapIdx fun n c => if (node b.P c.1).slot.val = i then eqAt (stage b.P g χ m d (SeedEngine.parts d.depth.val)).u n *
      (gen ^ c.2.2.val + 1) * (m.points c.1).ks.getD c.2.1 0 else 0).sum = spreadAt b (
        (((runs b.P z χ d).zipIdx.filter fun r => (node b.P r.1.1).slot.val = i ∧ (Trace.weights b.P d)[r.2]! ≠ 0).map fun r =>
          (r.1.1, (List.range (node b.P r.1.1).count.val).map fun a => eqAt (Trace.stageOn b.P g χ b.x d [] (SeedEngine.parts d.depth.val)).u
            ((((runs b.P z χ d).take r.2).map fun a => 64 * Check.upto (node b.P a.1).count.val 64).sum + a) * (gen ^ (r.1.2 a).val + 1))), 0) := by
    rw [leafCells, run_cells, st, k3, spreadAt, add_zero, List.map_map, filter_sum]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    obtain ⟨lt, er⟩ := List.mem_zipIdx' hr
    have F := runs_facts (P := b.P) (d := d) (z := z) (χ := χ)
    obtain ⟨f1, f2⟩ := (List.forall₂_iff_get.1 F).2 r.2 lt (F.length_eq ▸ lt)
    simp only [List.get_eq_getElem, ← er] at f1 f2
    obtain ⟨n, wr⟩ := Link.leaf_is K' D f1
    obtain ⟨t, _, tz⟩ := t3 _ (.tail _ f1)
    have len := (ks_of tz (.inl wr.2.1) t).2
    rw [idx_sum]
    simp only [List.length_map, List.length_range, Function.comp, decide_eq_true_eq, Check.upto]
    by_cases sl : (node b.P r.1.1).slot.val = i
    swap; · simp [sl]
    simp only [sl, if_true, true_and, getElem!_pos (Trace.weights b.P d) r.2 (F.length_eq ▸ lt)]
    split
    · rw [← sum_subset (range_subset_range.2 (show (node b.P r.1.1).count.val ≤ _ by omega)) fun a _ ha => by
        rw [List.getD_eq_default _ _ (by rw [len]; simpa using ha), mul_zero]]
      exact sum_congr rfl fun a ha => by
        rw [E.val L (.inl wr.2.1) t ⟨_, tz⟩ (mem_range.1 ha)]; simp [mem_range.1 ha]
    · next n0 => exact sum_eq_zero fun a _ => by simp [f2 (not_not.1 n0) a, CharTwo.add_self_eq_zero]
  rw [a4, show (Vec.k ((List.range b.P.terms.slots.val).map (lastPart b.P z g χ m d))).ks.getD i 0 = lastPart b.P z g χ m d i by simp [Vec.ks, hi],
    lastPart, leaves]
  unfold Trace.last
  dsimp only
  split
  · simp only [spreadAt, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [list _ k1, st, k2]; ring
  · simp

/-! ## The field -/
theorem link_early {P : Plan} (h : FirmOk P) {l : Link} (hl : l ∈ P.link) : l.after.val + 5 < rounds P := by
  have b := in_batch h hl
  obtain ⟨e1, e2, -⟩ := batch_tally h b
  have T := tally_ok h (c := 0) (by omega)
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ T.rings.1
  have := ((batch_of h b).flow.link l hl).1
  have := congrArg (·.val) ((T.tests t ht).weighed.2 b)
  have := (T.tests t ht).weighed.1
  omega
theorem lanes_k {v : View K} {o : Own K} (E : AllMoved v.toSeen s) (ol : OwnLate v.P)
    (M : ∀ w < v.P.nodes.val.length, Unfolds v.P w → (v.x.points w).There ∧ Made v.P v.x w)
    (R : ∀ L ∈ v.P.link, ∀ y ∈ v.link, Proof.Bridge.Rowed v.P y.1 (v.views (L.after.val + 3)) y.2 v.x) (hw : w < v.P.nodes.val.length)
    (hi : i < (node v.P w).count.val) (n : (node v.P w).op ≠ .Given ∨ v.P.own_wires.val ≤ w) {S} (e : expand (deadK (deg v.P)) v w i = some S) :
    point (deadK (deg v.P)) v.toSeen w i = whole (deadK (deg v.P)) v o S + S.constant := by
  unfold expand at e
  dsimp only at e
  split at e
  · split at e <;> cases e
    rename_i c
    rw [whole_of_lanes fun a ha => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha; exact ⟨_, _, rfl⟩]
    refine (E.ends M (w + 1) (w, i) (by omega) ⟨hw, hi, c.1⟩).trans ?_
    simp only [unfolded, List.map_map, Function.comp_def, value, Option.getD_some, one_mul]
    rw [((List.mergeSort_perm _ _).map _).sum_eq, CharTwo.natCast_eq_mod]
    exact congrArg (· + _) (odd_sum _ (bitPoint v.toSeen)).symm
  rw [if_pos (n.resolve_left ‹_›)] at e
  obtain ⟨y, ey, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨L, eL, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨q, eq, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [whole_of_lanes fun a ha => by
    obtain ⟨u, -, k⟩ := List.mem_flatMap.1 ha; obtain ⟨j, -, rfl⟩ := List.mem_mapIdx.1 k; exact ⟨_, _, rfl⟩]
  refine (E.rows (link_ok E.plan.1 eL) ol (R L eL y ey) hi eq).trans ?_
  rw [spreadAt, List.map_flatMap, flat_sumK]
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun a _ => ?_)) rfl
  rw [← range_sumK]
  exact congrArg List.sum (List.ext_getElem (by simp [deadK, fieldK, Check.checkK, Vec.ks]) fun j h1 _ => by
    simp at h1; simp [value, bitPoint, deadK, fieldK, Check.checkK, Vec.ks, h1])
theorem faithful_lanes {R T : Type} [CommRing R] {C : Dead R T} (W : Words64) {X : Ext} {aes} (A : Aes X aes) (al : Aligns X) {d : Dying}
    (h : GivenOnce aes { d.x with asked := some 0 }) (ek : Either d.k) (sr : d.Searched) (ow : Owed d) (o1 : OwnWires d.b.P) (o2 : OwnLate d.b.P)
    (K : Known d.b.P C) (i : ℕ) {o : Own R} (hr : ReadsHold C (viewIn C d.b i) o) : ∀ w j, ∀ S ∈ sumOf C (viewIn C d.b i) 3 w j,
      shownOf d.b.P w = none → point C d.b w j = whole C (viewIn C d.b i) o S + S.constant := fun w j S eS _ => by
  by_cases own : (node d.b.P w).op = .Given ∧ w < d.b.P.own_wires.val
  · exact hr.2.1 w own.2 own.1 j S eS
  have r := h.reached
  obtain ⟨ok, -⟩ := opened W X aes A al d r ek sr ow
  have safe := SeedEngineFirm.Proof.safeFirm_holds W X aes A al
  obtain ⟨-, ⟨c, act⟩, -⟩ := safe _ r
  have fo := ok.rules.1.plan.1
  have run := ok.rules.1.plan.2.1
  obtain ⟨e1, e2, e3, e4, e5⟩ := ok.seen
  obtain ⟨ns, ph⟩ := now_eq sr.2.1 nofun
  have L : Live { d.x with asked := some 0 } := ⟨ns, e1 ▸ run, .inr (.inr (.inr ph))⟩
  have cl := reached_clean (fun x rx w hw => let ⟨_, ⟨_, a⟩, _⟩ := safe x rx; ⟨_, a.store.point hw⟩) h L (once_of (e1 ▸ fo) (e1 ▸ o1)) (e1 ▸ o2)
  have bt := batch_tally fo run
  have rp := ((reached_held r).2 ns (e1 ▸ run)).2.2 (.inr (.inr ph)) sr.2.2.2.1
  have dn : rounds d.b.P ≤ d.x.done + 1 := e1 ▸ act.logs.1 ▸ rp.views.1
  have E : AllMoved d.b c.store := ⟨⟨fo, run⟩, fun p hp a ha => e2 ▸ (reached_settled r L).2.2 p (e1 ▸ hp) (by
    have := bt.2.2.2 p hp; show (step d.x.plan p).round.val ≤ d.x.done; rw [← e1]; omega) a (e1 ▸ ha), stands (d := d.ask (some 0)) act (ok.ask _)⟩
  simp only [sumOf, show ¬ (3 ≤ 1) by omega, show ¬ (3 = 2) by omega, if_false, if_true, Option.mem_def, Option.ite_none_right_eq_some] at eS
  obtain ⟨⟨hw, hj, cls, -⟩, eS⟩ := eS
  have n : (node d.b.P w).op ≠ .Given ∨ d.b.P.own_wires.val ≤ w := by by_contra c; push Not at c; exact own c
  have zero : C.cls = 0 := by
    rw [← cls]
    unfold expand at eS
    dsimp only at eS
    split at eS
    · split at eS <;> cases eS
      rename_i c; exact congrArg classOf c.1
    rw [if_pos (by exact n.resolve_left ‹_›)] at eS
    obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 eS
    obtain ⟨l, hl, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨q, e, -⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨u, e, -⟩ := Option.map_eq_some_iff.1 e
    have D := ((link_ok fo hl).dealers u (List.mem_of_find?_eq_some e)).rows
    have := List.find?_some e
    simp only [nats, List.map, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [congrArg classOf D.1.1.2.1, congrArg classOf D.2.1.1.2.1, congrArg classOf D.2.2.1.1.2.1, congrArg classOf D.2.2.2.1.2.1]
  cases K <;> try cases zero
  refine lanes_k (v := viewIn _ d.b i) E o2 (fun u hu un => ?_) (fun l hl y hy => ?_) hw hj n eS
  · have t := ok.rules.2 u hu
    rw [show Dispute.maskOf d.b.P u = none from un.unmasked fo run] at t
    exact ⟨t, by have := cl.sums u (e1 ▸ hu) (e1 ▸ un) (e2 ▸ t); rw [← e1, ← e2] at this; exact this⟩
  · obtain ⟨z, -, k⟩ := cl.link (by simp [ph]) l (e1 ▸ hl)
    have late := link_early fo hl
    have sb : l.after.val + 4 < Proof.Bridge.sentBy { d.x with asked := some 0 } := lt_of_lt_of_le (show _ < d.x.done by omega) (by unfold Proof.Bridge.sentBy; split <;> simp)
    have k1 := (k.weights (by show _ ≤ d.x.done; omega)).2
    have k2 := (k.coin (by omega)).2.1
    have k3 := k.rows sb
    have ey : d.b.link = some y := hy
    rw [ow.seen.2.2.2.2.2, if_pos (by rw [show d.b.P.link = some l from hl]; rfl), Trace.drawn, e1, e2, e3] at ey
    rw [show linkWeigh d.x.plan d.x.rid ⟨[], [], none⟩ d.x.mem = _ from k1, Option.bind_some] at ey
    split at ey <;> cases ey
    have lv : l.after.val + 3 < d.views.val.length := by rw [← List.length_map (bytes ·.val), e4]; exact k2
    show Proof.Bridge.Rowed d.b.P _ (d.b.views (l.after.val + 3)) _ d.b.x
    rw [e5 _ lv, e1, e2, show Slots.view d.views (l.after.val + 3) = d.x.views[l.after.val + 3]! by
      rw [Slots.view, ← e4, getElem!_pos _ _ (by simpa using lv), getElem!_pos (d.views.val.map (bytes ·.val)) _ (by simpa using lv)]; simp]
    exact k3

end Refine.SeedEngineFirm.Dispute
