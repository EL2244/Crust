import Refine.SeedEngineFirm.Proof.SearchEnds.Base
import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeOpened
import Refine.SeedEngineFirm.Proof.Dispute.Unfold
import Refine.SeedEngineFirm.Proof.Dispute.Expand
/-! # The descent from a lane ends -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}

/-! ## Wires -/
/-- A wire of the link that the engine gives. -/
def Late (P : Plan) (w : ℕ) : Prop := ∃ d ∈ dealers P, w ∈ nats [d.left, d.right, d.claims, d.last]
theorem Setting.linked (h : Setting C I v len log A) {d} (hd : d ∈ dealers v.P) : v.P.link.isSome ∧ LinkOk v.P ∧ v.link.isSome := by
  have s : v.P.link.isSome := by
    cases e : v.P.link with
    | none => simp [dealers, e] at hd
    | some _ => rfl
  have a := h.batch.link
  have b := h.rules.link
  rw [if_pos s] at a b
  exact ⟨s, a.1, b.1⟩
theorem shown_some (h : Setting C I v len log A) {w} (hw : w < v.P.nodes.val.length) (o : (node v.P w).op = .Shown) : (shownOf v.P w).isSome := by
  obtain ⟨p, hp, a, ha, e, -⟩ := (SeedEngineFirm.Proof.Safe.flows h.firm).shown w hw o
  have out : (step v.P p).out.isSome := by
    rcases SeedEngineFirm.Proof.Safe.mem_moves.1 ha with k | k
    exacts [by rw [k.2]; rfl, k.2.1]
  obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 out
  obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 (Safe.out_facts (h.framed.steps p hp) ex).2.1
  rw [shownOf, Option.isSome_map, List.getLast?_isSome]
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨SeedEngineFirm.Proof.Bridge.mem_given.2 ⟨p, hp, a, ha, u, eu, rfl⟩, by simpa using e⟩)
theorem whole_ring {bits r} (hr : FirmRing bits r) (w : IsWhole r) : WholeRing r := by
  rcases hr with (rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨n, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> first | exact w.elim | simp [WholeRing, Full.Whole]
theorem late_ring (h : Setting C I v len log A) {w} (l : Late v.P w) : (node v.P w).ring = .K := by
  obtain ⟨d, hd, m⟩ := l
  obtain ⟨r1, r2, r3, r4⟩ := ((h.linked hd).2.1.dealers d hd).rows
  simp only [nats, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  exacts [r1.1.2.1, r2.1.2.1, r3.1.2.1, r4.1.2.1]
theorem not_second (h : Setting C I v len log A) {w} (hw : w < v.P.nodes.val.length) (G a) : (node v.P w).op ≠ .Second G a := fun o => by
  obtain ⟨-, -, -, -, k⟩ := h.framed.nodes w hw
  simp only [o] at k
  have := h.firm.draw.2 (region v.P G.val) (by rw [region, getElem!_pos v.P.regions.val _ k.1]; exact List.getElem_mem _)
  rcases k.2.2.2.2.2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e] at this
/-- A wire is shown, basic, given by the caller, a sum of bits, or given by the link. -/
theorem kinds (h : Setting C I v len log A) {w} (hw : w < v.P.nodes.val.length) : ((shownOf v.P w).isSome ∨ Basic v.P w) ∨
    ((node v.P w).op = .Given ∧ w < v.P.own_wires.val ∧ ¬ IsWhole (node v.P w).ring) ∨
    ((node v.P w).op ≠ .Given ∧ (node v.P w).ring = .Bit ∧ ∀ x i, (down v.P x w i).isSome) ∨
    (node v.P w).op = .Given ∧ v.P.own_wires.val ≤ w ∧ Late v.P w := by
  obtain ⟨-, -, -, -, k⟩ := h.framed.nodes w hw
  have T := h.batch.search.plain.2.2 w
  cases o : (node v.P w).op <;> simp only [o] at k
  case Drawn G a => exact .inl (.inr (.inl ⟨G, a, by simp only [o]⟩))
  case Second G a => exact absurd o (not_second h hw G a)
  case Low a => exact .inl (.inr (.inl (by simpa only [o] using (T (h.ordered.low w hw a o)).2.1 a o)))
  case Given =>
    by_cases c : w < v.P.own_wires.val
    · exact .inr (.inl ⟨rfl, c, fun x => ((T c).1 o).1 (whole_ring (h.firm.rings.2 _ (node_mem hw)) x)⟩)
    · obtain ⟨d, hd, m⟩ := (h.ordered.slotted.given w (List.mem_filter.2 ⟨List.mem_range.2 hw, by simpa using o⟩)).resolve_left c
      exact .inr (.inr (.inr ⟨rfl, not_lt.1 c, d, hd, m⟩))
  case Shown => exact .inl (.inl (shown_some h hw o))
  case OfSet U => exact .inl (.inr (.inr ⟨U, by simp only [o]⟩))
  case Zero => exact .inr (.inr (.inl ⟨nofun, k, fun _ _ => by simp only [down, o, Option.isSome_some]⟩))
  all_goals exact .inr (.inr (.inl ⟨nofun, k.1, fun _ _ => by simp only [down, o, Option.isSome_some]⟩))
theorem cost_le (P : Plan) (a : At) : cost P a ≤ 23 := by
  cases a <;> simp only [cost]
  · split_ifs <;> omega
  · omega
theorem cost_zero {P : Plan} {w i} (c : (shownOf P w).isSome ∨ Basic P w) : cost P (.lane w i) = 0 := if_pos c
theorem cost_bit {P : Plan} {w i} (c : (node P w).ring = .Bit) : cost P (.lane w i) ≤ 15 := by
  simp only [cost, c]
  split_ifs <;> simp_all
theorem cost_given {P : Plan} {w i} (c : (node P w).op = .Given ∧ w < P.own_wires.val) : cost P (.lane w i) ≤ 6 := by
  simp only [cost, if_pos c]
  split_ifs <;> omega
theorem cost_narrow (h : Setting C I v len log A) {w i} (hw : w < v.P.nodes.val.length) (r : ¬ IsWhole (node v.P w).ring) :
    cost v.P (.lane w i) ≤ 15 := by
  rcases kinds h hw with c | c | c | c
  exacts [cost_zero c ▸ Nat.zero_le _, (cost_given ⟨c.1, c.2.1⟩).trans (by omega), cost_bit c.2.1, (r (late_ring h c.2.2 ▸ trivial)).elim]

/-! ## Claims that fit -/
/-- The factor under which claims on a lane must fit. -/
def scale (R : Type) [CommRing R] (P : Plan) (w : ℕ) : R := match (node P w).ring with
  | .Z n => 2 ^ (firmBits P - held P n.val)
  | _ => 1
theorem fitsAt_iff {w i y} : FitsAt C v (.lane w i) y ↔ Fits C v (y.map (scale R v.P w * ·)) := by
  simp only [FitsAt, scale]
  cases (node v.P w).ring <;> simp
theorem scale_plain {P : Plan} {w} (h : ∀ n, (node P w).ring = .Z n → firmBits P ≤ held P n.val) : scale R P w = 1 := by
  unfold scale
  split
  · next n e => rw [Nat.sub_eq_zero_of_le (h n e), pow_zero]
  · rfl
theorem fitsAt_plain {w i y} (h : ∀ n, (node v.P w).ring = .Z n → firmBits v.P ≤ held v.P n.val) : FitsAt C v (.lane w i) y ↔ Fits C v y := by
  simp [fitsAt_iff, scale_plain h]
theorem fits_mul (h : Setting C I v len log A) {y} (hy : ByRank v.P y) (k : Fits C v y) (a : R) : Fits C v (y.map (a * ·)) := by
  simpa using fits_map h.alg h.staffed hy k a 0
theorem fits_shift (h : Setting C I v len log A) {y} (hy : ByRank v.P y) (e c : R) (k : Fits C v ((y.map (· - c)).map (e * ·))) :
    Fits C v (y.map (e * ·)) := by
  have := fits_map h.alg h.staffed (by simpa [ByRank] using hy) k 1 (e * c)
  simpa [Function.comp_def, mul_sub] using this
/-- A term on a lane whose points are held in all bits. -/
theorem leaf_plain (h : Setting C I v len log A) {w i c} (a : R) (ha : Named C v.toSeen (.lane w i))
    (p : ∀ n, (node v.P w).ring = .Z n → firmBits v.P ≤ held v.P n.val) (hc : cost v.P (.lane w i) ≤ c) : Leaf C v c (.lane w i, a) :=
  ⟨ha, fun _ hy k => fits_mul h hy ((fitsAt_plain p).1 k) a, hc⟩

/-! ## Cuts -/
theorem inv_cut {y} (e : W.wait = .sum y) (k : W.ask.kind = 2) (h : W.asked = preparers v.P ∧ ByRank v.P y ∧ ¬ Fits C v y ∧ W.ask.n[3]! < W.ask.n[4]! ∧
    ∃ S ∈ sumOf C v W.ask.n[0]! W.ask.n[1]! W.ask.n[2]!, W.ask.n[4]! ≤ S.terms.length ∧
      ∃ k c, W.ask.n[4]! - W.ask.n[3]! ≤ 81 ^ (k + 1) ∧ n + k + c ≤ 32 ∧ ∀ t ∈ S.terms, Leaf C v c t) : Inv C v n W := by
  simp only [Inv, e, k]; exact h
theorem good_cut (h : Setting C I v len log A) {kind a b y S k c} (e : sumOf C v kind a b = some S) (hy : ByRank v.P y) (no : ¬ Fits C v y)
    (hk : S.terms.length ≤ 81 ^ (k + 1)) (hn : n + 1 + k + c ≤ 32) (hl : ∀ t ∈ S.terms, Leaf C v c t) : Good C v n (cut C v W kind a b y) := by
  have hr : ByRank v.P (y.map (· - S.constant)) := (List.length_map _).trans hy
  have no' : ¬ Fits C v (y.map (· - S.constant)) := fun k => no (by simpa using fits_shift h hy 1 S.constant (fits_mul h hr k 1))
  simp only [cut, e, Option.elim_some]
  split
  · exact good_named fun z => no' (fits_of (s := 0) h.alg h.staffed ((Batch.OnCurve.zero ..).congr
      (fun j hj => (not_not.1 (names_zero z (rank_lt hj))).symm) rfl)).1
  · exact good_all h (by omega) (inv_cut rfl rfl ⟨rfl, hr, no', List.length_pos_iff.2 ‹_›, S, e, le_rfl, k, c, hk, by omega, hl⟩)

/-! ## Sums under a lane -/
theorem leaves_mem {P : Plan} {x : Mem} (h : Framed P) : ∀ n a, BitLane P a → ∀ b ∈ (leaves P x n a).1, BitLane P b ∧ down P x b.1 b.2 = none
  | 0, _, _, b, m => by simp [leaves] at m
  | n + 1, a, ha, b, m => by
    rw [leaves] at m
    cases e : down P x a.1 a.2 with
    | none =>
      rw [e] at m
      exact List.mem_singleton.1 m ▸ ⟨ha, e⟩
    | some d =>
      rw [e] at m
      obtain ⟨c, hc, m⟩ := List.mem_flatMap.1 m
      exact leaves_mem h n c (down_lt h ha.1 ha.2.1 e c hc).2 b m
theorem bits_ok (h : Setting C I v len log A) {w i} (ha : BitLane v.P (w, i)) (c : C.cls = 0) :
    (unfolded v w i : Sum R).terms.length ≤ 81 ^ 9 ∧ ∀ t ∈ (unfolded v w i : Sum R).terms, Leaf C v 6 t := by
  have all := leaves_mem (x := v.x) h.framed (w + 1) _ ha
  refine ⟨?_, fun t m => ?_⟩
  · rw [unfolded, List.length_map, List.length_mergeSort]
    exact (lanes_bound ((List.nodup_dedup _).filter _) fun a m => (all a (List.mem_dedup.1 (List.mem_of_mem_filter m))).1).trans
      (h.facts.wires.2.1.le.trans (by norm_num))
  · obtain ⟨a, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨b, d⟩ := all a (List.mem_dedup.1 (List.mem_of_mem_filter (List.mem_mergeSort.1 m')))
    refine leaf_plain h _ ⟨b.1, b.2.1, by rw [b.2.2, c]; rfl⟩ (fun n e => nomatch b.2.2.symm.trans e) ?_
    rcases kinds h b.1 with k | k | k | k
    exacts [cost_zero k ▸ Nat.zero_le _, cost_given ⟨k.1, k.2.1⟩, absurd (k.2.2 v.x a.2) (by simp [d]), nomatch b.2.2.symm.trans (late_ring h k.2.2)]
theorem lane_wires {P : Plan} (hl : LinkOk P) {y g χ x w i z} (e : Trace.lane P y g χ x w i = some z) :
    ∀ a ∈ z.1, (node P a.1).ring = .Bit ∨ ∃ d ∈ dealers P, a.1 = listWire P d := by
  obtain ⟨d, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  have m := List.mem_of_find?_eq_some e1
  have hd := hl.dealers d m
  have one (c : List K) : ∀ a ∈ [(listWire P d, c)], (node P a.1).ring = .Bit ∨ ∃ d ∈ dealers P, a.1 = listWire P d :=
    fun a ha => .inr ⟨d, m, by rw [List.mem_singleton.1 ha]⟩
  have wires : (runs P y χ d).map (·.1) = leafWires P d := by
    simp [runs, leafWires, numberWires, List.map_flatMap, Function.comp_def]
  have bits : ∀ a ∈ leafWires P d, (node P a).ring = .Bit := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨l, k, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨c, k', rfl⟩ := List.mem_map.1 ha
      exact ((Link.numbersOk hl (Link.nats_lt hd k)).2.2.2.1 c k').2.1
    · obtain ⟨s, k, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨-, -, s1, s2, -⟩ := hd.sums s k
      rcases List.mem_pair.1 ha with rfl | rfl
      exacts [s1.2.1, s2.2.1]
  have leaf (p : (ℕ × (ℕ → Expo)) × ℕ → Bool) (f : (ℕ × (ℕ → Expo)) × ℕ → List K) :
      ∀ a ∈ ((runs P y χ d).zipIdx.filter p).map fun r => (r.1.1, f r), (node P a.1).ring = .Bit ∨ ∃ d ∈ dealers P, a.1 = listWire P d := fun a ha => by
    obtain ⟨r, k, rfl⟩ := List.mem_map.1 ha
    exact .inl (bits r.1.1 (wires ▸ List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx (List.mem_of_mem_filter k))))
  split
  · exact one _
  split
  · exact one _
  unfold Trace.last
  dsimp only
  split
  exacts [fun a ha => (List.mem_append.1 ha).elim (leaf _ _ a) (one _ a), leaf _ _]
theorem values_le {P : Plan} (K' : Known P C) (l : List K) : (C.values (.k l)).length ≤ l.length := by
  cases K'
  exacts [le_rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _]
theorem link_ok (h : Setting C I v len log A) (hl : LinkOk v.P) {y g χ w i z} (e : Trace.lane v.P y g χ v.x w i = some z) (c : C.cls = 0) :
    let l : List (At × R) := z.1.flatMap fun a => (C.values (.k a.2)).mapIdx fun k f => (.lane a.1 k, f)
    l.length ≤ 81 ^ 8 ∧ ∀ t ∈ l, Leaf C v 15 t := by
  obtain ⟨-, o1, o2⟩ := lane_facts h.framed hl e
  refine ⟨?_, fun t m => ?_⟩
  · rw [List.length_flatMap]
    exact (List.sum_le_sum fun a _ => by simpa using values_le h.laws.known a.2).trans (o1.le.trans (by norm_num))
  · obtain ⟨a, ha, m⟩ := List.mem_flatMap.1 m
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 m
    obtain ⟨a1, a2, a3⟩ := o2 a ha
    refine leaf_plain h _ ⟨a1, a2 ▸ hk.trans_le (values_le h.laws.known _), a3.trans c.symm⟩ (fun n e => by rw [e] at a3; cases a3) ?_
    rcases lane_wires hl e a ha with b | ⟨d, hd, b⟩
    · exact cost_bit b
    · obtain ⟨p1, p2, -⟩ := (hl.dealers d hd).list
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, m⟩ := h.framed.steps _ p1
      simp only [p2] at m
      obtain ⟨_, o, -, -, eo, -, op, -⟩ := m.2.2.2
      rw [cost_zero (.inl (shown_some h a1 (by rwa [b, listWire, eo])))]
      omega
theorem reads_ok (h : Setting C I v len log A) {w i} (ha : Named C v.toSeen (.lane w i)) (o : (node v.P w).op = .Given) (own : w < v.P.own_wires.val)
    (nw : ¬ IsWhole (node v.P w).ring) {a} (m : a ∈ (v.reads w i).1) : Leaf C v 0 (a.1, small C a.2) := by
  obtain ⟨-, ok⟩ := (h.rules.reads w own i ha.2.1 o nw).2 a (.tail _ m)
  obtain ⟨x, b⟩ := a
  cases x with
  | carried k => exact ⟨⟨ok, w, i, ha.2.2, _, m, rfl⟩, fun y hy f => fits_mul h hy f _, le_rfl⟩
  | lane u k =>
    obtain ⟨e1, e2⟩ := h.reads w own i _ m u k rfl
    refine ⟨⟨ok.1, ok.2.1, ok.2.2.trans ha.2.2⟩, fun y hy f => ?_, (cost_zero (e1.symm.imp_left (shown_some h ok.1))).le⟩
    by_cases z : ∃ n, (node v.P u).ring = .Z n
    · obtain ⟨n, z⟩ := z
      have wide : C.Wide := by rw [Dead.Wide, ← ha.2.2, ← ok.2.2, z]; rfl
      obtain ⟨c, ec⟩ := e2 n z
      have := fits_mul h (by simpa [ByRank] using hy) (fitsAt_iff.1 f) c
      simp only [scale, z, h.alg.bits wide, List.map_map, Function.comp_def] at this
      dsimp only at ec
      simpa only [h.alg.numbers wide, ec, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, mul_left_comm] using this
    · exact fits_mul h hy ((fitsAt_plain fun n e => (z ⟨n, e⟩).elim).1 f) _
theorem drawn_basic (h : Setting C I v len log A) {w u} (hw : w < v.P.nodes.val.length) (d : DrawnFrom v.P w u) : Basic v.P w := by
  obtain ⟨G, a, o, -⟩ := d
  have o := o.resolve_right (not_second h hw G a)
  exact .inl ⟨G, a, by simp only [o]⟩

theorem good_descend (h : Setting C I v len log A) {a y} (ha : Named C v.toSeen a) (hy : ByRank v.P y) (no : ¬ FitsAt C v a y)
    (hn : n + cost v.P a ≤ 32) : Good C v n (descend C v W a y) := by
  unfold descend
  cases a with
  | carried k => exact good_accounts no
  | lane w i =>
  dsimp only
  split
  · next m e =>
    obtain ⟨ring, count, w1, w2, -⟩ := given_facts h.framed (shownOf_mem e)
    refine good_accounts fun f => no ?_
    rw [fitsAt_iff, show scale R v.P m.1 = scale R v.P w by simp only [scale, show (node v.P m.1).ring = _ from w1.2.1, show (node v.P w).ring = _ from w2.2.1]] at f
    exact fitsAt_iff.2 (fits_shift h hy _ _ f)
  next e =>
  split
  · exact good_accounts no
  next b =>
  have top : sumOf C v 3 w i = expand C v w i := by simp [sumOf, ha.1, ha.2.1, ha.2.2, b]
  have c0 : ¬ ((shownOf v.P w).isSome ∨ Basic v.P w) := by simp [e, b]
  rw [cost, if_neg c0] at hn
  rcases (kinds h ha.1).resolve_left c0 with ⟨o, own, nw⟩ | ⟨o, r, -⟩ | ⟨o, own, l⟩
  · rw [if_pos ⟨o, own⟩] at hn
    replace no : ¬ Fits C v y := fun f => no ((fitsAt_plain fun n z => by
      have := ((h.batch.search.plain.2.2 w own).2.2 n z)
      rw [this.1, this.2 o, held]
      split <;> omega).2 f)
    simp only [expand, o, ne_eq, not_true, if_false, not_le.2 own, nw] at top
    split at top
    · next a ea =>
      have m := List.mem_of_find?_eq_some ea
      obtain ⟨-, -, -, s4, s5, -, u, s6, s7, -⟩ := h.batch.search.sums.2.2.1 a m
      obtain rfl : w = u := Eq.symm (by simpa [s6] using List.find?_some ea)
      refine good_cut h top hy no (k := 0) (c := 0) (by simp) (by omega) fun t m => ?_
      rw [List.mem_singleton.1 m]
      exact leaf_plain h _ ⟨s4.1, by rw [s4.2.2, ← s7.2.2]; exact ha.2.1, by rw [s4.2.1, ← s7.2.1]; exact ha.2.2⟩
        (fun n z => nomatch s4.2.1.symm.trans z) (cost_zero (.inr (drawn_basic h s4.1 s5))).le
    · refine good_cut h top hy no (k := 5) (c := 0) ?_ (by omega) fun t m => ?_
      · have := (h.rules.reads w own i ha.2.1 o nw).1
        rw [List.length_map, List.length_append, add_comm, ← List.length_eq_length_filter_add]
        exact this.le.trans (by rw [cap_eq]; norm_num)
      · obtain ⟨a, m', rfl⟩ := List.mem_map.1 m
        exact reads_ok h ha o own nw ((List.mem_append.1 m').elim List.mem_of_mem_filter List.mem_of_mem_filter)
  · rw [if_neg (fun c => o c.1), if_pos r] at hn
    obtain ⟨k1, k2⟩ := bits_ok h (w := w) (i := i) ⟨ha.1, ha.2.1, r⟩ (by rw [← ha.2.2, r]; rfl)
    exact good_cut h (k := 8) (c := 6) (top.trans (by simp [expand, o, r, e])) hy (fun f => no ((fitsAt_plain fun n z => nomatch r.symm.trans z).2 f)) k1 (by omega) k2
  · have r := late_ring h l
    rw [if_neg (fun c => absurd c.2 (not_lt.2 own)), if_neg (by simp [r])] at hn
    obtain ⟨d, hd, m⟩ := l
    obtain ⟨l1, l2, l3⟩ := h.linked hd
    obtain ⟨L, eL⟩ := Option.isSome_iff_exists.1 l1
    obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 l3
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (show (Trace.lane v.P x.1 (v.views (L.after.val + 3)) x.2 v.x w i).isSome by
      rw [Trace.lane, Option.isSome_map, List.find?_isSome]
      exact ⟨d, hd, by simpa using m⟩)
    obtain ⟨k1, k2⟩ := link_ok h l2 ez (by rw [← ha.2.2, r]; rfl)
    exact good_cut h (k := 7) (c := 15) (top.trans (by simp only [expand, o, ne_eq, not_true, if_false, own, if_true, eL, ex, Option.bind_some, ez, Option.map_some]; rfl)) hy
      (fun f => no ((fitsAt_plain fun n z => nomatch r.symm.trans z).2 f)) k1 (by omega) k2

end Refine.SeedEngineFirm.Dispute.Ends
