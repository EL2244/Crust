import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundMisc
open Common Refine.MoulinMajorityFull.Coordinator.Out _root_.Rust MoulinMajority
open moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Shared.Games Moulin.Proof moulin_majority_full
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills)
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G} {n : ℕ} {kept : Bool} {fl : wire.Field} {f : MoulinMajority.Field G}
variable {P : Slice (alloc.vec.Vec U8)} {pv : Party G → Bytes}

theorem getElem_eq {p} (hp : At t p j) {a} (ha : a < t.partyList.length) : t.partyList[a] = j ↔ p.val = a := by
  rw [← at_idx hp]; exact ⟨fun e => e ▸ olds_nodup.idxOf_getElem _ ha, fun e => by subst e; simp⟩
theorem put_spec (hw : System.Platform.numBits = 64) {p} (hp : At t p j) (e : owned P.val = t.partyList.map pv) (y : Slice U8)
    (s : (pv j).length + y.val.length < 2 ^ 60) :
    put P p y ⦃ r => owned r.val = t.partyList.map fun i => pv i ++ if i = j then bytes y.val else [] ⦄ := by
  have l : P.val.length = t.partyList.length := by simpa [owned] using congrArg List.length e
  have := at_lt hp
  have big := usize_wide hw
  have ej : bytes P.val[p.val].val = pv j := by
    have := congrArg (·[p.val]?) e
    simpa [owned, hp, List.getElem?_eq_getElem (show p.val < P.val.length by omega)] using this
  unfold put
  step as ⟨v, back, ev, eb⟩
  step with Plan.extend8 v y (by rw [← ej, bytes_length, ← ev] at s; omega) as ⟨w, ew⟩
  rw [eb, Slice.set_val_eq, owned, List.map_set, ← owned, e, ew, bytes_append, ev, ej]
  refine List.ext_getElem (by simp) fun a h1 h2 => ?_
  have ha : a < t.partyList.length := by simpa using h2
  simp only [List.getElem_set, List.getElem_map, getElem_eq hp ha]
  split_ifs with u
  · rw [(getElem_eq hp ha).2 u]
  · simp
theorem flat_slice {m : ℕ} : ∀ {ps : List Bytes} {k}, (∀ y ∈ ps, y.length = m) → k < ps.length →
    m * k + m ≤ ps.flatten.length ∧ ps.flatten.slice (m * k) (m * k + m) = ps.getD k []
  | y :: ps, 0, h, _ => by have := h y (by simp); simp [List.slice, this]
  | y :: ps, k + 1, h, hk => by
    have a := h y (by simp)
    obtain ⟨u, w⟩ := flat_slice (ps := ps) (k := k) (fun z n => h z (List.mem_cons_of_mem _ n)) (by simpa using hk)
    refine ⟨by simp only [List.flatten_cons, List.length_append]; rw [Nat.mul_succ]; omega, ?_⟩
    rw [List.getD_cons_succ, ← w, List.slice, List.slice, List.flatten_cons, Nat.mul_succ, Nat.add_comm (m * k), ← List.drop_drop,
      List.drop_left' a]
    congr 1; omega
def passed (t : MoulinMajority.Task G) (T : List (Party G)) (a k : ℕ) : ℕ := (((t.partyList.take k).drop a).filter (· ∈ T)).length
theorem passed_succ {T a} {p : Usize} (hp : At t p j) (h : a ≤ p.val) : passed t T a (p.val + 1) = passed t T a p.val + if j ∈ T then 1 else 0 := by
  have := at_lt hp
  rw [passed, List.take_add_one, hp, List.drop_append_of_le_length (by simp; omega), List.filter_append, List.length_append]
  split_ifs <;> simp [passed, *]
theorem passed_idx {r L T} {p : Usize} (s : Spans t r L) (e : L.filter (· ∈ T) = T) (hp : At t p j) (hj : j ∈ T) :
    T.idxOf j = passed t T r.start.val p.val := by
  have lt := at_lt hp
  obtain ⟨a, b⟩ := (Spans.mem s hp).1 (List.mem_filter.1 (e ▸ hj)).1
  have : L = (t.partyList.take p.val).drop r.start.val ++ j :: (t.partyList.take r.end.val).drop (p.val + 1) := by
    have := s.2.1
    rw [s.2.2, ← List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    congr 1
    conv_lhs => rw [← List.take_append_drop p.val (t.partyList.take _), List.take_take, Nat.min_eq_left b.le,
      List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.getElem_take, (getElem_eq hp lt).2 rfl]
  have nd : j ∉ (t.partyList.take p.val).drop r.start.val := fun m => by
    obtain ⟨k, hk, u⟩ := List.getElem_of_mem (List.mem_of_mem_drop m)
    simp only [List.length_take, List.getElem_take] at hk u
    have := (getElem_eq hp (by omega)).1 u; omega
  conv_lhs => rw [← e, this, List.filter_append, List.filter_cons_of_pos (by simpa using hj)]
  rw [List.idxOf_append_of_notMem fun m => nd (List.mem_filter.1 m).1, List.idxOf_cons_self]; rfl
def handed (t : MoulinMajority.Task G) (pv : Party G → Bytes) (T : List (Party G)) (ch : Party G → Bytes) (k : ℕ) (i : Party G) : Bytes :=
  pv i ++ if i ∈ T ∧ t.partyList.idxOf i < k then ch i else []
theorem handed_at {T ch} {p : Usize} (hp : At t p j) : handed t pv T ch p.val j = pv j := by simp [handed, at_idx hp]
theorem handed_yes {T ch} {p : Usize} (hp : At t p j) (hj : j ∈ T) :
    (t.partyList.map fun i => handed t pv T ch p.val i ++ if i = j then ch j else []) = t.partyList.map (handed t pv T ch (p.val + 1)) :=
  List.map_congr_left fun i m => by
    by_cases e : i = j
    · subst e; simp [handed, at_idx hp, hj]
    · have : t.partyList.idxOf i ≠ p.val := fun u => e ((List.idxOf_inj m).1 (u.trans (at_idx hp).symm))
      simp only [handed, e, if_false, List.append_nil, show t.partyList.idxOf i < p.val + 1 ↔ t.partyList.idxOf i < p.val by omega]
theorem handed_no {T ch} {p : Usize} (hp : At t p j) (hj : j ∉ T) :
    t.partyList.map (handed t pv T ch p.val) = t.partyList.map (handed t pv T ch (p.val + 1)) :=
  List.map_congr_left fun i m => by
    by_cases e : i = j
    · subst e; simp [handed, hj]
    · have : t.partyList.idxOf i ≠ p.val := fun u => e ((List.idxOf_inj m).1 (u.trans (at_idx hp).symm))
      simp only [handed, show t.partyList.idxOf i < p.val + 1 ↔ t.partyList.idxOf i < p.val by omega]
theorem handed_ends {r L T ch} (le : t.partyList.length ≤ 128) (s : Spans t r L) (e : L.filter (· ∈ T) = T) :
    t.partyList.map pv = t.partyList.map (handed t pv T ch r.start.val) ∧
    t.partyList.map (handed t pv T ch r.end.val) = t.partyList.map fun i => pv i ++ if i ∈ T then ch i else [] := by
  have u (i) (m : i ∈ t.partyList) (hi : i ∈ T) : r.start.val ≤ t.partyList.idxOf i ∧ t.partyList.idxOf i < r.end.val := by
    have lt := List.idxOf_lt_length_of_mem m
    obtain ⟨p, hp⟩ := usize_at (lt.le.trans le)
    exact hp ▸ (Spans.mem s (p := p) (j := i) (by simp [At, hp, lt])).1 (List.mem_filter.1 (e ▸ hi)).1
  constructor <;> refine List.map_congr_left fun i m => ?_ <;> by_cases hi : i ∈ T
  · simp [handed, Nat.not_lt.2 (u i m hi).1]
  · simp [handed, hi]
  · simp [handed, hi, (u i m hi).2]
  · simp [handed, hi]

theorem takers_echo (h : QuorumFits c t) (u : MoulinMajorityFull.routeOf fl ≠ .Dealt) : fl.takers c ⦃ r => Spans t r (targetParties t fl.to) ⦄ :=
  spec_mono (field_takers_spec h.is (Out.small h)) fun r ⟨a, b⟩ => by
    rw [Loops.takersOf_other u] at a b
    exact ⟨by rw [a, b]; exact (targetOf_le t _).1, by rw [b, ← parties h]; exact (targetOf_le t _).2,
      by rw [← targetOf_parties, a, b, parties h, List.drop_take]⟩
theorem takers (h : QuorumFits c t) (z : t.slots = 0) : fl.takers c ⦃ r => Spans t r (partiesOn t fl.to) ⦄ :=
  spec_mono (field_takers_spec h.is (Out.small h)) fun r ⟨a, b⟩ => by
    rw [Loops.takersOf_zero z] at a b
    exact ⟨by rw [a, b]; exact placesOf_le t _, by rw [b, ← parties h]; exact placesOf_le_length t _,
      by rw [partiesOn, ← placesOf_parties, a, b, Out.news h, List.append_nil, List.drop_take]⟩
theorem hand_tags_spec (h : QuorumFits c t) {L} (tk : fl.takers c ⦃ r => Spans t r L ⦄) (pre : L <+: t.partyList) {p} (hp : At t p i) (rows tags : Slice U8) (each : Usize)
    (he : each.val ≤ 2 ^ 30) {row : Party G → Bytes} (hr : bytes rows.val = (t.partyList.map row).flatten) (hl : ∀ j, (row j).length = each.val)
    {ts : List Bytes} (ht : bytes tags.val = ts.flatten) (t32 : ∀ y ∈ ts, y.length = 32) (tl : ts.length = (L.erase i).length)
    (e : owned P.val = t.partyList.map pv) (s : ∀ j, (pv j).length < 2 ^ 50) :
    hand_tags fl c p rows each tags P ⦃ r => owned r.val = t.partyList.map fun j => pv j ++
      if j ∈ L.erase i then row j ++ ts.getD ((L.erase i).idxOf j) [] else [] ⦄ := by
  have big := usize_wide h.wide
  have le := olds_le h
  have nd : L.Nodup := olds_nodup.sublist pre.sublist
  have mem (j) (m : j ∈ L) : j ∈ L.erase i ↔ j ≠ i := by rw [nd.mem_erase_iff]; simp [m]
  have fil : L.filter (· ∈ L.erase i) = L.erase i := by
    conv_rhs => rw [nd.erase_eq_filter]
    exact List.filter_congr fun j m => by rw [Bool.eq_iff_iff]; simp [mem j m]
  unfold hand_tags hand_tags_loop
  step with tk as ⟨rg, sp⟩
  obtain ⟨a, z⟩ := rg
  obtain ⟨e1, e2⟩ := handed_ends (pv := pv) (ch := fun j => row j ++ ts.getD ((L.erase i).idxOf j) []) le sp fil
  rw [← e2]
  refine span_loop _ (fun k (r : Slice (alloc.vec.Vec U8) × Usize) => r.2.val = 32 * passed t (L.erase i) a.val k ∧
    owned r.1.val = t.partyList.map (handed t pv _ _ k)) _ _ _ _ sp.1 ⟨by simp [passed], e.trans e1⟩
    (fun k it it' ⟨r, o⟩ ak hk en ⟨i1, i2⟩ => ?_) fun it ⟨r, o⟩ en I => ?_
  · simp only [hand_tags_loop.body, en, bind_tc_ok, uncurry_apply_pair, wire.TAG]
    dsimp only at i1 i2
    have lt : k.val < t.partyList.length := by have := sp.2.1; dsimp only at this; omega
    have hL := (Spans.mem sp (at_of lt)).2 ⟨ak, hk⟩
    have hk := at_of lt
    generalize t.partyList[k.val] = j at hk hL
    have ps := passed_succ (T := L.erase i) hk ak
    split
    · rename_i ne
      have hj : j ∈ L.erase i := (mem j hL).2 fun u => by simp [(at_eq hk hp).1 u] at ne
      have ix := passed_idx sp fil hk hj
      obtain ⟨r1, r2⟩ := flat_slice (m := each.val) (ps := t.partyList.map row) (k := k.val) (by simp [hl]) (by simpa using lt)
      obtain ⟨t1, t2⟩ := flat_slice t32 (k := (L.erase i).idxOf j) (tl ▸ List.idxOf_lt_length_of_mem hj)
      rw [← hr, bytes_length] at r1; rw [← ht, bytes_length] at t1
      have b1 : each.val * k.val ≤ 2 ^ 30 * 128 := Nat.mul_le_mul he (by omega)
      dsimp only at ix
      have sj := s j
      step as ⟨x1, h1⟩
      step as ⟨x2, h2⟩
      step as ⟨x3, h3⟩
      rw [h2, Nat.mul_succ] at h3
      step as ⟨y1, ey1, ly1⟩
      step with put_spec h.wide hk i2 y1 (by rw [handed_at hk]; scalar_tac) as ⟨q1, eq1⟩
      step as ⟨x4, h4⟩
      step as ⟨y2, ey2, ly2⟩
      step with put_spec h.wide hk eq1 y2 (by simp only [handed_at hk, if_true, List.length_append, bytes_length]; scalar_tac) as ⟨q2, eq2⟩
      step as ⟨x5, h5⟩
      refine ⟨by rw [h5, ps, if_pos hj, i1]; omega, ?_⟩
      rw [eq2, ← handed_yes hk hj, ey1, ey2, vb_slice, vb_slice, h1, h3, hr, r2, h4, i1, ← ix, ht, t2]
      refine List.map_congr_left fun x _ => ?_
      split_ifs <;> simp [hk]
    · rename_i eq
      have hj : j ∉ L.erase i := fun m => (mem j hL).1 m ((at_eq hk hp).2 (UScalar.eq_of_val_eq (by simpa using eq)))
      exact (spec_ok _).2 ⟨rfl, by rw [ps, if_neg hj]; exact i1, i2.trans (handed_no hk hj)⟩
  · simp only [hand_tags_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 I.2
theorem hand_spec (h : QuorumFits c t) {b} (st : Stands t n kept fl (.deal b)) {p} (hp : At t p i) (hi : i ∈ t.dealers) (entry : Slice U8)
    (len : Usize) (he : len.val ≤ 2 ^ 30) {ps : List Bytes} (hy : bytes entry.val = ps.flatten) (pl : ∀ y ∈ ps, y.length = len.val)
    (tl : ps.length = ((Field.deal b).targets t i).length) (e : owned P.val = t.partyList.map pv) (s : ∀ j, (pv j).length < 2 ^ 50) :
    hand fl c p entry len P ⦃ r => owned r.val = t.partyList.map fun j => pv j ++
      if j ∈ (Field.deal b).targets t i then ps.getD (((Field.deal b).targets t i).idxOf j) [] else [] ⦄ := by
  have big := usize_wide h.wide
  have le := olds_le h
  generalize hT : (Field.deal b).targets t i = T at *
  have to' : partiesOn t fl.to = t.holders b := by
    rw [st.is.2.2.2.2.2, Task.holders, new_empty h]; cases b <;> rfl
  have fil : (t.holders b).filter (· ∈ T) = T := by
    rw [← hT, Field.targets]; exact List.filter_congr fun j m => by simp [m]
  unfold hand hand_loop
  step with takers h st.formal as ⟨rg, sp⟩
  obtain ⟨a, z⟩ := rg
  rw [to'] at sp
  obtain ⟨e1, e2⟩ := handed_ends (pv := pv) (ch := fun j => ps.getD (T.idxOf j) []) le sp fil
  rw [← e2]
  refine span_loop _ (fun k (r : Slice (alloc.vec.Vec U8) × Usize) => r.2.val = len.val * passed t T a.val k ∧
    owned r.1.val = t.partyList.map (handed t pv _ _ k)) _ _ _ _ sp.1 ⟨by simp [passed], e.trans e1⟩
    (fun k it it' ⟨r, o⟩ ak hk en ⟨i1, i2⟩ => ?_) fun it ⟨r, o⟩ en I => ?_
  · simp only [hand_loop.body, en, bind_tc_ok, uncurry_apply_pair, gets_piece, route_of st.is, routeFor]
    dsimp only at i1 i2
    have lt : k.val < t.partyList.length := by have := sp.2.1; dsimp only at this; omega
    have hk := at_of lt
    generalize t.partyList[k.val] = j at hk
    have pz := passed_succ (T := T) hk ak
    step with Out.deals h st hp hk as ⟨u, eu⟩
    rw [hT] at eu
    split
    · have hj : j ∈ T := by simp_all
      have ix := passed_idx sp fil hk hj
      obtain ⟨t1, t2⟩ := flat_slice pl (k := T.idxOf j) (tl ▸ List.idxOf_lt_length_of_mem hj)
      rw [← hy, bytes_length] at t1
      dsimp only at ix
      have sj := s j
      rw [← ix] at i1
      step as ⟨x1, h1⟩
      step as ⟨y, ey, ly⟩
      step with put_spec h.wide hk i2 y (by rw [handed_at hk]; scalar_tac) as ⟨q, eq⟩
      step as ⟨x2, h2⟩
      refine ⟨by rw [h2, pz, if_pos hj, i1, ix, Nat.mul_succ], ?_⟩
      rw [eq, ← handed_yes hk hj, ey, vb_slice, h1, i1, hy, t2]
    · have hj : j ∉ T := by simp_all
      exact (spec_ok _).2 ⟨rfl, by rw [pz, if_neg hj]; exact i1, i2.trans (handed_no hk hj)⟩
  · simp only [hand_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 I.2
end Refine.MoulinMajorityFull.Coordinator.Cf
