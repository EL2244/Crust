import Refine.Freshet.Witness.Honest.Run
import Refine.RangeKeys.Proof.Honest.Plans
import Refine.RangeKeys.Proof.Honest.Keys
/-! # The plan, the openings and the keys -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical Polynomial
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes shuffled bodyOf blend lagrange points)
open Refine.RangeKeys.Honest (Curve Low)
open Refine.Nilas (label byteList bodyBytes)
open Refine.RangeKeys.Spec (numbers SeedsFit robust)
open Refine.RangeKeys.Honest (cut_flatMap length_flatMap cut_front numbers_list at_idxOf field_body body_length sum_range_get image_list
  bodyOf_bodyBytes seedBytes_flatMap)
open Refine.RangeKeys (range_map_get cut_length seedBytes_length seedsFit_seedBytes)
open Refine.Nilas (field)
variable {R : Run}

theorem drop_flatMap {α β : Type} [Inhabited α] {L : List α} {f : α → List β} {m : ℕ} (h : ∀ a ∈ L, (f a).length = m) {j : ℕ}
    (hj : j < L.length) (y : List β) : ∃ z, (L.flatMap f ++ y).drop (m * j) = f L[j]! ++ z := by
  induction L generalizing j with
  | nil => cases hj
  | cons a L ih =>
    have ha := h a (List.mem_cons_self ..)
    rw [List.flatMap_cons, List.append_assoc]
    cases j with
    | zero => exact ⟨_, rfl⟩
    | succ j =>
      rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' ha, List.getElem!_cons_succ]
      exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (by simpa using hj)
theorem find_map {β : Type} (d : β → ℕ) (f : ℕ → β) (hd : ∀ j, d (f j) = j) (S : List ℕ) (i : ℕ) :
    (S.map f).find? (fun e => d e = i) = if i ∈ S then some (f i) else none := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    by_cases c : a = i
    · subst c; simp [hd]
    · rw [List.map_cons, List.find?_cons_of_neg (by simpa [hd] using c), ih]
      simp [Ne.symm c]
theorem key_lot (i : ℕ) {a : ℕ} (ha : a < R.sh.keyLots) :
    (R.lot i a).digest = (commit R.O R.sid i a (seedBytes (R.lot i a).vals)).1 ∧ bodyOf (R.lot i a).body =
      (commit R.O R.sid i a (seedBytes (R.lot i a).vals)).2 + image R.g.a.2 (R.lot i a).x := by
  unfold Run.lot form
  rw [if_pos ha]
  dsimp only
  rw [bodyOf_bodyBytes]
  exact ⟨rfl, rfl⟩
theorem vals_length (i a : ℕ) : (R.lot i a).vals.length = 17 := (Sharing.lot_lengths ..).1
theorem held_at (h : R.g.s.Rising R.S) {i : ℕ} (hi : i ∈ R.S) (l : ℕ) : (R.held l).low[i - 1]! = R.low i l ∧
    (R.held l).high[i - 1]! = R.high i l ∧ (R.held l).digests[i - 1]! = (R.dealing i).digests :=
  ⟨on_mem h _ _ hi, on_mem h _ _ hi, on_mem h _ _ hi⟩

/-! ## The plan -/

theorem plan_reads (h : R.Fair) (L : R.Lays) : readPlan R.g R.sh R.S R.planReq = .ok R.plan ∧ R.planReq.length < 2 ^ 20 := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.sizes
  obtain ⟨k1, k2, k3, k4⟩ := L.makers
  have ol : R.order.length = R.S.length := L.order.length_eq
  have small : ∀ j ∈ R.S, j ≤ 128 := fun j hj => (h.rising.2 j hj).2.trans s5
  have bk : (byteList R.makers).length = R.g.s.f + 1 := by rw [byteList, List.length_map, k1]
  have ks : R.keySums.length = R.sh.keys := by rw [Run.keySums, List.length_map, List.length_range]
  have bs : (R.keySums.flatMap bodyBytes).length = 4416 * R.sh.keys := by rw [length_flatMap fun _ _ => body_length _, ks]
  have K : numbers (cut R.planReq (4416 * R.sh.keys) (R.g.s.f + 1)) = R.makers := by
    rw [Run.planReq, Refine.RangeKeys.Bridge.cut_append _ _ _ bs bk]
    exact numbers_list fun j hj => small j (k4 hj)
  have P : numbers (R.planReq.drop (4416 * R.sh.keys + (R.g.s.f + 1))) = R.order := by
    rw [Run.planReq, List.drop_left' (by rw [List.length_append, bs, bk])]
    exact numbers_list fun j hj => small j (L.order.subset hj)
  have len : R.planReq.length = 4416 * R.sh.keys + (R.g.s.f + 1) + R.S.length := by
    rw [Run.planReq, List.length_append, List.length_append, bs, bk, byteList, List.length_map, ol]
  have fld : ∀ k < R.sh.keys, ∀ i : Fin (6 * 256), field 23 (R.planReq.drop (4416 * k)) i = (R.keySums[k]! i).val := fun k hk i => by
    obtain ⟨z, e⟩ := drop_flatMap (f := bodyBytes) (fun _ _ => body_length _) (ks ▸ hk) (byteList R.makers ++ byteList R.order)
    rw [Run.planReq, List.append_assoc, e, field_body]
  have sums : ((List.range R.sh.keys).map fun k => bodyOf (R.planReq.drop (4416 * k))) = R.keySums := by
    refine List.ext_getElem (by rw [ks, List.length_map, List.length_range]) fun k a b => funext fun i => ?_
    rw [List.getElem_map, List.getElem_range, bodyOf, fld k (ks ▸ b), ZMod.natCast_zmod_val, getElem!_pos R.keySums k b]
  have := L.sizes.2.2.2
  refine ⟨?_, by omega⟩
  simp only [readPlan, K, P, sums]
  rw [if_neg (not_or.2 ⟨by omega, fun ⟨k, hk, i, hi, c⟩ => absurd ((fld k hk ⟨i, hi⟩).trans_lt (ZMod.val_lt _)) (not_lt.2 c)⟩),
    if_pos ⟨k2, L.order.nodup_iff.2 (rising_nodup h.rising), L.order.subset, k3⟩]
  rfl

theorem plan_made (h : R.Fair) (V : R.Values) (L : R.Lays) (C : R.Checks) :
    R.judging.plan R.O R.g R.examined (R.seed 0 7) = .ok (R.planned, R.planReq) := by
  obtain ⟨s1, s2, s3, -⟩ := h.sizes
  have e1 : R.examined.filter (·.caught) = [] := List.filter_eq_nil_iff.2 fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; simp
  have e2 : R.examined.filter (·.passes) = R.examined := List.filter_eq_self.2 fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; rfl
  have e3 : R.examined.map (·.dealer) = R.S := by rw [Run.examined, List.map_map]; exact List.map_id' _
  have e4 : ((List.range R.sh.keys).map fun k => (R.makers.map fun i =>
      bodyOf (R.counted.body R.g i R.counted.sorted[i - 1]!.keys[k]!)).sum) = R.keySums :=
    List.map_congr_left fun k hk => congrArg List.sum (List.map_congr_left fun i hi => by
      have hi := L.makers.2.2.2 hi
      have := L.keyLot i k (List.mem_range.1 hk)
      rw [show R.counted.sorted[i - 1]! = R.lots i from (V.sorted i).2 hi]
      exact congrArg bodyOf ((C.parts i hi).2.1 _ (by unfold Shape.lots; exact Nat.lt_add_right _ (Nat.lt_add_right _ this))).1)
  have e5 : (R.g.s.parties.map fun i => ((R.examined.find? (·.dealer = i)).map (·.openings)).getD []) = R.all R.spareOps :=
    List.map_congr_left fun i _ => by
      rw [Run.examined, find_map Examined.dealer _ fun _ => rfl]
      split <;> rfl
  rw [Run.planned, Run.planDigest, Run.plan, Run.planReq, ← e4, ← e5]
  simp only [Judging.plan, e1, e2, e3]
  rw [if_neg (by omega)]
  rfl

/-! ## The keys -/

theorem ops_facts (L : R.Lays) (rest : Bytes) : R.ops.length = 51 * R.sh.keys * (R.g.s.f + 1) ∧ ∀ κ < R.sh.keys, ∀ j < R.g.s.f + 1,
    cut (R.ops ++ rest) (51 * (κ * (R.g.s.f + 1) + j)) 51 = seedBytes (R.lot R.makers[j]! (R.keyLot R.makers[j]! κ)).vals := by
  have one : ∀ κ, ∀ i ∈ R.makers, (seedBytes (R.lot i (R.keyLot i κ)).vals).length = 51 := fun κ i _ => by
    rw [seedBytes_length, vals_length]
  have row : ∀ κ, (R.makers.flatMap fun i => seedBytes (R.lot i (R.keyLot i κ)).vals).length = 51 * (R.g.s.f + 1) := fun κ => by
    rw [length_flatMap (one κ), L.makers.1]
  simp only [Run.ops, seedBytes_flatMap]
  refine ⟨by rw [length_flatMap fun κ _ => row κ, List.length_range]; ring, fun κ hκ j hj => ?_⟩
  obtain ⟨z, e⟩ := drop_flatMap (L := List.range R.sh.keys) (fun κ _ => row κ) (by rwa [List.length_range]) rest
  rw [show (List.range R.sh.keys)[κ]! = κ by simp [hκ]] at e
  rw [cut, show 51 * (κ * (R.g.s.f + 1) + j) = 51 * (R.g.s.f + 1) * κ + 51 * j by ring, ← List.drop_drop, e, ← cut,
    cut_front _ _ (by rw [row]; omega), cut_flatMap (one κ) (L.makers.1 ▸ hj)]

theorem keys_open (V : R.Values) (L : R.Lays) (ds : List Bytes) (rest : Bytes) (hd : ∀ i ∈ R.makers, ds[i - 1]! = (R.dealing i).digests) :
    R.plan.keys R.O R.g R.sid R.sorted ds (R.ops ++ rest) = .ok R.pks := by
  have len := L.makers.1
  have ks : R.keySums.length = R.sh.keys := by rw [Run.keySums, List.length_map, List.length_range]
  have mem : ∀ j < R.g.s.f + 1, R.makers[j]! ∈ R.makers := fun j hj => Laying.pick_mem (len ▸ hj)
  have so : ∀ j < R.g.s.f + 1, ∀ κ : ℕ, R.sorted[R.makers[j]! - 1]!.keys[κ]! = R.keyLot R.makers[j]! κ := fun j hj κ => by
    rw [(V.sorted _).2 (L.makers.2.2.2 (mem j hj))]; rfl
  have ops := (ops_facts L rest).2
  have pl : R.plan.makers = R.makers ∧ R.plan.sums = R.keySums := ⟨rfl, rfl⟩
  simp only [Plan.keys, pl, len, ks]
  rw [List.filter_eq_nil_iff.2 fun x hx => by
    have hκ : x / (R.g.s.f + 1) < R.sh.keys := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).2 (List.mem_range.1 hx)
    have hj : x % (R.g.s.f + 1) < R.g.s.f + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    have := ops _ hκ _ hj
    rw [Nat.div_add_mod'] at this
    have lt := L.keyLot R.makers[x % (R.g.s.f + 1)]! _ hκ
    rw [decide_eq_true_eq, not_not, this, so _ hj, hd _ (mem _ hj), (V.digests _).2 _ lt]
    exact ⟨seedsFit_seedBytes _, (key_lot _ lt).1⟩]
  refine congrArg Except.ok (List.flatMap_congr fun κ hκ => ?_)
  have hκ := List.mem_range.1 hκ
  rw [Finset.sum_congr rfl fun j hj => by
    have hj := Finset.mem_range.1 hj
    rw [ops κ hκ j hj, Nat.add_comm (κ * _), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.add_mul_div_right _ _ (Nat.succ_pos _),
      Nat.div_eq_of_lt hj, Nat.zero_add, so j hj], ← len,
    sum_range_get R.makers fun i => (commit R.O R.sid i (R.keyLot i κ) (seedBytes (R.lot i (R.keyLot i κ)).vals)).2, Run.keySums,
    range_map_get _ hκ, List.map_congr_left fun i _ => (key_lot i (L.keyLot i κ hκ)).2, List.sum_map_add, add_sub_cancel_left, Run.key,
    image_list]

/-! ## The openings -/

theorem party_opens (h : R.Fair) (G : R.Greets) (V : R.Values) (L : R.Lays) {l : ℕ} (hl : l ∈ R.S) :
    (R.planEchoed l).open R.O R.g (R.tags R.planDigest l) = .ok (R.final l, pack (R.opening l)) := by
  have mk : ∀ i ∈ R.makers, ∀ κ : ℕ, R.sorted[i - 1]!.keys[κ]! = R.keyLot i κ := fun i hi κ => by
    rw [(V.sorted i).2 (L.makers.2.2.2 hi)]; rfl
  have e1 : ((List.range R.sh.keys).flatMap fun κ => List.ofFn (R.makers.map fun i =>
      vecAt (R.held l).high[i - 1]! (R.g.s.width * R.sorted[i - 1]!.keys[κ]!) R.g.s.groups).sum) = R.keyShares l :=
    List.flatMap_congr fun κ _ => congrArg (fun y : List (Vec R.g.s.groups Fq) => List.ofFn y.sum) (List.map_congr_left fun i hi => by
      rw [(held_at h.rising (L.makers.2.2.2 hi) l).2.1, mk i hi])
  have e2 : (((List.range R.sh.keys).flatMap fun κ => R.makers.flatMap fun i =>
      cut (R.held l).low[i - 1]! (R.sh.openingsAt R.g + 17 * R.sorted[i - 1]!.keys[κ]!) 17) ++
      R.order.flatMap fun i => cut (R.held l).low[i - 1]! (R.sh.masterAt R.g) 17) = R.opening l :=
    congrArg₂ _ (List.flatMap_congr fun κ _ => List.flatMap_congr fun i hi => by
      rw [(held_at h.rising (L.makers.2.2.2 hi) l).1, mk i hi])
      (List.flatMap_congr fun i hi => by rw [(held_at h.rising (L.order.subset hi) l).1])
  have e3 : (R.g.s.parties.map fun i => if i ∈ R.base then cut (R.held l).low[i - 1]! (R.sh.locksAt R.g) (36 * R.sh.views) else []) =
      R.on R.base (fun i => cut (R.low i l) (R.sh.locksAt R.g) (36 * R.sh.views)) [] :=
    on_congr (x := fun i => cut (R.held l).low[i - 1]! (R.sh.locksAt R.g) (36 * R.sh.views)) [] fun i hi => by
      rw [(held_at h.rising (L.base.2.2 hi) l).1]
  have e4 : R.sh.nonces R.g R.order.length = R.supply := by rw [L.order.length_eq]; rfl
  rw [Run.final, ← e1, ← e2, ← e3, ← e4, PlanEchoed.open, show (R.planEchoed l).earlier.earlier.session.on R.g = .ok () from if_pos rfl,
    show (R.planEchoed l).earlier.earlier.held.links.hold R.O R.g (R.planEchoed l).digest _ = _ from G.hold R.planDigest l hl]
  rfl

theorem spare_ops (V : R.Values) (C : R.Checks) {i : ℕ} (hi : i ∈ R.S) :
    ((R.lots i).spare.drop ((R.lots i).spare.length - R.sh.spareNonces)).flatMap (R.counted.opening R.O R.g i · (R.master i)) =
      R.spareOps i := by
  obtain ⟨-, a, -, -, b, c⟩ := (V.sorted i).1
  rw [a, Shape.spares, Nat.add_sub_cancel, Run.spareOps]
  conv_rhs => rw [← List.take_append_drop (R.sh.keys * R.sh.spareKeys) (R.lots i).spare, List.flatMap_append,
    List.flatMap_eq_nil_iff.2 fun x hx => if_pos (b x hx), List.nil_append]
  refine List.flatMap_congr fun x hx => ?_
  obtain ⟨c1, c2⟩ := c x (List.mem_append_left _ hx)
  rw [if_neg (not_lt.2 c1), ((C.parts i hi).2.1 x c2).2 c1]

theorem keys_tabled (h : R.Fair) (V : R.Values) (L : R.Lays) (C : R.Checks) :
    R.planned.open R.O R.g (R.all fun l => pack (R.opening l)) (R.seed 0 8) = .ok R.tabling := by
  obtain ⟨s1, s2, s3, -⟩ := h.sizes
  have len := L.makers.1
  have ks : R.keySums.length = R.sh.keys := by rw [Run.keySums, List.length_map, List.length_range]
  have ol : R.order.length = R.S.length := L.order.length_eq
  have c1 : Curve R.g.s.f (17 * R.makers.length * (List.range R.sh.keys).length) fun l => (List.range R.sh.keys).flatMap fun κ =>
      R.makers.flatMap fun i => cut (R.low i l) (R.sh.openingsAt R.g + 17 * R.keyLot i κ) 17 :=
    Curve.flatMap (r := fun κ l => R.makers.flatMap fun i => cut (R.low i l) (R.sh.openingsAt R.g + 17 * R.keyLot i κ) 17) fun κ hκ =>
      Curve.flatMap (r := fun i l => cut (R.low i l) (R.sh.openingsAt R.g + 17 * R.keyLot i κ) 17) fun i _ => (V.curve i).cut (by
        have := L.keyLot i κ (List.mem_range.1 hκ)
        unfold Shape.low Shape.locksAt Shape.masterAt; omega)
  have each : ∀ i, Curve R.g.s.f 17 fun l => cut (R.low i l) (R.sh.masterAt R.g) 17 := fun i =>
    (V.curve i).cut (by unfold Shape.low Shape.locksAt; omega)
  have c2 : Curve R.g.s.f (17 * R.order.length) fun l => R.order.flatMap fun i => cut (R.low i l) (R.sh.masterAt R.g) 17 :=
    Curve.flatMap (r := fun i l => cut (R.low i l) (R.sh.masterAt R.g) 17) fun i _ => each i
  have wide : 17 * R.makers.length * (List.range R.sh.keys).length = 17 * (R.keySums.length * R.makers.length) := by
    rw [ks, List.length_range]; ring
  rw [wide] at c1
  have c : Curve R.g.s.f (17 * (R.keySums.length * R.makers.length + R.order.length)) R.opening := Nat.mul_add .. ▸ c1.append c2
  have v := V.vectors R.opening _ (by omega) c.1
  have rb := V.decodes R.opening _ (coins R.O (R.seed 0 8) (2 * (17 * (R.keySums.length * R.makers.length + R.order.length)))) c
    (Sharing.valsG_length ..)
  have op : seedBytes ((R.opening 0).take (17 * (R.keySums.length * R.makers.length))) = R.ops ++ [] := by
    rw [Run.opening, List.take_left' (c1.1 0), List.append_nil, Run.ops]
    exact congrArg _ (List.flatMap_congr fun κ hκ => List.flatMap_congr fun i _ => V.vals i _ (L.keyLot i κ (List.mem_range.1 hκ)))
  have ms : ∀ i ∈ R.order, seedBytes (cut (R.opening 0) (17 * (R.keySums.length * R.makers.length + R.order.idxOf i)) 17) = R.master i :=
    fun i hi => by
      rw [Run.opening, Nat.mul_add, cut, ← List.drop_drop, List.drop_left' (c1.1 0), ← cut,
        cut_flatMap (fun j _ => (each j).1 0) (List.idxOf_lt_length_of_mem hi), at_idxOf hi, (V.master i).1]
  have key := keys_open V L (R.g.s.parties.map fun i => if i ∈ R.order then R.counted.digests R.g i else []) [] fun i hi => by
    rw [parties_at _ (rising_mem L.makers.2.1 hi), if_pos (L.makers.2.2.1 hi), (C.parts i (L.makers.2.2.2 hi)).1]
  have lists : ∀ i ∈ R.order, (R.sorted[i - 1]!.spare.drop (R.sorted[i - 1]!.spare.length - R.sh.spareNonces)).flatMap
      (R.counted.opening R.O R.g i · (seedBytes (cut (R.opening 0) (17 * (R.keySums.length * R.makers.length + R.order.idxOf i)) 17))) =
      (R.all R.spareOps)[i - 1]! := fun i hi => by
    have hS := L.order.subset hi
    rw [ms i hi, (V.sorted i).2 hS, spare_ops V C hS, Run.all, on_mem h.rising _ _ hS]
  have pl : R.planned.plan = R.plan ∧ R.plan.passing = R.order ∧ R.plan.sums = R.keySums ∧ R.plan.makers = R.makers ∧
      R.planned.counted = R.counted ∧ R.counted.sorted = R.sorted ∧ R.counted.dealt.shape = R.sh ∧ R.counted.dealt.sid = R.sid ∧
      R.planned.openings = R.all R.spareOps := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Planned.open, pl, v, rb, op, key]
  rw [List.filter_eq_nil_iff.2 fun i hi => by simpa using lists i hi, List.append_nil, List.append_nil]
  refine congrArg (fun y => Except.ok (Tabling.mk R.planned R.pks R.ops y)) (List.map_congr_left fun i _ => ?_)
  by_cases hi : i ∈ R.S
  · have ho := L.order.symm.subset hi
    rw [if_pos ⟨ho, lists i ho⟩, if_pos hi, ms i ho]
  · rw [if_neg fun c => hi (L.order.subset c.1), if_neg hi]

theorem plans (h : R.Deals) (G : R.Greets) (V : R.Values) (L : R.Lays) (C : R.Checks) : R.Plans := by
  have hf := h.toFair
  refine ⟨plan_made hf V L C, fun l _ => ?_, (plan_reads hf L).2, fun _ => party_opens hf G V L, keys_open V L, (ops_facts L []).1,
    keys_tabled hf V L C⟩
  rw [Spared.echo, show (R.spared l).earlier.session.on R.g = .ok () from if_pos rfl,
    show readPlan R.g (R.spared l).earlier.session.shape (R.spared l).earlier.counted R.planReq = _ from (plan_reads hf L).1]
  rfl

end Refine.Freshet.Prepare.Honest
