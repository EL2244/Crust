import Refine.GlazeDealer.Proof.Groups
import Refine.Glaze.Witness.Shape
import Refine.Glaze.Witness.Met
/-! # The zero key and its members -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical Finset
open Common (Fq)
open Fips204 (R Rq)
open Mldsa (par intProduct)
open _root_.Glaze _root_.Glaze.Proof
open KeyCheck Witness

theorem adds_zero {k l : ℕ} (A : Vector (Vector Rq l) k) (t1 : Vector R k) (t0 : List R) (D u shares)
    (h : ∀ j < l + k, ∀ c : Fin 256, (total D u shares j)[c] = 0) (h1 : ∀ (i : Fin k) (c : Fin 256), t1[i][c] = 0)
    (h0 : ∀ i < k, ∀ c : Fin 256, (t0[i]!)[c] = 0) : AddsUp A t1 t0 D u shares := by
  refine Vector.ext fun i hi => Vector.ext fun c hc => ?_
  have a := h1 ⟨i, hi⟩ ⟨c, hc⟩
  have b := h0 i hi ⟨c, hc⟩
  have e := h (l + i) (by omega) ⟨c, hc⟩
  have z (j : Fin l) (x : Fin 256) := h j (by omega) x
  simp only [Fin.getElem_fin] at a b e z
  simp [-List.getElem!_eq_getElem?_getD, image, Fips204.add, Fips204.matrixVector, Fips204.modq, Fips204.toRq, Fips204.ringProduct, a, b, e, z]
theorem checked_passes (verdict : key.Rest → Except key.KeyCheck (R × R)) (M : List dealer.Member)
    (h : ∀ m ∈ M, ∃ y, verdict (restOf m) = .ok y) : (checked verdict M).isOk := by
  unfold checked
  induction M with
  | nil => rfl
  | cons m M ih =>
    obtain ⟨y, e⟩ := h m (by simp)
    have := ih fun x hx => h x (by simp [hx])
    rw [List.mapM_cons, e]
    generalize List.mapM (m := Except dealer.Dealing) _ M = w at this ⊢
    cases w with
    | ok _ => rfl
    | error _ => cases this
/-- A key for each pair, from the smaller and the larger number. -/
def twin (i j : ℕ) : Common.Bytes := List.ofFn fun b : Fin 32 => Fin.ofNat 256 (if b.val = 0 then min i j + 1 else max i j + 1)
def twins (i n : ℕ) (h : n ≤ 25) : Vec (Std.Array U8 32#usize) :=
  .from ((List.range n).map fun j => arr 32#usize fun b => Fin.ofNat 256 (if b.val = 0 then min i j + 1 else max i j + 1))
    (by have := big; simp; omega)
theorem twins_length (i n h) : (twins i n h).val.length = n := by simp [twins]
theorem twins_get {i n h j} (hj : j < n) : (strs (twins i n h).val)[j]! = twin i j := by
  rw [getElem!_pos _ _ (by simpa [strs, twins] using hj)]
  simp only [twins, alloc.vec.Vec.from_val, strs, List.getElem_map, List.getElem_range]
  exact bytes_arr _ _
theorem twin_eq {i j k l : ℕ} (b : i < 25 ∧ j < 25 ∧ k < 25 ∧ l < 25) : twin i j = twin k l ↔ min i j = min k l ∧ max i j = max k l := by
  refine ⟨fun e => ?_, fun e => by rw [twin, twin, e.1, e.2]⟩
  have e := List.ofFn_injective e
  have e0 := congrArg Fin.val (congrFun e 0)
  have e1 := congrArg Fin.val (congrFun e 1)
  simp only [Fin.val_ofNat, Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false] at e0 e1
  omega
theorem twin_zero {i j : ℕ} (b : i < 25 ∧ j < 25) : twin i j ≠ .replicate 32 0 := fun e => by
  rw [twin, ← List.ofFn_const] at e
  have e0 := congrArg Fin.val (congrFun (List.ofFn_injective e) 0)
  simp only [Fin.val_ofNat, if_true, Fin.val_zero] at e0
  omega
/-- The first parties of a row, with zero shares and rests under the zero key. -/
theorem parts_met (hw : Words64) {r d} (S : Glaze.Sized r d) : ∃ p A, ∃ (u : Option (Vec Ints)) (M : Vec dealer.Member),
    Given r p A ∧ Suits r p (u.map (·.val)) ∧ Whole r p A (u.map (·.val)) M.val ∧ M.length = r.signers.val ∧
    (∀ m ∈ M.val, m.share = m.rest ∧ m.rest.val.map ip = .replicate (polys r) 0) ∧
    ∀ m ∈ M.val, ∀ m' ∈ M.val, (strs m.pairs.val)[m'.id.val]! = (strs m'.pairs.val)[m.id.val]! := by
  have big := hw.max
  have sg := S.signers
  have k8 : (par (setOf r.format)).k ≤ 8 ∧ (par (setOf r.format)).l ≤ 7 := by cases r.format <;> decide
  have zero : ip none256 = 0 := ip_none
  let t : Slice Ints := .from (.replicate (par (setOf r.format)).k none256) (by simp; omega)
  have ht : ∀ x ∈ t.val, x = none256 := fun x hx => by
    rw [Slice.from_val] at hx; exact (List.mem_replicate.1 hx).2
  obtain ⟨p, -, pf, key, -, p0, pk⟩ := spec_imp_exists ((publics hw r.format (.repeat _ 0#u8)).2 t t (by simp [t])
    fun x hx v hv => by
      rw [ht x hx, ip_none] at hv
      obtain rfl := (Vector.mem_replicate.1 hv).2
      decide)
  have tz (i) (hi : i < (par (setOf r.format)).k) : ip t.val[i]! = 0 := by
    have : i < t.val.length := by simpa [t] using hi
    rw [getElem!_pos t.val i this, ht _ (List.getElem_mem _), zero]
  let z : Vec Ints := .from (.replicate (polys r) none256) (by simp [polys]; omega)
  have ez : z.val.map ip = .replicate (polys r) 0 := by simp [z, zero]
  have hz : ∀ x ∈ z.val, x = none256 := fun x hx => by
    rw [alloc.vec.Vec.from_val] at hx; exact (List.mem_replicate.1 hx).2
  have sp := S.spare
  obtain ⟨c, ec⟩ := word _ (lcm9 (r.n.val - r.t.val + 1) (by omega)).2
  let u : Option (Vec Ints) := if r.t.val < r.n.val ∧ 13 ≤ r.t.val then some z else none
  have hu : ∀ x ∈ u, x = z := fun x hx => by simp only [u] at hx; split_ifs at hx <;> cases hx; rfl
  let m (i : ℕ) : dealer.Member := ⟨.ofNatCore (i % 32) (by scalar_tac), z, z, c, twins i r.n.val sg.2.2.2⟩
  have tl (i) : (m i).pairs.val.length = r.n.val := twins_length _ _ sg.2.2.2
  have tg (i) {j} (hj : j < r.n.val) : (strs (m i).pairs.val)[j]! = twin i j := twins_get (h := sg.2.2.2) hj
  let M : Vec dealer.Member := .from ((List.range r.signers.val).map m) (by simp; omega)
  have eM : M.val = (List.range r.signers.val).map m := by simp [M]
  have id (i) (hi : i < r.signers.val) : (m i).id.val = i := by simp [m]; omega
  have ei : ids M.val = List.range r.signers.val := by
    rw [ids, eM, List.map_map]
    exact (List.map_congr_left fun i hi => id i (List.mem_range.1 hi)).trans (List.map_id _)
  have each {P : dealer.Member → Prop} (h : ∀ i < r.signers.val, P (m i)) : ∀ x ∈ M.val, P x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (eM ▸ hx)
    exact h i (List.mem_range.1 hi)
  have get (j) (hj : j < polys r) (x : Fin 256) : ((z.val.map ip)[j]!)[x] = 0 := by
    rw [ez, getElem!_pos _ j (by simpa using hj), List.getElem_replicate]; simp
  refine ⟨p, _, u, M, ⟨fun _ => key, by rw [key.pk]; cases r.format <;> decide⟩, ⟨⟨pf, ?_, fun x hx v hv => ?_⟩, by simp [u], fun x hx => ?_⟩,
    ⟨⟨ei ▸ List.pairwise_lt_range, fun i hi => ?_⟩, each fun i _ => ⟨by simp [m, z], by simp [m, z], tl i⟩,
      each fun i hi => ⟨ec, ?_⟩, each fun i hi => ?_, each fun i _ x hx => hz x hx ▸ small_none _, adds_zero _ _ _ _ _ _ (fun j hj x => ?_) (fun i x => ?_)
        fun i hi x => ?_, fun _ => each fun _ _ => rfl, ?_, each fun _ _ z => z⟩, by simp [M], each fun i _ => ⟨rfl, ez⟩, each fun i hi => each fun j hj => ?_⟩
  · show _ ≤ p.t0.val.length
    rw [p0]; simp [t]
  · rw [ht x (p0 ▸ hx), ip_none] at hv
    obtain rfl := (Vector.mem_replicate.1 hv).2
    decide
  · obtain ⟨y, e, rfl⟩ := Option.mem_map.1 hx
    rw [hu y e]; exact ⟨by simp [z], fun a ha => hz a ha ▸ small_none _⟩
  · have := List.mem_range.1 (ei ▸ hi); omega
  · simp only [id i hi, others, show (strs (m i).pairs.val).length = r.n.val from (List.length_map _).trans (tl _)]
    have at' {j} (hj : j ∈ (List.range r.n.val).filter fun j => decide (j ≠ i ∧ j < r.n.val)) :
        (j ≠ i ∧ j < r.n.val) ∧ (strs (m i).pairs.val)[j]! = twin i j :=
      let c := of_decide_eq_true (List.mem_filter.1 hj).2; ⟨c, tg _ c.2⟩
    refine ⟨fun z => ?_, (List.nodup_range.filter _).map_on fun a ha b hb e => ?_⟩
    · obtain ⟨j, hj, e⟩ := List.mem_map.1 z
      exact twin_zero (by have := (at' hj).1; omega) ((at' hj).2.symm.trans e)
    · have := (at' ha).1
      have := (at' hb).1
      have := (twin_eq (by omega)).1 ((at' ha).2.symm.trans (e.trans (at' hb).2))
      omega
  · rw [id i hi]
    have n : (strs (m i).pairs.val).length = r.n.val := (List.length_map _).trans (tl _)
    have own : (strs (m i).pairs.val)[i]! = twin i i := tg _ (by omega)
    refine ⟨by omega, fun e => twin_zero (by omega) (own.symm.trans e), fun j hj ne e => ?_⟩
    have := (twin_eq (i := i) (j := j) (by omega)).1 ((tg _ (n ▸ hj)).symm.trans (e.trans own))
    omega
  · rw [total, Fin.getElem_fin, Vector.getElem_ofFn, List.sum_eq_zero, zero_sub, neg_eq_zero]
    · refine mul_eq_zero_of_right _ ?_
      cases e : u with
      | none => rfl
      | some y => rw [hu y e]; exact get j hj x
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      exact each (P := fun w => ((w.share.val.map ip)[j]!)[x] = 0) (fun _ _ => get j hj x) w hw
  · rw [pk, (Steer.pk_back _ _ (by simp) _ fun a b => by simp [-List.getElem!_eq_getElem?_getD, tz a a.2]).1]
    simp [-List.getElem!_eq_getElem?_getD, tz i i.2]
  · rw [p0, getElem!_pos _ i (by simpa [t] using hi), List.getElem_map, ht _ (List.getElem_mem _), zero]; simp
  · rw [eM, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj lt x hx y hy => ?_
    have hi := List.mem_range.1 hi
    have hj := List.mem_range.1 hj
    have hx : x < r.n.val := hx.trans_eq (tl _)
    have hy : y < r.n.val := hy.trans_eq (tl _)
    rw [id i hi, id j hj, show (strs (m i).pairs.val)[x]! = twin i x from tg _ hx,
      show (strs (m j).pairs.val)[y]! = twin j y from tg _ hy, twin_eq (by omega)]
    omega
  · rw [id i hi, id j hj, show (strs (m i).pairs.val)[j]! = twin i j from tg _ (by omega),
      show (strs (m j).pairs.val)[i]! = twin j i from tg _ (by omega), twin_eq (by omega)]
    omega
theorem installed_met [Ext] (hw : Words64) {r p A} (hr : IsListed r) (ef : p.format = r.format) (k : KeyIs r.format p A)
    (low : Low r.format p) :
    ∃ file x, (file = none ↔ r.dev0.val = 0) ∧ Installed r p file x := by
  by_cases h0 : r.dev0.val = 0
  · exact ⟨none, none, by simp [h0], trivial⟩
  have big := hw.max
  obtain ⟨m, em⟩ : ∃ n, n = 619072 := ⟨_, rfl⟩
  obtain ⟨b, lb⟩ : ∃ b : Slice U8, b.length = 619072 :=
    ⟨.from (.replicate m 0#u8) (by rw [List.length_replicate]; omega), by rw [← em]; simp⟩
  let bd := Centred.basis (bytes p.rho.val) (bytes b.val)
  let l : list.List := ⟨.from [r.number] (by simp; omega), .new _⟩
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (Wide.finds.1 r.number)
  obtain rfl : o = some r := (ho r).2 ⟨hr, rfl⟩
  obtain ⟨A, tab⟩ := table_in p _ ef _ k.matrix low.wide
  have run := Centred.installs hw p A tab l r.number b (some ⟨r.number, arr _ (fix 64 bd), .repeat _ 0#u8⟩) _ (by omega) eo
  have ed' : bytes (arr 64#usize (fix 64 bd)).val = bd :=
    (bytes_arr _ _).trans (ofFn_fix 64 bd (by simp [bd, Centred.basis, digest, Mldsa.read]))
  rw [Centred.install, if_neg (by simpa using lb)] at run
  dsimp only at run
  rw [if_neg (by simp [h0, l, nats, ef]), Option.map_some, ed', Option.filter_some, if_pos (by simp [bd])] at run
  obtain ⟨y, e, hy⟩ := spec_imp_exists run
  cases y with
  | Err _ => exact hy.elim
  | Ok x => exact ⟨some b, some x, by simp [h0], by omega, l, _, e⟩

end Refine.Glaze.Dealer
