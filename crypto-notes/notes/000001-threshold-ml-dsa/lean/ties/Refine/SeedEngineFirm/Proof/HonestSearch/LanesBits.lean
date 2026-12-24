import Refine.SeedEngineFirm.Proof.HonestSearch.LanesReach
import Refine.SeedEngineFirm.Proof.Dispute.Unfold
/-! # A sum of bits is the sum of its leaves -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof.Safe Refine.SeedEngineFirm.Proof.Bridge
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset hiding fold
variable {b : Seen} {s : store.Store} {m : Mem} {w i : ℕ}

/-- The point on a lane of bits or of K. -/
def bitPoint (b : Seen) (a : ℕ × ℕ) : K := point (deadK (deg b.P)) b a.1 a.2
theorem lane_ks (n : ℕ) (ring : Ring) (v : Vec) (i : ℕ) : (deadK n).lane ring v i = v.ks.getD i 0 := by unfold Dead.lane; split <;> rfl
theorem ks_of {n planes ring count d v} (h : IsVec n planes ring count d v) (r : ring = .Bit ∨ ring = .K) (t : v.There) :
    v = .k v.ks ∧ v.ks.length = count := by
  rcases r with rfl | rfl
  · obtain ⟨a, -, e, p⟩ := h.bit t; exact ⟨e, by rw [p.2.2]; simp⟩
  · obtain ⟨a, -, rfl, l⟩ := h.k t; exact ⟨rfl, by simpa [Vec.ks, elsK] using l⟩
/-- The batch has ended: all masks have moved, and all other wires are there. -/
structure AllMoved (b : Seen) (s : store.Store) : Prop where
  plan : FirmOk b.P ∧ b.P.run = false
  moved : ∀ p < b.P.steps.val.length, ∀ a ∈ moves (step b.P p), b.x.points a.1.val = .none
  stands : Stands b.P s b.x
theorem pt_there (t : (b.x.points w).There) (i : ℕ) : bitPoint b (w, i) = (b.x.points w).ks.getD i 0 := by
  unfold bitPoint point; dsimp only
  split
  exacts [by rw [if_pos t, lane_ks], lane_ks ..]
theorem AllMoved.val (E : AllMoved b s) (L : Lasts b.P m b.x) (r : (node b.P w).ring = .Bit ∨ (node b.P w).ring = .K) (t : (m.points w).There)
    (z : SeedEngineFirm.Proof.Bridge.Sized b.P m w) (hi : i < (node b.P w).count.val) : bitPoint b (w, i) = (m.points w).ks.getD i 0 := by
  rcases L.1 w t with e | ⟨a, ha, e1, e2, e3⟩
  · rw [pt_there (e ▸ t), e]
  obtain ⟨p, hp, c, hc, u, -, rfl, rfl⟩ := mask_move ha
  obtain ⟨w1, w2, -⟩ := (flows E.plan.1).wires p hp c hc
  obtain ⟨_, z⟩ := z
  obtain ⟨k1, k2⟩ := ks_of z r t
  have k3 := (ks_of (E.stands.point w2.1) (by rw [w2.2.1, ← w1.2.1]; exact r) e2).2
  simp only [bitPoint, point, Option.mem_def.1 ha, E.moved p hp c hc, Vec.There, ne_eq, not_true, if_false, lane_ks]
  dsimp only at e1 e2
  rw [k1] at e1
  rw [e1] at e2 k3 ⊢
  generalize b.x.publics u.val = e at *
  cases e <;> try exact (e2 rfl).elim
  simp only [Vec.add, Vec.ks, List.length_zipWith, w2.2.2, ← w1.2.2] at k3 ⊢
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega), List.getElem_zipWith,
    add_sub_cancel_right]
theorem AllMoved.bit (E : AllMoved b s) {p count} (h : IsShown b.P p .Bit count) (t : (b.x.publics p).There) : b.x.publics p = .k (b.x.publics p).ks ∧
    (b.x.publics p).ks.length = count ∧ ∀ i < count, (b.x.publics p).ks.getD i 0 = (decide ((b.x.publics p).ks.getD i 0 = 1)).toNat := by
  have k := E.stands.publics.at h.1 h.2.2.2
  rw [h.2.1, h.2.2.1] at k
  obtain ⟨a, -, e, q⟩ := k.bit t
  refine ⟨e, by rw [q.2.2]; simp, fun i hi => ?_⟩
  rw [q.2.2, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, sum_range_one, pow_zero, mul_one, bitK]
  cases SeedEngine.bit a.val _ <;> simp
theorem add_all {α : Type} (l : List α) (x : α → Vec) {n : ℕ} (h : ∀ a ∈ l, x a = .k (x a).ks ∧ (x a).ks.length = n) (u : List K) (hu : u.length = n)
    (hi : i < n) : (l.foldl (fun (sum : Vec) a => sum.add (x a)) (.k u)).ks.getD i 0 = u.getD i 0 + (l.map fun a => (x a).ks.getD i 0).sum := by
  induction l generalizing u with
  | nil => simp [Vec.ks]
  | cons a l ih =>
    obtain ⟨e, la⟩ := h a (.head _)
    rw [List.foldl_cons, e, show (Vec.k u).add (.k (x a).ks) = .k (List.zipWith (· + ·) u (x a).ks) from rfl,
      ih (fun c hc => h c (.tail _ hc)) _ (by simp [hu, la]), List.map_cons, List.sum_cons, ← add_assoc]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem u _ (by omega), List.getD_eq_getElem (x a).ks _ (by omega), List.getElem_zipWith]
theorem at_sum {α : Type} (l : List α) (g : α → K) (i : ℕ) : (l.map g).getD i 0 = (l[i]?.toList.map g).sum := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> simp
theorem part_map (l : List K) {a n : ℕ} (h : a + n ≤ l.length) : (l.drop a).take n = (List.range' a n).map (l.getD · 0) :=
  List.ext_getElem (by simp; omega) fun j h1 h2 => by simp at h2; simp [List.getElem?_eq_getElem (show a + j < l.length by omega)]
theorem down_unfolds {P : Plan} {d} (e : down P m w i = some d) : Unfolds P w ∧ ∀ c ∈ d.1, c.1 ∈ operands (node P w).op := by
  unfold down at e
  dsimp only at e
  split at e <;> rename_i t <;> cases e <;> refine ⟨by simp [Unfolds, t, Local], fun c hc => ?_⟩ <;> rw [t] <;> simp only [operands]
  · simp at hc ⊢; rcases hc with rfl | rfl <;> simp
  · simp_all
  · split at hc <;> simp_all
  · simp_all
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc; exact List.mem_map_of_mem ha
  all_goals try cases hc
  all_goals
    obtain ⟨a, ha, k⟩ := List.mem_flatMap.1 (List.mem_of_getElem? (Option.mem_toList.1 hc))
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 k
    exact List.mem_map.2 ⟨a, ha, rfl⟩
theorem AllMoved.down (E : AllMoved b s) (hw : w < b.P.nodes.val.length) (hi : i < (node b.P w).count.val) {d} (e : down b.P b.x w i = some d)
    (t : (b.x.points w).There) (M : Made b.P b.x w) : bitPoint b (w, i) = (d.1.map (bitPoint b)).sum + d.2.toNat := by
  obtain ⟨m, L, o1, o2, ev⟩ := M
  have N := E.plan.1.nodes w hw
  obtain ⟨u, op⟩ := down_unfolds e
  have bits := (Safe.operand_bit N u.2.2).1
  have ks : ∀ a ∈ operands (node b.P w).op, m.points a = .k (m.points a).ks ∧ (m.points a).ks.length = (node b.P a).count.val := fun a ha =>
    let ⟨t, _, z⟩ := o1 a ha; ks_of z (.inl (bits a ha)) t
  rw [pt_there t, ev, List.map_congr_left fun c hc => E.val L (.inl (bits _ (op c hc))) (o1 _ (op c hc)).1 (o1 _ (op c hc)).2
    (down_lt E.plan.1.toFramed hw hi e c hc).2.2.1, linear_congr (u := b.x.publics) (fun _ _ => rfl) fun p hp => (L.2 p (o2 p hp)).symm]
  replace o2 : ∀ p ∈ coefficients (node b.P w).op, (b.x.publics p).There := fun p hp => L.2 p (o2 p hp) ▸ o2 p hp
  have k := N.2.2.2.2
  have zip : ∀ (f : K → K → K) (x y : List K), i < x.length → i < y.length → (List.zipWith f x y).getD i 0 = f (x.getD i 0) (y.getD i 0) :=
    fun f x y h1 h2 => by rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_zipWith]
  have add : ∀ x y : Vec, x = .k x.ks → y = .k y.ks → i < x.ks.length → i < y.ks.length → (x.add y).ks.getD i 0 = x.ks.getD i 0 + y.ks.getD i 0 :=
    fun x y e1 e2 h1 h2 => by
      refine Eq.trans ?_ (zip (· + ·) _ _ h1 h2)
      conv_lhs => rw [e1, e2]
      rfl
  have mul : ∀ x y : Vec, x = .k x.ks → y = .k y.ks → i < x.ks.length → i < y.ks.length → (x.mul y).ks.getD i 0 = x.ks.getD i 0 * y.ks.getD i 0 :=
    fun x y e1 e2 h1 h2 => by
      refine Eq.trans ?_ (zip (· * ·) _ _ h1 h2)
      conv_lhs => rw [e1, e2]
      rfl
  unfold Dispute.down at e
  unfold Batch.linear
  dsimp only at e
  split at e <;> rename_i q <;> cases e <;> rw [q] at k ks o2 ⊢ <;> simp only [operands, coefficients, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at k ks o2 ⊢
  · rw [add _ _ ks.1.1 ks.2.1 (by rw [ks.1.2, k.2.1.2]; exact hi) (by rw [ks.2.2, k.2.2.2]; exact hi)]; simp
  · rw [add _ _ ks.1 rfl (by rw [ks.2, k.2.2]; exact hi) (by simpa [Vec.ks] using hi)]; simp [hi, show ∀ l, (Vec.k l).ks = l from fun _ => rfl]
  · obtain ⟨p1, p2, p3⟩ := E.bit k.2.2.1 o2
    rw [mul _ _ ks.1 p1 (by rw [ks.2, k.2.1.2]; exact hi) (p2 ▸ hi)]
    have := p3 i hi
    split <;> rename_i c
    · rw [of_decide_eq_true c]; simp
    · rw [this, Bool.eq_false_iff.2 c]; simp
  · obtain ⟨p1, p2, p3⟩ := E.bit k.2.2.1 o2
    rw [add _ _ ks.1 p1 (by rw [ks.2, k.2.1.2]; exact hi) (p2 ▸ hi), ← p3 i hi]; simp
  · rw [add_all _ (fun a : Wire => m.points a.val) (fun a ha => ⟨(ks a ha).1, (ks a ha).2.trans (congrArg _ (k.2.2 a ha).2)⟩) _ (by simp) hi, add_comm]
    simp [hi, bitK, Function.comp_def]
  · rw [← at_sum, List.map_flatMap, List.flatMap_congr fun a ha => part_map _ (by rw [(ks a ha).2]; exact (k.2.2 a ha).2)]
    simp [Vec.ks, Function.comp_def]
  · obtain ⟨a, -, la, ea⟩ := (E.stands.publics.any k.2.2.1).picks k.2.2.2.1 o2
    have li : i < (nats a.val).length := by simp [la, k.2.2.2.2.1, hi]
    rw [← at_sum, List.map_flatMap, ea, List.flatMap_congr (g := fun a : Wire => (List.range' 0 (node b.P a.val).count.val).map ((m.points a.val).ks.getD · 0))
      fun a ha => by rw [← part_map _ (by rw [(ks a ha).2]; omega), List.drop_zero, ← (ks a ha).2, List.take_length]]
    simp only [Vec.ks, List.map_map, Function.comp_def, Bool.toNat_false, Nat.cast_zero, add_zero]
    rw [List.getD_eq_getElem _ _ (by simpa using li), List.getElem_map, List.getD_eq_getElem (nats a.val) _ li]
  · simp [Vec.zero, Vec.ks, hi]
theorem flat_sumK {α : Type} (l : List α) (f : α → List K) : (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l <;> simp_all
theorem AllMoved.ends (E : AllMoved b s) (M : ∀ w < b.P.nodes.val.length, Unfolds b.P w → (b.x.points w).There ∧ Made b.P b.x w) :
    ∀ n a, a.1 < n → BitLane b.P a → bitPoint b a = ((ends b.P b.x a).1.map (bitPoint b)).sum + (ends b.P b.x a).2
  | n + 1, a, lt, ha => by
    cases e : Dispute.down b.P b.x a.1 a.2 with
    | none => simp [ends_none e]
    | some d =>
      obtain ⟨t, k⟩ := M _ ha.1 (down_unfolds e).1
      rw [ends_some E.plan.1.toFramed ha e, show bitPoint b a = _ from E.down ha.1 ha.2.1 e t k, List.map_congr_left fun c hc =>
        let k := down_lt E.plan.1.toFramed ha.1 ha.2.1 e c hc; E.ends M n c (by omega) k.2, List.sum_map_add]
      simp only [List.map_flatMap, flat_sumK, Nat.cast_add, Nat.cast_list_sum, List.map_map, Function.comp_def]
      ring
theorem odd_sum (l : List (ℕ × ℕ)) (f : ℕ × ℕ → K) : ((l.dedup.filter fun a => Odd (l.count a)).map f).sum = (l.map f).sum := by
  rw [Finset.sum_list_map_count l, ← List.sum_toFinset _ (l.nodup_dedup.filter _), List.toFinset_filter,
    show l.dedup.toFinset = l.toFinset by ext; simp, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have e : ∀ n : ℕ, n • f a = if decide (Odd n) = true then f a else 0 := fun n => by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> simp [succ_nsmul, mul_nsmul', CharTwo.two_eq_zero]
  rw [e]
  congr
  exact lawful_beq_subsingleton _ _

end Refine.SeedEngineFirm.Dispute
