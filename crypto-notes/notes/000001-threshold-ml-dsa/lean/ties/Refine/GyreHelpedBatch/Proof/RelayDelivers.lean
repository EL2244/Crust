import Refine.GyreHelpedBatch.Proof.RelayEngine
/-! # The relay on the replies of helpers -/
noncomputable section
namespace Refine.GyreHelpedBatch.Relay
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

theorem flat_fin {M : ℕ} {α : Type} (f : ℕ → List α) : (List.range M).flatMap f = (ofFn fun a : Fin M => f a).flatten := by
  rw [List.flatMap_def, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl
theorem cut_flat {n : ℕ} : ∀ (L : List Bytes) (a : ℕ) (h : a < L.length), (∀ x ∈ L, x.length = n) → cut L.flatten (n * a) n = L[a]
  | x :: L, 0, _, h => by simp [cut, List.take_left' (h x (by simp))]
  | x :: L, a + 1, lt, h => by
    have := cut_flat L a (by simpa using lt) fun y hy => h y (by simp [hy])
    rw [cut, List.flatten_cons, Nat.mul_succ, add_comm, ← List.drop_drop, List.drop_left' (h x (by simp))]
    simpa [cut] using this
theorem cells_ofFn {M : ℕ} (v : Fin M → List Fq) (t : Fin M → Bytes) : cells (ofFn fun a => (v a, t a)) = routed v t := by
  rw [cells, List.flatMap_def, List.map_ofFn]; rfl
theorem readDelivery_routed {M : ℕ} (v : Fin M → List Fq) (t : Fin M → Bytes) (h : ∀ a, (v a).length ≤ 2 ^ 26 ∧ (t a).length = 32) :
    readDelivery (fun a => (v a).length) (routed v t) = some (v, t) := by
  rw [readDelivery, read_enc (enc := fun x : {x : (Fin M → List Fq) × (Fin M → Bytes) // ∀ a, (x.1 a).length = (v a).length ∧ (x.2 a).length = 32} =>
    routed x.1.1 x.1.2) (x := ⟨(v, t), fun a => ⟨rfl, (h a).2⟩⟩) fun y e => ?_]
  · rfl
  have := (routeOk_fixed.apart M (ofFn fun a => (y.1.1 a, y.1.2 a)) (ofFn fun a => (v a, t a)) [] [] ⟨by simp, fun i hi => by simpa [routeOk, (y.2 _).1, (y.2 _).2] using (h _).1⟩
    ⟨by simp, fun i hi => by simpa [routeOk] using h _⟩ (by rw [cells_ofFn, cells_ofFn, e])).1
  have := List.ofFn_injective this
  exact Subtype.ext (Prod.ext (funext fun a => congrArg Prod.fst (congrFun this a)) (funext fun a => congrArg Prod.snd (congrFun this a)))
theorem readLists_wire {M n : ℕ} (v : Fin M → List Fq) (h : ∀ a, (v a).length = n) (hn : n < 2 ^ 32) :
    readLists M n (le 4 M ++ (ofFn fun a => wire (v a)).flatten) = some v := by
  rw [readLists, read_enc (enc := fun x : {x : Fin M → List Fq // ∀ a, (x a).length = n} => le 4 M ++ (ofFn fun a => wire (x.1 a)).flatten)
    (x := ⟨v, h⟩) fun y e => ?_]
  · rfl
  rw [List.append_cancel_left_eq] at e
  have sm (u : Fin M → List Fq) (hu : ∀ a, (u a).length = n) (z) (hz : z ∈ ofFn u) : Small z := by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hz; exact (hu a).trans_lt hn
  have := (flat_inj wire Small (fun _ _ _ _ hx hy e => wire_append_inj hx hy e) _ _ [] [] (sm _ y.2) (sm _ h) (by simp)
    (by simpa only [List.append_nil, List.flatMap_def, List.map_ofFn, Function.comp_def] using e)).1
  rw [List.take_of_length_le (by simp)] at this
  exact Subtype.ext (List.ofFn_injective this)
theorem flat_len {κ : ℕ} (o : List (Fin κ → Fq)) : (o.flatMap ofFn).length = κ * o.length := by
  simp [List.length_flatMap, mul_comm]
theorem flat_same {κ : ℕ} : ∀ o o' : List (Fin κ → Fq), o.length = o'.length → o.flatMap ofFn = o'.flatMap ofFn → o = o'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: o, a' :: o', h, e => by
    obtain ⟨e1, e2⟩ := List.append_inj (by simpa only [List.flatMap_cons] using e) (by simp)
    rw [List.ofFn_injective e1, flat_same o o' (by simpa using h) e2]
theorem readLanes_wire {κ : ℕ} (o : List (Fin κ → Fq)) (h : κ * o.length < 2 ^ 32) : readLanes κ o.length (wire (o.flatMap ofFn)) = some o := by
  rw [readLanes, read_enc (enc := fun x : {x : List (Fin κ → Fq) // x.length = o.length} => wire (x.1.flatMap ofFn)) (x := ⟨o, rfl⟩) fun y e => ?_]
  · rfl
  exact Subtype.ext (flat_same _ _ y.2 (wire_append_inj (a := []) (b := []) (by unfold GyreHelped.Small; rwa [flat_len, y.2])
    (by unfold GyreHelped.Small; rwa [flat_len]) (by simpa using e)).1)
theorem sameLists_wire {M n limit : ℕ} (h0 : 0 < M) (v : Fin M → List Fq) (h : ∀ a, (v a).length = n) (hn : n ≤ limit) (hl : limit < 2 ^ 32)
    {body : ℕ → Bytes} (hb : ∀ a : Fin M, body a = wire (v a)) : ∃ L, sameLists M limit body = some L ∧ ∀ a : Fin M, L a = v a := by
  have one (a : Fin M) : readAs wire (·.length ≤ limit) (body a) = some (v a) := by
    simpa [hb] using readAs_rest (wire_apart (S := (·.length ≤ limit)) fun x h => lt_of_le_of_lt h hl) (x := v a) (h a ▸ hn) []
  refine ⟨fun i => (readAs wire (·.length ≤ limit) (body i)).getD default, ?_, fun a => by beta_reduce; rw [one]; rfl⟩
  rw [sameLists, every_some fun i hi => by rw [one ⟨i, hi⟩]; rfl, Option.filter_some, if_pos]
  refine decide_eq_true fun i hi => ?_
  beta_reduce
  rw [one ⟨i, hi⟩, one ⟨0, h0⟩]; exact (h _).trans (h _).symm
theorem delivers_hold : Delivers := by
  intro g hg B j
  obtain ⟨-, -, m2, hM, -⟩ := hg.bounds
  have hκ : g.κ ≤ 33 := by obtain ⟨⟨_, a, b, _⟩, _⟩ := hg; unfold Geometry.D₀ at b; omega
  have h0 : 0 < g.M := by omega
  have tags {k : Fin 256} {x : Fin g.M → Bytes} (h : ∀ a : Fin g.M, B a = k :: x a) : (∀ i < g.M, (B i).head? = (B 0).head?) ∧
      (B 0).head?.map (·.val) = some k.val ∧ ∀ a : Fin g.M, (B a).tail = x a :=
    ⟨fun i hi => by rw [h ⟨i, hi⟩, h ⟨0, h0⟩]; rfl, by rw [h ⟨0, h0⟩]; rfl, fun a => by rw [h]; rfl⟩
  have rep (b : Bytes) : (List.replicate g.M b).getD j [] = b := by simp [List.getD_eq_getElem?_getD]
  refine ⟨fun x h => ?_, fun v t h => ?_, fun n v hv => ⟨fun hn h => ?_, fun hn h => ?_⟩⟩
  · obtain ⟨t1, t2, t3⟩ := tags fun a => (h a).2
    refine ⟨_, by rw [relayBatch, if_neg (not_not.2 t1), t2]; exact if_pos fun i hi => by rw [(h ⟨i, hi⟩).2, List.length_cons, (h _).1], by simp, ?_⟩
    rw [rep, flat_fin]
    simp only [t3]
    have l (z) (hz : z ∈ ofFn x) : z.length = 64 := by obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hz; exact (h a).1
    exact ⟨by simp [List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def, (h _).1, mul_comm],
      fun a => by rw [cut_flat _ _ (by simp) l]; simp⟩
  · obtain ⟨t1, t2, t3⟩ := tags (x := fun a => le 4 g.M ++ routed (v a) (t a)) fun a => (h a).2
    have one (a : Fin g.M) : readAs (le 4 g.M ++ cells ·) (Laid g.M routeOk) (B a).tail = some (ofFn fun b => (v a b, t a b)) := by
      have := readAs_rest ((routeOk_fixed.apart g.M).pre (le 4 g.M)) (x := ofFn fun b => (v a b, t a b))
        ⟨by simp, fun i hi => by simpa [routeOk] using (h a).1 _⟩ []
      rwa [List.append_nil, if_pos rfl, cells_ofFn, ← t3] at this
    refine ⟨crossed g.M g.M fun i => (readAs (le 4 g.M ++ cells ·) (Laid g.M routeOk) (B i).tail).getD default, ?_, by simp [crossed], ?_⟩
    · rw [relayBatch, if_neg (not_not.2 t1), t2]
      exact congrArg (Option.map _) (every_some fun i hi => by have := one ⟨i, hi⟩; exact Option.isSome_iff_exists.2 ⟨_, this⟩)
    · rw [crossed, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, cells_map, flat_fin]
      simp only [one, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.2, dif_pos]
      exact readDelivery_routed (fun i => v i j) (fun i => t i j) fun a => (h a).1 j
  · obtain ⟨t1, t2, t3⟩ := tags h
    obtain ⟨L, e, hL⟩ := sameLists_wire (body := fun i => (B i).tail) h0 v hv hn (by norm_num) t3
    refine ⟨_, by rw [relayBatch, if_neg (not_not.2 t1), t2]; exact congrArg (Option.map _) e, by simp, ?_⟩
    rw [rep, show L 0 = v ⟨0, h0⟩ from hL ⟨0, h0⟩, hv]
    simp only [hL]
    have := readLanes_wire ((List.range n).map fun t => throughLanes g.κ univ fun a => (v a).getD t 0)
      (by rw [List.length_map, List.length_range]; exact lt_of_le_of_lt (Nat.mul_le_mul hκ hn) (by norm_num))
    rwa [List.length_map, List.length_range, List.flatMap_map] at this
  · obtain ⟨t1, t2, t3⟩ := tags h
    obtain ⟨L, e, hL⟩ := sameLists_wire (body := fun i => (B i).tail) h0 v hv hn (by norm_num) t3
    refine ⟨_, by rw [relayBatch, if_neg (not_not.2 t1), t2]; exact congrArg (Option.map _) e, by simp, ?_⟩
    rw [rep, flat_fin]
    simp only [hL]
    exact readLists_wire v hv (by omega)
end Refine.GyreHelpedBatch.Relay
