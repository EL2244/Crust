import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundBase
import Moulin.Proof.Chain.GateInst
open MoulinMajority
open _root_.Rust moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Shared.Games Moulin.Proof moulin_majority_full
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills)
variable {G : Setup} {i j : Party G} {n : ℕ} {fl : wire.Field} {f : MoulinMajority.Field G}
open Refine.MoulinMajorityFull.Coordinator.Out (WordsAre)

def half (h : Bool) (v : Vals) (k : ℕ) : ℕ := if h then (v k).2.val else (v k).1.val
theorem half_lt (h v k) : half h v k < modulus h := by
  cases h; exacts [ZMod.val_lt (v k).1, ZMod.val_lt (v k).2]
theorem half_add (h a y k) : half h (a + y) k = (half h a k + half h y k) % modulus h := by
  cases h; exacts [ZMod.val_add (a k).1 (y k).1, ZMod.val_add (a k).2 (y k).2]
theorem modulus_lt (h) : modulus h < 2 ^ 44 := by cases h <;> decide
theorem words_iff {l : List U64} {x v} : WordsAre l x v ↔ l.length = x.2 ∧ ∀ k (h : k < l.length), l[k].val = half x.1 v k := by
  constructor
  · intro e
    have n : l.length = x.2 := by simpa using congrArg List.length e
    exact ⟨n, fun k h => by have := congrArg (·[k]?) e; simpa [nats, h, n ▸ h, half] using this⟩
  · rintro ⟨n, e⟩
    exact List.ext_getElem (by simp [n]) fun k a _ => by simpa [nats, half] using e k (by simpa using a)
theorem add_spec (hw : System.Platform.numBits = 64) {v : wire.Vector} {x} (h : VecIs v x) (hv : x.2 < 2 ^ 22) (s : Slice U64) {a}
    (hs : WordsAre s.val x a) (d : Slice U8) {y} (hd : bytes d.val = MoulinMajority.pack [x] y) : add s v d ⦃ r => WordsAre r.val x (a + y) ⦄ := by
  unfold add add_loop
  step with Out.read_words hw h hv d hd as ⟨w, ew⟩
  obtain ⟨n, ew⟩ := words_iff.1 ew
  obtain ⟨m, hs⟩ := words_iff.1 hs
  refine span_loop _ (fun k (r : Slice U64) => r.val.length = x.2 ∧ ∀ i (h : i < r.val.length),
    r.val[i].val = if i < k then half x.1 (a + y) i else half x.1 a i) _ _ _ _ (by simp) ⟨m, by simpa using hs⟩
    (fun k it it' r _ hk en I => ?_) fun it r en I => ?_
  · simp only [add_loop.body, en, bind_tc_ok]
    have hk : k.val < x.2 := by simpa [n] using hk
    have l1 := half_lt x.1 a k.val
    have l2 := half_lt x.1 y k.val
    have l3 := modulus_lt x.1
    have ha := half_add x.1 a y k.val
    have e1 := I.2 k.val (by omega)
    have e2 := ew k.val (by omega)
    have md := h.2.2
    rw [if_neg (by omega)] at e1
    step as ⟨p, hp⟩
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    have : (if z >= v.modulus then z - v.modulus else ok z) ⦃ z' => z'.val = half x.1 (a + y) k.val ⦄ := by
      have hz : z.val = half x.1 a k.val + half x.1 y k.val := by rw [hz, hp, hu, e1, e2]
      split
      · step as ⟨z', e⟩
        rw [e, ha, ← hz, md, Nat.mod_eq_sub_mod (by scalar_tac), Nat.mod_eq_of_lt (by omega)]
      · rw [spec_ok, ha, ← hz, Nat.mod_eq_of_lt (by scalar_tac)]
    step with this as ⟨z', ez⟩
    step as ⟨r', er⟩
    refine ⟨by simp [er, I.1], fun i hi => ?_⟩
    simp only [er, Slice.set_val_eq, List.length_set] at hi ⊢
    rw [List.getElem_set]
    split_ifs with a1 a2 a2 <;> first | omega | (subst a1; exact ez) | (rw [I.2 i hi]; split_ifs <;> first | rfl | omega)
  · simp only [add_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 (words_iff.2 ⟨I.1, fun k hk => by rw [I.2 k hk, if_pos (by simp; omega)]⟩)

def rest : Form → ℕ → Vals → Vals
  | x :: l, k + 1, v => rest l k (skip (span x) v)
  | _, _, v => v
theorem rest_add : ∀ (x : Form) k a y, rest x k (a + y) = rest x k a + rest x k y
  | [], _, _, _ => by simp [rest]
  | _ :: _, 0, _, _ => rfl
  | x :: l, k + 1, a, y => rest_add l k (skip (span x) a) (skip (span x) y)
theorem sums_iff : ∀ {ws : List (alloc.vec.Vec U64)} {x : Form} {v}, SumsAre ws x v ↔ ws.length = x.length ∧
    ∀ k (h : k < ws.length) (h' : k < x.length), WordsAre ws[k].val x[k] (rest x k v)
  | [], [], _ => by simp [SumsAre]
  | [], _ :: _, _ => by simp [SumsAre]
  | _ :: _, [], _ => by simp [SumsAre]
  | w :: ws, y :: x, v => by
    rw [SumsAre, sums_iff]
    constructor
    · rintro ⟨a, b, e⟩
      refine ⟨by simp [b], fun k h h' => ?_⟩
      cases k with
      | zero => exact a
      | succ k => exact e k (by simpa using h) (by simpa using h')
    · rintro ⟨b, e⟩
      exact ⟨e 0 (by simp) (by simp), by simpa using b, fun k h h' => e (k + 1) (by simpa using h) (by simpa using h')⟩
theorem pack_one (x v) (l : Form) : MoulinMajority.pack (x :: l) v = MoulinMajority.pack [x] v ++ MoulinMajority.pack l (skip (span x) v) := by simp [MoulinMajority.pack]
theorem pack_take : ∀ (x : Form) k v (h : k < x.length), MoulinMajority.pack (x.take (k + 1)) v = MoulinMajority.pack (x.take k) v ++ MoulinMajority.pack [x[k]] (rest x k v)
  | y :: l, 0, v, _ => by simp [rest, MoulinMajority.pack]
  | y :: l, k + 1, v, h => by
    rw [List.take_succ_cons, List.take_succ_cons, pack_one, pack_one y v (l.take k), pack_take l k _ (by simpa using h), List.append_assoc]; rfl
theorem pack_split : ∀ (x : Form) k v, MoulinMajority.pack x v = MoulinMajority.pack (x.take k) v ++ MoulinMajority.pack (x.drop k) (rest x k v)
  | [], _, _ => by simp [MoulinMajority.pack]
  | _ :: _, 0, _ => by simp [MoulinMajority.pack, rest]
  | y :: l, k + 1, v => by rw [List.take_succ_cons, pack_one, pack_one y _ (l.take k), pack_split l k, List.append_assoc]; rfl
theorem size_le {x : Form} (u : ∀ y ∈ x, y.2 < 2 ^ 22) : x.size ≤ x.length * 2 ^ 25 := by
  induction x with
  | nil => simp [Form.size]
  | cons y l ih =>
    have := ih fun z m => u z (by simp [m])
    have := u y (by simp)
    simp only [Form.size, List.map_cons, List.sum_cons, List.length_cons, width] at *
    split <;> omega
theorem vecs_at {l x} (h : VecsAre l x) (s : Short 4 l.val) : l.val.length = x.length ∧ x.length ≤ 4 ∧ (∀ y ∈ x, y.2 < 2 ^ 22) ∧
    ∀ k (a : k < l.val.length) (b : k < x.length), VecIs l.val[k] x[k] := by
  have e := List.forall₂_iff_get.1 h
  refine ⟨e.1, e.1 ▸ s.1, fun y m => ?_, fun k a b => e.2 k a b⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
  exact (e.2 k (e.1 ▸ hk) hk).1 ▸ s.2 _ (List.get_mem ..)
theorem len_one (hw : System.Platform.numBits = 64) {v : wire.Vector} {x} (h : VecIs v x) (hv : x.2 < 2 ^ 22) :
    v.len ⦃ r => r.val = Form.size [x] ⦄ :=
  spec_mono (Out.vector_len hw (.inl ⟨x, h⟩) (h.1 ▸ hv)) fun r e => by rw [e, formOf_vec h]; simp
theorem take_sums (hw : System.Platform.numBits = 64) {fl : wire.Field} {x} (h : VecsAre fl.entry x) (s : Short 4 fl.entry.val) (v : alloc.vec.Vec (alloc.vec.Vec U64)) {a}
    (hv : SumsAre v.val x a) (p : Usize) (d : Slice U8) {y} (hd : bytes d.val = MoulinMajority.pack x y) :
    Gathered.take (.Sums v) fl p d ⦃ g => ∃ w, g = .Sums w ∧ SumsAre w.val x (a + y) ⦄ := by
  obtain ⟨n, n4, sm, at'⟩ := vecs_at h s
  obtain ⟨m, hv⟩ := sums_iff.1 hv
  have big := usize_wide hw
  unfold Gathered.take Gathered.take_loop
  have : loop (fun (x : Plan.Span × _ × _) => Gathered.take_loop.body d fl.entry x.1 x.2.1 x.2.2) (⟨0#usize, fl.entry.len⟩, v, 0#usize)
      ⦃ w => SumsAre w.val x (a + y) ⦄ := by
    refine span_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec U64) × Usize) => r.2.val = Form.size (x.take k) ∧ r.1.val.length = x.length ∧
      ∀ i (h : i < r.1.val.length) (h' : i < x.length), WordsAre r.1.val[i].val x[i] (rest x i (if i < k then a + y else a)))
      _ _ _ _ (by simp) ⟨rfl, m, by simpa using hv⟩ (fun k it it' ⟨r, o⟩ _ hk en I => ?_) fun it ⟨r, o⟩ en I => ?_
    · simp only [Gathered.take_loop.body, en, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.deref_mut, Std.lift]
      have hk : k.val < x.length := by simpa [n] using hk
      obtain ⟨o1, o2, o3⟩ := I
      dsimp only at o1 o2 o3
      have vk := at' k.val (by omega) hk
      have sk := sm _ (List.getElem_mem hk)
      have t1 := size_le (x := x.take k.val) fun y m => sm y (List.mem_of_mem_take m)
      have t2 := size_le (x := [x[k.val]]) (by simpa using sk)
      have split := pack_split x (k.val + 1) y
      rw [pack_take x k.val y hk, ← hd] at split
      have ln := congrArg List.length split
      simp only [List.length_append, plen, bytes_length, List.length_take, List.length_cons, List.length_nil] at ln t1 t2
      step as ⟨w, back, ew, eb⟩
      step as ⟨v1, e1⟩
      step as ⟨v2, e2⟩
      step with len_one hw (e2 ▸ vk) sk as ⟨z, ez⟩
      step as ⟨z1, ez1⟩
      step as ⟨s1, es1, _⟩
      step with add_spec hw (e1 ▸ vk) sk w.slice (a := rest x k.val a) (by have := o3 k.val (by omega) hk; rw [if_neg (by omega), ← ew] at this; exact this) s1 (y := rest x k.val y)
        (by rw [es1, vb_slice, split, ez1, o1, ez, List.slice, List.append_assoc, List.drop_left' (plen ..), Nat.add_sub_cancel_left,
          List.take_left' (plen ..)]) as ⟨s2, es2⟩
      step as ⟨v3, e3⟩
      step with len_one hw (e3 ▸ vk) sk as ⟨z2, ez2⟩
      step as ⟨z3, ez3⟩
      refine ⟨?_, by simp [eb, o2], fun i hi h' => ?_⟩
      · rw [ez3, o1, ez2, ← plen _ y, ← plen (x.take (k.val + 1)) y, pack_take x k.val y hk]
        simp [plen]
      · simp only [eb, alloc.vec.Vec.set_val_eq, List.length_set] at hi ⊢
        rw [List.getElem_set]
        split
        · rename_i u; subst u; rw [if_pos (by omega), rest_add]; exact es2
        · have := o3 i hi h'
          rwa [show (if i < k.val + 1 then a + y else a) = if i < k.val then a + y else a by split_ifs <;> first | rfl | omega]
    · simp only [Gathered.take_loop.body, en, bind_tc_ok]
      refine (spec_ok _).2 (sums_iff.2 ⟨I.2.1, fun k a b => ?_⟩)
      have := I.2.2 k a b
      rwa [if_pos (by simp; omega)] at this
  step with this as ⟨w, ew⟩
  exact ⟨w, rfl, ew⟩
theorem write_sums_spec (hw : System.Platform.numBits = 64) {l x} (h : VecsAre l x) (s : Short 4 l.val) (v : alloc.vec.Vec (alloc.vec.Vec U64)) {a}
    (hv : SumsAre v.val x a) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 59) :
    write_sums l.deref v.deref out ⦃ r => bytes r.val = bytes out.val ++ MoulinMajority.pack x a ⦄ := by
  obtain ⟨n, n4, sm, at'⟩ := vecs_at h s
  obtain ⟨m, hv⟩ := sums_iff.1 hv
  unfold write_sums write_sums_loop
  refine span_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ MoulinMajority.pack (x.take k) a) _ _ _ _ (by simp) (by simp [MoulinMajority.pack])
    (fun k it it' r _ hk en I => ?_) fun it r en I => ?_
  · simp only [write_sums_loop.body, en, bind_tc_ok]
    have hk : k.val < x.length := by simpa [n] using hk
    have t1 := size_le (x := x.take k.val) fun y m => sm y (List.mem_of_mem_take m)
    have ln := congrArg List.length I
    simp only [List.length_append, plen, bytes_length, List.length_take] at ln t1
    step as ⟨v1, e1⟩
    have : k.val < v.deref.length := by simp; omega
    step as ⟨w, e2⟩
    simp only [Plan.deref_val] at e1 e2
    step with Out.write_words hw (e1 ▸ at' k.val (by omega) hk) (sm _ (List.getElem_mem hk)) r (by omega) w.deref (y := rest x k.val a)
      (by rw [Plan.deref_val, e2]; exact hv k.val (by omega) hk) as ⟨r', er⟩
    rw [er, I, pack_take x k.val a hk, List.append_assoc]
  · simp only [write_sums_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 (by simpa [n] using I)
theorem zeros_spec {l x} (h : VecsAre l x) (s : Short 4 l.val) :
    Gathered.new_loop0 ⟨0#usize, l.len⟩ l (alloc.vec.Vec.new _) ⦃ w => SumsAre w.val x 0 ⦄ := by
  obtain ⟨n, n4, sm, at'⟩ := vecs_at h s
  have z : ∀ (x : Form) k, rest x k 0 = 0 := fun x k => by simpa using rest_add x k 0 0
  unfold Gathered.new_loop0
  refine span_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec U64)) => r.val.length = k ∧
    ∀ i (h : i < r.val.length) (h' : i < x.length), WordsAre r.val[i].val x[i] 0) _ _ _ _ (by simp) (by simp)
    (fun k it it' r _ hk en I => ?_) fun it r en I => ?_
  · simp only [Gathered.new_loop0.body, en, bind_tc_ok]
    have hk : k.val < x.length := by simpa [n] using hk
    have := I.1
    step as ⟨v1, e1⟩
    step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 v1.count rfl as ⟨w, e2, _⟩
    step as ⟨r', er⟩
    refine ⟨by simp [er, I.1], fun i a b => ?_⟩
    simp only [er, List.getElem_append]
    split
    · exact I.2 i _ b
    · obtain rfl : i = k.val := by simp [er] at a; omega
      refine words_iff.2 ⟨by simp [e2, e1, (at' _ (by omega) hk).1], fun m _ => ?_⟩
      simp [e2, half]
  · simp only [Gathered.new_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 (sums_iff.2 ⟨by simpa [n] using I.1, fun k a b => by rw [z]; exact I.2 k a b⟩)
end Refine.MoulinMajorityFull.Coordinator.Cf
