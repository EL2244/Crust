import Refine.MoulinMajorityFull.Proof.CircuitPath
import Refine.MoulinMajorityFull.Proof.ProgramRoundBoard2
open Moulin moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

def recVals (p : List field.Fp) (lists : List ℕ) (l : List program.Claims) : List Fp :=
  l.flatMap fun r => (List.range r.len.val).map (claimVal p lists r)
def RecOk (p : List field.Fp) (lists : List ℕ) (r : program.Claims) : Prop :=
  r.less.val ≤ 1 ∧ Reads lists r.x 0 (r.per.val * r.len.val) p.length ∧ Reads lists r.y 0 (r.per.val * r.len.val) p.length ∧
    (Reads lists r.v 0 r.len.val p.length ∨ r.v.len.val = 0)

theorem take_drop_succ {α : Type} (l : List α) (a i : ℕ) (hai : a ≤ i) (hi : i < l.length) :
    (l.take (i + 1)).drop a = (l.take i).drop a ++ [l[i]] := by
  rw [List.take_add_one, List.drop_append_of_le_length (by simp; omega), List.getElem?_eq_getElem hi]
  rfl

theorem outer_spec (c : program.Program) (a en : Usize) (he : en.val = c.claims.val.length) (hae : a.val ≤ en.val)
    (boarding : secret.Secret (alloc.vec.Vec field.Fp))
    (hrec : ∀ r ∈ c.claims.val, RecOk (pts c) (c.lists.val.map (·.val)) r)
    (hp : ∀ z ∈ pts c, FpOk z) (hb : ∀ z ∈ (boarding : alloc.vec.Vec field.Fp).val, FpOk z)
    (hroom : (boarding : alloc.vec.Vec field.Fp).val.length + ((c.claims.val.drop a.val).map (·.len.val)).sum ≤ Usize.max) :
    Program.outbound_loop0 ⟨a, en⟩ c.points c.follows c.received c.signs c.dealt c.taken c.wires c.nodes c.terms
      c.inputs c.maps c.floor c.lists c.bounds c.kept c.claims c.count c.products c.values c.used boarding ⦃ b =>
      (∀ z ∈ (b : alloc.vec.Vec field.Fp).val, FpOk z) ∧
      (b : alloc.vec.Vec field.Fp).val.map fpOf = (boarding : alloc.vec.Vec field.Fp).val.map fpOf ++
        recVals (pts c) (c.lists.val.map (·.val)) (c.claims.val.drop a.val) ⦄ := by
  unfold Program.outbound_loop0
  refine Loop.range_loop _ en.val (fun j (b : secret.Secret (alloc.vec.Vec field.Fp)) => a.val ≤ j ∧
      (b : alloc.vec.Vec field.Fp).val.length = (boarding : alloc.vec.Vec field.Fp).val.length +
        (((c.claims.val.take j).drop a.val).map (·.len.val)).sum ∧
      (∀ z ∈ (b : alloc.vec.Vec field.Fp).val, FpOk z) ∧
      (b : alloc.vec.Vec field.Fp).val.map fpOf = (boarding : alloc.vec.Vec field.Fp).val.map fpOf ++
        recVals (pts c) (c.lists.val.map (·.val)) ((c.claims.val.take j).drop a.val)) _ _ _ rfl hae
      ⟨le_rfl, by simp, hb, by simp [recVals]⟩ ?_ ?_
  · intro i it it' b hi e ⟨ha, h1, h2, h3⟩
    unfold Program.outbound_loop0.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    simp only [bind_tc_ok]
    have hi' : i.val < c.claims.val.length := he ▸ hi
    have hi'' : i.val < alloc.vec.Vec.length c.claims := hi'
    step as ⟨r1, hr1⟩
    step as ⟨r2, hr2⟩
    subst hr1 hr2
    have hmem : c.claims.val[i.val] ∈ c.claims.val := List.getElem_mem _
    obtain ⟨q1, q2, q3, q4⟩ := hrec _ hmem
    have hsplit := take_drop_succ c.claims.val a.val i.val ha hi'
    have hpre : ((c.claims.val.take (i.val + 1)).drop a.val) <+: c.claims.val.drop a.val := by
      rw [List.drop_take]; exact List.take_prefix _ _
    have hsum := (hpre.map (·.len.val)).sublist.sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [hsplit] at hsum
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum
    have hroom' : (b : alloc.vec.Vec field.Fp).val.length + (c.claims.val[i.val]).len.val ≤ Usize.max := by omega
    simp only [Std.lift, bind_tc_ok]
    step with middle_spec c (c.claims.val[i.val]) b (UScalar.cast UScalarTy.Usize (c.claims.val[i.val]).len)
      (UScalar.cast UScalarTy.Usize (c.claims.val[i.val]).per) (usize_of_u32 _) (usize_of_u32 _) q1 q2 q3 q4 hp h2 hroom'
      as ⟨nb, hnb1, hnb2⟩
    have hlen := congrArg List.length hnb2
    simp only [List.length_map, List.length_append, List.length_range] at hlen
    refine ⟨nb, rfl, by omega, ?_, hnb1, ?_⟩
    · rw [hlen, h1, hsplit]; simp [add_assoc]
    · rw [hnb2, h3, hsplit]; simp [recVals, List.flatMap_append, List.append_assoc]
  · intro it b e ⟨ha, h1, h2, h3⟩
    unfold Program.outbound_loop0.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    simp only [bind_tc_ok]
    have ht : c.claims.val.take en.val = c.claims.val := List.take_of_length_le (by omega)
    rw [ht] at h3
    exact ⟨b, rfl, h2, h3⟩

def shapeV (m : Prog) (ys : Ys) (s : List (ℕ × ℕ) × Option ℕ × Bool) : Fp :=
  (s.1.map fun p => m.val ys p.1 * m.val ys p.2).sum + s.2.1.elim 0 fun w => if s.2.2 then -m.val ys w else m.val ys w

theorem boarding_shape (m : Prog) (ys : Ys) : m.boarding ys = (m.claims.drop m.landed).map (shapeV m ys ∘ CW.shape) := by
  unfold Prog.boarding
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp, shapeV, CW.shape, Prog.added]
  cases x.add <;> rfl

theorem drop_shapes {c : program.Program} {m : Prog} (h : Is c m) :
    (m.claims.drop m.landed).map CW.shape = (c.claims.val.drop c.received.val).flatMap (cw m.lists) := by
  rw [List.map_drop, ← h.claims, ← h.landed.2]
  have e : c.claims.val.flatMap (cw m.lists) = (c.claims.val.take c.received.val).flatMap (cw m.lists) ++
      (c.claims.val.drop c.received.val).flatMap (cw m.lists) := by rw [← List.flatMap_append, List.take_append_drop]
  rw [e, List.drop_left]

theorem list_sum_range (n : ℕ) (g : ℕ → Fp) : ((List.range n).map g).sum = ∑ j ∈ range n, g j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem point_val {c : program.Program} {m : Prog} (h : Is c m) (hd : m.follows = false) {w : ℕ} (hw : w < m.wires)
    (hn : m.wait w = false) (v : ℕ → Fp) : fpOf ((pts c).getD w 0#u64) = m.val (m.path v) w :=
  ((h.points hd).2 w hw).2.1 hn v

theorem claimVal_eq {c : program.Program} {m : Prog} (h : Is c m) (hd : m.follows = false) (v : ℕ → Fp)
    {r : program.Claims} (hr : r ∈ c.claims.val) {k : ℕ} (hk : k < r.len.val) :
    claimVal (pts c) (c.lists.val.map (·.val)) r k = shapeV m (m.path v) ((cw m.lists r)[k]'(by simp [cw, hk])) := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.recs r hr
  have hmem : (cw m.lists r)[k]'(by simp [cw, hk]) ∈ m.claims.map CW.shape := by
    rw [← h.claims]; exact List.mem_flatMap.2 ⟨r, hr, List.getElem_mem _⟩
  obtain ⟨x, hx, hxs⟩ := List.mem_map.1 hmem
  obtain ⟨hp, ha⟩ := h.ready x hx
  have hl : c.lists.val.map (·.val) = m.lists := h.lists
  have hxs' : x.pairs = (List.range r.per.val).map (fun j => ((wv r.x).get m.lists (r.per.val * k + j),
      (wv r.y).get m.lists (r.per.val * k + j))) ∧ x.add = (if r.v.len.val = 0 then none else some ((wv r.v).get m.lists k)) ∧
      x.less = decide (r.less.val = 1) := by
    simp only [CW.shape, cw, List.getElem_map, List.getElem_range] at hxs
    exact ⟨(Prod.mk.inj hxs).1, (Prod.mk.inj (Prod.mk.inj hxs).2).1, (Prod.mk.inj (Prod.mk.inj hxs).2).2⟩
  have hwx := r5 r.x (by simp)
  have hwy := r5 r.y (by simp)
  have hwv := r5 r.v (by simp)
  rw [hl, ← hxs]
  simp only [shapeV, CW.shape, claimVal, addVal]
  congr 1
  · rw [hxs'.1, prodSum, Nat.cast_sum, List.map_map, list_sum_range, Finset.sum_Ico_eq_sum_range]
    have e1 : r.per.val * (k + 1) - r.per.val * k = r.per.val := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e1]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < r.per.val := Finset.mem_range.1 hj
    have hjl : r.per.val * k + j < r.per.val * r.len.val :=
      calc r.per.val * k + j < r.per.val * k + r.per.val := by omega
        _ = r.per.val * (k + 1) := by ring
        _ ≤ r.per.val * r.len.val := Nat.mul_le_mul_left _ hk
    have hpm : ((wv r.x).get m.lists (r.per.val * k + j), (wv r.y).get m.lists (r.per.val * k + j)) ∈ x.pairs := by
      rw [hxs'.1]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj', rfl⟩
    have hn := hp _ hpm
    simp only [Function.comp, Nat.cast_mul]
    rw [← point_val h hd (hwx.2 _ (by rw [r1]; exact hjl)) hn.1 v,
      ← point_val h hd (hwy.2 _ (by rw [r2, r1]; exact hjl)) hn.2 v]
    rfl
  · by_cases e0 : r.v.len.val = 0
    · simp only [hxs'.2.1, e0, if_true]; rfl
    · have hkv : k < r.v.len.val := by rcases r3 with e | e <;> omega
      have hn := ha _ (by rw [hxs'.2.1, if_neg e0]; rfl)
      simp only [hxs'.2.1, if_neg e0, Option.elim_some, hxs'.2.2, decide_eq_true_eq]
      rw [point_val h hd (hwv.2 _ hkv) hn v]

theorem recVals_eq {c : program.Program} {m : Prog} (h : Is c m) (hd : m.follows = false) (v : ℕ → Fp) :
    recVals (pts c) (c.lists.val.map (·.val)) (c.claims.val.drop c.received.val) = m.boarding (m.path v) := by
  rw [boarding_shape, ← List.map_map, drop_shapes h, List.map_flatMap]
  unfold recVals
  refine List.flatMap_congr fun r hr => ?_
  apply List.ext_getElem (by simp [cw]) fun k h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact claimVal_eq h hd v (List.mem_of_mem_drop hr) (by simpa using h1)

theorem recOk_of {c : program.Program} {m : Prog} (h : Is c m) (hd : m.follows = false) {r : program.Claims}
    (hr : r ∈ c.claims.val) : RecOk (pts c) (c.lists.val.map (·.val)) r := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.recs r hr
  have hl : c.lists.val.map (·.val) = m.lists := h.lists
  have hpl := (h.points hd).1
  have hw := h.room.1.1
  have reads (w : program.Wires) (hw5 : IsW c w (wv w) ∧ ∀ i < w.len.val, (wv w).get m.lists i < m.wires) (n : ℕ)
      (hn : n ≤ w.len.val) : Reads (c.lists.val.map (·.val)) w 0 n (pts c).length := by
    intro t _ ht
    have hg := hw5.2 t (by omega)
    refine ⟨by omega, fun e => ?_, fun e => ?_, by rw [hl, hpl]; exact hg⟩
    · simp only [Wv.get, wv, e, if_true] at hg; omega
    · have := (hw5.1.2 e (by omega)).2.1; simp; omega
  refine ⟨r4, reads _ (r5 r.x (by simp)) _ (by omega), reads _ (r5 r.y (by simp)) _ (by omega), ?_⟩
  rcases r3 with e | e
  · exact .inr e
  · exact .inl (reads _ (r5 r.v (by simp)) _ (by omega))

theorem pts_ok {c : program.Program} {m : Prog} (h : Is c m) (hd : m.follows = false) : ∀ z ∈ pts c, FpOk z := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have := ((h.points hd).2 i (by rw [← (h.points hd).1]; exact hi)).1
  rwa [List.getD_eq_getElem _ _ hi] at this

theorem lens_sum {c : program.Program} {m : Prog} (h : Is c m) : (c.claims.val.map (·.len.val)).sum = m.count := by
  have e := congrArg List.length h.claims
  simp only [List.length_flatMap, List.length_map, cw, List.length_range] at e
  rw [e]; rfl

theorem boarding_spec (h : Is c m) :
    c.outbound ⦃ r => (m.follows = false → (∀ x ∈ (r : alloc.vec.Vec field.Fp).val, FpOk x) ∧
      ∀ v, (r : alloc.vec.Vec field.Fp).val.map fpOf = m.boarding (m.path v)) ∧
      (m.follows = true → (r : alloc.vec.Vec field.Fp).val = []) ⦄ := by
  unfold Program.outbound
  have hfo := h.follows
  cases hf : m.follows
  · rw [hf] at hfo
    rw [if_neg (fun e => by rw [e] at hfo; simp at hfo)]
    have hvl : c.values.val.length ≤ c.count.val := by
      have e1 := congrArg List.length h.values.1
      rw [List.length_map] at e1
      rw [e1, h.count]; exact h.shown
    simp only [program.Program.waiting]
    step as ⟨w, hw⟩
    simp only [secret_new_eq, bind_tc_ok]
    have hroom : (alloc.vec.Vec.with_capacity field.Fp w).val.length +
        ((c.claims.val.drop c.received.val).map (·.len.val)).sum ≤ Usize.max := by
      have e2 := lens_sum h
      have e3 : ((c.claims.val.drop c.received.val).map (·.len.val)).sum ≤ (c.claims.val.map (·.len.val)).sum := by
        rw [List.map_drop]; exact (List.drop_sublist _ _).sum_le_sum (fun _ _ => Nat.zero_le _)
      have e4 : m.count ≤ Usize.max := by rw [← h.count]; scalar_tac
      have e5 : (alloc.vec.Vec.with_capacity field.Fp w).val.length = 0 := by simp [alloc.vec.Vec.with_capacity]
      rw [e5]; omega
    step with outer_spec c c.received (alloc.vec.Vec.len c.claims) (by simp) h.landed.1
      (alloc.vec.Vec.with_capacity field.Fp w) (fun r hr => recOk_of h hf hr) (pts_ok h hf)
      (by simp [alloc.vec.Vec.with_capacity]) hroom as ⟨b, hb1, hb2⟩
    refine ⟨hb1, fun v => ?_, fun e => by cases e⟩
    rw [hb2, recVals_eq h hf v]
    simp [alloc.vec.Vec.with_capacity]
  · rw [hf] at hfo
    rw [if_pos (UScalar.eq_of_val_eq (by rw [hfo]; rfl))]
    simp [secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]

end Refine.MoulinMajorityFull.Prog.Round
