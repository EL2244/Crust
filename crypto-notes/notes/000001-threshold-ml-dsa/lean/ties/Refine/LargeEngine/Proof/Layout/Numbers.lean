import Refine.LargeEngine.Proof.Layout.Blocks
import Refine.SeedEngine.Proof.Hash
/-! # The numbers that the digest of a plan takes -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open Common (Bytes)

/-- A loop that appends F x for each item x of a list. -/
theorem append_loop {α : Type} (l : List α) (F : α → Bytes)
    (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8))) (n : Usize) (hn : n.val = l.length)
    (out : alloc.vec.Vec U8) {cap : ℕ} (hc : out.val.length + (l.flatMap F).length ≤ cap)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U8) (h : i.val < l.length), nextOf it = ok (some i, it') → x.val.length + (F l[i.val]).length ≤ cap →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ bytes x'.val = bytes x.val ++ F l[i.val] ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => bytes r.val = bytes out.val ++ l.flatMap F ⦄ := by
  refine index_loop body (fun k x => bytes x.val = bytes out.val ++ (l.take k).flatMap F) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have hl : i.val < l.length := hn ▸ hi
    have e1 : (l.take (i.val + 1)).flatMap F = (l.take i.val).flatMap F ++ F l[i.val] := by
      rw [List.take_succ_eq_append_getElem hl, List.flatMap_append]; simp
    have e2 := ((List.take_sublist (i.val + 1) l).flatMap F).length_le
    have e3 := congrArg List.length h
    rw [e1] at e2
    simp only [List.length_append, bytes_length] at e2 e3
    refine spec_mono (hs i it it' x hl e (by omega)) ?_
    rintro _ ⟨x', rfl, h'⟩
    exact ⟨_, rfl, by rw [h', h, e1, List.append_assoc]⟩
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', by rw [h, hn, List.take_length]⟩

@[simp] theorem eights_length (l : List ℕ) : (eights l).length = 8 * l.length := by simp [eights, List.length_flatMap, Nat.mul_comm]
theorem eights_append (a b : List ℕ) : eights (a ++ b) = eights a ++ eights b := List.flatMap_append
theorem eights_flat {α : Type} (l : List α) (f : α → List ℕ) : eights (l.flatMap f) = l.flatMap fun x => eights (f x) := List.flatMap_assoc
theorem eights_map {α : Type} (l : List α) (f : α → ℕ) : eights (l.map f) = l.flatMap fun x => eights [f x] := by
  simp [eights, List.flatMap_map]
/-- The vector r is out with the numbers l after it. -/
def After (out r : alloc.vec.Vec U8) (l : List ℕ) : Prop := bytes r.val = bytes out.val ++ eights l
theorem After.length {out r l} (h : After out r l) : r.val.length = out.val.length + 8 * l.length := by
  simpa using congrArg List.length h
theorem After.trans {a b c l m} (h : After a b l) (h' : After b c m) : After a c (l ++ m) := by
  rw [After, h', h, eights_append, List.append_assoc]

variable [W : Fact Words64]
theorem eight_spec (out : alloc.vec.Vec U8) (x : U64) (h : out.val.length + 8 ≤ 2 ^ 62) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (core.num.U64.to_le_bytes x).to_slice ⦃ r => After out r [x.val] ⦄ := by
  have := umax
  step with extend_spec out (core.num.U64.to_le_bytes x).to_slice (by simp; omega) as ⟨r, hr⟩
  rw [After, hr, bytes_append, to_slice_val, u64_to_le]; simp [eights]
@[local step] theorem number_spec (out : alloc.vec.Vec U8) (x : Usize) (h : out.val.length + 8 ≤ 2 ^ 62) :
    program.number out x ⦃ r => After out r [x.val] ⦄ := by
  simp only [program.number, Std.lift, bind_tc_ok]
  exact usize_cast_u64 x ▸ eight_spec out _ h
theorem numbers_spec (out : alloc.vec.Vec U8) (x : Slice Usize) (l : List ℕ) (e : nats x.val = l) (h : out.val.length + 8 * l.length ≤ 2 ^ 62) :
    program.numbers out x ⦃ r => After out r l ⦄ := by
  subst e
  simp only [After, nats, eights_map]
  refine append_loop _ _ _ _ (by simp) _ (cap := 2 ^ 62) (by rw [← eights_map]; simpa using h) ?_ ?_
  · intro i it it' v hi e hc
    simp only [numbers_loop.body, step_next e, bind_tc_ok, unc, sidx _ _ hi]
    refine spec_bind (number_spec v _ (by simpa using hc)) fun r hr => ?_
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' v e
    simp only [numbers_loop.body, step_next e, bind_tc_ok, unc, spec_ok]

theorem products_spec (v : alloc.vec.Vec (Wire × Wire)) (out : alloc.vec.Vec U8) (h : out.val.length + 16 * v.val.length ≤ 2 ^ 62) :
    Step.put_loop ⟨0#usize, v.len⟩ v out ⦃ r => After out r (v.val.flatMap fun x => [x.1.val, x.2.val]) ⦄ := by
  simp only [After, eights_flat]
  refine append_loop _ _ _ _ (by simp) _ (cap := 2 ^ 62) (by simp [List.length_flatMap]; omega) ?_ ?_
  · intro i it it' y hi e hc
    simp only [Step.put_loop.body, step_next e, bind_tc_ok, unc, idx _ _ hi, Std.lift]
    refine spec_bind (numbers_spec y _ _ rfl (by simpa using hc)) fun r hr => ?_
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' v e
    simp only [Step.put_loop.body, step_next e, bind_tc_ok, unc, spec_ok]
theorem sum_spec (v : alloc.vec.Vec (Wire × U64)) (out : alloc.vec.Vec U8) (h : out.val.length + 16 * v.val.length ≤ 2 ^ 62) :
    Node.put_loop0 ⟨0#usize, v.len⟩ out v ⦃ r => After out r (v.val.flatMap fun x => [x.1.val, x.2.val]) ⦄ := by
  simp only [After, eights_flat]
  refine append_loop _ _ _ _ (by simp) _ (cap := 2 ^ 62) (by simp [List.length_flatMap]; omega) ?_ ?_
  · intro i it it' y hi e hc
    simp only [Node.put_loop0.body, step_next e, bind_tc_ok, unc, idx _ _ hi, Std.lift]
    simp only [eights_length, List.length_cons, List.length_nil] at hc
    step as ⟨r, hr⟩
    have := hr.length
    refine spec_bind (eight_spec r _ (by simp at this; omega)) fun r' hr' => ?_
    exact (spec_ok _).2 ⟨_, rfl, hr.trans hr'⟩
  · intro it it' v e
    simp only [Node.put_loop0.body, step_next e, bind_tc_ok, unc, spec_ok]
theorem join_spec (v : alloc.vec.Vec Wire) (out : alloc.vec.Vec U8) (h : out.val.length + 8 * v.val.length ≤ 2 ^ 62) :
    Node.put_loop1 ⟨0#usize, v.len⟩ out v ⦃ r => After out r (nats v.val) ⦄ := by
  simp only [After, nats, eights_map]
  refine append_loop _ _ _ _ (by simp) _ (cap := 2 ^ 62) (by simp [List.length_flatMap]; omega) ?_ ?_
  · intro i it it' y hi e hc
    simp only [Node.put_loop1.body, step_next e, bind_tc_ok, unc, idx _ _ hi]
    refine spec_bind (number_spec y _ (by simpa using hc)) fun r hr => ?_
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' v e
    simp only [Node.put_loop1.body, step_next e, bind_tc_ok, unc, spec_ok]
theorem pick_spec (v : alloc.vec.Vec (Usize × Bool)) (out : alloc.vec.Vec U8) (h : out.val.length + 8 * v.val.length ≤ 2 ^ 62)
    (hv : ∀ x ∈ v.val, x.1.val < 2 ^ 60) :
    Node.put_loop2 ⟨0#usize, v.len⟩ out v ⦃ r => After out r (v.val.map fun x => 2 * x.1.val + x.2.toNat) ⦄ := by
  have := umax
  simp only [After, eights_map]
  refine append_loop _ _ _ _ (by simp) _ (cap := 2 ^ 62) (by simp [List.length_flatMap]; omega) ?_ ?_
  · intro i it it' y hi e hc
    have := hv _ (List.getElem_mem hi)
    have := Bool.toNat_le v.val[i.val].2
    have := UScalar.cast_fromBool_val_eq .Usize v.val[i.val].2
    simp only [Node.put_loop2.body, step_next e, bind_tc_ok, unc, idx _ _ hi, Std.lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine spec_bind (number_spec y _ (by simpa using hc)) fun r hr => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hb, ha, UScalar.cast_fromBool_val_eq] at hr⟩
  · intro it it' v e
    simp only [Node.put_loop2.body, step_next e, bind_tc_ok, unc, spec_ok]

theorem node_spec (n : Node) (out : alloc.vec.Vec U8) (h : out.val.length + 8 * (nodeNumbers n).length ≤ 2 ^ 62)
    (hs : ∀ k, n.shape = .Low k → k.val < 2 ^ 60) (hv : ∀ w v, n.op = .Pick w v → ∀ x ∈ v.val, x.1.val < 2 ^ 60) :
    Node.put n out ⦃ r => After out r (nodeNumbers n) ⦄ := by
  have := umax
  unfold Node.put
  unfold nodeNumbers at h ⊢
  refine spec_bind (Pₘ := fun r => r.val = numberOf n.ring) ?_ fun a ha => ?_
  · refine spec_mono (IScalar.hcast_inBounds_spec _ _ ?_) fun y hy => ?_
    · cases n.ring <;> simp [read_discriminant, base.Ring.read_discriminant] <;> scalar_tac
    · revert hy; cases n.ring <;> simp [read_discriminant, base.Ring.read_discriminant, numberOf] <;> omega
  refine spec_bind (Pₘ := fun r => r.val = shapeNumber n.shape) ?_ fun b hb => ?_
  · unfold Shape.number
    cases e : n.shape <;> simp only [shapeNumber, spec_ok] <;> try rfl
    have := hs _ e
    step as ⟨y, hy⟩
    exact hy
  simp only [Std.lift, bind_tc_ok, List.length_append, List.length_cons, List.length_nil] at h ⊢
  refine spec_bind (numbers_spec out _ [numberOf n.ring, n.count.val, shapeNumber n.shape] (by simp [nats, ha, hb]) (by simp; omega)) fun o1 h1 => ?_
  have l1 := h1.length
  cases e : n.op <;> simp only [e, List.length_append, List.length_cons, List.length_nil] at h l1 ⊢
  case Given => exact spec_mono (number_spec _ _ (by omega)) fun _ h2 => h1.trans h2
  case Sum v c =>
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul] at h
    refine spec_bind (numbers_spec o1 _ [8, v.val.length] (by simp [nats]) (by simp; omega)) fun o2 h2 => ?_
    have l2 := h2.length
    refine spec_bind (eight_spec o2 _ (by simp at l2; omega)) fun o3 h3 => ?_
    have l3 := h3.length
    exact spec_mono (sum_spec v o3 (by simp at l2 l3; omega)) fun _ h4 => h1.trans ((h2.trans h3).trans h4)
  case Join v =>
    rw [nats_length] at h
    refine spec_bind (numbers_spec o1 _ [9, v.val.length] (by simp [nats]) (by simp; omega)) fun o2 h2 => ?_
    have l2 := h2.length
    exact spec_mono (join_spec v o2 (by simp at l2; omega)) fun _ h4 => h1.trans (h2.trans h4)
  case Pick w v =>
    rw [List.length_map] at h
    refine spec_bind (numbers_spec o1 _ [10, w.val] (by simp [nats]) (by simp; omega)) fun o2 h2 => ?_
    have l2 := h2.length
    exact spec_mono (pick_spec v o2 (by simp at l2; omega) (hv _ _ e)) fun _ h4 => h1.trans (h2.trans h4)
  all_goals exact spec_mono (numbers_spec _ _ _ (by simp [nats]) (by simp; omega)) fun _ h2 => h1.trans h2

theorem step_spec (s : Step) (out : alloc.vec.Vec U8) (h : out.val.length + 8 * (2 * s.form.products.val.length + 8) ≤ 2 ^ 62)
    (hs : ∀ p x, s.kind = .Values (.Coordinates p) x → p.val < 2 ^ 60) (hv : ∀ w ∈ s.form.linear, w.val < 2 ^ 60) :
    Step.put s out ⦃ r => After out r (stepNumbers s) ⦄ := by
  have := umax
  unfold Step.put stepNumbers
  refine spec_bind (Pₘ := fun r => After out r (match s.kind with
    | .Gate _ => [0, 0] | .Lift m _ formed .. => [1 + formed.toNat, m.val] | .Values t _ => [3, toNumber t]) ∧
      r.val.length = out.val.length + 16) ?_ ?_
  · cases e : s.kind <;> simp only [Std.lift, bind_tc_ok]
    case Gate => exact spec_mono (numbers_spec _ _ _ (by simp [nats]) (by simp; omega)) fun _ h2 => ⟨h2, h2.length⟩
    case Lift m _ f _ _ _ =>
      have := Bool.toNat_le f
      have := UScalar.cast_fromBool_val_eq .Usize f
      step as ⟨a, ha⟩
      exact spec_mono (numbers_spec _ _ _ (by simp [nats, ha]) (by simp; omega)) fun _ h2 => ⟨h2, h2.length⟩
    case Values t x =>
      cases t <;> simp only [Std.lift, bind_tc_ok, toNumber]
      case Coordinates p =>
        have := hs _ _ e
        step as ⟨a, ha⟩
        exact spec_mono (numbers_spec _ _ _ (by simp [nats, ha]) (by simp; omega)) fun _ h2 => ⟨h2, h2.length⟩
      all_goals exact spec_mono (numbers_spec _ _ _ (by simp [nats]) (by simp; omega)) fun _ h2 => ⟨h2, h2.length⟩
  rintro o1 ⟨h1, l1⟩
  step as ⟨o2, h2⟩
  have l2 := h2.length
  refine spec_bind (products_spec _ o2 (by simp at l2; omega)) fun o3 h3 => ?_
  have l3 := h3.length
  simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul] at l2 l3
  rw [vec_len_val] at h2
  have tail (o4 : alloc.vec.Vec U8) (k : ℕ) (h4 : After o3 o4 [k]) : (match s.form.star with
      | none => program.number o4 0#usize
      | some star => do
        let s ← ok (Array.to_slice (Array.make 4#usize [star.period, star.runs, star.x, star.s]))
        program.numbers o4 s) ⦃ r => After o4 r ((s.form.star.map fun x => [x.period.val, x.runs.val, x.x.val, x.s.val]).getD [0]) ⦄ := by
    have l4 := h4.length
    cases s.form.star <;> simp only [bind_tc_ok, List.length_cons, List.length_nil] at l4 ⊢
    · exact number_spec _ _ (by omega)
    · exact numbers_spec _ _ _ (by simp [nats]) (by simp; omega)
  cases e : s.form.linear <;> dsimp only
  · step as ⟨o4, h4⟩
    exact spec_mono (tail o4 _ h4) fun _ h5 => (((h1.trans h2).trans h3).trans h4).trans h5
  · have := hv _ e
    step as ⟨a, ha⟩
    step as ⟨o4, h4⟩
    rw [ha] at h4
    exact spec_mono (tail o4 _ h4) fun _ h5 => (((h1.trans h2).trans h3).trans h4).trans h5

end Refine.LargeEngine.Build
