import Refine.MoulinUnaided.Proof.Landed
/-! # Comparing bytes, the names of echoes, and the parts of a task that fix sid -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical

theorem le_one (x : ℕ) : le 1 x = [.ofNat 256 x] := by
  simp only [le, pack, List.length_singleton, Nat.ofDigits_singleton]
  show List.ofFn (n := 1) _ = _
  simp [List.ofFn_succ, Fin.ext_iff]
theorem le_two (x : U8) : le 2 x.val = [byte x, 0] := by
  have : x.val < 256 := by scalar_tac
  simp only [le, pack, List.length_singleton, Nat.ofDigits_singleton]
  show List.ofFn (n := 2) _ = _
  simp [List.ofFn_succ, Fin.ext_iff]; omega
theorem byte_ofNat (x : U8) : Fin.ofNat 256 x.val = byte x := Fin.ext (Nat.mod_eq_of_lt (by scalar_tac))
theorem differ_zero (d x y : U8) : (d ||| (x ^^^ y)) = 0#u8 ↔ d = 0#u8 ∧ x = y := by
  simp [UScalar.eq_equiv_bv_eq]
theorem cut_replicate (y : Bytes) (w n : ℕ) :
    cut (List.replicate n w) y = (List.range n).map fun i => (y.drop (w * i)).take w := by
  refine List.ext_getElem (by simp) fun i h _ => ?_
  have hi : i < n := by simpa using h
  rw [← List.getD_eq_getElem _ [], cut_getD]
  simp [hi, hi.le, mul_comm]

variable [X : Ext] {O : Calls} (hO : Answers O)
theorem same_spec (a b : Slice U8) : channel.same a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold channel.same
  dsimp only
  split
  · rename_i ne
    exact (spec_ok _).2 (by simpa using fun e : a.val = b.val => by have := congrArg List.length e; scalar_tac)
  have eq : a.val.length = b.val.length := by scalar_tac
  unfold channel.same_loop
  refine spec_bind (run_loop _ (fun k (d : U8) => d = 0#u8 ↔ a.val.take k = b.val.take k) id (by simp) (by simp)
    (fun i it it' d _ hi e hd => ?_) fun it it' s e => by simp only [channel.same_loop.body, e, bind_tc_ok]; rfl) ?_
  · have hi' : i.val < a.val.length := by simpa using hi
    simp only [channel.same_loop.body, e, Std.lift, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [differ_zero, hd, List.take_succ_eq_append_getElem hi', List.take_succ_eq_append_getElem (eq ▸ hi'), hx, hy]
    exact ⟨fun h => by rw [h.1, h.2], fun h => by simpa using List.append_inj' h rfl⟩
  · rintro d ⟨_, hd, rfl⟩
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp [eq])] at hd
    simp [core.hint.black_box, ct.open, hd]
theorem title_spec {e : labels.Echo} (he : ∀ n, e = .Toss n → n.val ≤ 9) : labels.Echo.name e ⦃ y => bytes y.val = titleOf e ⦄ := by
  cases e with
  | Toss n =>
    have hn := he n rfl
    simp only [labels.Echo.name, Std.lift, bind_tc_ok]
    step as ⟨i, hi⟩
    have : bytes [116#u8, 111#u8, 115#u8, 115#u8, 45#u8, i] = [116, 111, 115, 115, 45, Fin.ofNat 256 (48 + n.val)] := by
      rw [← hi, byte_ofNat]; rfl
    refine this.trans ?_
    rw [titleOf]
    generalize n.val = k at hn
    interval_cases k <;> decide
  | _ =>
    simp only [labels.Echo.name, Std.lift, bind_tc_ok]
    exact spec_mono (to_vec_spec _) fun y hy => by rw [hy]; decide
omit X in
theorem widened_spec {s : Slice U8} (hs : s.val.length ≤ 2 ^ 16) :
    task.widened s ⦃ v => bytes v.val = le 1 s.val.length ++ (nats s.val).flatMap (le 2) ⦄ := by
  have big := usize_big
  unfold task.widened task.widened_loop
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (run_loop _ (fun k (v : alloc.vec.Vec U8) => v.val.length = 1 + 2 * k ∧
      bytes v.val = le 1 s.val.length ++ (nats (s.val.take k)).flatMap (le 2)) id (by simp) ⟨rfl, ?_⟩
    (fun i it it' v _ hi e hv => ?_) fun it it' s e => by simp only [task.widened_loop.body, e, bind_tc_ok]; rfl) ?_
  · show [byte (UScalar.cast .U8 s.len)] = _
    simp [le_one, nats, Fin.ext_iff, UScalar.cast_val_eq]
  · have hi' : i.val < s.val.length := by simpa using hi
    have := hv.1
    simp only [task.widened_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨v1, h1⟩
    have : v1.val.length = v.val.length + 1 := by simp [h1]
    step as ⟨v2, h2⟩
    refine ⟨_, rfl, by simp [h2, h1]; omega, ?_⟩
    rw [h2, h1, List.take_succ_eq_append_getElem hi', ← hx]
    simp [hv.2, nats, le_two]; rfl
  · rintro v ⟨_, hv, rfl⟩
    simpa using hv.2
theorem parts_spec {t : task.Task} (ht : t.signers.val.length ≤ 2 ^ 16) : task.Task.parts t ⦃ v => owned v.val = partsOf t ⦄ := by
  have big := usize_big
  unfold task.Task.parts
  refine spec_bind (Pₘ := fun k : U8 => partsOf t = [bytes t.design.val, le 1 k.val, le 1 t.attempts.val, bytes t.committee.val,
      le 1 t.signers.val.length ++ (nats t.signers.val).flatMap (le 2), (t.name.map (bytes ·.val)).getD []] ++
      (t.resharing.map (·.val.map (bytes ·.val))).getD [])
    (by unfold partsOf; cases t.kind <;> exact (spec_ok _).2 rfl) fun k hk => ?_
  rw [hk]
  simp only [Std.lift, bind_tc_ok, to_vec_eq]
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by show 3 < _; omega)) fun a ha => ?_
  have al : a.val.length = 4 := by rw [ha]; rfl
  refine spec_bind (widened_spec (s := t.signers.deref) (by simpa using ht)) fun u hu => ?_
  step as ⟨b, hb⟩
  have bl : b.val.length = 5 := by simp [hb, al]
  have ob : owned b.val = [bytes t.design.val, le 1 k.val, le 1 t.attempts.val, bytes t.committee.val,
      le 1 t.signers.val.length ++ (nats t.signers.val).flatMap (le 2)] := by
    rw [hb, ha, le_one, le_one, byte_ofNat, byte_ofNat]
    simp only [deref_val] at hu
    rw [← hu]; simp [owned, alloc.slice.Slice.into_vec, bytes]
  refine spec_bind (Pₘ := fun c : alloc.vec.Vec (alloc.vec.Vec U8) => c.val.length = 6 ∧
    owned c.val = owned b.val ++ [(t.name.map (bytes ·.val)).getD []]) ?_ fun c hc => ?_
  · cases t.name <;> dsimp only
    all_goals
      step as ⟨c, hc⟩
      simp [hc, bl, owned]
  rw [ob] at hc
  have := hc.1
  cases t.resharing with
  | none => exact (spec_ok _).2 (by simpa using hc.2)
  | some x =>
    dsimp only
    step as ⟨x0, h0⟩
    step as ⟨d, hd⟩
    have : d.val.length = 7 := by simp [hd, hc.1]
    step as ⟨x1, h1⟩
    step as ⟨f, hf⟩
    obtain ⟨p, q, e⟩ := List.length_eq_two.1 (show x.val.length = 2 by simp)
    have o := hc.2
    simp only [owned] at o
    simp [hf, hd, owned, o, h0, h1, e]
include hO in
theorem sid_spec {t : task.Task} (ht : t.signers.val.length ≤ 2 ^ 16) {y : Slice U8} (hy : y.val.length ≤ 2 ^ 60) :
    task.Task.sid t y ⦃ d => bytes d.val =
      O.digest "sid" (partsOf t ++ cut (List.replicate (y.val.length / 64) 64) (bytes y.val)) ⦄ := by
  have lab : bytes labels.SID.val = purpose "sid" := by unfold labels.SID; rw [toStr_bytes _ (by decide)]; decide
  have big := usize_big
  have := y.property
  have pl : (partsOf t).length ≤ 8 := by unfold partsOf; cases t.resharing <;> simp
  unfold task.Task.sid
  refine spec_bind (parts_spec ht) fun v hv => ?_
  step as ⟨n, hn⟩
  have hn' : n.val = y.val.length / 64 := by simpa using hn
  unfold task.Task.sid_loop
  refine spec_bind (run_loop _ (fun k (u : alloc.vec.Vec (alloc.vec.Vec U8)) =>
      owned u.val = partsOf t ++ (List.range k).map fun i => ((bytes y.val).drop (64 * i)).take 64) id (by simp) (by simpa using hv)
    (fun i it it' u _ hi e hu => ?_) fun it it' s e => by simp only [task.Task.sid_loop.body, e, bind_tc_ok]; rfl) ?_
  · have ul : u.val.length = (partsOf t).length + i.val := by simpa [owned] using congrArg List.length hu
    simp only [task.Task.sid_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    refine spec_bind (slice_range y (by omega) (by omega)) fun s hs => ?_
    step as ⟨z, hz⟩
    step as ⟨u', hu'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← List.append_assoc, ← hu, hu']
    simp [owned, hz, hs, ha, hb, hj, Nat.mul_add]
  · rintro u ⟨_, hu, rfl⟩
    refine spec_mono (hO.owned _ _) fun d hd => ?_
    rw [hd, lab, deref_val, cut_replicate, ← hn']
    exact congrArg (O.digest "sid") hu
end Refine.MoulinUnaided.Wire
