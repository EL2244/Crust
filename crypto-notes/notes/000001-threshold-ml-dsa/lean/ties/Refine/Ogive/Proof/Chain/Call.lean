import Refine.Ogive.Proof.Chain.Slots
import Refine.Ogive.Proof.Chain.OnList
/-! # Call -/
noncomputable section
namespace Refine.Ogive.Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Rime.Tie (slice_index array_index vec_index)
variable [X : ogive.Ext]

theorem find_loop {τ : Terms} (c : chain.Chain) {l : List Body} (h : List.Forall₂ (IsBody τ) c.places.val l) (few : l.length ≤ 64) (k : Usize) :
    chain.Keeper.call_loop0 c k 0#usize ⦃ r => r.1 = c.ch ∧ r.2.1 = c.far ∧ r.2.2.1 = c.places ∧
      match l.find? (·.k = k.val) with
      | none => r.2.2.2.val = l.length
      | some z => ∃ hi : r.2.2.2.val < c.places.val.length, IsBody τ c.places.val[r.2.2.2.val] z ∧ z.k = k.val ∧ z ∈ l ⦄ := by
  have hl := h.length_eq
  unfold chain.Keeper.call_loop0
  refine loop.spec_decr_nat (fun a : Usize => l.length - a.val) (fun a => a.val ≤ l.length ∧
    l.find? (·.k = k.val) = (l.drop a.val).find? (·.k = k.val)) _ _ _ ?_ ⟨by simp, rfl⟩
  rintro a ⟨h1, h2⟩
  unfold chain.Keeper.call_loop0.body
  dsimp only
  split
  next c1 =>
    have c1 : a.val < l.length := by scalar_tac
    have hb : IsBody τ c.places.val[a.val] l[a.val] := (List.forall₂_iff_get.1 h).2 a.val (by omega) c1
    rw [List.drop_eq_getElem_cons c1, List.find?_cons] at h2
    refine spec_bind (index_at _ a (by omega)) fun z hz => ?_
    subst hz
    split
    next c2 =>
      have c2 : ¬ l[a.val].k = k.val := by rw [← hb.k]; scalar_tac
      refine spec_bind (uadd _ _ (by simp; omega)) fun a' ha' => (spec_ok _).2 ?_
      replace ha' : a'.val = a.val + 1 := by simpa using ha'
      exact ⟨⟨by omega, by rw [h2, ha']; simp [c2]⟩, by omega⟩
    next c2 =>
      have c2 : l[a.val].k = k.val := by rw [← hb.k]; scalar_tac
      refine (spec_ok _).2 ⟨rfl, rfl, rfl, ?_⟩
      rw [h2]
      simp only [c2, decide_true]
      exact ⟨by omega, hb, trivial, List.getElem_mem c1⟩
  next c1 =>
    have c1 : a.val = l.length := by scalar_tac
    refine (spec_ok _).2 ⟨rfl, rfl, rfl, ?_⟩
    rw [h2, c1, List.drop_length]
    exact rfl
omit X in
theorem or_zero (a b : U8) : (a ||| b).val = 0 ↔ a.val = 0 ∧ b.val = 0 := by rw [UScalar.val_or]; exact Nat.or_eq_zero_iff
theorem differ_loop (b : Slice U8) (hb : b.length = 49) (w : Array U8 32#usize) (d : U8) :
    chain.Keeper.call_loop1 { start := 0#usize, «end» := 32#usize } b w d ⦃ r =>
      (r.val = 0 ↔ d.val = 0 ∧ bytes w.val = (bytes b.val).drop 17) ⦄ := by
  unfold chain.Keeper.call_loop1
  refine index_loop _ (fun m (s : Array U8 32#usize × U8) => s.1 = w ∧ (s.2.val = 0 ↔ d.val = 0 ∧ ∀ j < m, w.val[j]! = b.val[17 + j]!))
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro m it it' ⟨_, e⟩ hm en ⟨rfl, h⟩
    have hm : m.val < 32 := hm
    unfold chain.Keeper.call_loop1.body
    simp only [en, bind_tc_ok, lift, kept_eq]
    refine spec_bind (array_index _ _ hm) fun u hu => spec_bind (uadd _ _ (by simp; omega)) fun i hi =>
      spec_bind (slice_index _ _ (by simp at hi hb; omega)) fun v hv => spec_bind (spread_spec (c := True) _ rfl) fun mk hmk =>
      (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    replace hi : i.val = 17 + m.val := by simpa using hi
    rw [or_zero, h, hmk.and_right, if_pos trivial, UScalar.val_xor, Nat.xor_eq_zero_iff, ← UScalar.eq_equiv, hu, hv, hi,
      Nat.forall_lt_succ_right, and_assoc]
  · rintro it it' ⟨_, e⟩ en ⟨rfl, h⟩
    unfold chain.Keeper.call_loop1.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.trans (and_congr_right fun _ => ?_)⟩
    rw [← bytes_drop, bytes_inj]
    have get (j : ℕ) : (b.val.drop 17)[j]! = b.val[17 + j]! := by simp [List.getElem!_eq_getElem?_getD]
    exact ⟨fun k => Rime.Tie.ext_get (by simp at hb ⊢; omega) fun j hj => by rw [get]; exact k j (by simpa using hj),
      fun k j _ => by rw [k, get]⟩
theorem call_spec {x K} (h : IsKeeper x K) (b : Slice U8) :
    chain.Keeper.call x b ⦃ r x' => Moves IsKeeper Same (K.call (bytes b.val)) r x' ⦄ := by
  have big := usize_big
  unfold chain.Keeper.call Keeper.call
  refine on_list h b _ _ _ (by simp) (fun _ => rfl) (by simp) fun y l x' rest _ hy hx' room load => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (pool_spec hx' _) fun r hr => ?_
  rw [hy.names.2.1] at hr
  rcases hr.cases with ⟨n, m, rfl, e, rfl⟩ | ⟨e, rfl, he⟩
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, he, step_err]; exact (spec_ok _).2 (Stepped.err ..)
  simp only [branch_ok, bind_tc_ok, e, step_ok, bytes_length, lift, kept_eq]
  refine spec_bind (pools_index hx' n (Keeper.pool_ok e).1) fun xp ⟨hp, _⟩ => ?_
  split
  next c => rw [need_neg (by scalar_tac), step_err]; exact (spec_ok _).2 (Stepped.err _ .Malformed)
  next c =>
    have c : b.length = 49 := by scalar_tac
    have h64 := hy.attempts.2; have dn := hy.done.2; have few := hy.chain.2.1
    rw [need_pos c, step_ok]
    refine spec_bind (slice_index _ _ (by simp at c ⊢; omega)) fun u hu => ?_
    have ek : (core.convert.num.FromUsizeU8.from u).val = num (bytes b.val) 16 1 := by
      rw [num_one _ (by simp at c; omega), hu]; simp
    generalize core.convert.num.FromUsizeU8.from u = k at ek ⊢
    rw [← ek]
    refine spec_bind (find_loop y.chain hy.chain.1.places (by omega) k) ?_
    rintro ⟨_, _, _, a⟩ ⟨rfl, rfl, rfl, ha⟩
    have lp := hy.chain.1.places.length_eq
    simp only [uncurry_apply_pair] at ha ⊢
    generalize l.chain.places.find? (fun z => decide (z.k = k.val)) = o at ha ⊢
    match o, ha with
    | none, ha => rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 (Stepped.err _ .Refused)
    | some z, ⟨hi, hz, zk, zm⟩ =>
      have lt : k.val < l.attempts.length := by have := hy.chain.2.2 z zm; omega
      rw [if_neg (by scalar_tac)]
      simp only [must, step_ok]
      refine spec_bind (index_at _ a hi) fun w hw => ?_
      rw [← hw] at hz
      have mk := hz.marks
      refine spec_bind (array_index _ _ (by simp)) fun s hs => spec_bind (differ_loop b c _ _) fun d hd =>
        spec_bind (array_index _ _ (by simp)) fun f hf => spec_bind (core.hint.black_box_spec _) fun d' hd' =>
        spec_bind (ct.open_spec _ _) fun t ht => ?_
      have get (j : ℕ) : (w.marks.val[j]!).val = [z.flag.toNat, z.sent.toNat][j]! := by
        rw [← mk]; simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]; cases w.marks.val[j]? <;> rfl
      have es : (s ^^^ 1#u8).val = 0 ↔ z.sent = true := by rw [UScalar.val_xor, hs, get]; cases z.sent <;> simp
      have ef : ((f ^^^ 1#u8) &&& core.convert.num.FromU8Bool.from true).val = 0 ↔ z.flag = true := by
        rw [UScalar.val_and, UScalar.val_xor, hf, get]; cases z.flag <;> simp [core.convert.num.FromU8Bool.from]
      have et : t = true ↔ z.sent = true ∧ z.shown = (bytes b.val).drop 17 ∧ z.flag = true := by
        rw [ht, decide_eq_true_eq, UScalar.eq_equiv, hd', show (0#u8).val = 0 from rfl, or_zero, hd, es, ef, hz.shown, and_assoc]
      split
      next c' =>
        rw [need_pos (et.1 c'), step_ok, step_pure]
        refine spec_bind (Pₘ := fun v => Same v (if l.slots = 0 then responsePart K.pools[n.val]! l k.val z.pick.c else [])) ?_ fun v hv =>
          spec_bind (uadd _ _ (by simp [core.convert.num.FromUsizeBool.from]; omega)) fun i hi' => ?_
        · have := hy.slots.1
          split
          next c0 =>
            rw [if_pos (by scalar_tac)]
            exact spec_bind (response_spec (y := y) hp hy.attempts.1 k lt hz.pick) fun r hr =>
              spec_mono (to_vec_spec _) fun v hv => by rw [Same, hv, deref_val, hr.1]
          next c0 => rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
        replace hi' : i.val = k.val + 1 := by simpa [core.convert.num.FromUsizeBool.from] using hi'
        have la := hy.attempts.1.length_eq
        have lf := hx'.free.length_eq
        have : K.free.length ≤ ({ K with lists := rest } : Keeper).load := by unfold Keeper.load; dsimp only; omega
        refine spec_bind (split_off_spec _ _ _ (by omega)) ?_
        rintro ⟨later, _⟩ ⟨h1, -⟩
        refine spec_bind (append_spec _ _ _ (by dsimp only at lf; rw [h1]; simp; omega)) ?_
        rintro ⟨fr, _⟩ ⟨h2, -⟩
        refine (spec_ok _).2 (Stepped.pass hv (hx'.setFree ?_ (by simp; omega)))
        rw [h2, h1, hi']
        exact List.rel_append hx'.free (List.forall₂_drop _ hy.attempts.1)
      next c' => rw [need_neg (mt et.2 c'), step_err]; exact (spec_ok _).2 (Stepped.err _ .Nobody)
end Refine.Ogive.Chain
