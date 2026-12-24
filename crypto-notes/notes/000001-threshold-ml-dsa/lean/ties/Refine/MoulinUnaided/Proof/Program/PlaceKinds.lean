import Refine.MoulinUnaided.Proof.Program.PlaceNew
/-! # src/placement.rs: the needs of each kind of session -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Pl
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Proof.Placing
open _root_.MoulinUnaided.Box (Trit Tn)
variable {k : Kind}

/-- The list has n entries, and entry i meets P i. -/
def Each {α : Type} [Inhabited α] (P : ℕ → α → Prop) (n : ℕ) (l : List α) : Prop := l.length = n ∧ ∀ i < n, P i l[i]!
theorem Each.push {α : Type} [Inhabited α] {P : ℕ → α → Prop} {n : ℕ} {v : alloc.vec.Vec α} (h : Each P n v.val) {a : α} (ha : P n a)
    (hn : n < 2 ^ 31) : v.push a ⦃ w => Each P (n + 1) w.val ⦄ := by
  refine spec_mono (push_is v a (h.1 ▸ hn)) fun w hw => ⟨by simp [hw, h.1], fun i hi => ?_⟩
  rw [hw, bang_push, h.1]
  split_ifs with c
  exacts [c ▸ ha, h.2 i (by omega)]
theorem block_val : moulin_core.dist.BLOCK ⦃ n => n.val = 11264 ⦄ := by
  unfold moulin_core.dist.BLOCK moulin_core.hadamard.ORDER
  exact mul_is (by simp [global_simps]) (by decide)
theorem attempts_val : moulin_core.dist.ATTEMPTS ⦃ n => n.val = 4 ⦄ := by
  unfold moulin_core.dist.ATTEMPTS
  exact spec_bind block_val fun b hb => spec_mono (div_is coordinates_val (by decide)) fun _ e => by rw [e, hb]
theorem block_runs : placement.BLOCK_RUNS ⦃ n => n.val = 21 ⦄ := by
  unfold placement.BLOCK_RUNS; exact add_is (by simp [global_simps]) (by decide)
theorem attempt_signs : placement.ATTEMPT_SIGNS ⦃ n => n.val = 764 ⦄ := by
  unfold placement.ATTEMPT_SIGNS
  refine spec_bind (mul_is (n := 552) (by simp [global_simps]) (by decide)) fun a ha => ?_
  refine spec_bind (add_is (n := 676) (by simp [global_simps, ha]) (by decide)) fun b hb => ?_
  refine spec_bind (mul_is (n := 88) (by simp [global_simps]) (by decide)) fun c hc => ?_
  exact add_is (by rw [hb, hc]) (by decide)
theorem key_with_macs : placement.KEY_WITH_MACS ⦃ n => n.val = 5895 ⦄ := by
  unfold placement.KEY_WITH_MACS
  refine spec_bind (mul_is (n := 5892) (by simp [global_simps]) (by decide)) fun a ha => ?_
  exact add_is (by simp [ha]) (by decide)
theorem two_each {α : Type} (f g : ℕ → α) (n : ℕ) : ((List.range n).flatMap fun a => [f a, g a]) =
    (List.range (n * 2)).map fun i => if i % 2 = 0 then f (i / 2) else g (i / 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ (n := n), List.flatMap_append, ih, show (n + 1) * 2 = n * 2 + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.append_assoc]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append]
    rw [if_pos (by omega), if_neg (by omega), show n * 2 / 2 = n by omega, show (n * 2 + 1) / 2 = n by omega]

variable [moulin_unaided.Ext]
theorem reshare_spec : placement.Placement.reshare ⦃ pl => PlacementIs .reshare pl ⦄ := by
  unfold placement.Placement.reshare
  simp only [placement.set, lift, bind_tc_ok]
  refine spec_bind key_rows fun r hr => spec_bind (add_is (n := 2952) (by simp [global_simps]) (by decide)) fun p hp => ?_
  refine new_spec (k := .reshare) trivial ⟨rfl, ⟨rfl, fun s hs => ?_⟩, ⟨0, fun _ => 0, ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩, rfl, rfl⟩,
    ⟨0, fun _ => 0, ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩, rfl, rfl⟩, hp, by simp, rfl⟩
  have hs : s < 4 := hs
  interval_cases s <;> simp [SetIs, setAt, nfixed, least, Kind.blocks, alloc.slice.Slice.into_vec, global_simps, hr]
theorem keygen_spec : placement.Placement.keygen .Fips204 ⦃ pl => PlacementIs .keygen pl ⦄ := by
  unfold placement.Placement.keygen
  simp only [placement.set, placement.region, lift, bind_tc_ok, moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq,
    decide_true, if_true]
  refine spec_bind (mul_is (n := 1408) (by simp [global_simps]) (by decide)) fun a ha => ?_
  refine spec_bind (Pₘ := fun x => (∃ b : Usize, b.val = 5632 ∧ x.1.val = [⟨a, .Unasked⟩, ⟨b, .Held⟩]) ∧ x.2.val = 0) ?_ ?_
  · refine spec_bind (mul_is (n := 5632) (by simp [global_simps]) (by decide)) fun b hb => ?_
    exact spec_bind (push_is _ _ (by simp [alloc.slice.Slice.into_vec])) fun v hv => (spec_ok _).2
      ⟨⟨b, hb, by simpa [alloc.slice.Slice.into_vec] using hv⟩, rfl⟩
  rintro ⟨tw, signs⟩ ⟨⟨b, hb, h1⟩, h2⟩
  dsimp only at h1 h2
  refine spec_bind key_with_macs fun m hm => spec_bind (add_is (n := 5901) (by simp [global_simps, hm]) (by decide)) fun p hp => ?_
  refine spec_bind (mul_is (n := 30720) (by simp [global_simps]) (by decide)) fun q hq => ?_
  refine spec_bind (mul_is (n := 264) (by simp [global_simps]) (by decide)) fun c hc => ?_
  refine new_spec (k := .keygen) trivial ⟨rfl, ⟨rfl, fun s hs => ?_⟩,
    ⟨2, fun i => [0, 1408, 7040][i]!, ⟨by simp [h1], rfl, fun i hi => ?_, fun i hi v v1 v2 => ?_, fun i hi => ?_, by simp⟩, rfl, rfl⟩,
    ⟨4, fun i => [0, 0, 30720, 30984, 31633][i]!, ⟨rfl, rfl, fun i hi => ?_, fun i hi v v1 v2 => ?_, fun i hi => ?_, by simp⟩, rfl, rfl⟩,
    hp, by simp, rfl⟩
  · have hs : s < 5 := hs
    interval_cases s <;> simp [SetIs, setAt, nfixed, least, Kind.blocks, alloc.slice.Slice.into_vec, global_simps]
  · interval_cases i <;> simp [h1, ha, hb]
  · interval_cases i <;> simp [h1, twinKind] at v1 v2 ⊢ <;> omega
  · interval_cases i <;> simp
  · interval_cases i <;> simp [alloc.slice.Slice.into_vec, global_simps, h2, hq, hc]
  · interval_cases i <;> simp [alloc.slice.Slice.into_vec, freeKind] at v1 v2 ⊢ <;> omega
  · interval_cases i <;> simp
/-- The count and kind of each region of twins and of free values in a batch. -/
def TwinRegion (nb i : ℕ) (r : placement.Region) : Prop := r.count.val = 11264 ∧ r.square = if i < nb then .Unasked else .Opened
def FreeRegion (nb i : ℕ) (r : placement.Region) : Prop := if i < nb then r.count.val = 236544 ∧ r.square = .Opened
  else if (i - nb) % 2 = 0 then r.count.val = 764 ∧ r.square = .Opened else r.count.val = 1165 ∧ r.square = .Held
def freeFrom (nb i : ℕ) : ℕ := if i < nb then 236544 * i else 236544 * nb + 1929 * ((i - nb) / 2) + 764 * ((i - nb) % 2)
theorem batch_spec {nb : ℕ} {n : Usize} (h1 : 1 ≤ nb) (h8 : nb ≤ 8) (hn : n.val = 4 * nb) :
    placement.Placement.batch n ⦃ pl => PlacementIs (.batch nb) pl ⦄ := by
  have hk : (Kind.batch nb).Valid := ⟨h1, h8⟩
  have nf : nfixed (.batch nb) = 1 + 12 * nb := rfl
  have quarter {β : Type} {f : Usize → Result β} {P : β → Prop} (next : ∀ q : Usize, q.val = nb → f q ⦃ x => P x ⦄) :
      (do let a ← moulin_core.dist.ATTEMPTS; let q ← n / a; f q) ⦃ x => P x ⦄ :=
    spec_bind attempts_val fun a ha => spec_bind (div_is ha (by decide)) fun q hq => next q (by omega)
  unfold placement.Placement.batch
  simp only [placement.set, lift, bind_tc_ok]
  refine spec_bind (assert_ok (by scalar_tac)) fun _ _ => quarter fun q hq => spec_bind attempts_val fun a ha => ?_
  refine spec_bind (mul_is (n := 4 * nb) (by rw [hq, ha, mul_comm]) (by omega)) fun m hm => ?_
  refine spec_bind (assert_ok (UScalar.eq_of_val_eq (hm.trans hn.symm))) fun _ _ => spec_bind key_rows fun r hr => ?_
  refine spec_bind (Pₘ := fun v => Each (SetIs (.batch nb)) (1 + 3 * (4 * nb)) v.val) ?_ fun s1 e1 => ?_
  · unfold placement.Placement.batch_loop0
    refine index_loop _ (fun i (v : alloc.vec.Vec placement.Set) => Each (SetIs (.batch nb)) (1 + 3 * i) v.val) _ _ _ _ (by simp)
      ⟨rfl, fun i hi => ?_⟩ ?_ ?_
    · obtain rfl : i = 0 := by simpa using hi
      have e : setAt (.batch nb) 0 = (982, 9, fun r => .key (.ofNat _ r)) := by
        rw [setAt, if_neg (by omega), if_neg (by omega), if_pos (by simp only [Kind.blocks]; omega), if_pos rfl]
      exact ⟨e ▸ hr, e ▸ rfl, by omega, (key_facts h1).2.2⟩
    · intro i it it' v hi e hv
      rw [hn] at hi
      have one (j : ℕ) (hj : j < 3) {rows masks : Usize} (a : rows.val = (tryRows i j).1) (b : masks.val = (tryRows i j).2.1) :
          SetIs (.batch nb) (1 + 3 * i + j) ⟨rows, masks, .Grid i⟩ := by
        rw [show 1 + 3 * i.val + j = 1 + j + 3 * i by omega]
        exact ⟨at_try hi hj ▸ a, at_try hi hj ▸ b, by omega, by omega, (try_facts hi hj).2.2⟩
      simp only [placement.Placement.batch_loop0.body, e, placement.set, bind_tc_ok]
      refine spec_bind test_row_masks fun t ht => ?_
      refine spec_bind (hv.push (one 0 (by decide) rfl ht) (by omega)) fun v1 p1 => ?_
      refine spec_bind (p1.push (one 1 (by decide) rfl (by simp [global_simps, tryRows])) (by omega)) fun v2 p2 => ?_
      exact spec_bind (p2.push (one 2 (by decide) (by simp [global_simps, tryRows]) rfl) (by omega)) fun v3 p3 =>
        (spec_ok _).2 ⟨_, rfl, p3⟩
    · intro it it' v e hv
      simp only [placement.Placement.batch_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ hv⟩
  refine spec_bind (e1.push (a := ⟨1#usize, placement.KEY_VECTOR, .Spare⟩) ?_ (by omega)) fun s2 e2 => ?_
  · rw [SetIs, setAt, if_pos (by omega)]
    exact ⟨rfl, by simp [global_simps], by dsimp only; omega⟩
  refine spec_bind (Pₘ := fun v => Each (SetIs (.batch nb)) (nsets (.batch nb)) v.val) ?_ fun s3 e3 => quarter fun q1 hq1 => ?_
  · unfold placement.Placement.batch_loop1
    refine index_loop _ (fun i (v : alloc.vec.Vec placement.Set) => Each (SetIs (.batch nb)) (1 + 3 * (4 * nb) + 1 + i) v.val)
      _ _ _ _ (by simp) e2 ?_ ?_
    · intro i it it' v hi e hv
      simp only [placement.Placement.batch_loop1.body, e, placement.set, bind_tc_ok]
      refine spec_bind (hv.push ?_ (by omega)) fun v1 p1 => (spec_ok _).2 ⟨_, rfl, p1⟩
      rw [SetIs, setAt, if_neg (by omega), if_pos (by omega)]
      exact ⟨by simp [global_simps], rfl, by dsimp only; omega⟩
    · intro it it' v e hv
      simp only [placement.Placement.batch_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [hn, show 1 + 3 * (4 * nb) + 1 + 4 * nb = nsets (.batch nb) by simp only [nsets]; omega] at hv⟩
  refine spec_bind (Pₘ := fun x => Each (TwinRegion nb) nb x.1.val ∧ Each (FreeRegion nb) nb x.2.val) ?_ ?_
  · unfold placement.Placement.batch_loop2
    refine index_loop _ (fun i (x : alloc.vec.Vec placement.Region × alloc.vec.Vec placement.Region) =>
      Each (TwinRegion nb) i x.1.val ∧ Each (FreeRegion nb) i x.2.val) _ _ _ _ (by simp) ⟨⟨rfl, by simp⟩, rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨u, v⟩ hi e ⟨hu, hv⟩
      rw [hq1] at hi
      simp only [placement.Placement.batch_loop2.body, e, placement.region, bind_tc_ok]
      refine spec_bind block_val fun b hb => spec_bind (hu.push ⟨hb, (if_pos hi).symm⟩ (by omega)) fun u1 p1 => ?_
      refine spec_bind block_runs fun c hc => spec_bind block_val fun d hd => ?_
      refine spec_bind (mul_is (n := 236544) (by rw [hc, hd]) (by decide)) fun w hw => ?_
      exact spec_bind (hv.push (by rw [FreeRegion, if_pos hi]; exact ⟨hw, rfl⟩) (by omega)) fun v1 p2 => (spec_ok _).2 ⟨_, rfl, p1, p2⟩
    · rintro it it' ⟨u, v⟩ e h
      simp only [placement.Placement.batch_loop2.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hq1 ▸ h⟩
  rintro ⟨t1, f1⟩ ⟨ht1, hf1⟩
  refine quarter fun q2 hq2 => spec_bind (Pₘ := fun v => Each (TwinRegion nb) (nb + nb) v.val) ?_ fun t2 ht2 => ?_
  · unfold placement.Placement.batch_loop3
    refine index_loop _ (fun i (v : alloc.vec.Vec placement.Region) => Each (TwinRegion nb) (nb + i) v.val) _ _ _ _ (by simp) ht1 ?_ ?_
    · intro i it it' v hi e hv
      simp only [placement.Placement.batch_loop3.body, e, placement.region, bind_tc_ok]
      exact spec_bind block_val fun b hb => spec_bind (hv.push ⟨hb, (if_neg (by omega)).symm⟩ (by omega)) fun v1 p1 =>
        (spec_ok _).2 ⟨_, rfl, p1⟩
    · intro it it' v e hv
      simp only [placement.Placement.batch_loop3.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hq2 ▸ hv⟩
  refine spec_bind (Pₘ := fun v => Each (FreeRegion nb) (nb + 4 * nb * 2) v.val) ?_ fun f2 hf2 => ?_
  · unfold placement.Placement.batch_loop4
    refine index_loop _ (fun i (v : alloc.vec.Vec placement.Region) => Each (FreeRegion nb) (nb + i * 2) v.val) _ _ _ _ (by simp)
      (by simpa using hf1) ?_ ?_
    · intro i it it' v hi e hv
      simp only [placement.Placement.batch_loop4.body, e, placement.region, bind_tc_ok]
      refine spec_bind attempt_signs fun b hb => ?_
      refine spec_bind (hv.push (by rw [FreeRegion, if_neg (by omega), if_pos (by omega)]; exact ⟨hb, rfl⟩) (by omega)) fun v1 p1 => ?_
      refine spec_bind (p1.push (by rw [FreeRegion, if_neg (by omega), if_neg (by omega)]; exact ⟨by simp [global_simps], rfl⟩)
        (by omega)) fun v2 p2 => (spec_ok _).2 ⟨_, rfl, by rwa [show nb + (i + 1) * 2 = nb + i * 2 + 1 + 1 by ring]⟩
    · intro it it' v e hv
      simp only [placement.Placement.batch_loop4.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ hv⟩
  have bl : (Kind.batch nb).blind = 11264 * nb := rfl
  have bk : (Kind.batch nb).blocks = nb := rfl
  refine new_spec hk ⟨masks_val, ⟨e3.1, e3.2⟩,
    ⟨nb + nb, (11264 * ·), ⟨ht2.1, rfl, fun i hi => ?_, fun i hi v v1 v2 => ?_, fun i hi => by omega, by omega⟩,
      by rw [twinCount, bl, bk]; ring, by rw [twinStarts, two_mul]⟩,
    ⟨nb + 4 * nb * 2, freeFrom nb, ⟨hf2.1, by simp [freeFrom], fun i hi => ?_, fun i hi v v1 v2 => ?_, fun i hi => ?_, by omega⟩, ?_, ?_⟩,
    by simp [global_simps, Kind.plains], by simp, hn⟩
  · rw [(ht2.2 i hi).1]; ring
  · rw [(ht2.2 i hi).2, twinKind, if_neg nofun]
    exact if_congr (by omega) rfl rfl
  · have := hf2.2 i hi
    unfold FreeRegion at this; unfold freeFrom; dsimp only
    split_ifs at this ⊢ <;> omega
  · have := hf2.2 i hi
    unfold FreeRegion at this; unfold freeFrom at v1 v2
    rw [freeKind, if_neg nofun, bk]
    by_cases c : i < nb
    · rw [if_pos c] at this v1; rw [this.2, if_pos (.inl (by split_ifs at v2 <;> omega))]
    rw [if_neg c] at this v1; rw [if_neg (by omega)] at v2
    by_cases d : (i - nb) % 2 = 0
    · rw [if_pos d] at this
      rw [this.2, if_pos (in_try (t := (i - nb) / 2) (o := v - (236544 * nb + 1929 * ((i - nb) / 2))) (by omega) (by omega))]
    · rw [if_neg d] at this
      obtain ⟨o, e, o1, o2⟩ : ∃ o, v - 236544 * nb = 1929 * ((i - nb) / 2) + o ∧ 764 ≤ o ∧ o < 1929 :=
        ⟨v - (236544 * nb + 1929 * ((i - nb) / 2)), by omega, by omega, by omega⟩
      rw [this.2, if_neg (by rw [e, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt o2]; omega)]
  · unfold freeFrom; split_ifs <;> omega
  · rw [freeFrom, if_neg (by omega)]; simp only [Kind.needs]; omega
  · rw [freeStarts, two_each, List.range_add, List.map_append, List.map_map]
    refine congrArg₂ _ (List.map_congr_left fun i hi => if_pos (List.mem_range.1 hi)) (List.map_congr_left fun i _ => ?_)
    rw [Function.comp, freeFrom, if_neg (by omega), Nat.add_sub_cancel_left]
    split_ifs <;> omega
end Refine.MoulinUnaided.Prog.Pl
