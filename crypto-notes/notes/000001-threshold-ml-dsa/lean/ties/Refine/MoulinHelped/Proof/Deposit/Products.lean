import Refine.MoulinHelped.Proof.Short.State
import Refine.MoulinHelped.Proof.Sign.Phase
open Common Refine.Moulin Moulin MoulinMajority MoulinHelped MoulinHelped.MacField
/-! # The products of the deposit -/
noncomputable section
namespace Refine.Helped.Short
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority moulin_helped
open Moulin.Engine (nth)
open Refine.Helped.Sign (AttemptIs Loaded ReadyAs)
variable {G : Setup} {b : sign.Batch} {H : Here G} {keep : OutputShares} {p : ReadyBatch} {pub : ℕ → ℕ → Fq} {n : ℕ}

theorem val_eq {x : Result Usize} {c : Usize} (h : x ⦃ r => r.val = c.val ⦄) : x = ok c := by
  obtain ⟨r, e, u⟩ := spec_imp_exists h; rw [e, UScalar.eq_of_val_eq u]
theorem guard_eq : deposit.GUARD = ok 1284#usize := val_eq (by unfold deposit.GUARD; rw [Steer.LEN_L_eq, bind_tc_ok]; step*)
theorem gram_eq : deposit.GRAM = ok 512#usize := val_eq (by unfold deposit.GRAM ntt.N; step*)
theorem term_eq : deposit.TERM = ok 2788#usize := val_eq (by
  unfold deposit.TERM deposit.ROW ntt.N dist.CELLS; simp only [Steer.LEN_L_eq, bind_tc_ok, LawfulMonad.bind_assoc]; step*)
section
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] {L : Laws I m} {x : ℕ → ZMod m}
theorem vec_range {v : alloc.vec.Vec F} (h : Tags.Holds L v.val n x) (a c : Usize) {k : ℕ} (e : c.val = a.val + k) (hc : c.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice F) v ⟨a, c⟩ ⦃ s => Tags.Holds L s.val k fun i => x (a.val + i) ⦄ := by
  have := h.1
  step as ⟨s, es⟩
  exact es ▸ holds_slice h e hc
theorem vec_to {v : alloc.vec.Vec F} (h : Tags.Holds L v.val n x) (c : Usize) (hc : c.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice F) v ⟨c⟩ ⦃ s => Tags.Holds L s.val c.val x ⦄ := by
  have := h.1
  step as ⟨s, es⟩
  exact es ▸ (holds_slice (a := 0) h (by simp) hc).congr fun _ _ => by rw [Nat.zero_add]
theorem slice_from {v : Slice F} (h : Tags.Holds L v.val n x) (a : Usize) (ha : a.val ≤ n) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice F) v ⟨a⟩ ⦃ s => Tags.Holds L s.val (n - a.val) fun i => x (a.val + i) ⦄ := by
  have := h.1
  step as ⟨s, es⟩
  exact es ▸ h.drop _ ha
theorem grow (z : zeroize.DefaultIsZeroes F) (hc : ∀ x, z.coremarkerCopyInst.cloneInst.clone x = ok x) {v : alloc.vec.Vec F} {s : Slice F} {k : ℕ} {y}
    (h : Tags.Holds L v.val n x) (hs : Tags.Holds L s.val k y) (e : ∀ i < k, x (n + i) = y i) (hn : n + k ≤ 2 ^ 30) :
    secret.SecretVec.extend_from_slice z v s ⦃ r => Tags.Holds L (show alloc.vec.Vec F from r).val (n + k) x ⦄ :=
  spec_mono (Sign.extend_secret z hc v s (by rw [h.1, hs.1]; scalar_tac)) fun _ u => u ▸ h.append (hs.congr fun i hi => (e i hi).symm)
end
theorem of_p {l : List U64} {z : Vals} (h : HoldsP l n z) : Tags.Holds fpLaws l n fun i => (z i).1 := holds_p.2 (Sign.holdsP_tab.1 h)
theorem of_q {l : List U32} {z : Vals} (h : HoldsQ l n z) : Tags.Holds fqLaws l n fun i => (z i).2 := holds_q.2 (Sign.holdsQ_tab.1 h)

/-- row is the correlation by slots, and then the coin. -/
theorem row_spec (hb : Loaded .live b H keep p) {τ img q} {a : sign.Attempt} (ha : AttemptIs .live keep q τ img a) :
    deposit.row b a ⦃ r => Tags.Holds fpLaws (show alloc.vec.Vec U64 from r).val 377 (authenticated H.l.task p.maskedKey τ keep) ⦄ := by
  have st := of_p (ha.statistic nofun)
  have df : Tags.Holds fpLaws b.difference.val 2816 fun n => slot p.maskedKey (n / 256) (n % 256) :=
    holds_p.2 ((Sign.below_tab.1 hb.difference).congr fun i hi => dif_pos hi)
  let c (j k : ℕ) : Fp := scaleOf H.l.task.row j * slot p.maskedKey j (255 - k) * slot (fun g => (keep (.nonce τ) g).1) j k
  let S (n k : ℕ) : Fp := (keep (.cross τ) k).1 + ∑ j ∈ range 11, if 256 * j + k < n then c j k else 0
  unfold deposit.row deposit.row_loop dist.COORDINATES params.POLYNOMIALS
  simp only [secret_deref, secret_new, bind_tc_ok]
  refine spec_bind (vec_from st _ (by simp)) fun s hs => spec_bind (to_vec' _ (fun _ => rfl) s) fun v ev => ?_
  refine spec_bind (Pₘ := fun i : Usize => i.val = 2816) (by unfold ntt.N; step*) fun i hi => ?_
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => Tags.Holds fpLaws r.val 256 (S 2816))
    (index_loop _ (fun n (r : alloc.vec.Vec U64) => Tags.Holds fpLaws r.val 256 (S n)) _ _ _ _ (by simp) ?_ ?_ ?_) fun r hr => ?_
  · exact ev ▸ hs.congr fun k _ => by simp [S, ofP, Gate.gateOf]
  · intro n it it' r hn u J
    replace hn : n.val < 2816 := by omega
    have := J.1
    simp only [deposit.row_loop.body, u, bind_tc_ok, secret_deref, secret_deref_mut, uncurry_apply_pair]
    unfold ntt.N
    step as ⟨j, ej⟩
    step as ⟨k, ek⟩
    replace ej : j.val = n.val / 256 := by simpa using ej
    replace ek : k.val = n.val % 256 := by simpa using ek
    refine spec_bind (scale_reads hb.params j) fun w ew => spec_bind (fp_from_i64_spec w) fun f hf => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    refine spec_bind (vec_at df i4 (by omega)) fun f1 h1 => spec_bind (fpLaws.mul f f1 hf.1 h1.1) fun g hg => ?_
    refine spec_bind (vec_at J k (by omega)) fun f2 h2 => spec_bind (vec_at st n (by omega)) fun f3 h3 => ?_
    refine spec_bind (fpLaws.mul g f3 hg.1 h3.1) fun f4 h4 => spec_bind (fpLaws.add f2 f4 h2.1 h4.1) fun f5 h5 => ?_
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    refine holds_set (y := S (n.val + 1)) J ⟨h5.1, ?_⟩ fun k' hk ne => by
      simp only [S]; rw [sum_congr rfl fun j' _ => if_congr (show 256 * j' + k' < n.val ↔ 256 * j' + k' < n.val + 1 by omega) rfl rfl]
    have one : fpLaws.val f4 = c j k := by
      rw [h4.2, hg.2, h1.2, h3.2, show fpLaws.val f = _ from hf.2, ew, show i4.val / 256 = j.val by omega, show i4.val % 256 = 255 - k.val by omega]
      simp only [c, ofP, Gate.gateOf, if_pos hn, ej, ek, scaleOf, Task.row]
      split <;> simp
    rw [h5.2, h2.2, one]
    simp only [S]
    rw [add_assoc, ← sum_ite_eq_of_mem' (range 11) j.val (fun j => c j k) (mem_range.2 (by omega)), ← sum_add_distrib]
    rw [add_right_inj]
    refine sum_congr rfl fun j' _ => ?_
    split_ifs <;> first | omega | simp
  · intro it it' r u J
    simp only [deposit.row_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hi ▸ J⟩
  refine grow (n := 256) (k := 121) _ (fun _ => rfl) (hr.congr fun k hk => ?_) (deref (of_p (ha.coin nofun))) (fun i _ => by simp [authenticated]) (by norm_num)
  rw [authenticated, if_pos hk]
  simp only [S]; rw [add_right_inj]
  exact sum_congr rfl fun j hj => if_pos (by have := mem_range.1 hj; omega)
/-- authenticated appends each coefficient of the key times the values. -/
theorem authenticated_spec {out : alloc.vec.Vec U64} {key values : Slice U64} {k : ℕ} {x κ y : ℕ → Fp} (ho : Tags.Holds fpLaws out.val n x)
    (hκ : Tags.Holds fpLaws key.val 4 κ) (hy : Tags.Holds fpLaws values.val k y) (hk : 0 < k) (e : ∀ i < 4 * k, x (n + i) = κ (i / k) * y (i % k))
    (hn : n + 4 * k ≤ 2 ^ 30) : deposit.authenticated out key values ⦃ r => Tags.Holds fpLaws (show alloc.vec.Vec U64 from r).val (n + 4 * k) x ⦄ := by
  have lv : values.len.val = k := by simpa using hy.1
  unfold deposit.authenticated deposit.authenticated_loop
  step as ⟨m, em⟩
  refine index_loop _ (fun i (r : alloc.vec.Vec U64) => Tags.Holds fpLaws r.val (n + i) x) _ _ _ _ (by simp) ho ?_ ?_
  · intro i it it' r hi u J
    simp only [deposit.authenticated_loop.body, u, bind_tc_ok]
    step as ⟨i1, e1⟩
    refine spec_bind (slice_at hκ i1 (by rw [e1, lv]; exact Nat.div_lt_of_lt_mul (by omega))) fun f hf => ?_
    step as ⟨i3, e3⟩
    refine spec_bind (slice_at hy i3 (by rw [e3, lv]; exact Nat.mod_lt _ hk)) fun g hg => spec_bind (fpLaws.mul f g hf.1 hg.1) fun w hw => ?_
    exact spec_bind (Sign.push_secret _ r w (by rw [J.1]; scalar_tac)) fun r' er => (spec_ok _).2
      ⟨_, rfl, er ▸ J.push ⟨hw.1, by rw [hw.2, hf.2, hg.2, e1, e3, lv, e _ (by omega)]⟩⟩
  · intro it it' r u J
    simp only [deposit.authenticated_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [em, lv] at J; exact J⟩
theorem deposited_p (t : MoulinHelped.Task G) (τ : ℕ) {k : ℕ} (hk : k < 2788) : (depositProducts t p keep (512 + 2788 * τ + k)).1 = (attemptProducts t p keep τ k).1 := by
  simp only [depositProducts, cat]
  rw [if_neg (by omega), show (512 + 2788 * τ + k - 512) / 2788 = τ by omega, show (512 + 2788 * τ + k - 512) % 2788 = k by omega]
theorem deposited_q (t : MoulinHelped.Task G) (τ : ℕ) {k : ℕ} (hk : k < 8 + 8 * #t.signers) :
    (depositProducts t p keep ((8 + 8 * #t.signers) * τ + k)).2 = (attemptProducts t p keep τ k).2 := by
  simp only [depositProducts, cat]
  rw [if_neg (by omega), Nat.sub_zero, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.add_zero]
/-- products are the holder's points of all products. -/
theorem products_spec (h : ReadyAs .live pub b H keep p) (hx : HoldsBoth b.extra H.l.task.macCount (keep .macKeys))
    (void : ∀ τ < H.l.task.attempts, p.image τ = none → keep (.nonce τ) = 0 ∧ keep (.cross τ) = 0 ∧ keep (.noise τ) = 0) {w : Usize}
    (hw : w.val = 8 + 8 * #H.l.task.signers) : deposit.products b w ⦃ r =>
      Both r (512 + 2788 * H.l.task.attempts, (8 + 8 * #H.l.task.signers) * H.l.task.attempts) (depositProducts H.l.task p keep) ⦄ := by
  have sd : Sound H.l.task := h.ch.group.sound
  have mx := sd.max; have h32 := h.toLoaded.plain.2.2.1; have kl := Task.keepers_le sd.setup sd.task; have hc := h.count
  obtain ⟨x, y, ee⟩ : ∃ x y, b.extra = (x, y) := ⟨_, _, rfl⟩
  have X : Tags.Holds fpLaws (alloc.vec.Vec.val x) (4 + 1284 * H.l.task.attempts) fun i => (keep .macKeys i).1 := of_p (ee ▸ hx).1
  have Y : Tags.Holds fqLaws (alloc.vec.Vec.val y) (1536 + w.val * H.l.task.attempts) fun i => (keep .macKeys i).2 := hw ▸ of_q (ee ▸ hx).2
  have first (v : Vals) : MacField.element v 0 = MacField.wide v := by simp [MacField.element, MacField.wide, skip]
  unfold deposit.products deposit.products_loop
  simp only [deal_none, ee, secret_deref, bind_tc_ok]
  refine spec_bind (vec_to X 4#usize (by simp)) fun s hs => ?_
  refine spec_bind (authenticated_spec (n := 0) (x := fun i => (depositProducts H.l.task p keep i).1) (Tags.holds_nil _) hs (deref (of_p (h.gram nofun))) (by decide)
    (fun i hi => by simp only [depositProducts, cat, Nat.zero_add]; rw [if_pos hi]; rfl) (by norm_num)) fun p0 h0 => ?_
  refine index_loop _ (fun i (r : alloc.vec.Vec U64 × alloc.vec.Vec U32) => Both r (512 + 2788 * i, w.val * i) (depositProducts H.l.task p keep)) _ _ _ _
    (by simp) ⟨h0, Tags.holds_nil _⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ hi e ⟨U, V⟩
    replace hi : i.val < H.l.task.attempts := by simpa [hc] using hi
    have m1 : w.val * (i.val + 1) ≤ w.val * H.l.task.attempts := Nat.mul_le_mul_left _ hi
    have m2 : w.val * H.l.task.attempts ≤ 1032 * 32 := Nat.mul_le_mul (by omega) h32
    have m3 : w.val * (i.val + 1) = w.val * i.val + w.val := Nat.mul_succ ..
    dsimp only at U V
    simp only [deposit.products_loop.body, e, bind_tc_ok, guard_eq, Steer.LEN_K_eq, secret_deref]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    refine spec_bind (vec_range X i3 i7 (k := 1284) (by omega) (by omega)) fun xi hxi => ?_
    step as ⟨i8, e8⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    rw [e11] at e12
    step as ⟨i14, e14⟩
    refine spec_bind (vec_range Y i10 i14 (k := w.val) (by omega) (by omega)) fun yi hyi => ?_
    replace hxi : Tags.Holds fpLaws xi.val 1284 fun k => (macOf H.l.task i keep k).1 := hxi.congr fun k _ => by rw [e3, e2]; rfl
    replace hyi : Tags.Holds fqLaws yi.val (8 + 8 * #H.l.task.signers) fun k => (macOf H.l.task i keep k).2 := hw ▸ hyi.congr fun k _ => by rw [e10, e8, hw]; rfl
    step as ⟨o, eo⟩
    have ha := h.attempts i (by omega)
    rw [← eo] at ha
    have tp (k) (hk : k < 1508) : (depositProducts H.l.task p keep (512 + 2788 * i.val + k)).1 = (keep .macKeys (k / 377)).1 * authenticated H.l.task p.maskedKey i keep (k % 377) := by
      rw [deposited_p _ _ (by omega)]; simp [attemptProducts, cat, hk, ofP, MoulinHelped.inner, MacField.narrow, nth]
    have tq (k) (hk : k < 8) : (depositProducts H.l.task p keep (w.val * i.val + k)).2 = nth (Small.vals8 (∑ e ∈ range 192,
        (MacField.element (keep .macKeys) e).2 * (MacField.element (ofQ (imaged p.A i keep)) e).2)) k := by
      rw [hw, deposited_q _ _ (by omega)]; simp only [attemptProducts, cat, if_pos hk, ofP, MoulinHelped.inner, MacField.narrow, Pi.add_apply, Prod.snd_add, zero_add]; rw [show (Small.vals8 : Small.F8 ≃ₗ[Fq] _) = MacField.coordsq from rfl]
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 × alloc.vec.Vec U32 => Both r (512 + 2788 * i.val + 1508, w.val * i.val + 8) (depositProducts H.l.task p keep)) ?_ ?_
    · generalize ez : p.image i.val = z at ha
      cases ha with
      | none =>
        obtain ⟨z1, z2, z3⟩ := void i hi ez
        simp only [Std.lift, bind_tc_ok]
        refine spec_bind (grow _ (fun _ => rfl) U (y := fun _ => 0) (by rw [Array.val_to_slice, Array.repeat_val]; exact holds_zero zero_p _) (fun k hk => ?_) (by omega)) fun u' U' =>
          spec_bind (grow _ (fun _ => rfl) V (y := fun _ => 0) (by rw [Array.val_to_slice, Array.repeat_val]; exact holds_zero zero_q _) (fun k hk => ?_) (by omega)) fun v' V' => (spec_ok _).2 ⟨U', V'⟩
        · rw [tp k hk, authenticated, z1, z2, z3]; simp [slot, ntt]
        · have : ofQ (imaged p.A i keep) = 0 := by
            have := (half_imaged p.A i · |>.2 0 keep)
            funext g; simp only [ofQ, imaged, z1] at this ⊢
            simpa [z1] using (this g)
          rw [tq k hk, this]; simp [MacField.element, MacField.wide, skip, nth, Pi.zero_def.symm]
      | some ha =>
        refine spec_bind (vec_to X 4#usize (by simp)) fun s2 h2 => spec_bind (row_spec (b := { b with extra := (x, y) }) ⟨h.ch, h.task, h.past, h.keyed, h.key,
          h.table, h.params, h.difference, h.gram, h.s1⟩ ha) fun r hr => ?_
        refine spec_bind (authenticated_spec U h2 (deref hr) (by decide) tp (by omega)) fun u' U' => ?_
        refine spec_bind (Sign.image_spec h.key (by rw [deref_val]; exact Sign.holdsQ_tab.1 (ha.mask nofun))) fun g hg => ?_
        refine spec_bind (inner_spec (holdsQ_of (deref Y)) (vy := ofQ (imaged p.A i keep)) (by rw [deref_val]; exact Sign.holdsQ_tab.2 hg) (by omega) le_rfl)
          fun f hf => ?_
        simp only [Std.lift, bind_tc_ok]
        exact spec_bind (grow _ (fun _ => rfl) V (values8 hf.1) (fun k hk => by rw [tq k hk, hf.2]) (by omega)) fun v' V' => (spec_ok _).2 ⟨U', V'⟩
    rintro ⟨u', v'⟩ ⟨U', V'⟩
    dsimp only at U' V'
    simp only [uncurry_apply_pair]
    refine spec_bind (slice_from hxi 4#usize (by simp)) fun s2 h2 => spec_bind (read4 hxi 0#usize (by simp)) fun f hf => ?_
    refine spec_bind (times_p mx h2 (x := MacField.element (macOf H.l.task i keep) 0) hf) fun s3 h3 => ?_
    refine spec_bind (grow _ (fun _ => rfl) U' (deref h3) (fun k hk => ?_) (by omega)) fun u2 U2 => ?_
    · rw [Nat.add_assoc, deposited_p _ _ (by omega)]; simp only [attemptProducts, cat]; rw [if_neg (by omega), Nat.add_sub_cancel_left, first]
    refine spec_bind (slice_from hyi 8#usize (by simp)) fun s5 h5 => spec_bind (read8 hyi 0#usize (by simp)) fun f1 hf1 => ?_
    refine spec_bind (times_q mx kl (by simpa using h5) (x := MacField.element (macOf H.l.task i keep) 0) hf1) fun s6 h6 => ?_
    refine spec_bind (grow _ (fun _ => rfl) V' (deref h6) (fun k hk => ?_) (by omega)) fun v2 V2 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [Nat.add_assoc, hw, deposited_q _ _ (by omega)]; simp only [attemptProducts, cat]; rw [if_neg (by omega), Nat.add_sub_cancel_left, first]
    · exact (show 512 + 2788 * i.val + 1508 + 1280 = 512 + 2788 * (i.val + 1) by omega) ▸ U2
    · exact (show w.val * i.val + 8 + 8 * #H.l.task.signers = w.val * (i.val + 1) by omega) ▸ V2
  · rintro it it' ⟨u, v⟩ e J
    simp only [deposit.products_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [show b.attempts.len.val = H.l.task.attempts by simpa using hc, hw] at J; exact J⟩
end Refine.Helped.Short
