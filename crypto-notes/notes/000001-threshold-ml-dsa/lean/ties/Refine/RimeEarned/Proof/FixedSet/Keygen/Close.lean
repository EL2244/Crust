import Refine.RimeEarned.Proof.FixedSet.Keygen.Tests
import Refine.RimeEarned.Proof.Rows
/-! # Round 4, and the close of a round -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns}
variable {x : transcript.Transcript} {t : Board} {e s : ℕ → Bytes}

/-- The string of party j, opened. -/
def opened (φ : Fns) (t : Board) (e : ℕ → Bytes) (j : ℕ) : Bytes :=
  xorBytes (t.imagePad φ j (e j)) ((t.entry 3 j).drop (64 * (2 * (t.d.ρ.T - j) + 1)))
theorem xor_length (a b : Bytes) : (xorBytes a b).length = min a.length b.length := by simp [xorBytes]
theorem third_length (h : IsBoard φ x t) (h4 : 4 ≤ t.round) {j} (hj : 1 ≤ j ∧ j ≤ t.d.ρ.T) :
    (t.entry 3 j).length = 64 * (2 * (t.d.ρ.T - j) + 1) + (64 + imageLen t.d.ρ) := by
  rw [(h.lens 3 (by omega) (by omega)).2 j hj.1 hj.2]; simp only [lenAt]; omega
theorem opened_length (h : IsBoard φ x t) (h4 : 4 ≤ t.round) {j} (hj : 1 ≤ j ∧ j ≤ t.d.ρ.T) : (opened φ t e j).length = 64 + imageLen t.d.ρ := by
  rw [opened, xor_length, List.length_drop, third_length h h4 hj]; simp [Board.imagePad]
theorem opened_spec (C : Computes φ) (h : IsBoard φ x t) (h4 : 4 ≤ t.round) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.T) {y : Slice U8}
    (hy : bytes y.val = e j.val) (hb : (e j.val).length ≤ 2 ^ 20) :
    transcript.Transcript.opened x j y ⦃ r => bytes r.val = opened φ t e j.val ⦄ := by
  unfold transcript.Transcript.opened
  refine spec_bind (entry_spec h 3#usize j (by simp; omega) hj) fun u hu => ?_
  refine spec_bind (image_pad_spec C h (by omega) j hy hb) fun w hw => spec_bind (vec_bytes (deref_bytes hw)) fun o ho => ?_
  have l := third_length h h4 hj
  have lu : u.val.length = (t.entry 3 j.val).length := length_of hu
  have lo : o.val.length = 64 + imageLen t.d.ρ := (length_of ho).trans (by simp [Board.imagePad])
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step as ⟨i1, e1⟩
  refine spec_bind (image_len_spec h.d.row) fun i2 e2 => ?_
  step as ⟨i3, e3⟩
  have e3 : i3.val = 64 * (2 * (t.d.ρ.T - j.val) + 1) := by simp at e1; omega
  refine spec_bind (slice_from hu i3 (by simp; omega)) fun u2 hu2 => ?_
  have l2 : u2.val.length = 64 + imageLen t.d.ρ := by rw [length_of hu2, List.length_drop]; simp; omega
  refine spec_bind (xor_spec _ u2 (by simp only [Slice.length]; rw [l2]; exact lo)) fun r hr => (spec_ok _).2 ?_
  refine hr.1.trans ?_
  rw [hu2, e3, opened, ← ho]; rfl
theorem all_opened_spec (C : Computes φ) (h : IsBoard φ x t) (h4 : 4 ≤ t.round) {l : Slice transcript.Listed}
    (hl : IsListed l.val t.d.ρ.T e s) (he : Fill t e) :
    transcript.Transcript.all_opened x l ⦃ r => owned r.val = (List.range' 1 t.d.ρ.T).map (opened φ t e) ⦄ := by
  unfold transcript.Transcript.all_opened transcript.Transcript.all_opened_loop
  have := usize_big; have := h.T
  have n : l.len.val = t.d.ρ.T := by simpa using hl.1
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = (List.range' 1 k).map (opened φ t e)) _ _ _ _
    (by simp) rfl ?_ ?_
  · intro a it it' o ha en ho
    unfold nextOf at en
    simp only [transcript.Transcript.all_opened_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (listed_at hl a (by omega)) fun y hy => ?_
    have := lenAt_le h.d.row.sizes t.round (a.val + 1)
    refine spec_bind (opened_spec (e := e) C h h4 j (by omega) (deref_bytes (hj ▸ hy.1))
      (by rw [hj, he _ (by omega) (by omega)]; omega)) fun v hv => ?_
    have : o.val.length = a.val := by simpa [owned] using congrArg List.length ho
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range'_concat, List.map_append, ← ho, ho', one_mul, Nat.add_comm 1, ← hj]; simp [owned, hv]
  · intro it it' o en ho
    unfold nextOf at en
    simp only [transcript.Transcript.all_opened_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ ho⟩
theorem map_at {α : Type} [Inhabited α] (f : ℕ → α) {T a : ℕ} (h : a < T) : ((List.range' 1 T).map f)[a]! = f (a + 1) := by
  rw [getElem!_pos _ _ (by simpa)]; simp [Nat.add_comm]
variable {f : ℕ → Bytes} {T : ℕ} {l : Slice (alloc.vec.Vec U8)}
theorem zeros_spec {y : Slice U8} {b : Bytes} (hy : bytes y.val = b) (hb : 64 ≤ b.length) :
    transcript.zeros y ⦃ r => (r = true ↔ b.take 64 = List.replicate 64 0) ⦄ := by
  unfold transcript.zeros
  refine spec_bind (slice_to hy 64#usize hb) fun u hu => ?_
  simp only [lift, bind_tc_ok]
  exact same_bytes (y := List.replicate 64 0) hu (by simp [bytes, byte])
theorem narrow_spec {y : Slice U8} {b : Bytes} (hy : bytes y.val = b) (k : Usize) (hk : k.val ≤ 8) (hb : b.length = 64 + 736 * k.val) :
    transcript.narrow y k ⦃ r => (r = true ↔ ∀ p < 256 * k.val, unpacked 23 (b.drop 64) p < q) ⦄ := by
  unfold transcript.narrow
  refine spec_bind (slice_from hy 64#usize (by simp; omega)) fun u hu => ?_
  refine spec_bind (unpacked_spec u k hk (by have := length_of hu; simp at this; simp only [Slice.length]; omega)) fun z hz => ?_
  have lz : z.val.length = k.val := hz.1
  refine spec_mono (Mldsa.reduced_spec _ _ (by rw [deref_val]; omega)) fun r hr => hr.trans ?_
  rw [deref_val, show b.drop 64 = bytes u.val from hu.symm]
  refine ⟨fun c p hp => ?_, fun c => ⟨lz.ge, fun i hi m hm => ?_⟩⟩
  · rw [← hz.2 p hp]; exact_mod_cast c.2 _ (by omega) _ (by omega)
  · have := c (256 * i + m) (by omega)
    rw [← hz.2 _ (by omega), show (256 * i + m) / 256 = i by omega, show (256 * i + m) % 256 = m by omega] at this
    exact_mod_cast this
theorem unopened_spec {n : ℕ} (hT : T ≤ 17) (hl : owned l.val = (List.range' 1 T).map f) (hf : ∀ j, 1 ≤ j → j ≤ T → (f j).length = 64 + n) :
    transcript.unopened l ⦃ (Names · T fun j => (f j).take 64 = List.replicate 64 0) ⦄ := by
  unfold transcript.unopened transcript.unopened_loop
  have n : l.len.val = T := by simpa [owned] using congrArg List.length hl
  rw [← n]
  refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [transcript.unopened_loop.body, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (owned_spec hl a (by simp; omega)) fun v hv => ?_
  rw [map_at f (by omega)] at hv
  refine spec_bind (zeros_spec (deref_bytes hv) (by rw [hf _ (by omega) (by omega)]; simp)) fun b hb => ?_
  refine spec_bind (first_spec hw hj hb) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
theorem too_wide_spec (hT : T ≤ 17) (hl : owned l.val = (List.range' 1 T).map f) (k : Usize) (hk : k.val ≤ 8)
    (hf : ∀ j, 1 ≤ j → j ≤ T → (f j).length = 64 + 736 * k.val) :
    transcript.too_wide l k ⦃ (Names · T fun j => ∀ p < 256 * k.val, unpacked 23 ((f j).drop 64) p < q) ⦄ := by
  unfold transcript.too_wide transcript.too_wide_loop
  have n : l.len.val = T := by simpa [owned] using congrArg List.length hl
  rw [← n]
  refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [transcript.too_wide_loop.body, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (owned_spec hl a (by simp; omega)) fun v hv => ?_
  rw [map_at f (by omega)] at hv
  refine spec_bind (narrow_spec (deref_bytes hv) k hk (hf _ (by omega) (by omega))) fun b hb => ?_
  exact spec_bind (first_spec hw hj hb) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
theorem ids_spec (h : IsBoard φ x t) (h4 : 4 ≤ t.round) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.T) : transcript.Transcript.ids x j
    ⦃ r => bytes r.val = part (t.entry 3 j.val) (64 * (t.d.ρ.T - j.val)) (64 * (t.d.ρ.T - j.val + 1)) ⦄ := by
  unfold transcript.Transcript.ids
  have := usize_big; have := h.T; have l := third_length h h4 hj
  refine spec_bind (t_spec h.d) fun i hi => ?_
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine spec_bind (entry_spec h 3#usize j (by simp; omega) hj) fun u hu => spec_bind (t_spec h.d) fun i' hi' => ?_
  refine spec_bind (ids_len_spec i' j (by omega)) fun i4 e4 => ?_
  step as ⟨i5, e5⟩
  refine spec_mono (slice_part hu i3 i5 e5 (by simp; omega)) fun r hr => ?_
  rw [hr, e4, hi', show i3.val = 64 * (t.d.ρ.T - j.val) by omega]; rfl
theorem ids_sum (T : ℕ) (f : ℕ → Bytes) (hf : ∀ j, 1 ≤ j → j ≤ T → (f j).length = 64 * (T - j + 1)) (k : ℕ) (hk : k ≤ T) :
    ((List.range' 1 k).flatMap f).length + 32 * k * k = 64 * T * k + 32 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have := ih (by omega)
    rw [List.range'_concat, List.flatMap_append, List.length_append]
    simp only [one_mul, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hf _ (by omega) (by omega), show k + 1 + m - (1 + k) = m by omega]
    nlinarith
theorem ids_length (h : IsBoard φ x t) (h4 : 4 ≤ t.round) : ((List.range' 1 t.d.ρ.T).flatMap fun j =>
    part (t.entry 3 j) (64 * (t.d.ρ.T - j)) (64 * (t.d.ρ.T - j + 1))).length = 32 * t.d.ρ.T * (t.d.ρ.T + 1) := by
  have := ids_sum t.d.ρ.T (fun j => part (t.entry 3 j) (64 * (t.d.ρ.T - j)) (64 * (t.d.ρ.T - j + 1)))
    (fun j h1 h2 => by have := third_length h h4 ⟨h1, h2⟩; simp [part]; omega) _ le_rfl
  nlinarith
theorem reverse_range (T : ℕ) : (List.range' 1 T).reverse = (List.range' 0 T).map (T - ·) := by
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  simp at h1 ⊢; omega
theorem publish_spec (h : IsBoard φ x t) (h4 : 4 ≤ t.round) (hl : owned l.val = (List.range' 1 t.d.ρ.T).map f)
    (hf : ∀ j, 1 ≤ j → j ≤ t.d.ρ.T → (f j).length = 64 + imageLen t.d.ρ) : transcript.Transcript.publish x l ⦃ r => bytes r.val = t.rho ++ t.sid ++
      (List.range' 1 t.d.ρ.T).flatMap (fun j => part (t.entry 3 j) (64 * (t.d.ρ.T - j)) (64 * (t.d.ρ.T - j + 1))) ++
      (List.range' 1 t.d.ρ.T).reverse.flatMap fun j => (f j).drop 64 ⦄ := by
  unfold transcript.Transcript.publish transcript.Transcript.put_ids transcript.Transcript.put_ids_loop transcript.Transcript.publish_loop
  have := usize_big; have hT := h.T; have l1 := arr_length h.rho; have l2 := arr_length h.sid; have l3 := ids_length h h4
  have li := imageLen_range h.d.row.sizes
  have n : l.len.val = t.d.ρ.T := by simpa [owned] using congrArg List.length hl
  simp only [lift, bind_tc_ok]
  refine spec_bind (join_bytes (arr_bytes h.rho) (arr_bytes h.sid) (by simp at l1 l2; omega)) fun o ho => ?_
  refine spec_bind (t_spec h.d) fun i hi => ?_
  step as ⟨i1, e1⟩
  refine spec_bind (append_loop _ (fun j => part (t.entry 3 j) (64 * (t.d.ρ.T - j)) (64 * (t.d.ρ.T - j + 1))) _ _ _ ho (by simp; omega)
    (fun j it it' o h1 h2 en ho => ?_) fun it it' o en => by simp only [transcript.Transcript.put_ids_loop.body, en, bind_tc_ok]; rfl)
    fun o1 ho1 => ?_
  · simp only [transcript.Transcript.put_ids_loop.body, en, bind_tc_ok]
    have h1 : 1 ≤ j.val := h1
    refine spec_bind (ids_spec h h4 j (by omega)) fun u hu => ?_
    have : ((List.range' 1 (j.val - 1)).flatMap fun j => part (t.entry 3 j) (64 * (t.d.ρ.T - j)) (64 * (t.d.ρ.T - j + 1))).length ≤
        2000 * (j.val - 1) := flat_le fun j _ _ => by simp [part]; omega
    refine spec_bind (extend_bytes rfl hu (by rw [ho]; simp [part] at l1 l2 this ⊢; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'⟩
  rw [show i1.val - (1#u16 : U16).val = t.d.ρ.T by simp; omega] at ho1
  rw [reverse_range, List.flatMap_map]
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes o1.val ++
    (List.range' 0 (k - 0)).flatMap fun a => (f (t.d.ρ.T - a)).drop 64) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro a it it' o ha en ho
    unfold nextOf at en
    simp only [transcript.Transcript.publish_loop.body, en, bind_tc_ok]
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    refine spec_bind (owned_spec hl a2 (by simp; omega)) fun v hv => ?_
    rw [map_at f (by omega), show a2.val + 1 = t.d.ρ.T - a.val by omega] at hv
    have l4 := hf (t.d.ρ.T - a.val) (by omega) (by omega)
    refine spec_bind (vec_from hv 64#usize (by simp; omega)) fun u hu => ?_
    have : ((List.range' 0 (a.val - 0)).flatMap fun a => (f (t.d.ρ.T - a)).drop 64).length ≤ 5888 * (a.val - 0) :=
      flat_le fun j _ _ => by rw [List.length_drop, hf _ (by omega) (by omega)]; omega
    have : 32 * t.d.ρ.T * (t.d.ρ.T + 1) ≤ 32 * 17 * 18 := Nat.mul_le_mul (by omega) (by omega)
    refine spec_bind (extend_bytes ho hu (by
      simp only [ho1, List.length_append, List.length_drop] at *; simp only [show (1#u16 : U16).val = 1 from rfl] at *
      simp at l1 l2; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho', flat_succ _ (Nat.zero_le _), List.append_assoc]; rfl
  · intro it it' o en ho
    unfold nextOf at en
    simp only [transcript.Transcript.publish_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, ho1, n]; rfl⟩
/-- What a passed test leaves: the public data with their length, and valid keys in round 2. -/
def Passed (φ : Fns) (t : Board) (e : ℕ → Bytes) (v : alloc.vec.Vec U8) (z : Bytes) : Prop :=
  Same v z ∧ (z.length = if t.round = 4 then publicLen t.d.ρ else 0) ∧
    (t.round = 2 → ∀ j, 1 ≤ j → j ≤ t.d.ρ.T → φ.valid ((e j).take 1568))
theorem test_spec (C : Computes φ) (h : IsBoard φ x t) (h4 : t.round ≤ 4) {l : Slice transcript.Listed} (hl : IsListed l.val t.d.ρ.T e s)
    (he : Fill t e) : transcript.Transcript.test x l ⦃ (Gives (Passed φ t e) · (t.test φ e s)) ⦄ := by
  unfold transcript.Transcript.test Board.test Board.Fits
  have hT := h.T; have hr := h.round.1
  split
  · next c =>
    have c : t.round = 1 := by rw [← hr, c]; rfl
    refine spec_bind (t_spec h.d) fun i hi => ?_
    step as ⟨i1, e1⟩
    refine spec_bind (false_empty_spec C h c hl he i1 (by omega)) fun w hw => spec_bind (nobody_spec hw) fun r hr => ?_
    simp only [c]
    exact try_then hr (fun _ => residual_err _) fun _ _ _ _ => (spec_ok _).2 ⟨rfl, by simp [c], by simp [c]⟩
  · next c =>
    have c : t.round = 2 := by rw [← hr, c]; rfl
    refine spec_bind (test_second_spec C h c hl he) fun r hr => ?_
    simp only [c]
    rw [← bind_assoc, ← bind_assoc, bind_assoc (quiet _ _)]
    exact try_then hr (fun _ => residual_err _) fun _ _ _ v => (spec_ok _).2 ⟨rfl, by simp [c], fun _ => v⟩
  · next c =>
    have c : t.round = 3 := by rw [← hr, c]; rfl
    simp only [c]
    rw [show (quiet t.d.ρ.T fun _ => True) = .ok () from need_pos fun _ _ => trivial]
    exact (spec_ok _).2 ⟨rfl, by simp [c], by simp [c]⟩
  · next c1 c2 c3 =>
    have c : t.round = 4 := by
      have := h.round.2.1
      have := mt (fun e : x.round.val = 1 => UScalar.eq_of_val_eq (j := 1#u16) e) c1
      have := mt (fun e : x.round.val = 2 => UScalar.eq_of_val_eq (j := 2#u16) e) c2
      have := mt (fun e : x.round.val = 3 => UScalar.eq_of_val_eq (j := 3#u16) e) c3
      omega
    simp only [c]
    rw [quiet_and, bind_assoc]
    unfold transcript.Transcript.test_fourth
    have hf j h1 h2 := opened_length (e := e) h c.ge (j := j) ⟨h1, h2⟩
    refine spec_bind (all_opened_spec C h c.ge hl he) fun v hv => ?_
    have hv : owned v.deref.val = _ := (deref_val v).symm ▸ hv
    refine spec_bind (unopened_spec hT.2 hv hf) fun w hw => spec_bind (nobody_spec hw) fun r hr => ?_
    refine try_then hr (fun _ => residual_err _) fun _ _ _ _ => ?_
    refine spec_bind (k2_spec h.d.row) fun k hk => ?_
    refine spec_bind (too_wide_spec hT.2 hv k (by have := h.d.row.sizes.k; omega) (hk ▸ hf)) fun w hw => spec_bind (nobody_spec hw) fun r hr => ?_
    rw [hk] at hr
    refine try_then hr (fun _ => residual_err _) fun _ _ _ _ => ?_
    refine spec_bind (publish_spec h c.ge hv hf) fun r hr => (spec_ok _).2 ⟨hr, ?_, by simp [c]⟩
    have l1 := arr_length h.rho; have l2 := arr_length h.sid
    have : ((List.range' 0 t.d.ρ.T).flatMap fun a => (opened φ t e (t.d.ρ.T - a)).drop 64).length = imageLen t.d.ρ * t.d.ρ.T :=
      flat_length fun j _ _ => by rw [List.length_drop, hf _ (by omega) (by omega), Nat.add_sub_cancel_left]
    rw [if_pos c, List.length_append, List.length_append, List.length_append, ids_length h c.ge, l1, l2, reverse_range, List.flatMap_map]
    exact congrArg _ this
theorem entry_digests_spec (C : Computes φ) (hT : T ≤ 17) {l : Slice transcript.Listed} (hl : IsListed l.val T e s)
    (he : ∀ j, 1 ≤ j → j ≤ T → (e j).length ≤ 2 ^ 20) :
    transcript.entry_digests l ⦃ r => bytes r.val = (List.range' 1 T).flatMap fun j => φ.HK "entry" [e j] ⦄ := by
  unfold transcript.entry_digests transcript.entry_digests_loop
  have n : l.len.val = T := by simpa using hl.1
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = (List.range' 1 k).flatMap fun j => φ.HK "entry" [e j]) _ _ _ _
    (by simp) rfl ?_ ?_
  · intro a it it' o ha en ho
    unfold nextOf at en
    simp only [transcript.entry_digests_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (listed_at hl a (by omega)) fun y hy => ?_
    refine spec_bind (entry_digest_spec C (deref_bytes hy.1) (he _ (by omega) (by omega))) fun d hd => ?_
    have : ((List.range' 1 a.val).flatMap fun j => φ.HK "entry" [e j]).length = 64 * a.val := flat_length fun _ _ _ => HK_length ..
    refine spec_bind (extend_bytes ho (arr_bytes hd) (by rw [this, HK_length]; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho', List.range'_concat, List.flatMap_append]; simp [Nat.add_comm]
  · intro it it' o en ho
    unfold nextOf at en
    simp only [transcript.entry_digests_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ ho⟩
theorem toss_spec (C : Computes φ) {d : Description} (hd : IsDescription φ x.d d) {V E} (hV : viewsOf x = V) (hE : entriesOf x = E)
    (lV : 2 ≤ V.length) (l1 : (V[1]!).length = 64) (lE : 2 ≤ E.length) (hf : E[1]! = (List.range' 1 d.ρ.T).map f)
    (lf : ∀ j, 1 ≤ j → j ≤ d.ρ.T → (f j).length = 1600) : transcript.Transcript.toss x ⦃ x' =>
      let both := φ.HR d.ρ.P "dkg/rho" [V[1]!, (List.range' 1 d.ρ.T).flatMap fun j => (f j).drop 1568] 96
      bytes x'.rho.val = both.take 32 ∧ bytes x'.sid.val = both.drop 32 ∧ x' = { x with rho := x'.rho, sid := x'.sid } ⦄ := by
  unfold transcript.Transcript.toss transcript.Transcript.coins transcript.Transcript.coins_loop
  have hT := hd.row.sizes.T
  refine spec_bind (t_spec hd) fun i hi => ?_
  step as ⟨i1, e1⟩
  refine spec_bind (append_loop _ (fun j => (f j).drop 1568) _ _ _ (x := []) rfl (by simp; omega)
    (fun j it it' o h1 h2 en ho => ?_) fun it it' o en => by simp only [transcript.Transcript.coins_loop.body, en, bind_tc_ok]; rfl)
    fun o ho => ?_
  · simp only [transcript.Transcript.coins_loop.body, en, bind_tc_ok]
    have h1 : 1 ≤ j.val := h1
    refine spec_bind (entry_spec' hE 2#usize j (by simpa) ⟨h1, by show _ ≤ (E[1]!).length; rw [hf]; simp; omega⟩) fun u hu => ?_
    have hu : bytes u.val = f j.val := by
      rw [hu]; show (E[1]!)[j.val - 1]! = _; rw [hf, map_at f (by omega), Nat.sub_add_cancel h1]
    have := lf j.val h1 (by omega)
    refine spec_bind (slice_from hu _ (by rw [kem_val]; omega)) fun u1 hu1 => ?_
    rw [kem_val] at hu1
    have : ((List.range' 1 (j.val - 1)).flatMap fun j => (f j).drop 1568).length = 32 * (j.val - 1) :=
      flat_length fun j _ _ => by rw [List.length_drop, lf _ (by omega) (by omega)]
    refine spec_bind (extend_bytes rfl hu1 (by rw [ho]; simp at this ⊢; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'⟩
  rw [show i1.val - (1#u16 : U16).val = d.ρ.T by simp; omega, List.nil_append] at ho
  have lo : ((List.range' 1 d.ρ.T).flatMap fun j => (f j).drop 1568).length = 32 * d.ρ.T :=
    flat_length fun j _ _ => by rw [List.length_drop, lf _ (by omega) (by omega)]
  simp only [lift, bind_tc_ok]
  refine spec_bind (hr_short hd.row.set "dkg/rho" (by decide) (by decide)) fun g h0 => ?_
  refine spec_bind (views_spec hV 1#usize (by simp; omega)) fun a ha => ?_
  refine spec_bind (part_short h0 (arr_bytes ha) (by rw [arr_length ha]; simp)) fun g h1 => ?_
  refine spec_bind (part_short h1 (deref_bytes ho) (lo.trans_le (by omega))) fun g h2 => ?_
  refine spec_bind (public_spec C h2.1 _) fun both hb => ?_
  have hb : bytes both.val = φ.HR d.ρ.P "dkg/rho" [V[1]!, (List.range' 1 d.ρ.T).flatMap fun j => (f j).drop 1568] 96 := hb
  rw [← hb]
  simp only [Array.to_slice_mut]
  step as ⟨s4, e4⟩
  step as ⟨s5, e5⟩
  refine spec_bind (matrix_seed_spec _ _) fun a2 e2 => ?_
  subst e2
  step as ⟨s7, e7⟩
  step as ⟨s8, e8⟩
  refine ⟨?_, ?_⟩
  · rw [Array.from_slice_val _ _ (by simp [e5, e4]), e5, e4, ← bytes_take]; simp [List.slice]
  · rw [Array.from_slice_val _ _ (by simp [e8, e7]), e8, e7, ← bytes_drop]; simp
theorem listed_map {v : List transcript.Listed} (h : IsListed v T e s) : (v.map fun y => bytes y.entry.val) = (List.range' 1 T).map e := by
  refine List.ext_getElem (by simp [h.1]) fun a h1 _ => ?_
  simp [(h.2 a (by simpa using h1)).1, Nat.add_comm]
theorem close_spec (C : Computes φ) (h : IsBoard φ x t) (h4 : t.round ≤ 4) (v : alloc.vec.Vec transcript.Listed) {L : List Bytes}
    (hl : IsListed v.val t.d.ρ.T (fun j => (L[j - 1]!).take (t.entryLen j)) fun j => (L[j - 1]!).drop (t.entryLen j))
    (hb : ∀ j, 1 ≤ j → j ≤ t.d.ρ.T → (L[j - 1]!).length = t.listedLen j) : transcript.Transcript.close x v
    ⦃ r x' => Gives (fun _ t' => IsBoard φ x' t' ∧ t'.d = t.d ∧ t'.round = t.round + 1) r (t.close φ L) ∧ ∀ e, r = .Err e → x' = x ⦄ := by
  unfold transcript.Transcript.close Board.close
  have := usize_big; have hT := h.T; have hr := h.round
  generalize he : (fun j => (L[j - 1]!).take (t.entryLen j)) = e at hl
  have ef j : (L[j - 1]!).take (t.entryLen j) = e j := congrFun he j
  have fill : Fill t e := fun j h1 h2 => by
    rw [← ef, List.length_take, hb j h1 h2, ← entryLen_eq, Board.listedLen]; omega
  have hl' : IsListed v.deref.val _ _ _ := (deref_val v).symm ▸ hl
  refine spec_bind (test_spec C h h4 hl' fill) fun r hr => ?_
  simp only [he]
  rcases cases_of hr with ⟨p, z, rfl, ez, hz⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, fun _ _ => rfl⟩
  simp only [branch_ok, bind_tc_ok, lift, ok_bind, pure_ok]
  refine spec_bind (hk_short "view" (by decide) (by decide)) fun g h0 => ?_
  refine spec_bind (view_spec' (x := { x with «public» := p }) h.views.1 (List.length_pos_iff.1 (by have := h.views.2; omega))) fun a ha => ?_
  refine spec_bind (part_short h0 (arr_bytes ha) (by rw [arr_length ha]; simp)) fun g h1 => ?_
  refine spec_bind (word_short h1 _ h.round.1) fun g h2 => ?_
  refine spec_bind (entry_digests_spec C hT.2 hl' fun j j1 j2 => by
    have := lenAt_le h.d.row.sizes t.round j; rw [fill j j1 j2]; omega) fun d hd => ?_
  refine spec_bind (part_short h2 (deref_bytes hd) ((flat_length (m := 64) fun _ _ _ => HK_length ..).trans_le (by omega))) fun g h3 => ?_
  refine spec_bind (part_short h3 empty_bytes (by simp)) fun g h4 => spec_bind (public_spec C h4.1 _) fun nv hnv => ?_
  have lv : x.views.val.length = t.round := by rw [← h.views.2, ← h.views.1]; simp [viewsOf]
  have le : x.entries.val.length + 1 = t.round := by rw [← h.entries.2, ← h.entries.1]; simp [entriesOf]
  step as ⟨v1, e1⟩
  step as ⟨v2, e2⟩
  have hV : (v1.val.map fun a => bytes a.val) = t.views ++ [φ.HK "view" [t.view, Rust.le 2 t.round,
      ((List.range' 1 t.d.ρ.T).map e).flatMap (φ.HK "entry" [·]), []]] := by
    rw [e1, List.map_append, List.flatMap_map]; exact congrArg₂ _ h.views.1 (congrArg (fun x => [x]) hnv)
  have hE : (v2.val.map fun l => l.val.map fun e => bytes e.entry.val) = t.entries ++ [(List.range' 1 t.d.ρ.T).map e] := by
    rw [e2, List.map_append]; exact congrArg₂ _ h.entries.1 (congrArg (fun x => [x]) (listed_map hl))
  have last : (t.entries ++ [(List.range' 1 t.d.ρ.T).map e])[t.round - 1]! = (List.range' 1 t.d.ρ.T).map e := by
    rw [← h.entries.2]; simp
  have old k (hk : k + 1 < t.round) : (t.entries ++ [(List.range' 1 t.d.ρ.T).map e])[k]! = t.entries[k]! := by
    have := h.entries.2
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show k < t.entries.length by omega)]
  have fin (y : transcript.Transcript) (both : Bytes) (a1 : bytes y.rho.val = both.take 32) (a2 : bytes y.sid.val = both.drop 32)
      (a3 : y = { x with views := v1, entries := v2, «public» := p, rho := y.rho, sid := y.sid }) (i : U16) (hi : i.val = t.round + 1) :
      IsBoard φ { y with round := i } ⟨t.d, t.round + 1, t.views ++ [φ.HK "view" [t.view, Rust.le 2 t.round,
        ((List.range' 1 t.d.ρ.T).map e).flatMap (φ.HK "entry" [·]), []]], t.entries ++ [(List.range' 1 t.d.ρ.T).map e],
        both.take 32, both.drop 32, z⟩ := by
    rw [a3]
    refine ⟨h.d, ⟨hi, by simp, by simp; omega⟩, ⟨hV, by simp [h.views.2]⟩, ⟨hE, by simp [h.entries.2]⟩, fun k k1 k2 => ?_,
      fun c j j1 j2 => ?_, a1, a2, hz.1, by simpa using hz.2.1⟩
    · dsimp only [Board.entry] at k2 ⊢
      by_cases c : k = t.round
      · subst c
        rw [last]
        exact ⟨by simp, fun j j1 j2 => by rw [map_at e (by omega), Nat.sub_add_cancel j1, fill j j1 j2]⟩
      · rw [old _ (by omega)]; exact h.lens k k1 (by omega)
    · dsimp only [Board.entry] at c j2 ⊢
      by_cases c2 : t.round = 2
      · rw [show 2 - 1 = t.round - 1 by omega, last, map_at e (by omega), Nat.sub_add_cancel j1]; exact hz.2.2 c2 j j1 j2
      · rw [old _ (by omega)]; exact h.valid (by omega) j j1 j2
  split
  · next c =>
    have c : t.round = 2 := by rw [← h.round.1, c]; rfl
    have v1' : (t.views ++ [φ.HK "view" [t.view, Rust.le 2 t.round, ((List.range' 1 t.d.ρ.T).map e).flatMap (φ.HK "entry" [·]), []]])[1]! =
        t.view := by
      have := h.views.2
      rw [Board.view]; generalize φ.HK _ _ _ = u
      rcases hv : t.views with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [hv, c] at this ⊢
    refine spec_bind (toss_spec (x := { x with views := v1, entries := v2, «public» := p }) C h.d hV hE (by simp [h.views.2, c])
      (by rw [v1', Board.view, arr_length ha]; rfl) (by have := h.entries.2; simp; omega) (by simpa only [c] using last)
      fun j j1 j2 => by rw [fill j j1 j2, c]; rfl) fun y hy => ?_
    have : y.round = x.round := by rw [hy.2.2]
    step as ⟨i, hi⟩
    rw [v1', ← List.flatMap_map (fun j => e j) (·.drop 1568)] at hy
    rw [if_pos c]
    exact ⟨⟨fin y _ hy.1 hy.2.1 hy.2.2 i (by rw [hi, this, h.round.1]), rfl, rfl⟩, fun _ c => by cases c⟩
  · next c =>
    have c : t.round ≠ 2 := fun e => c (UScalar.eq_of_val_eq (h.round.1.trans e))
    simp only [bind_tc_ok]
    step as ⟨i, hi⟩
    rw [if_neg c]
    have l1 : t.rho.length = 32 := arr_length h.rho
    exact ⟨⟨fin { x with views := v1, entries := v2, «public» := p } (t.rho ++ t.sid) (by rw [List.take_left' l1]; exact h.rho)
      (by rw [List.drop_left' l1]; exact h.sid) rfl i (by rw [hi, h.round.1]),
      rfl, rfl⟩, fun _ c => by cases c⟩
end Refine.RimeEarned.FixedSet.Keygen
