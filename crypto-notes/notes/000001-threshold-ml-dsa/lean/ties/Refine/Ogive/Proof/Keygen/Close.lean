import Refine.Ogive.Proof.Keygen.Tests
import Refine.Mldsa.Proof.Verify
/-! # Round 4, and the close of a round -/
noncomputable section
namespace Refine.Ogive.Keygen
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly AllRed read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns}
variable {x : transcript.Transcript} {t : Board} {e s : ℕ → Bytes}

omit X in
theorem hidden_cases (τ : Terms) (j : ℕ) : (τ.dealt j).length = 0 ∧ τ.deals j = 0 ∧ τ.hiddenLen j = 0 ∨
    1 ≤ (τ.dealt j).length ∧ τ.deals j = 1 ∧ τ.hiddenLen j = 64 + 4416 * (τ.dealt j).length := by
  unfold Terms.hiddenLen Terms.deals; omega
theorem third_length (h : IsBoard φ x t) (h4 : 4 ≤ t.round) {j} (hj : 1 ≤ j ∧ j ≤ t.d.τ.N) :
    (t.entry 3 j).length = 64 * (t.d.τ.N - j) + t.d.τ.idsLen j + t.d.τ.hiddenLen j := (h.lens 3 (by omega) (by omega)).2 j hj.1 hj.2
theorem opened_length (h : IsBoard φ x t) (h4 : 4 ≤ t.round) {j} (hj : 1 ≤ j ∧ j ≤ t.d.τ.N) (op : Bytes) :
    (t.opened φ j op).length = t.d.τ.hiddenLen j := by
  simp [Board.opened, Board.imagePad, third_length h h4 hj]
theorem opened_spec (C : Computes φ) (h : IsBoard φ x t) (h4 : 4 ≤ t.round) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.τ.N) {y : Slice U8}
    {op : Bytes} (hy : bytes y.val = op) : transcript.Transcript.opened x j y ⦃ r => bytes r.val = t.opened φ j.val op ⦄ := by
  unfold transcript.Transcript.opened
  have := usize_big; have := h.N; have := h.terms.N; have := h.fit.idsLen_le j.val
  have l := third_length h h4 hj
  refine spec_bind (entry_spec h 3#usize j (by simp; omega) hj) fun u hu => ?_
  step as ⟨i, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine spec_bind (ids_len_spec h.terms j hj.2) fun i3 e3 => ?_
  step as ⟨i4, e4⟩
  have e4 : i4.val = 64 * (t.d.τ.N - j.val) + t.d.τ.idsLen j.val := by omega
  refine spec_bind (slice_from hu i4 (by show _ ≤ (t.entry 3 j.val).length; omega)) fun u2 hu2 => ?_
  refine spec_bind (image_pad_spec C h (by omega) j hy _) fun w hw => spec_bind (vec_bytes (deref_bytes hw)) fun o ho => ?_
  have lo : o.val.length = u2.val.length := (length_of ho).trans (by simp [Board.imagePad])
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (xor_spec _ u2 lo.le) fun r hr => (spec_ok _).2 (hr.2.trans ?_)
  rw [Board.opened, ← e4]
  exact congrArg₂ xor (ho.trans (by rw [show u2.len.val = _ from length_of hu2]; rfl)) hu2
theorem all_opened_spec (C : Computes φ) (h : IsBoard φ x t) (h4 : 4 ≤ t.round) {l : Slice transcript.Listed} (hl : IsListed l.val t.d.τ.N e s) :
    transcript.Transcript.all_opened x l ⦃ r => owned r.val = (List.range' 1 t.d.τ.N).map fun j => t.opened φ j (e j) ⦄ := by
  unfold transcript.Transcript.all_opened transcript.Transcript.all_opened_loop
  have := usize_big; have := h.N
  have n : l.len.val = t.d.τ.N := by simpa using hl.1
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = (List.range' 1 k).map fun j => t.opened φ j (e j)) _ _ _ _
    (by simp) rfl ?_ ?_
  · intro a it it' o ha en ho
    unfold nextOf at en
    simp only [transcript.Transcript.all_opened_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (listed_at hl a (by omega)) fun y hy => ?_
    refine spec_bind (opened_spec C h h4 j (by omega) (deref_bytes hy.1)) fun v hv => ?_
    have : o.val.length = a.val := by simpa [owned] using congrArg List.length ho
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range'_concat, List.map_append, ← ho, ho', one_mul, Nat.add_comm 1]; simp [owned, hv, hj]
  · intro it it' o en ho
    unfold nextOf at en
    simp only [transcript.Transcript.all_opened_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ ho⟩
variable {f : ℕ → Bytes} {T : ℕ} {l : Slice (alloc.vec.Vec U8)} {τ : Terms}
theorem head_spec {y : Slice U8} {b : Bytes} (hy : bytes y.val = b) {j} (hb : b.length = τ.hiddenLen j) :
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize y.len 64#usize ⦃ r => r.val = 64 * τ.deals j ∧ r.val ≤ b.length ∧
      b.take r.val = b.take 64 ∧ b.drop r.val = b.drop 64 ⦄ := by
  have := length_of hy
  step as ⟨r, hr⟩
  have hr : r.val = min b.length 64 := by rw [hr, ← this]; simp
  rcases hidden_cases τ j with c | c
  · have : b = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [hr, c]
  · have : r.val = 64 := by omega
    exact ⟨by omega, by omega, by rw [this], by rw [this]⟩
theorem has_zeros_spec {y : Slice U8} {b : Bytes} (hy : bytes y.val = b) {j} (hb : b.length = τ.hiddenLen j) :
    transcript.has_zeros y ⦃ r => (r = true ↔ b.take 64 = zeros (64 * τ.deals j)) ⦄ := by
  unfold transcript.has_zeros
  refine spec_bind (head_spec hy hb) fun n ⟨n1, n2, n3, _⟩ => spec_bind (slice_to hy n n2) fun u hu => ?_
  have : τ.deals j ≤ 1 := Nat.min_le_right ..
  step as ⟨z, hz⟩
  refine same_bytes (hu.trans n3) ?_
  rw [hz, ← n1, ← bytes_zeros, to_slice_val, Array.repeat_val, List.slice, List.drop_zero, List.take_replicate]
  rw [show min (n.val - 0) (64#usize : Usize).val = n.val by simp; omega]
theorem has_images_spec {y : Slice U8} {b : Bytes} (hy : bytes y.val = b) {j} (hb : b.length = τ.hiddenLen j) :
    transcript.has_images y ⦃ r => (r = true ↔ ∀ p < 1536 * (τ.dealt j).length, unpackQ (b.drop 64) p < q) ⦄ := by
  unfold transcript.has_images
  refine spec_bind (head_spec hy hb) fun n ⟨n1, n2, _, n3⟩ => spec_bind (slice_from hy n n2) fun u hu => ?_
  have lu : u.val.length / 736 = 6 * (τ.dealt j).length := by
    rw [length_of hu, List.length_drop, hb, n1, Terms.hiddenLen]; omega
  refine spec_bind (unpacked_spec u) fun z hz => spec_mono (Mldsa.reduced_spec _ _ (by simp)) fun r hr => hr.trans ?_
  rw [lu, hu, n3] at hz
  rw [deref_val, show z.len.val = 6 * (τ.dealt j).length from hz.1]
  refine ⟨fun c p hp => ?_, fun c => ⟨hz.1.ge, fun i hi k hk => ?_⟩⟩
  · rw [← hz.2 p (by omega)]; exact c.2 _ (by omega) _ (by omega)
  · have := c (256 * i + k) (by omega)
    rwa [← hz.2 _ (by omega), word, show (256 * i + k) / 256 = i by omega, show (256 * i + k) % 256 = k by omega] at this
theorem unopened_spec (hT : T ≤ 16) (hl : owned l.val = (List.range' 1 T).map f) (hf : ∀ j, 1 ≤ j → j ≤ T → (f j).length = τ.hiddenLen j) :
    transcript.unopened l ⦃ (Names · T fun j => (f j).take 64 = zeros (64 * τ.deals j)) ⦄ := by
  unfold transcript.unopened transcript.unopened_loop
  have n : l.len.val = T := by simpa [owned] using congrArg List.length hl
  rw [← n]
  refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [transcript.unopened_loop.body, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (owned_spec hl a (by simp; omega)) fun v hv => ?_
  rw [map_at f (by omega)] at hv
  refine spec_bind (has_zeros_spec (deref_bytes hv) (hf _ (by omega) (by omega))) fun b hb => ?_
  refine spec_bind (first_spec hw hj hb) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
theorem too_wide_spec (hT : T ≤ 16) (hl : owned l.val = (List.range' 1 T).map f) (hf : ∀ j, 1 ≤ j → j ≤ T → (f j).length = τ.hiddenLen j) :
    transcript.too_wide l ⦃ (Names · T fun j => ∀ p < 1536 * (τ.dealt j).length, unpackQ ((f j).drop 64) p < q) ⦄ := by
  unfold transcript.too_wide transcript.too_wide_loop
  have n : l.len.val = T := by simpa [owned] using congrArg List.length hl
  rw [← n]
  refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [transcript.too_wide_loop.body, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (owned_spec hl a (by simp; omega)) fun v hv => ?_
  rw [map_at f (by omega)] at hv
  refine spec_bind (has_images_spec (deref_bytes hv) (hf _ (by omega) (by omega))) fun b hb => ?_
  refine spec_bind (first_spec hw hj hb) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
theorem ids_spec (h : IsBoard φ x t) (h4 : 4 ≤ t.round) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.τ.N) : transcript.Transcript.ids x j
    ⦃ r => bytes r.val = part (t.entry 3 j.val) (64 * (t.d.τ.N - j.val)) (t.d.τ.idsLen j.val) ⦄ := by
  unfold transcript.Transcript.ids
  have := usize_big; have := h.N; have := h.terms.N; have l := third_length h h4 hj; have := h.fit.idsLen_le j.val
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine spec_bind (entry_spec h 3#usize j (by simp; omega) hj) fun u hu => spec_bind (ids_len_spec h.terms j hj.2) fun i4 e4 => ?_
  step as ⟨i5, e5⟩
  refine spec_mono (slice_range hu i3 i5 e5 (by show _ ≤ (t.entry 3 j.val).length; omega)) fun r hr => ?_
  rw [hr, e4, show i3.val = 64 * (t.d.τ.N - j.val) by omega]; rfl
omit X in
theorem dealt_idx {U : ℕ} (hU : U ∈ τ.blocks) : (τ.dealt (dealer U)).idxOf U < (τ.dealt (dealer U)).length :=
  List.idxOf_lt_length_of_mem (List.mem_filter.2 ⟨hU, by simp⟩)
/-- The image of block U in the strings f. -/
def imageIn (τ : Terms) (f : ℕ → Bytes) (U : ℕ) : Bytes := part (f (dealer U)) (64 + 4416 * (τ.dealt (dealer U)).idxOf U) 4416
omit X in
theorem imageIn_length (h : τ.Fit) (hf : ∀ j, 1 ≤ j → j ≤ τ.N → (f j).length = τ.hiddenLen j) {U} (hU : U ∈ τ.blocks) :
    64 + 4416 * (τ.dealt (dealer U)).idxOf U + 4416 ≤ (f (dealer U)).length ∧ (imageIn τ f U).length = 4416 := by
  have := dealt_idx hU; have d := Terms.mem_parties.1 (h.dealer U hU); have := hidden_cases τ (dealer U); have := hf _ d.1 d.2
  exact ⟨by omega, part_length _ (by omega)⟩
theorem put_image_spec (h : IsBoard φ x t) (hl : owned l.val = (List.range' 1 t.d.τ.N).map f)
    (hf : ∀ j, 1 ≤ j → j ≤ t.d.τ.N → (f j).length = t.d.τ.hiddenLen j) (c : U16) (hc : c.val ∈ t.d.τ.blocks) (o : alloc.vec.Vec U8)
    (ho : o.val.length ≤ 2 ^ 30) : transcript.Transcript.put_image x l c o ⦃ r => bytes r.val = bytes o.val ++ imageIn t.d.τ f c.val ⦄ := by
  unfold transcript.Transcript.put_image
  have := usize_big; have d := Terms.mem_parties.1 (h.fit.dealer _ hc); have := dealt_idx hc; have := h.fit.dealt_le (dealer c.val)
  have len := imageIn_length h.fit hf hc
  refine spec_bind (dealer_spec c) fun j hj => spec_bind (dealt_spec' h.terms j) fun v hv => spec_bind (index_spec _ c) fun i hi => ?_
  rw [deref_val, hv, hj] at hi
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [e1] at e2
  step as ⟨a, ea⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  refine spec_bind (owned_spec hl i4 (by simp; omega)) fun w hw => ?_
  rw [map_at f (by omega), show i4.val + 1 = dealer c.val by omega] at hw
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  refine spec_bind (vec_part (n := 4416) hw a i6 (by omega) (by omega)) fun u hu => ?_
  rw [show a.val = 64 + 4416 * (t.d.τ.dealt (dealer c.val)).idxOf c.val by omega] at hu
  exact extend_bytes rfl hu (by rw [bytes_length, len.2]; omega)
theorem ids_length (h : IsBoard φ x t) (h4 : 4 ≤ t.round) : (t.d.τ.parties.flatMap fun j =>
    part (t.entry 3 j) (64 * (t.d.τ.N - j)) (t.d.τ.idsLen j)).length = (t.d.τ.parties.map t.d.τ.idsLen).sum := by
  rw [List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun j hj => part_length _ ?_)
  have := third_length h h4 (Terms.mem_parties.1 hj); omega
theorem publish_spec (h : IsBoard φ x t) (h4 : 4 ≤ t.round) (hl : owned l.val = (List.range' 1 t.d.τ.N).map f)
    (hf : ∀ j, 1 ≤ j → j ≤ t.d.τ.N → (f j).length = t.d.τ.hiddenLen j) : transcript.Transcript.publish x l ⦃ r => bytes r.val = t.rho ++ t.sid ++
      t.d.τ.parties.flatMap (fun j => part (t.entry 3 j) (64 * (t.d.τ.N - j)) (t.d.τ.idsLen j)) ++ t.d.τ.blocks.flatMap (imageIn t.d.τ f) ⦄ := by
  unfold transcript.Transcript.publish transcript.Transcript.put_ids transcript.Transcript.put_ids_loop transcript.Transcript.put_images
    transcript.Transcript.put_images_loop Terms.parties
  have := usize_big; have hT := h.N; have := h.terms.N; have l1 : t.rho.length = 32 := arr_length h.rho
  have l2 : t.sid.length = 64 := arr_length h.sid
  have most (a k : ℕ) : ((List.range' a k).flatMap fun j => part (t.entry 3 j) (64 * (t.d.τ.N - j)) (t.d.τ.idsLen j)).length ≤ 1088 * k :=
    flat_le fun j _ _ => by have := h.fit.idsLen_le j; simp [part]; omega
  simp only [lift, bind_tc_ok]
  refine spec_bind (join_bytes (arr_bytes h.rho) (arr_bytes h.sid) (by omega)) fun o ho => ?_
  step as ⟨i1, e1⟩
  refine spec_bind (append_loop _ (fun j => part (t.entry 3 j) (64 * (t.d.τ.N - j)) (t.d.τ.idsLen j)) _ _ _ ho (by simp; omega)
    (fun j it it' o h1 h2 en ho => ?_) fun it it' o en => by simp only [transcript.Transcript.put_ids_loop.body, en, bind_tc_ok]; rfl)
    fun o1 ho1 => ?_
  · simp only [transcript.Transcript.put_ids_loop.body, en, bind_tc_ok]
    have h1 : 1 ≤ j.val := h1
    have := most (1#u16 : U16).val (j.val - (1#u16 : U16).val); have := h.fit.idsLen_le j.val
    refine spec_bind (ids_spec h h4 j (by omega)) fun u hu => ?_
    refine spec_bind (extend_bytes rfl hu (by
      rw [ho, List.length_append, List.length_append]; have : (part (t.entry 3 j.val) (64 * (t.d.τ.N - j.val)) (t.d.τ.idsLen j.val)).length ≤
        t.d.τ.idsLen j.val := by simp [part]
      omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'⟩
  rw [show i1.val - (1#u16 : U16).val = t.d.τ.N by simp; omega] at ho1
  have hb := deref_nats h.terms.blocks
  have lb : t.d.τ.blocks.length ≤ 16 := by rw [h.fit.blocks_length]; split <;> omega
  refine list_loop _ (imageIn t.d.τ f) t.d.τ.blocks _ (by rw [← hb]; simp) _ ho1 (fun m it it' o hm en ho => ?_) fun it it' o en => by
    unfold nextOf at en; simp only [transcript.Transcript.put_images_loop.body, en, bind_tc_ok]; rfl
  unfold nextOf at en
  simp only [transcript.Transcript.put_images_loop.body, en, bind_tc_ok]
  refine spec_bind (nats_spec hb m hm) fun c hc => ?_
  have : ((t.d.τ.blocks.take m.val).flatMap (imageIn t.d.τ f)).length = 4416 * (t.d.τ.blocks.take m.val).length :=
    flat_len fun U hU => (imageIn_length h.fit hf (List.mem_of_mem_take hU)).2
  have := most 1 t.d.τ.N
  refine spec_bind (put_image_spec h hl hf c (hc ▸ List.getElem_mem hm) o (by
    rw [length_of ho]; simp only [List.length_append, List.length_take] at *; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, hc ▸ ho'⟩
/-- What a passed test leaves: the public data with their length, and valid keys in round 2. -/
def Passed (φ : Fns) (t : Board) (e : ℕ → Bytes) (v : alloc.vec.Vec U8) (z : Bytes) : Prop :=
  Same v z ∧ (z.length = if t.round = 4 then t.d.τ.publicLen else 0) ∧
    (t.round = 2 → ∀ j, 1 ≤ j → j ≤ t.d.τ.N → φ.rime.valid (fix 1568 (e j)))
theorem test_spec (C : Computes φ) (h : IsBoard φ x t) (h4 : t.round ≤ 4) {l : Slice transcript.Listed} (hl : IsListed l.val t.d.τ.N e s)
    (he : Fill t e) : transcript.Transcript.test x l ⦃ (Gave (Passed φ t e) · (t.test φ e s)) ⦄ := by
  unfold transcript.Transcript.test Board.test
  have hT := h.N; have hr := h.round.1; have := h.terms.N
  split
  · next c =>
    have c : t.round = 1 := by rw [← hr, c]; rfl
    step as ⟨i1, e1⟩
    refine spec_bind (false_empty_spec C h c hl he i1 (by omega)) fun w hw => spec_bind (require_spec hw) fun r hr => ?_
    simp only [Board.Passes, c]
    exact try_then hr (fun _ => residual_err _ _) fun _ _ _ _ => (spec_ok _).2 ⟨rfl, by simp [c], by simp [c]⟩
  · next c =>
    have c : t.round = 2 := by rw [← hr, c]; rfl
    refine spec_bind (test_second_spec C h c hl he) fun r hr => ?_
    simp only [Board.Passes, c]
    rw [← LawfulMonad.bind_assoc, ← LawfulMonad.bind_assoc, LawfulMonad.bind_assoc (need _ _)]
    exact try_then hr (fun _ => residual_err _ _) fun _ _ _ v => (spec_ok _).2 ⟨rfl, by simp [c], fun _ => v⟩
  · next c =>
    have c : t.round = 3 := by rw [← hr, c]; rfl
    simp only [Board.Passes, c, implies_true]
    rw [need_pos trivial, step_ok]
    exact (spec_ok _).2 ⟨rfl, by simp [c], by simp [c]⟩
  · next c1 c2 c3 =>
    have c : t.round = 4 := by
      have := h.round.2.1
      have := mt (fun e : x.round.val = 1 => UScalar.eq_of_val_eq (j := 1#u16) e) c1
      have := mt (fun e : x.round.val = 2 => UScalar.eq_of_val_eq (j := 2#u16) e) c2
      have := mt (fun e : x.round.val = 3 => UScalar.eq_of_val_eq (j := 3#u16) e) c3
      omega
    simp only [Board.Passes, c]
    rw [all_both]
    unfold transcript.Transcript.test_fourth
    have hf j h1 h2 := opened_length (φ := φ) h c.ge (j := j) ⟨h1, h2⟩ (e j)
    refine spec_bind (all_opened_spec C h c.ge hl) fun v hv => ?_
    have hv : owned v.deref.val = _ := (deref_val v).symm ▸ hv
    refine spec_bind (unopened_spec hT.2 hv hf) fun w hw => spec_bind (require_spec hw) fun r hr => ?_
    refine try_then hr (fun _ => residual_err _ _) fun _ _ _ _ => ?_
    refine spec_bind (too_wide_spec hT.2 hv hf) fun w hw => spec_bind (require_spec hw) fun r hr => ?_
    refine try_then hr (fun _ => residual_err _ _) fun _ _ _ _ => ?_
    refine spec_bind (publish_spec h c.ge hv hf) fun r hr => (spec_ok _).2 ⟨hr, ?_, by simp [c]⟩
    have l1 : t.rho.length = 32 := arr_length h.rho
    have l2 : t.sid.length = 64 := arr_length h.sid
    have : (t.d.τ.blocks.flatMap (imageIn t.d.τ fun j => t.opened φ j (e j))).length = 4416 * t.d.τ.blocks.length :=
      flat_len fun U hU => (imageIn_length h.fit hf hU).2
    rw [if_pos c, List.length_append, List.length_append, List.length_append, ids_length h c.ge, l1, l2, Terms.publicLen]
    exact (congrArg _ this).trans (by omega)
theorem opens_spec (C : Computes φ) (h : IsBoard φ x t) (h4 : 4 ≤ t.round) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.τ.N) {y : Slice U8}
    {b : Bytes} (hy : bytes y.val = b) : transcript.Transcript.opens x j y ⦃ r => (r = true ↔
      (t.opened φ j.val b).take 64 = zeros (64 * t.d.τ.deals j.val) ∧
      ∀ p < 1536 * (t.d.τ.dealt j.val).length, unpackQ ((t.opened φ j.val b).drop 64) p < q) ⦄ := by
  unfold transcript.Transcript.opens
  have lo := opened_length (φ := φ) h h4 hj b
  refine spec_bind (opened_spec C h h4 j hj hy) fun v hv => spec_bind (has_zeros_spec (deref_bytes hv) lo) fun c hc => ?_
  split
  · next n => exact spec_mono (has_images_spec (deref_bytes hv) lo) fun r hr => hr.trans (and_iff_right (hc.1 n)).symm
  · next n => exact (spec_ok _).2 (iff_of_false (by simp) fun a => n (hc.2 a.1))
theorem passes_spec (C : Computes φ) (h : IsBoard φ x t) (h4 : t.round ≤ 4) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.τ.N) {y : Slice U8}
    {b : Bytes} (hy : bytes y.val = b) (hb : b.length = t.listedLen j.val) : transcript.Transcript.passes x j y ⦃ r => (r = true ↔
      t.Passes φ j.val (b.take (t.d.τ.entryLen t.round j.val)) (b.drop (t.d.τ.entryLen t.round j.val))) ⦄ := by
  unfold transcript.Transcript.passes
  have hT := h.N; have hr := h.round.1; have := h.terms.N
  have len : (b.take (t.d.τ.entryLen t.round j.val)).length = t.d.τ.entryLen t.round j.val := by
    rw [List.length_take, hb, Board.listedLen]; omega
  refine spec_bind (listed_spec h hy hb) fun l hl => ?_
  generalize b.take (t.d.τ.entryLen t.round j.val) = u at len hl ⊢
  generalize b.drop (t.d.τ.entryLen t.round j.val) = g at hl ⊢
  split
  · next c =>
    have c : t.round = 1 := by rw [← hr, c]; rfl
    simp only [Board.Passes, c]
    step as ⟨i1, e1⟩
    exact empty_deals_spec C h j i1 hj.2 (by omega) (deref_bytes hl.1) (by rw [len, c])
  · next c =>
    have c : t.round = 2 := by rw [← hr, c]; rfl
    simp only [Board.Passes, c]
    exact is_signed_spec C h j hj l hl
  · next c =>
    have c : t.round = 3 := by rw [← hr, c]; rfl
    simp only [Board.Passes, c]
    exact (spec_ok _).2 (by simp)
  · next c1 c2 c3 =>
    have c : t.round = 4 := by
      have := h.round.2.1
      have := mt (fun e : x.round.val = 1 => UScalar.eq_of_val_eq (j := 1#u16) e) c1
      have := mt (fun e : x.round.val = 2 => UScalar.eq_of_val_eq (j := 2#u16) e) c2
      have := mt (fun e : x.round.val = 3 => UScalar.eq_of_val_eq (j := 3#u16) e) c3
      omega
    simp only [Board.Passes, c]
    exact opens_spec C h c.ge j hj (deref_bytes hl.1)
theorem entry_digests_spec (C : Computes φ) (hT : T ≤ 16) {l : Slice transcript.Listed} (hl : IsListed l.val T e s) :
    transcript.entry_digests l ⦃ r => bytes r.val = (List.range' 1 T).flatMap fun j => φ.HK "entry" [e j] ⦄ := by
  unfold transcript.entry_digests transcript.entry_digests_loop
  have n : l.len.val = T := by simpa using hl.1
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = (List.range' 1 k).flatMap fun j => φ.HK "entry" [e j]) _ _ _ _
    (by simp) rfl ?_ ?_
  · intro a it it' o ha en ho
    unfold nextOf at en
    simp only [transcript.entry_digests_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (listed_at hl a (by omega)) fun y hy => spec_bind (entry_digest_spec C (deref_bytes hy.1)) fun d hd => ?_
    have : ((List.range' 1 a.val).flatMap fun j => φ.HK "entry" [e j]).length = 64 * a.val := flat_length fun _ _ _ => HK_length ..
    refine spec_bind (extend_bytes ho (arr_bytes hd) (by rw [this, HK_length]; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho', List.range'_concat, List.flatMap_append]; simp [Nat.add_comm]
  · intro it it' o en ho
    unfold nextOf at en
    simp only [transcript.entry_digests_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ ho⟩
theorem toss_spec (C : Computes φ) {d : Description} (hd : IsDescription φ x.d d) {V E} (hV : viewsOf x = V) (hE : entriesOf x = E)
    (lV : 2 ≤ V.length) (lE : 2 ≤ E.length) (hf : E[1]! = (List.range' 1 d.τ.N).map f)
    (lf : ∀ j, 1 ≤ j → j ≤ d.τ.N → (f j).length = 1600) : transcript.Transcript.toss x ⦃ x' =>
      let both := φ.H d.τ.form "dkg/rho" [V[1]!, (List.range' 1 d.τ.N).flatMap fun j => (f j).drop 1568] 96
      bytes x'.rho.val = both.take 32 ∧ bytes x'.sid.val = both.drop 32 ∧ x' = { x with rho := x'.rho, sid := x'.sid } ⦄ := by
  unfold transcript.Transcript.toss transcript.Transcript.coins transcript.Transcript.coins_loop
  have hT := hd.terms.fit.N; have := hd.terms.N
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
  rw [show i1.val - (1#u16 : U16).val = d.τ.N by simp; omega, List.nil_append] at ho
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_of C hd.terms.form "dkg/rho") fun g h0 => spec_bind (views_spec hV 1#usize (by simp; omega)) fun a ha => ?_
  refine spec_bind (put C h0 (arr_bytes ha)) fun g h1 => spec_bind (put C h1 (deref_bytes ho)) fun g h2 => ?_
  refine spec_bind (public_spec C h2 _) fun both hb => ?_
  have hb : bytes both.val = φ.H d.τ.form "dkg/rho" [V[1]!, (List.range' 1 d.τ.N).flatMap fun j => (f j).drop 1568] 96 := hb
  rw [← hb]
  simp only [Array.to_slice_mut]
  step as ⟨s4, e4⟩
  step as ⟨s5, e5⟩
  step as ⟨s7, e7⟩
  step as ⟨s8, e8⟩
  refine ⟨?_, ?_⟩
  · rw [Array.from_slice_val _ _ (by simp [e5, e4]), e5, e4, ← bytes_take]; simp [List.slice]
  · rw [Array.from_slice_val _ _ (by simp [e8, e7]), e8, e7, ← bytes_drop]; simp
theorem listed_map {v : List transcript.Listed} (h : IsListed v T e s) : (v.map fun y => bytes y.entry.val) = (List.range' 1 T).map e := by
  refine List.ext_getElem (by simp [h.1]) fun a h1 _ => ?_
  simp [(h.2 a (by simpa using h1)).1, Nat.add_comm]
omit X in
theorem fill_of {L : List Bytes} (hb : ∀ j, 1 ≤ j → j ≤ t.d.τ.N → (L[j - 1]!).length = t.listedLen j) :
    Fill t fun j => (L[j - 1]!).take (t.d.τ.entryLen t.round j) := fun j h1 h2 => by
  rw [List.length_take, hb j h1 h2, Board.listedLen]; omega
theorem close_spec (C : Computes φ) (h : IsBoard φ x t) (h4 : t.round ≤ 4) (v : alloc.vec.Vec transcript.Listed) {L : List Bytes}
    (hl : IsListed v.val t.d.τ.N (fun j => (L[j - 1]!).take (t.d.τ.entryLen t.round j)) fun j => (L[j - 1]!).drop (t.d.τ.entryLen t.round j))
    (hb : ∀ j, 1 ≤ j → j ≤ t.d.τ.N → (L[j - 1]!).length = t.listedLen j) : transcript.Transcript.close x v
    ⦃ r x' => Gave (fun _ t' => IsBoard φ x' t' ∧ t'.d = t.d ∧ t'.round = t.round + 1) r (t.close φ L) ∧ ∀ e, r = .Err e → x' = x ⦄ := by
  unfold transcript.Transcript.close Board.close Terms.parties
  have := usize_big; have hT := h.N; have hr := h.round
  have fill := fill_of hb
  generalize he : (fun j => (L[j - 1]!).take (t.d.τ.entryLen t.round j)) = e at hl fill
  have hl' : IsListed v.deref.val _ _ _ := (deref_val v).symm ▸ hl
  refine spec_bind (test_spec C h h4 hl' fill) fun r hr => ?_
  dsimp only
  rcases hr.cases with ⟨p, z, rfl, ez, hz⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, fun _ _ => rfl⟩
  simp only [branch_ok, bind_tc_ok, lift, step_ok, step_pure]
  refine spec_bind (hk_lit C "view") fun g h0 => ?_
  refine spec_bind (view_spec' (x := { x with «public» := p }) h.views.1 (List.length_pos_iff.1 (by have := h.views.2; omega))) fun a ha => ?_
  refine spec_bind (put C h0 (arr_bytes ha)) fun g h1 => spec_bind (put_word C h1 _ h.round.1) fun g h2 => ?_
  refine spec_bind (entry_digests_spec C hT.2 hl') fun d hd => spec_bind (put C h2 (deref_bytes hd)) fun g h3 => ?_
  refine spec_bind (put C h3 empty_bytes) fun g h4 => spec_bind (public_spec C h4 _) fun nv hnv => ?_
  have lv : x.views.val.length = t.round := by rw [← h.views.2, ← h.views.1]; simp [viewsOf]
  have le : x.entries.val.length + 1 = t.round := by rw [← h.entries.2, ← h.entries.1]; simp [entriesOf]
  step as ⟨v1, e1⟩
  step as ⟨v2, e2⟩
  have hV : (v1.val.map fun a => bytes a.val) = t.views ++ [φ.HK "view" [t.view, Rust.le 2 t.round,
      ((List.range' 1 t.d.τ.N).map e).flatMap (φ.HK "entry" [·]), []]] := by
    rw [e1, List.map_append, List.flatMap_map]; exact congrArg₂ _ h.views.1 (congrArg (fun x => [x]) hnv)
  have hE : (v2.val.map fun l => l.val.map fun e => bytes e.entry.val) = t.entries ++ [(List.range' 1 t.d.τ.N).map e] := by
    rw [e2, List.map_append]; exact congrArg₂ _ h.entries.1 (congrArg (fun x => [x]) (listed_map hl))
  have last : (t.entries ++ [(List.range' 1 t.d.τ.N).map e])[t.round - 1]! = (List.range' 1 t.d.τ.N).map e := by
    rw [← h.entries.2]; simp
  have old k (hk : k + 1 < t.round) : (t.entries ++ [(List.range' 1 t.d.τ.N).map e])[k]! = t.entries[k]! := by
    have := h.entries.2
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show k < t.entries.length by omega)]
  have fin (y : transcript.Transcript) (both : Bytes) (a1 : bytes y.rho.val = both.take 32) (a2 : bytes y.sid.val = both.drop 32)
      (a3 : y = { x with views := v1, entries := v2, «public» := p, rho := y.rho, sid := y.sid }) (i : U16) (hi : i.val = t.round + 1) :
      IsBoard φ { y with round := i } ⟨t.d, t.round + 1, t.views ++ [φ.HK "view" [t.view, Rust.le 2 t.round,
        ((List.range' 1 t.d.τ.N).map e).flatMap (φ.HK "entry" [·]), []]], t.entries ++ [(List.range' 1 t.d.τ.N).map e],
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
    have v1' : (t.views ++ [φ.HK "view" [t.view, Rust.le 2 t.round, ((List.range' 1 t.d.τ.N).map e).flatMap (φ.HK "entry" [·]), []]])[1]! =
        t.view := by
      have := h.views.2
      rw [Board.view]; generalize φ.HK _ _ _ = u
      rcases hv : t.views with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [hv, c] at this ⊢
    refine spec_bind (toss_spec (x := { x with views := v1, entries := v2, «public» := p }) C h.d hV hE (by simp [h.views.2, c])
      (by have := h.entries.2; simp; omega) (by simpa only [c] using last)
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
end Refine.Ogive.Keygen
