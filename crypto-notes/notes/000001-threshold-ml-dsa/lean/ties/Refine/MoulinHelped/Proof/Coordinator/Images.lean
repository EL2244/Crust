import Refine.MoulinHelped.Proof.Coordinator.At
open Common Refine.Helped.Packed MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The public parts of the nonces and their images -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {t : MoulinHelped.Task G} {h : ByteBlame.RoundLog G} {s : Preparer} {r : Broadcast G} {key : KeyInfo}

theorem AuditIs.lives {a : rounding.Audit} (ha : AuditIs a t r) : Packed.LayoutIs.Lives t r a.live.val ∧ ∀ k < t.attempts, candidateOf t r k < t.candidates := by
  have n : ((List.range t.candidates).filter (· ∉ r.audited)).length = t.attempts := by
    have e : ((List.range t.candidates).filter (· ∉ r.audited)).toFinset = range t.candidates \ r.audited := by ext; simp
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), e, card_sdiff_of_subset ha.card.2, ha.card.1, card_range, Task.candidates]; omega
  refine ⟨⟨ha.live, by rw [← nats_length, ha.live, n]⟩, fun k hk => ?_⟩
  rw [candidateOf, List.getD_eq_getElem _ _ (n ▸ hk)]
  exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem _)).1
theorem live_spec (so : Sound t) (ha : AuditIs s.follower.early.audit t r) {dy : ℕ → Fq} (hd : HoldsQ s.rounded.val (2816 * t.candidates) (ofQ dy))
    {k : Usize} (hk : k.val < t.attempts) : coordinator.Preparing.live (either X) s k ⦃ x => HoldsQ x.val 2816 (ofQ (after (2816 * candidateOf t r k.val) dy)) ⦄ := by
  obtain ⟨⟨l1, l2⟩, l3⟩ := AuditIs.lives ha
  have := so.attempts_le; have := so.audits_le; have hw := so.max
  have c := l3 _ hk
  have cl : t.candidates ≤ 64 := by unfold Task.candidates; omega
  rw [Sign.holdsQ_tab] at hd
  have ld := hd.1
  simp only [coordinator.Preparing.live, prepare.Prepare.impl.early, bind_tc_ok, show dist.COORDINATES = 2816#usize by unfold dist.COORDINATES; rfl]
  step as ⟨a, ea⟩
  have ea : a.val = candidateOf t r k.val := by rw [candidateOf, ← l1, ea, nats_getD _ (by omega)]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨x, ex, lx⟩
  refine Sign.holdsQ_tab.2 ⟨by rw [show x.val.length = i3.val - i1.val from lx]; omega, fun i hi => ?_⟩
  simp only [ex, List.slice, List.getElem_take, List.getElem_drop]
  rw [hd.2, e1, ea]; rfl
/-- The part of attempt τ's nonce that the coordinator alone reads: none in a plain batch. -/
def extraOf (t : MoulinHelped.Task G) (h : ByteBlame.RoundLog G) (τ : ℕ) : Vals :=
  if t.slots = 0 then 0 else ofQ fun g => (flat (rounded t (Packed.openedNonce t (typed t h) τ) 0) g : ℤ)
theorem plus_spec {d : packed.desk.Desk} (hk : if t.slots = 0 then d.layout = none ∧ d.nonces.val = [] else CoordinatorIs d t (typed t h))
    (h6 : t.slots ≠ 0 → 6 ≤ h.length) (i : Usize) (hi : i.val < t.attempts) (x : Slice U32) {n : ℕ} {z : Vals} (hx : HoldsQ x.val n z) (hn : n ≤ 2816) :
    packed.desk.Desk.plus_nonce d i x ⦃ r => HoldsQ r.val n (z + extraOf t h i.val) ⦄ := by
  unfold extraOf
  split
  · rename_i k0
    rw [if_pos k0] at hk
    unfold packed.desk.Desk.plus_nonce packed.desk.Desk.plus_nonce_loop
    refine spec_bind (to_vec' _ (fun _ => rfl) x) fun out eo => ?_
    step as ⟨b, eb⟩
    rw [show b = true by simp [eb, hk.2], if_pos rfl, bind_tc_ok]
    refine index_loop _ (fun _ o => o = out) _ 0#usize 0#usize _ le_rfl rfl (fun _ _ _ _ c => absurd c (by simp)) ?_
    rintro it it' _ e rfl
    simp only [packed.desk.Desk.plus_nonce_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [add_zero, eo]; exact hx⟩
  · rename_i k0
    rw [if_neg k0] at hk
    exact Packed.plus_nonce_spec hk (by simpa [typed] using h6 k0) i hi x hx hn
theorem both_flat {α : Type} [Zero α] (v : Both α) : both (flat v) = v := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [both, flat, nth]
theorem imageOf_add (A : Mat) (x : ℕ → Fq) (y : Pair) : imageOf A (fun k => x k + ((flat y k : ℤ) : Fq)) = imageOf A x + Common.image A y := by
  have e1 : (both fun k => x k + ((flat y k : ℤ) : Fq)).1 = (both x).1 + modq y.1 := funext fun k => by simp [both, flat, nth, modq]
  have e2 : (both fun k => x k + ((flat y k : ℤ) : Fq)).2 = (both x).2 + modq y.2 := funext fun k => by simp [both, flat, nth, modq]
  have add (u v : Vec 5 Fq) : A.app (u + v) = A.app u + A.app v := funext fun c => by
    simp only [Mat.app, ringMul, Pi.add_apply, mul_add, sum_add_distrib]
  rw [imageOf, e1, e2, add, imageOf, Common.image]; abel
/-- The word of images. -/
def imagesOf (t : MoulinHelped.Task G) (h : ByteBlame.RoundLog G) (r : Broadcast G) (A : Mat) : Vals := ofQ fun k =>
  nth (imageOf A fun g => after (2816 * candidateOf t r (k / 1536)) ((typed t h).roundingSum t) g + (extraOf t h (k / 1536) g).2) (k % 1536)
theorem images_spec (so : Sound t) (ha : AuditIs s.follower.early.audit t r) (hd : HoldsQ s.rounded.val (2816 * t.candidates) (ofQ ((typed t h).roundingSum t)))
    (hk : if t.slots = 0 then s.desk.layout = none ∧ s.desk.nonces.val = [] else CoordinatorIs s.desk t (typed t h)) (h6 : t.slots ≠ 0 → 6 ≤ h.length)
    (hn : s.task.attempts.val = t.attempts) {A} (hA : Moulin.PublicKeyIs s.on.key key.rho A key.t) :
    coordinator.Preparing.images (either X) s ⦃ v => bytes v.val = MoulinHelped.pack [(true, 1536 * t.attempts)] (imagesOf t h r A) ⦄ := by
  have := so.attempts_le; have hw := so.max
  unfold coordinator.Preparing.images coordinator.Preparing.images_loop
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U32) => Sign.Tab v.val (1536 * k) fun i => (imagesOf t h r A i).2)
    (fun v => Sign.Tab v.val (1536 * t.attempts) fun i => (imagesOf t h r A i).2) 0#usize s.task.attempts _ (by simp) ⟨rfl, nofun⟩ ?_ ?_) fun v hv => ?_
  · intro k it it' v hk' ek hv
    simp only [coordinator.Preparing.images_loop.body, ek, bind_tc_ok]
    refine spec_bind (live_spec (s := s) so ha hd (hn ▸ hk')) fun x hx => ?_
    refine spec_bind (plus_spec hk h6 k (hn ▸ hk') x hx le_rfl) fun y hy => ?_
    refine spec_bind (Sign.image_spec hA (x := y.deref) (by rw [_root_.Rust.deref_val]; exact Sign.holdsQ_tab.1 hy)) fun (w : alloc.vec.Vec U32) hw' => ?_
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    have l1 := hv.1
    have l2 : w.val.length = 1536 := hw'.1
    refine spec_bind (extend_spec' _ (fun _ => rfl) v w.deref (by rw [_root_.Rust.deref_val]; omega)) fun v1 e1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e1, _root_.Rust.deref_val]
    refine ⟨by rw [List.length_append]; omega, fun i hi => ?_⟩
    rw [List.getElem_append]
    split
    · exact hv.2 _ _
    · rw [hw'.2]
      simp only [List.length_append] at hi
      simp only [imagesOf, ofQ, l1, show i / 1536 = k.val by omega, show i % 1536 = i - 1536 * k.val by omega]
      congr 3
  · intro it it' v ek hv
    simp only [coordinator.Preparing.images_loop.body, ek, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hv⟩
  · exact Side.write_spec side_q (s := v.deref) (by rw [_root_.Rust.deref_val]; exact holdsIn_q.2 (Sign.holdsQ_tab.2 hv)) (by omega)
theorem imagesOf_eq (A : Mat) (hr : t.slots ≠ 0 → (typed t h).rounds[2]?.elim {} (·.2.broadcast) = r) : imagesOf t h r A =
    if t.slots ≠ 0 then (typed t h).word t A else ofQ fun k => nth (imageOf A (after (2816 * candidateOf t r (k / 1536)) ((typed t h).roundingSum t))) (k % 1536) := by
  unfold imagesOf extraOf
  by_cases k0 : t.slots = 0
  · simp only [k0, if_true, ne_eq, not_true, if_false, Pi.zero_apply, Prod.snd_zero, add_zero]
  · simp only [k0, if_false, ne_eq, not_false_eq_true, if_true, RoundLog.word, hr k0, ← imageOf_add]; rfl
end Refine.Helped.Coordinator
