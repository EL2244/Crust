import Refine.Stateless.Proof.LateItems
/-! # Step 9: the test of a refusal, and the signature of a release -/
noncomputable section
namespace Refine.Stateless.Late
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open _root_.Nunatak (dither)
open Refine.Nunatak (IsTag RustTag below_iff nats_iff ints_iff sigBytes bitsAt)
open nunatak_stateless Refine.Stateless.Setting

theorem t3_fails_spec (v : Slice U32) {x : Fin 256 → Fq} (hv : Below q v.val x) :
    party.t3_fails v ⦃ b => b = true ↔ ∃ k, ¬ InResponseWindow (x k) ⦄ := by
  obtain ⟨lv, hv⟩ := below_iff.1 hv
  obtain ⟨lo, e1, h1⟩ := spec_imp_exists Sign.t3_low
  obtain ⟨hi, e2, h2⟩ := spec_imp_exists Sign.t3_end
  let P (n : ℕ) : Prop := ∃ k : Fin 256, k.val < n ∧ ¬ InResponseWindow (x k)
  unfold party.t3_fails
  refine spec_bind (Pₘ := fun b => b = if P 256 then 1#u32 else 0#u32) ?_ ?_
  · unfold party.t3_fails_loop
    refine index_loop _ (fun n b => b = if P n then 1#u32 else 0#u32) _ _ _ _ (by simp) (if_neg (by simp [P])).symm ?_ ?_
    · intro n it1 it2 b hn e hb
      have hn : n.val < 256 := by simpa [lv] using hn
      obtain ⟨w, ew, hw⟩ := spec_imp_exists (Nunatak.slice_read v n (by omega))
      have hw : w.val = (x ⟨_, hn⟩).val := by rw [hw]; exact hv ⟨_, hn⟩
      have out : (decide (w < lo) || decide (w ≥ hi)) = true ↔ ¬ InResponseWindow (x ⟨_, hn⟩) := by
        rw [InResponseWindow, ← hw, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, show q - 1632 = 8378785 from rfl]
        scalar_tac
      have next : P (n.val + 1) ↔ P n.val ∨ ¬ InResponseWindow (x ⟨_, hn⟩) := ⟨fun ⟨k, c, d⟩ =>
        (Nat.lt_succ_iff_lt_or_eq.1 c).imp (⟨k, ·, d⟩) fun c => by rwa [show (⟨_, hn⟩ : Fin 256) = k from Fin.ext c.symm],
        fun c => c.elim (fun ⟨k, c, d⟩ => ⟨k, by omega, d⟩) (⟨_, Nat.lt_succ_self _, ·⟩)⟩
      simp only [party.t3_fails_loop.body, vec_wipe, e, ew, e1, e2, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hb]
      simp only [next, ← out]
      generalize (decide (w < lo) || decide (w ≥ hi)) = c
      by_cases d : P n.val <;> cases c <;> simp only [d, if_true, if_false, true_or, or_true, or_self, Bool.false_eq_true] <;> rfl
    · intro it1 it2 b e hb
      simp only [party.t3_fails_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lv] using hb⟩
  intro b hb
  have : P 256 ↔ ∃ k, ¬ InResponseWindow (x k) := exists_congr fun k => and_iff_right k.isLt
  simp only [ct.open]
  refine (spec_ok _).2 ?_
  rw [← this, hb]
  by_cases d : P 256
  · rw [if_pos d]; exact iff_of_true rfl d
  · rw [if_neg d]; exact iff_of_false (by decide) d
theorem masks_fit_spec (m : Slice U32) {f : Vec 5 ℕ} (hm : nats m.val = .ofFn f) :
    party.masks_fit m ⦃ b => b = true ↔ ¬ ∃ k, 252 ≤ f k ⦄ := by
  obtain ⟨lm, hm⟩ := nats_iff.1 hm
  have nl := nonce_len
  have mv : params.MASK_VALUES.val = 252 := by unfold params.MASK_VALUES; rfl
  unfold party.masks_fit party.masks_fit_loop
  refine spec_mono (all_loop _ (fun j => (m.val[j]!).val < 252) _ _ _ (by simp) ?_ ?_) fun b hb => ?_
  · intro c it1 it2 b _ hc e
    simp only [party.masks_fit_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Nunatak.slice_read m c (by omega)) fun w ew => ?_
    subst ew
    split
    · exact (spec_ok _).2 ⟨_, rfl, iff_of_false (by simp) fun d => by have := d.2; scalar_tac⟩
    · exact (spec_ok _).2 ⟨_, rfl, (and_iff_left (by scalar_tac)).symm⟩
  · intro it1 it2 b e
    simp only [party.masks_fit_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · rw [hb, nl, not_exists]
    exact ⟨fun c k => by rw [← hm]; exact not_le.2 (c.2 k (Nat.zero_le _) k.isLt),
      fun c => ⟨rfl, fun j _ hj => hm ⟨j, hj⟩ ▸ not_le.1 (c ⟨j, hj⟩)⟩⟩

/-- The first n places hold the dithers D and the masks M of the four pieces. -/
def Rows (D : Party → Vec 5 (ZMod 8)) (M : Party → Vec 5 ℤ) (n : ℕ) (d : List U32) (m : List I32) : Prop :=
  d.length = 5120 ∧ m.length = 5120 ∧ ∀ (j : Party) (c : Fin (5 * 256)), 1280 * j.val + c.val < n →
    (d[1280 * j.val + c.val]!).val = (D j c).val ∧ (m[1280 * j.val + c.val]!).val = M j c
variable {D : Party → Vec 5 (ZMod 8)} {M : Party → Vec 5 ℤ}
theorem Rows.set {d m} {j : Party} {c : Fin (5 * 256)} (h : Rows D M (1280 * j.val + c.val) d m) {a : U32} {b : I32}
    (ha : a.val = (D j c).val) (hb : b.val = M j c) :
    Rows D M (1280 * j.val + (c.val + 1)) (d.set (1280 * j.val + c.val) a) (m.set (1280 * j.val + c.val) b) := by
  have := j.isLt
  have := c.isLt
  refine ⟨by simp [h.1], by simp [h.2.1], fun j' c' l => ?_⟩
  have := c'.isLt
  rw [Nunatak.set_at _ _ _ _ (by rw [h.1]; omega), Nunatak.set_at _ _ _ _ (by rw [h.2.1]; omega)]
  split
  · obtain rfl : j' = j := Fin.ext (by omega)
    obtain rfl : c' = c := Fin.ext (by omega)
    exact ⟨ha, hb⟩
  · exact h.2.2 j' c' (by omega)
theorem rows_flat {α β : Type} [Inhabited α] {l : List α} {f : α → β} {F : Party → Fin (5 * 256) → β} (h : l.length = 5120)
    (e : ∀ (j : Party) (c : Fin (5 * 256)), f l[1280 * j.val + c.val]! = F j c) :
    l.map f = (List.finRange 4).flatMap fun j => .ofFn (F j) := by
  have b := Sign.blocks_get (n := 5 * 256) (fun j => List.ofFn (F j)) (List.finRange 4) fun _ => List.length_ofFn
  have l4 : (List.finRange 4).length = 4 := List.length_finRange
  refine List.ext_getElem? fun i => ?_
  by_cases c : i < 5120
  · have := b.2 (i / 1280) (by omega) (i % 1280) (by omega)
    rw [show 5 * 256 * (i / 1280) + i % 1280 = i by omega] at this
    rw [this, List.getElem?_ofFn, dif_pos (by omega), ← e, List.getElem?_map, List.getElem?_eq_getElem (by omega), bang,
      Option.map_some, List.getElem_finRange]
    simp only [Fin.val_cast, Nat.div_add_mod]
  · rw [List.getElem?_eq_none (by rw [List.length_map]; omega), List.getElem?_eq_none (by rw [b.1]; omega)]
theorem put_held_spec (j : Usize) (p : Party) (hj : j.val = p.val) (u : Slice U8) (w : Slice I32) (d : Slice U32) (m : Slice I32)
    (hu : Below 8 u.val (D p)) (hw : IntsAre w.val (M p)) (h : Rows D M (1280 * p.val) d.val m.val) :
    party.put_held j u w d m ⦃ d' m' => Rows D M (1280 * (p.val + 1)) d'.val m'.val ⦄ := by
  obtain ⟨lu, hu⟩ := below_iff.1 hu
  obtain ⟨lw, hw⟩ := ints_iff.1 hw
  have nl := nonce_len
  have := p.isLt
  have := usize_big
  unfold party.put_held party.put_held_loop
  refine index_loop _ (fun c (z : Slice U32 × Slice I32) => Rows D M (1280 * p.val + c) z.1.val z.2.val) _ _ _ _ (by simp) h ?_ ?_
  · rintro c it1 it2 ⟨d, m⟩ hc e h
    have l1 := h.1
    have l2 := h.2.1
    dsimp only at l1 l2
    simp only [party.put_held_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Nunatak.slice_read u c (by omega)) fun a ea => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (lift_eq _) ?_
    rintro _ rfl
    step as ⟨d', ed⟩
    refine spec_bind (Nunatak.slice_read w c (by omega)) fun b eb => ?_
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨m', em⟩
    refine ⟨_, rfl, ?_⟩
    have := h.set (c := ⟨c.val, by omega⟩) (a := UScalar.cast .U32 a) (b := b) (by rw [← hu, ← ea]; scalar_tac) (by rw [← hw, eb])
    rwa [ed, em, Slice.set_val_eq, Slice.set_val_eq, show i2.val = 1280 * p.val + c.val by scalar_tac,
      show i4.val = 1280 * p.val + c.val by scalar_tac]
  · rintro it1 it2 ⟨d, m⟩ e h
    simp only [party.put_held_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [nl] at h⟩
theorem put_released_spec (j : Usize) (p : Party) (hj : j.val = p.val) (u w : Slice U32) (d : Slice U32) (m : Slice I32)
    {f : Vec 5 ℕ} (hu : Below 8 u.val (D p)) (hw : nats w.val = .ofFn f) (hf : ∀ c, f c < 252 ∧ M p c = (f c : ℤ) - 126)
    (h : Rows D M (1280 * p.val) d.val m.val) :
    party.put_released j u w d m ⦃ d' m' => Rows D M (1280 * (p.val + 1)) d'.val m'.val ⦄ := by
  obtain ⟨lu, hu⟩ := below_iff.1 hu
  obtain ⟨lw, hw⟩ := nats_iff.1 hw
  have nl := nonce_len
  have := p.isLt
  have := usize_big
  have := mask_low
  unfold party.put_released party.put_released_loop
  refine index_loop _ (fun c (z : Slice U32 × Slice I32) => Rows D M (1280 * p.val + c) z.1.val z.2.val) _ _ _ _ (by simp) h ?_ ?_
  · rintro c it1 it2 ⟨d, m⟩ hc e h
    have l1 := h.1
    have l2 := h.2.1
    dsimp only at l1 l2
    obtain ⟨f1, f2⟩ := hf ⟨c.val, by omega⟩
    simp only [party.put_released_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Nunatak.slice_read w c (by omega)) fun b eb => ?_
    have eb : b.val = f ⟨c.val, by omega⟩ := by rw [eb, ← hw]
    refine spec_bind (lift_eq _) ?_
    rintro _ rfl
    have cast : (UScalar.hcast .I32 b).val = b.val := by
      rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp [IScalarTy.numBits]; omega)
    refine spec_bind (Sign.add_i32 _ _ (by omega) (by omega)) fun b' eb' => ?_
    refine spec_bind (Nunatak.slice_read u c (by omega)) fun a ea => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨d', ed⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨m', em⟩
    refine ⟨_, rfl, ?_⟩
    have := h.set (c := ⟨c.val, by omega⟩) (a := a) (b := b') (by rw [← hu, ← ea]) (by omega)
    rwa [ed, em, Slice.set_val_eq, Slice.set_val_eq, show i2.val = 1280 * p.val + c.val by scalar_tac,
      show i4.val = 1280 * p.val + c.val by scalar_tac]
  · rintro it1 it2 ⟨d, m⟩ e h
    simp only [party.put_released_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [nl] at h⟩

variable [nunatak_stateless.Ext] {s : Listing} {L : Setting} {k : keys.Keys} {r r' : party.Run} {i : Usize} {it : Item}
theorem four_pieces_spec (K : Keyed s L k) (F : Fixed s L r) (hi : L.items[i.val]? = some it) (u m : Slice U32)
    {x : Vec 5 (ZMod 8)} {f : Vec 5 ℕ} (hu : Below 8 u.val x) (hm : nats m.val = .ofFn f) (hf : ∀ c, f c < 252) :
    party.Run.four_pieces r k i u m ⦃ d w => Rows (update (fun j => dither (L.X it.1 j)) L.me x)
      (update (fun j => maskOf (L.P it j)) L.me fun c => (f c : ℤ) - 126) 5120 d.val w.val ⦄ := by
  obtain ⟨y, ey, hy⟩ := forall₂_at F.attempts hi
  obtain ⟨n, en, -, -, hn⟩ := F.held (nonce_at hi)
  rw [← hy.2.2.1] at en
  obtain ⟨-, -, -, me, mu⟩ := F.begun.2.1.session
  have nl := nonce_len
  have pv := Sign.parties_val
  have := usize_big
  unfold party.Run.four_pieces
  simp only [get_eq ey, bind_tc_ok]
  step as ⟨a, ea⟩
  refine spec_bind (Nunatak.zeros core.clone.CloneU32 (fun _ => rfl) _ _) fun d ed => ?_
  step as ⟨b, eb⟩
  step as ⟨w, ew⟩
  unfold party.Run.four_pieces_loop
  refine index_loop _ (fun j (z : alloc.vec.Vec U32 × alloc.vec.Vec I32) => Rows (update (fun j => dither (L.X it.1 j)) L.me x)
    (update (fun j => maskOf (L.P it j)) L.me fun c => (f c : ℤ) - 126) (1280 * j) z.1.val z.2.val) _ _ _ _ (by simp)
    ⟨by rw [ed, List.length_replicate]; scalar_tac, by scalar_tac, fun _ _ c => absurd c (by simp)⟩ ?_ ?_
  · rintro j it1 it2 ⟨d, w⟩ hj e h
    have hj : j.val < 4 := by omega
    simp only [party.Run.four_pieces_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · have c : (⟨j.val, hj⟩ : Party) = L.me := Fin.ext (by rw [← me, ← ‹j = r.me›])
      refine spec_bind (deref_mut_spec d) ?_
      rintro ⟨d1, fd⟩ ⟨e1, hd⟩
      refine spec_bind (deref_mut_spec w) ?_
      rintro ⟨w1, fw⟩ ⟨e2, hw⟩
      rw [← show d1.val = (d, w).1.val from e1, ← show w1.val = (d, w).2.val from e2] at h
      refine spec_bind (put_released_spec j ⟨_, hj⟩ rfl u m d1 w1 (by rw [c, update_self]; exact hu) hm
        (fun c' => ⟨hf c', by rw [c, update_self]⟩) h) ?_
      rintro ⟨d2, w2⟩ h
      exact (spec_ok _).2 ⟨_, rfl, by rw [hd, hw]; exact h⟩
    · have c : (⟨j.val, hj⟩ : Party) ≠ L.me := fun c => ‹¬ j = r.me› (by have := congrArg Fin.val c; scalar_tac)
      simp only [array_eq' k.seeds j hj, array_eq' n.dither j hj, get_eq en, bind_tc_ok]
      refine spec_bind (K.masks _ r.mu _ _ it c mu hy.1 hy.2.1) fun p hp => ?_
      refine spec_bind (deref_mut_spec d) ?_
      rintro ⟨d1, fd⟩ ⟨e1, hd⟩
      refine spec_bind (deref_mut_spec w) ?_
      rintro ⟨w1, fw⟩ ⟨e2, hw⟩
      rw [← show d1.val = (d, w).1.val from e1, ← show w1.val = (d, w).2.val from e2] at h
      refine spec_bind (put_held_spec j ⟨_, hj⟩ rfl _ _ d1 w1 (by rw [update_of_ne c, Rust.deref_val]; exact (hn _ c).1)
        (by rw [update_of_ne c, Rust.deref_val]; exact hp.1) h) ?_
      rintro ⟨d2, w2⟩ h
      exact (spec_ok _).2 ⟨_, rfl, by rw [hd, hw]; exact h⟩
  · rintro it1 it2 ⟨d, w⟩ e h
    simp only [party.Run.four_pieces_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [pv] at h⟩

/-- The call gave the signature σ if the tests give no abort, and else their abort. -/
def Assembled (T : Option Abort) (σ : Bytes) : core.result.Result (alloc.vec.Vec U8) Abort → Prop
  | .Ok y => T = none ∧ bytes y.val = σ
  | .Err e => T = some e
omit [nunatak_stateless.Ext] in
theorem assembled {y : Option (alloc.vec.Vec U8)} {A B : Prop} [Decidable A] [Decidable B] {σ : Bytes}
    (h : y.map (bytes ·.val) = if B then some σ else none) (e : A ↔ B) :
    core.option.Option.ok_or y Abort.Verify ⦃ z => Assembled (if A then none else some .Verify) σ z ⦄ := by
  rcases y with _ | y <;> split at h <;> simp only [core.option.Option.ok_or] <;> refine (spec_ok _).2 ?_
  · cases h
  · exact if_neg (mt e.1 ‹_›)
  · exact ⟨if_pos (e.2 ‹_›), Option.some.inj h⟩
  · cases h
omit [nunatak_stateless.Ext] in
theorem accepts_at (L : Setting) (i : Item) (ζ : Vec 5 ℤ) (h : Vec 6 Bool) (hb : ∀ i, (ζ i).natAbs < 2 ^ 21) :
    (size ζ < 524288 - 196 ∧ (∀ k, useHint (h k) ((L.a.2.app (modq ζ) - scale (L.c i) (scaleUp (high L.t))) k) = L.w1 i k) ∧
      (Finset.univ.filter fun k => h k).card ≤ 55) ↔
    (∀ k, useHint (h k) ((L.a.2.app (modq ζ) - scale (L.c i) (scaleUp (high L.t))) k) = L.w1 i k) ∧
      Nunatak.Accepts L.a L.t L.msg ⟨Nunatak.ctOf Nunatak.H L.mu (L.w1 i), modq ζ, h⟩ := by
  unfold Setting.c Setting.mu
  exact Sign.tests_accepts L.a L.t L.msg ζ (L.w1 i) h hb
theorem sign_end (K : Keyed s L k) {y : party.Attempt} (hy : IsAttempt L y it) (z : alloc.vec.Vec I32) {ζ : Vec 5 ℤ}
    (hz : IntsAre z.val ζ) (sm : ∀ i, (ζ i).natAbs < 2 ^ 21) {D : Prop} (hD : D) {σ : Sig}
    (eq : σ = ⟨Nunatak.ctOf Nunatak.H L.mu (L.w1 it), modq ζ,
      fun k => highBits (L.a.2.app (modq ζ) - scale (L.c it) (scaleUp (high L.t))) k ≠ L.w1 it k⟩) :
    (sign.signature k.public y.c_tilde.deref y.c z.deref y.w1.deref >>= fun o => core.option.Option.ok_or o Abort.Verify) ⦃ u =>
      Assembled (if D ∧ (∀ k, useHint (σ.h k) ((L.a.2.app σ.z - scale (L.c it) (scaleUp (high L.t))) k) = L.w1 it k) ∧
        Nunatak.Accepts L.a L.t L.msg σ then none else some .Verify) (sigBytes σ) u ⦄ := by
  have ct := hy.2.2.2.2.1
  refine spec_bind (Sign.signature_spec _ _ _ y.c_tilde.deref _ _ z.deref _ y.w1.deref _ K.key (by
      rw [Rust.deref_val, ← bytes_length, ct, Nunatak.ctOf, Common.take, List.length_take, List.length_ofFn]
      exact Nat.min_eq_left (by decide)) hy.2.2.2.2.2.1
    (by rw [Rust.deref_val]; exact hz) sm (by rw [Rust.deref_val]; exact hy.2.2.2.1)) fun u hu => ?_
  rw [Rust.deref_val, ct] at hu
  have acc := accepts_at L it ζ σ.h sm
  subst eq
  dsimp only at hu acc ⊢
  generalize L.a.2.app (modq ζ) - scale (L.c it) (scaleUp (high L.t)) = w at hu acc ⊢
  convert assembled hu ((and_iff_right hD).trans (by convert acc.symm))
theorem assemble_spec (K : Keyed s L k) (F : Fixed s L r) (hi : L.items[i.val]? = some it) (v u m : Slice U32) {cl : Claim}
    {x : Vec 5 (ZMod 8)} {f : Vec 5 ℕ} (hv : Below q v.val cl.val.resp) (hu : Below 8 u.val x) (hm : nats m.val = .ofFn f) :
    party.Run.assemble r k i v u m ⦃ y => Assembled (L.tests ⟨it, cl, .final x f⟩) (sigBytes (L.sigAt it cl x f)) y ⦄ := by
  obtain ⟨y, ey, hy⟩ := forall₂_at F.attempts hi
  obtain ⟨n, en, -, hg, -⟩ := F.held (nonce_at hi)
  rw [← hy.2.2.1] at en
  have claims : Entry.claims ⟨it, cl, .final x f⟩ L.t (L.c it) (L.w1 it) (L.seen it cl) =
    if ∃ k, ¬ InResponseWindow ((L.seen it cl).resp k) then some .Claim else if ∃ k, 252 ≤ f k then some .Malformed else none := rfl
  unfold party.Run.assemble Setting.tests
  simp only [vec_wipe, array_wipe, bind_ok_id]
  rw [claims]
  refine spec_bind (nonce_side_spec K F hi) ?_
  rintro ⟨own, -⟩ ⟨h1, -⟩
  refine spec_bind (party_plus_spec _ _ hv (by simpa using h1)) fun ψ hψ => ?_
  rw [seen_resp] at hψ
  refine spec_bind (Sign.high_test_spec _ _ (by simpa using hψ)) fun d hd => ?_
  rcases d with _ | p
  swap
  · obtain ⟨w, ew, -⟩ := first_some hd.symm
    rw [if_pos (show ∃ k, ¬ InResponseWindow _ from not_forall.1 fun c => by rw [Sign.firstResp_none.2 c] at ew; cases ew)]
    exact (spec_ok _).2 rfl
  rw [if_neg (not_exists_not.2 (Sign.firstResp_none.1 (Option.map_eq_none_iff.1 hd.symm)))]
  show (party.masks_fit m >>= _) ⦃ _ ⦄
  refine spec_bind (masks_fit_spec m hm) fun b hb => ?_
  cases b
  · rw [if_pos (show ∃ k, 252 ≤ f k from not_not.1 (mt hb.2 nofun))]
    exact (spec_ok _).2 rfl
  rw [if_neg (hb.1 rfl), if_pos rfl, Option.none_or]
  have hf (c) : f c < 252 := not_le.1 fun d => hb.1 rfl ⟨c, d⟩
  refine spec_bind (four_pieces_spec K F hi u m hu hm hf) ?_
  rintro ⟨ds, ms⟩ ⟨l1, l2, h⟩
  have small (j c) : (update (fun j => maskOf (L.P it j)) L.me (fun c => (f c : ℤ) - 126) j c).natAbs ≤ 126 := by
    by_cases e : j = L.me
    · have := hf c; rw [e, update_self]; omega
    · have := ((L.P it j).1 c).isLt; rw [update_of_ne e, maskOf]; omega
  simp only [Std.uncurry_apply_pair, get_eq ey, get_eq en, bind_tc_ok]
  refine spec_bind (Sign.response_spec' _ _ _ _ _ _ _ _ (by simpa using hψ) (by simpa using hg)
    (by rw [Rust.deref_val]; exact rows_flat l1 fun j c => (h j c (by have := j.isLt; have := c.isLt; omega)).1)
    (by rw [Rust.deref_val]; exact rows_flat l2 fun j c => (h j c (by have := j.isLt; have := c.isLt; omega)).2) small) ?_
  rintro (_ | z) hz
  · simp only [core.option.Option.ok_or, halt, back, bind_tc_ok]
    exact (spec_ok _).2 (if_neg fun c => hz c.1)
  simp only [show core.option.Option.ok_or (some z) Abort.Verify = ok (.Ok z) from rfl, go, bind_tc_ok]
  step
  have eq := Sign.sigAt_eq L it cl x f
  dsimp only at eq hz
  have fin := sign_end K hy z hz.2 (Sign.response_small _ _ _ _ small) hz.1 eq
  generalize L.sigAt it cl x f = σ at fin ⊢
  convert fin

end Refine.Stateless.Late
