import Meta.Num
import Sylvanite.Proof.Impl.ProtoHash
import Sylvanite.Proof.Impl.ProtoCount
import Sylvanite.Proof.Impl.FpLanesPow
/-! Powers, folds and encodings of whole lists. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {n : ℕ}

theorem pow_fps (h : Ctx.WF cx C) (x : Slice _) (e : Slice U64) {f : Fin n → P.F} (hx : Fps P.p x.val f) :
    fp_lanes.pow_all cx.fc x e ⦃ r => Fps P.p r.val fun i => f i ^ wordsVal e.val ⦄ := by
  have hl := hx.len
  apply WP.spec_mono (pow_all_spec h.fc (by simp) x e (g := fun i => if c : i < n then f ⟨i, c⟩ else 0)
    fun i hi => by simpa only [dif_pos (hl ▸ hi : i < n)] using hx.rep ⟨i, hl ▸ hi⟩ hi)
  rintro r ⟨r1, r2⟩
  exact ⟨r1.trans hl, fun i hi => by simpa only [dif_pos i.2] using r2 i hi⟩

theorem chi_all_spec (h : Ctx.WF cx C) (x : Slice _) {f : Fin n → P.F} (hx : Fps P.p x.val f) :
    cx.chi_all x ⦃ r => Fps P.p r.val fun i => P.chi (f i) ⦄ := by
  unfold params_ctx.Ctx.chi_all
  simp only [lift, bind_tc_ok]
  apply WP.spec_mono (pow_fps h x _ hx)
  intro r hr
  rwa [Array.val_to_slice, h.g, h.num.g] at hr

theorem order_all_spec (h : Ctx.WF cx C) (x : Slice _) {f : Fin n → P.F} (hx : Fps P.p x.val f) :
    cx.order_all x ⦃ r => Fps P.p r.val fun i => f i ^ P.l ⦄ := by
  unfold params_ctx.Ctx.order_all
  simp only [lift, bind_tc_ok]
  apply WP.spec_mono (pow_fps h x _ hx)
  intro r hr
  rwa [Array.val_to_slice, h.num.l] at hr

theorem chi_pow_pred (hl : 2 ≤ P.l) (z : P.F) : P.chi z ^ (P.l - 1) = (P.chi z)⁻¹ := by
  by_cases c : P.chi z = 0
  · rw [c, zero_pow (by omega), inv_zero]
  · apply eq_inv_of_mul_eq_one_left
    have hp := P.hlg
    have g0 : P.g ≠ 0 := fun e => by
      rw [e, mul_zero] at hp; exact P.primep.out.one_lt.ne hp
    have z0 : z ≠ 0 := fun e => c (by rw [e, Params.chi, zero_pow g0])
    rw [← pow_succ, show P.l - 1 + 1 = P.l by omega, Params.chi, ← pow_mul, mul_comm,
      show P.l * P.g = P.p - 1 by omega, ZMod.pow_card_sub_one_eq_one z0]

theorem inv_image_all_spec (h : Ctx.WF cx C) (x : Slice _) {f : Fin n → P.F}
    (hx : Fps P.p x.val fun i => P.chi (f i)) :
    cx.inv_image_all x ⦃ r => Fps P.p r.val fun i => (P.chi (f i))⁻¹ ⦄ := by
  have hl := h.num.l
  unfold params_ctx.Ctx.inv_image_all
  unfold params_prf.PRF_L at hl ⊢
  step as ⟨i, hi⟩
  have ei : 1 ≤ i.val := by rw [hi]; decide +kernel
  step as ⟨j, hj⟩
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  apply WP.spec_mono (pow_fps h x _ hx)
  intro r hr
  have e1 : j.val = i.val - 1 := by omega
  have e : wordsVal a.val = P.l - 1 := by
    rw [← hl, ha, Array.set_val_eq, Array.make_val]
    simp only [wordsVal, show (0#usize).val = 0 from rfl, List.set_cons_zero, List.map, e1, hi]; decide +kernel
  have l2 : 2 ≤ P.l := by rw [← hl]; decide +kernel
  rw [Array.val_to_slice, e] at hr
  simpa only [chi_pow_pred l2] using hr

theorem ctx_folds_spec (h : Ctx.WF cx C) (z : Slice _) {f : P.Slot → P.F} (hz : Fps P.p z.val f) :
    cx.folds z ⦃ r => Fps P.p r.val (P.fold fun j => f (P.chk j)) ⦄ := by
  unfold params_ctx.Ctx.folds
  step with chunks_spec h as ⟨n, hn⟩
  unfold params_ctx.Ctx.folds_loop
  have hg := nGrp_le h
  apply WP.spec_mono (count_loop _ P.nGrp (fun i (r : alloc.vec.Vec _) =>
    FpsTo P.p (P.fold fun j => f (P.chk j)) i r.val) _ (FpsTo.nil _) ?_ ?_)
  · exact fun r hr => hr.full
  · intro s i hi hs
    have := hs.1
    dsimp only
    unfold params_ctx.Ctx.folds_loop.body
    rw [if_pos (by scalar_tac)]
    step with ctx_fold_spec h z i hz ⟨i, hi⟩ rfl as ⟨x, hx⟩
    step as ⟨o, ho⟩
    step as ⟨i1, hi1⟩
    exact ⟨_, _, rfl, hi1, ho ▸ hs.snoc hi hx⟩
  · intro s i hi
    dsimp only
    unfold params_ctx.Ctx.folds_loop.body
    rw [if_neg (by scalar_tac)]

theorem put_fps_spec (h : Ctx.WF cx C) (x : Slice _) (out : alloc.vec.Vec U8) {f : Fin n → P.F}
    (hx : Fps P.p x.val f) (hn : n ≤ 2048) (hl : out.length ≤ 2 ^ 20) :
    wire.put_fps cx x out ⦃ r => bytesV r.val = bytesV out.val ++ encFs f ⦄ := by
  unfold wire.put_fps wire.put_fps_loop
  have hx' := hx.len
  apply WP.spec_mono (count_loop _ n (fun i (r : alloc.vec.Vec U8) => bytesV r.val = bytesV out.val ++
    encTo f i) _ (by simp [encTo]) ?_ ?_)
  · exact fun r hr => by rw [hr, encTo_all]
  · intro s i hi hs
    have l := congrArg List.length hs
    rw [List.length_append, length_bytesV, length_bytesV, length_encTo _ hi.le] at l
    dsimp only
    unfold wire.put_fps_loop.body
    rw [if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    step with put_fp_spec h (hx.nth hi ha) s (by scalar_tac) as ⟨o, ho⟩
    step as ⟨i1, hi1⟩
    refine ⟨_, _, rfl, hi1, ?_⟩
    rw [ho, hs, encTo_succ _ hi, List.append_assoc]
  · intro s i hi
    dsimp only
    unfold wire.put_fps_loop.body
    rw [if_neg (by scalar_tac)]

/-- The first nMain entries are the main slots. -/
theorem Fps.mains {z s : List (fp.Fp num(limbs)#usize)} {f : P.Slot → P.F} (hz : Fps P.p z f)
    (hs : s = z.slice 0 P.nMain) : Fps P.p s fun i => f (P.main i) := by
  have hl := hz.len
  subst hs
  refine ⟨by simp [List.slice, hl], fun i hi => ?_⟩
  have := hz.rep (P.main i) (by rw [hl]; exact (P.main i).2)
  simpa [List.slice, Params.main] using this

end Sylvanite.Impl
