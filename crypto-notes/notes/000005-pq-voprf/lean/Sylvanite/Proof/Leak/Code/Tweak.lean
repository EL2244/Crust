import Meta.Num
import Sylvanite.Proof.Leak.Code.Defs
import Sylvanite.Proof.Impl.ProtoBlind
/-! phash.rs and the points of Blind: the verdicts of TagLift and the tests `x = 0`. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Params Hash Words Classical
open Leak (Dec.loop_spec Same upTo)
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem upTo_map {α β : Type} (g : α → β) (f : β → Words) (bad : β → Prop) (l : List α) :
    upTo f bad (l.map g) = upTo (fun a => f (g a)) (fun a => bad (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, upTo, ih]

theorem upTo_finRange (n : ℕ) (f : ℕ → Words) (bad : ℕ → Prop) :
    upTo (fun a : Fin n => f a) (fun a => bad a) (List.finRange n) = upTo f bad (List.range' 0 (n - 0)) := by
  rw [← upTo_map Fin.val, List.map_coe_finRange_eq_range, List.range_eq_range', Nat.sub_zero]

theorem upTo_step (f : ℕ → Words) (bad : ℕ → Prop) {c n : ℕ} (h : c < n) :
    upTo f bad (List.range' c (n - c)) =
      f c ++ if bad c then [] else upTo f bad (List.range' (c + 1) (n - (c + 1))) := by
  rw [show n - c = n - (c + 1) + 1 by omega, List.range'_succ, upTo]

theorem tag_try_same (kid info c) : Same (fun o => [[o.isSome.toNat]]) (phash.tag_try cx kid info c)
    (Leak.Of.sylvanite_core.phash.tag_try.dec cx kid info c) := by
  unfold phash.tag_try Leak.Of.sylvanite_core.phash.tag_try.dec
  refine .bind fun _ => .bind fun _ => .bind fun _ => .bind fun i => .bind fun j => ?_
  intro o e
  simp only [sylvanite_ct.public_bool, bind_tc_ok] at e
  split at e
  · rename_i c
    obtain ⟨_, -, e⟩ := Leak.bind_eq_ok e
    obtain ⟨_, -, e⟩ := Leak.bind_eq_ok e
    rw [← Result.ok_injective e, c]; rfl
  · rename_i c
    rw [← Result.ok_injective e, Bool.eq_false_iff.2 c]; rfl

/-- Whether candidate `c` has a short lift. -/
def Lifts (C : Consts P) (kid : Digest) (tag : List Byte) (c : ℕ) : Prop :=
  Neg.nsq (P.short (tagOf C kid tag c)) ≤ P.Fh2

theorem tag_try_dec (h : Ctx.WF cx C) (kid) (info : Slice U8) (c : U32) :
    Leak.Of.sylvanite_core.phash.tag_try.dec cx kid info c ⦃ d =>
      d = bit (Lifts C (digestV kid) (bytesV info.val) c.val) ⦄ := by
  apply WP.spec_mono ((tag_try_same kid info c).spec (tag_try_spec h kid info c))
  rintro _ ⟨o, ho, rfl⟩
  split_ifs at ho with c1
  · obtain ⟨_, rfl, -⟩ := ho; simp [bit, Lifts, c1]
  · subst ho; simp [bit, Lifts, c1]

theorem tag_lift_dec (h : Ctx.WF cx C) (kid) (info : Slice U8) :
    Leak.Of.sylvanite_core.phash.tag_lift.dec cx kid info ⦃ d =>
      d = upTo (fun c => bit (Lifts C (digestV kid) (bytesV info.val) c))
        (Lifts C (digestV kid) (bytesV info.val)) (List.range' 0 (64 - 0)) ⦄ := by
  unfold Leak.Of.sylvanite_core.phash.tag_lift.dec Leak.Of.sylvanite_core.phash.tag_lift_loop.dec
  set p := Lifts C (digestV kid) (bytesV info.val)
  apply Dec.loop_spec (fun (x : Option phash.Tweak × U32) => 64 - x.2.val) (fun x => x.2.val ≤ 64)
    (fun x => upTo (fun c => bit (p c)) p (List.range' x.2.val (64 - x.2.val)))
  · rintro ⟨r, c⟩ h1
    dsimp only at h1 ⊢
    unfold Leak.Of.sylvanite_core.phash.tag_lift_loop.body.dec phash.tag_lift_loop.body params.MAX_TAG_TRIES
    split
    · have hc : c.val < 64 := by scalar_tac
      apply WP.spec_mono (tag_try_dec h kid info c)
      rintro _ rfl
      step with tag_try_spec h as ⟨t, ht⟩
      rw [upTo_step _ _ hc]
      split_ifs at ht with c1
      · obtain ⟨tw, rfl, -⟩ := ht
        simp only [WP.spec_ok]
        exact ⟨by simp, by simp; omega, by rw [if_pos (show p c.val from c1)]; rfl⟩
      · subst ht
        step as ⟨c2, hc2⟩
        exact ⟨by omega, by omega, by rw [if_neg (show ¬ p c.val from c1), hc2]⟩
    · have hc : c.val = 64 := by scalar_tac
      simp only [WP.spec_ok, hc]; rfl
  · simp

theorem tweak_dec (E : Env) (kid) (info : Slice U8) :
    Leak.Of.sylvanite_core.phash.tweak.dec E.cx kid info ⦃ d =>
      ((¬ ∃ tag : E.S.H.Tag, bytesV info.val = tag.1.1) → d = []) ∧
      ∀ tag : E.S.H.Tag, bytesV info.val = tag.1.1 →
        d = Leak.tagShown (C := E.C) (E.H (.inl (.inl (.ht (digestV kid) tag)))) ⦄ := by
  have h := E.wf
  have ht := h.num.tau
  have he := h.num.small.2.2.2.2.1
  unfold Leak.Of.sylvanite_core.phash.tweak.dec params.MAX_INPUT_LEN
  dsimp only
  split
  · have e0 : E.P.e = 0 := by scalar_tac
    refine (WP.spec_ok _).2 ⟨fun _ => rfl, fun tag _ => ?_⟩
    unfold Leak.tagShown
    rw [List.eq_nil_of_length_eq_zero ((List.length_finRange ..).trans e0)]; rfl
  · have e1 : E.P.e = 1 := by scalar_tac
    split
    · refine (WP.spec_ok _).2 ⟨fun _ => rfl, fun tag e => ?_⟩
      have := tag.1.2
      rw [← e, length_bytesV] at this
      exfalso; scalar_tac
    · have hl : (bytesV info.val).length < 65535 := by rw [length_bytesV]; scalar_tac
      apply WP.spec_mono (tag_lift_dec h kid info)
      rintro _ rfl
      refine ⟨fun n => (n ⟨⟨⟨_, hl⟩, fun c => by omega⟩, rfl⟩).elim, fun tag e => ?_⟩
      erw [E.eqs.ht (digestV kid) tag]
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 ((List.length_finRange (n := E.P.e)).trans e1)
      unfold Leak.tagShown
      rw [hb, List.flatMap_singleton, ← upTo_finRange, e]; rfl

theorem point_dec (h : Ctx.WF cx C) (kid) (info input : Slice U8) :
    Leak.Of.sylvanite_core.phash.point.dec cx kid info input ⦃ d => d = if input.length < 65535 then
      bit (pointOf C (digestV kid) (bytesV info.val) (bytesV input.val) = 0) else [] ⦄ := by
  unfold Leak.Of.sylvanite_core.phash.point.dec params.MAX_INPUT_LEN
  dsimp only
  split
  · rw [WP.spec_ok, if_neg (by scalar_tac)]
  · have hl : input.length < 65535 := by scalar_tac
    step with hstart_spec h as ⟨t, ht⟩
    step with Transcript.field_spec _ _ _ _ ht as ⟨t1, h1⟩
    step with wide_spec h _ h1 as ⟨x, hx⟩
    have hx' : Fp.Rep P.p x (pointOf C (digestV kid) (bytesV info.val) (bytesV input.val)) := by
      simpa [pointOf, tags.H1] using hx
    step with fp_is_zero_spec h.fc hx' as ⟨z, hz⟩
    rw [if_pos hl, hz, bit]; congr

theorem inverse_points_dec (h : Ctx.WF cx C) (kid) (info : Slice U8) (inputs : Slice (alloc.vec.Vec U8))
    (hs : ∀ v ∈ inputs.val, v.val.length < 65535) {n} {x : Fin n → P.F} (hn : inputs.val.length = n)
    (hx : ∀ (i : Fin n) (hi : i.val < inputs.val.length),
      x i = pointOf C (digestV kid) (bytesV info.val) (bytesV inputs.val[i.val].val)) :
    Leak.Of.sylvanite_core.client.inverse_points.dec cx kid info inputs ⦃ d => d = Leak.points x ⦄ := by
  subst hn
  let p : ℕ → Prop := fun i => pointOf C (digestV kid) (bytesV info.val) (bytesV inputs.val[i]!.val) = 0
  have e : Leak.points x = upTo (fun c => bit (p c)) p (List.range' 0 (inputs.val.length - 0)) := by
    have : x = fun i => pointOf C (digestV kid) (bytesV info.val) (bytesV inputs.val[i.val]!.val) :=
      funext fun i => by rw [hx i i.2, getElem!_pos inputs.val i.val i.2]
    rw [← upTo_finRange, this]; rfl
  rw [e]
  unfold Leak.Of.sylvanite_core.client.inverse_points.dec Leak.Of.sylvanite_core.client.inverse_points_loop.dec
  apply Dec.loop_spec (fun (y : alloc.vec.Vec (fp.Fp num(limbs)#usize) × Bool × Usize) => inputs.val.length - y.2.2.val)
    (fun y => y.2.2.val ≤ inputs.val.length ∧ y.1.val.length ≤ y.2.2.val)
    (fun y => upTo (fun c => bit (p c)) p (List.range' y.2.2.val (inputs.val.length - y.2.2.val)))
  · rintro ⟨o, b, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold Leak.Of.sylvanite_core.client.inverse_points_loop.body.dec client.inverse_points_loop.body
    dsimp only
    split
    · have hi : i.val < inputs.val.length := by scalar_tac
      have hv : inputs.index_usize i = .ok inputs.val[i.val] := by
        obtain ⟨v, e, hv⟩ := WP.spec_imp_exists (Slice.index_usize_spec inputs i hi)
        rw [e, hv]
      have hl := hs _ (List.getElem_mem hi)
      have hp : p i.val ↔ pointOf C (digestV kid) (bytesV info.val) (bytesV inputs.val[i.val].val) = 0 := by
        simp only [p, getElem!_pos inputs.val i.val hi]
      simp only [hv, bind_tc_ok]
      apply WP.spec_mono (point_dec h kid info _)
      rintro _ rfl
      step with hpoint_spec h as ⟨r, hr⟩
      simp only [Slice.length, deref_val, hl, true_and, if_true] at hr ⊢
      rw [upTo_step _ _ hi, ← hp]
      split_ifs at hr with c
      · obtain ⟨a, rfl, ha⟩ := hr
        dsimp only
        step with fp_inv_spec h.fc ha as ⟨f, hf⟩
        have := inputs.property
        step as ⟨o1, ho1⟩
        step as ⟨i2, hi2⟩
        exact ⟨by omega, by simp [ho1]; omega, by omega, by rw [if_neg (mt hp.1 c), hi2]⟩
      · obtain ⟨e, rfl⟩ := hr
        simp only [WP.spec_ok]
        refine ⟨by simp, by simp; omega, by simp; omega, ?_⟩
        rw [if_pos (hp.2 (not_not.1 c))]; simp [upTo]
    · have hi : i.val = inputs.val.length := by scalar_tac
      simp only [WP.spec_ok, hi, Nat.sub_self]; rfl
  · simp

end Sylvanite.LeakCode
