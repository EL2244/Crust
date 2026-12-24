import Refine.SeedEngineFirm.Proof.Dispute.Rings.Shared
import Refine.SeedEngineFirm.Proof.Dispute.Rings.Planes
import Refine.SeedEngineFirm.Proof.Slots.Rings
/-! # The laws in K -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Two

theorem algebraK {P : Plan} (h : Valid P.terms) : Algebra (deadK (deg P)) P :=
  have hm : Degree (deg P) := (degree_of h).1
  { shape := ⟨le_rfl, (by decide : 1 ≤ 8), le_rfl, (by decide : 1 ≤ 3), top_le hm, rfl, (by decide : 0 < 4), trivial, .inl rfl⟩
    coords := coordsK hm
    zero := ⟨⟨rfl, fun c hc => List.eq_of_mem_replicate hc ▸ Nat.two_pow_pos _, digits_zero (zeta (deg P))⟩, digits_zero (zeta (deg P)), digits_one (zeta (deg P)),
      digits_zero gen⟩
    classes := fun r hr c => by
      rcases hr with (rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨n, h1, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ <;> try cases c
      · exact ⟨False.elim, fun _ => rfl⟩
      · exact ⟨fun _ => rfl, fun k => absurd trivial k⟩
    weight := fun _ _ _ => rfl
    picks := ⟨fun _ => rfl, fun _ => rfl, (if_pos rfl : slotE P.terms 0 = 0)⟩
    units := fun j hj l hl ne => by
      have := (degree_of h).2; have := h.2.2.2.2.1
      refine unit_K.2 (sub_ne_zero.2 fun e => ?_)
      have := inE_inj hm (show j + 1 < 2 ^ degreeOf P.terms by omega) (show l + 1 < 2 ^ degreeOf P.terms by omega) e
      omega
    numbers := fun k => absurd k narrowK
    narrow := by rintro _ rfl; exact ⟨id, rfl⟩
    sizes := ⟨rfl, rfl, (if_neg narrowK).symm, fun l l' e => ofK_congr l l' fun c _ => e c⟩
    bits := fun k => absurd k narrowK }
theorem smallsK (W : Words64) {P : Plan} (h : Valid P.terms) {b} (hb : IsBase (deadK (deg P)) P b) : Smalls (deadK (deg P)) P b :=
  have hm : Degree (deg P) := (degree_of h).1
  have lt : P.terms.n.val + P.terms.slots.val - 1 < 2 ^ deg P := (degree_of h).2
  Core.smalls W (algebraK h) hb
  { toSizes := (algebraK h).sized rfl fun k => absurd k narrowK
    sub := fun _ _ _ _ k k' => subK hm hb.1 (nearK.1 k) (nearK.1 k')
    mul := fun _ _ _ _ k k' => mulK hm hb.1 hb.2 (nearK.1 k) (nearK.1 k')
    inverse := fun _ _ k => inverseK hm hb.1 hb.2 (nearK.1 k)
    holder := fun j hj => holderK hm hb.1 j (by have := h.2.2.2.2.1; omega)
    slot := fun s hs => by
      unfold field.Base.slot
      rw [show b.«class» = .Bits from hb.1]
      exact spec_bind (slot_spec _ s h hs) fun x hx => by simp only [lift, bind_tc_ok]; exact pt_byte hx
    power := fun k hk => powerK hm hb.1 k (by rwa [if_pos (.inl rfl)] at hk)
    lane := by rintro _ _ count i _ _ rfl hp hv t _; exact laneK hm hb.1 count i hp hv t
    factor := fun _ _ _ k => k
    wideFactor := fun _ _ k => absurd k narrowK }

theorem lawsK (W : Words64) {P : Plan} (h : Valid P.terms) : Laws (deadK (deg P)) P k.K.Insts.Seed_engineFirmDisputeFieldWhole :=
  have hm : Degree (deg P) := (degree_of h).1
  { toLaws := (Slots.weighsK W P).toLaws
    toAlgebra := algebraK h
    known := .k
    rings := ⟨by simp [k.K.Insts.Seed_engineFirmDisputeFieldWhole.RING]; rfl, by simp [k.K.Insts.Seed_engineFirmDisputeFieldWhole.SMALL]; rfl⟩
    base := base_of
    smalls := fun h _ => smallsK W h
    small := fun b a y hb hk => by
      show k.K.Insts.Seed_engineFirmDisputeFieldWhole.small b a ⦃ _ ⦄
      unfold k.K.Insts.Seed_engineFirmDisputeFieldWhole.small
      simp only [Gr.aget a 0#usize (by simp), lift, bind_tc_ok]
      obtain ⟨k1, -, k2⟩ := ptK.1 (looseK.1 hk)
      have := top_le hm
      have e : (UScalar.cast .U8 a.val[0]!).val = wd a 0 := by
        rw [UScalar.cast_val_eq, ← Gr.nats_at]; exact Nat.mod_eq_of_lt (by show wd a 0 < 2 ^ 8; omega)
      exact spec_mono (embedK_spec _ _ hb.2 ⟨e ▸ k1, e ▸ k2⟩) fun _ k => ⟨trivial, k⟩
    same := fun a b _ _ => eqK_spec a b
    is_zero := fun a _ => spec_bind defaultK_spec fun z e => spec_mono (eqK_spec a z) fun _ k => by rwa [e, elK_zero] at k
    power := fun i hi => spec_mono (powerW i hi) fun _ k => ⟨trivial, k⟩
    along := fun _ _ _ => (spec_ok _).2 ⟨trivial, elK_zero⟩
    coin := fun st t i z j g e => spec_mono (drawK_spec st g) fun r k => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
      obtain ⟨r, st'⟩ := r
      exact ⟨⟨trivial, k.1.trans (by simpa using e1)⟩, by rw [← e2]; exact k.2⟩
    put := fun a out _ ho => by
      have e : (deadK (deg P)).put True (elK a) = kBytes (elK a) := (if_pos trivial).trans (List.append_nil _)
      exact spec_mono (encodeK_spec a out (by have := umax W; omega)) fun r k =>
        ⟨k.trans (congrArg _ e.symm), (congrArg _ e).trans ((le_length ..).trans (if_pos trivial).symm)⟩
    take := fun x hx => by
      have hx : x.val.length = 32 := hx.trans (if_pos trivial)
      refine spec_bind (decodeK_spec x hx.ge) fun r k => (spec_ok _).2 ?_
      have e : (deadK (deg P)).take True (bytes x.val) = some (kOf ((bytes x.val).take 32)) := by
        rw [Dead.take, if_pos trivial]
        show (decode .K 1 _).map (fun v => v.ks.getD 0 0) = _
        simp [decode, hx, Vec.ks]
      rw [e]; exact .some ⟨trivial, k⟩
    lanes := by
      rintro b _ _ count first _ _ f hb rfl hp hv t h0 hc hf -
      exact spec_mono (lanesK W hb.2 first f hp hv t h0 hc hf) fun _ k => ⟨trivial, k⟩
    group := by
      rintro b _ _ count a z _ _ hb rfl hp hv t hc ha hz hg
      exact spec_mono (groupK W hb.2 a z hp hv t hc ha hz hg) fun _ k => ⟨trivial, k⟩
    groupWide := fun _ _ _ _ _ _ _ k => absurd k narrowK }

end Refine.SeedEngineFirm.Dispute
