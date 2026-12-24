import Refine.MoulinUnaided.Statement.EngineMet
import Refine.MoulinUnaided.Proof.BoxesMet
import Refine.MoulinUnaided.Witness.Kem
import Refine.MoulinUnaided.Witness.Playable
/-! # The engine's premises can be met -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc
open _root_.MoulinUnaided.Layout (Kind)
open Refine.MoulinUnaided.Wire (Form Field Parties Seat)

/-- Bytes of 0 have each form. -/
theorem fits_zeros : ∀ fs : List Form, Wire.Fits fs (List.replicate (Wire.len fs) 0)
  | [] => by simp [Wire.Fits, Wire.cut]
  | f :: fs => by
    have read (n) : f.read (List.replicate n 0) = List.replicate f.count 0 := by
      simp [Form.read, Wire.unpack, Nat.ofDigits_replicate_zero]
    have one : Wire.Fits [f] (List.replicate f.len 0) := by
      refine ⟨by simp [Wire.len], .cons ?_ .nil⟩
      rw [List.take_of_length_le (by simp), Form.Holds, read]
      refine ⟨?_, fun x hx => by rw [List.eq_of_mem_replicate hx]; exact Nat.eq_zero_or_pos _⟩
      simp [Wire.pack, Form.len, Nat.ofDigits_replicate_zero]
    have e : Wire.len (f :: fs) = f.len + Wire.len fs := by simp [Wire.len]
    have e₁ : Wire.len [f] = f.len := by simp [Wire.len]
    refine (Wire.fits_append (a := [f])).2 ?_
    rw [e, e₁, List.take_replicate, List.drop_replicate, min_eq_left (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    exact ⟨one, fits_zeros fs⟩
/-- Each round of fields has a reply in form. -/
theorem reply [Ext] (w : Wire.Wide) {p ps fl} (hp : Wire.PartiesAre p ps) {v : alloc.vec.Vec wire.Field} (hv : Wire.FieldsAre v.val ps fl) :
    ∃ L l, Wire.Came L l ps.signers.length 0 fl := by
  let cs : List Bytes := fl.map fun f => List.replicate (Wire.len (f.common ps)) 0
  have lens : cs.map List.length = fl.map fun f => Wire.len (f.common ps) := by simp [cs, Function.comp_def]
  have short : cs.flatten.length ≤ Usize.max := by
    rw [List.length_flatten, lens]
    exact (Wire.fields_sum hv.few fun f m => (Wire.Field.Fine.forms w hp.fine (hv.fine f m) 0).2.2.1).trans (by rw [w]; norm_num)
  obtain ⟨c, hc⟩ : ∃ c : alloc.vec.Vec U8, bytes c.val = cs.flatten :=
    ⟨.from (unbytes cs.flatten) (by rw [unbytes, List.length_map]; exact short), by simp⟩
  obtain ⟨L, -, hL⟩ := spec_imp_exists (Wire.whole_spec w hp hv hc lens)
  refine ⟨L, _, hL, rfl, fun k f e => ⟨by simpa using e, ?_⟩⟩
  rw [zero_add, List.getD_eq_getElem?_getD, List.getElem?_map, e]
  exact fits_zeros _
theorem placed [Ext] {k : Kind} (hk : k.Valid) : ∃ pl, Met.Placed pl k ∧ Prog.PlacementIs k pl := by
  rcases k with _ | nb | _
  · exact spec_imp_exists Prog.placement_keygen
  · have := usize_big
    obtain ⟨n, hn⟩ : ∃ n : Usize, n.val = 4 * nb := ⟨.ofNatCore (4 * nb) (by have := hk.2; scalar_tac), by simp⟩
    obtain ⟨pl, e, h⟩ := spec_imp_exists (Prog.placement_batch hk.1 hk.2 hn)
    exact ⟨pl, ⟨hk.1, hk.2, n, hn, e⟩, h⟩
  · exact spec_imp_exists Prog.placement_reshare
theorem in_place_met [Ext] (w : Wire.Wide) (k : Kind) (hk : k.Valid) : ∃ pl, Met.Placed pl k ∧
    ∃ (G : Moulin.Engine.Setup) (P : Signer G) (D : Moulin.Engine.Scene G) (c : crs.Crs), P.s.layout = pl.layout ∧ D.T = 2 ∧ InPlace P D ∧
      (∃ c₀, Expanded Wire.calls c₀ ∧ c₀.expand_for P.s.seed P.s.parties.deref P.s.layout = .ok c) ∧ CrsIs P D c ∧ 0 < D.L.pairs.length ∧ ∀ e, ∃ L a l, Came P D e L a l := by
  have := usize_big
  obtain ⟨pl, hpl, hp⟩ := placed hk
  obtain ⟨two, htwo⟩ : ∃ v : alloc.vec.Vec U8, v.val = [1#u8, 2#u8] := ⟨.from [1#u8, 2#u8] (by simp; omega), by simp⟩
  let σ : Seat := ⟨[1, 2], 0, none⟩
  let s : engine.Setting := ⟨none, pl.layout, two, 0#usize⟩
  have at' : Met.At pl.layout σ s := ⟨rfl, by simp [σ, s, htwo, nats]⟩
  obtain ⟨G, D, j, S⟩ := Met.seats k σ (by simp [σ]) (by simp [σ]) (by simp [σ])
  have S' (x) : Met.Sits k (Met.scene D x) j σ := ⟨S.layout, S.signers, S.place⟩
  have A := Prog.answers hp.layout hp.laid
  have here := Met.in_place hk S hp.layout A w at' (strOf Wire.calls none)
  let B := Met.latticeBox hk S hp.layout A ⟨runs, fields_spec, decodes, pads, strings⟩ w
  obtain ⟨c₀, -, h₀⟩ := spec_imp_exists (strings _ rfl).1
  obtain ⟨c₁, e₁, h₁⟩ := spec_imp_exists ((strings _ rfl).2 c₀ h₀).2.1
  have none' : c₁.keys.val = [] := by
    rw [← Result.ok_injective e₁]; rfl
  obtain ⟨n, en, hn⟩ := spec_imp_exists here.laid.sizes.1
  obtain ⟨c, ec, hc, holds⟩ := spec_imp_exists (((strings _ rfl).2 c₁ h₁).2.2 none two.deref pl.layout n (by simp [htwo]) en
    (hn ▸ here.laid.caps.1.trans (by norm_num)) (by simp [none', htwo]; omega))
  have crs : c.holds none two.deref pl.layout ⦃ b => b = true → CrsIs _ _ c ⦄ := ((strings _ rfl).2 c hc).1 G _ _ here rfl
  rw [holds] at crs
  have crs' := (spec_ok true).1 crs rfl
  refine ⟨pl, hpl, G, Met.signer k D j s, Met.scene D (strOf Wire.calls none), c, at'.1, (S' _).length.symm, here, ⟨c₁, h₁, ec⟩, crs', ?_, fun e => ?_⟩
  · have : 0 < 16384 * k.pairs.length := B.places.1
    rw [(S' _).count]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, Wire.stepOf t = e := by
      cases e; exacts [⟨.Upload, rfl⟩, ⟨.JointKey, rfl⟩, ⟨.Multiply, rfl⟩, ⟨.Commit, rfl⟩, ⟨.Respond, rfl⟩]
    have hp' : Wire.PartiesAre ⟨.KeyGen, two, 0#usize⟩ ⟨false, [1, 2], 0⟩ :=
      ⟨by simp [Wire.partiesOf, htwo, nats], by simp [Parties.Fine]⟩
    obtain ⟨v, -, hv⟩ := spec_imp_exists (B.fields t 2#usize _ rfl rfl hp'.fine)
    obtain ⟨L, l, h⟩ := reply w hp' hv
    exact ⟨L, 0#usize, l, Met.came S h⟩
theorem met : Met := fun w => by
  obtain ⟨X, K, e, enc, -⟩ := Witness.kem_met (Witness.expanding 0).toMoulinMPC
  refine ⟨X, K, enc, fun rho => ⟨0, ?_⟩, in_place_met w⟩
  have := Witness.expands rho 0
  unfold Expands at this ⊢
  rwa [e]
end Refine.MoulinUnaided.Engine
