import Refine.SeedEngine.Proof.Run.PartsCode
import Refine.SeedEngine.Proof.Honest.Local
import Refine.SeedEngine.Witness.Plans.Flat
/-! # A run: wires of parts are shared -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof

/-! ## The sharing -/
open HonestLocal HonestDraw in
theorem veil_shares {P : Plan} (V : Valid P.terms) {c sl U S d : ℕ} (hs : sl < P.terms.slots.val) (hU : U < 2 ^ P.terms.n.val)
    (hd : (members U).card ≤ d) {μ : ℕ → Vec} {v e : Vec} (he : e.Fills (deg P) 1 .Bit c) (hμ : Shares P .Bit c sl S d μ v) :
    Shares P .Bit c sl S d (fun j => if U.testBit j then μ j else
      .k (List.zipWith (fun u b => u + phi (pointE (deg P)) (slotE P.terms sl) U j * b) (μ j).ks e.ks)) (v.add e) := by
  have hm : Degree (deg P) := (degree_of V).1
  have L := Lanes.of hμ
  have le := bits (eq_k he ▸ he)
  have φ := phi_curve (pointE (deg P)) (slotE P.terms sl) S U d hd fun u hu => slotE_apart V hs (Finset.mem_range.1 (members_subset hU hu))
  have sum := hμ.1.add hm (.inl rfl) he
  have key : HonestLocal.Lanes P c sl S d (fun j => List.zipWith (fun u b => u + phi (pointE (deg P)) (slotE P.terms sl) U j * b) (μ j).ks e.ks) (v.add e).ks := by
    refine .make (bits (eq_k sum ▸ sum)) (fun j hj => ⟨by simp [(bits (L.2.1 j hj)).1, le.1], fun z hz => ?_⟩) fun i => ?_
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_zip hz
      obtain ⟨t, rfl⟩ := plane_one.1 (le.2 b hb)
      exact Lies.add ((bits (L.2.1 j hj)).2 a ha) ((lies_phi hm (lies_slot hm _) _ _).mul hm (.bit hm t))
    · refine ((L.2.2 i).1.add (φ.mul_right (e.ks.getD i 0))).congr (fun j hj => ?_) ?_
      · exact (getD_zip (fun u b => u + phi (pointE (deg P)) (slotE P.terms sl) U j * b) (by simp) ((bits (L.2.1 j hj)).1.trans le.1.symm) i).symm
      · rw [eq_k hμ.1, eq_k he, one_mul]
        exact (getD_zip (· + ·) (by simp) ((bits L.1).1.trans le.1.symm) i).symm
  rw [eq_k sum]
  refine HonestLocal.congr key fun j hj => ?_
  split <;> rename_i q
  swap
  · rfl
  refine Eq.trans (congrArg Vec.k ?_) (eq_k (hμ.2.1 j hj)).symm
  have l1 : (μ j).ks.length = c := (bits (L.2.1 j hj)).1
  beta_reduce
  rw [phi_mem _ _ (mem_members.2 ⟨(mem_members.1 hj).1, q⟩)]
  exact List.ext_getElem (by rw [List.length_zipWith, l1, le.1, Nat.min_self]) fun i _ _ => by simp
theorem partShares_holds : PartShares := fun _ _ _ h _ _ _ _ _ hd he hμ => veil_shares h.terms h.gate.2.2.2.2 h.part.1 hd he hμ

/-! ## A place in a part -/
open Witness in
def gate : Plan := { flat with
  nodes := v [⟨.Bit, u 1, u 0, s 0, false, u 0, false, .Drawn (u 0) (u 0)⟩, ⟨.Bit, u 1, u 1, s 0, false, u 0, false, .Shown⟩]
  steps := v [{ (default : Step) with kind := .Kept, ring := .Bit, count := u 1, mask := some (u 0), out := some (u 1), slot := u 0
                                      unseen := s 1, part := u 0 }]
  publics := v [] }
theorem gate_ok : InParts gate 0 1 := by
  refine ⟨by unfold Valid; decide +kernel, by decide +kernel, ⟨rfl, rfl, by decide +kernel, by rw [cap_eq]; decide +kernel, by decide +kernel⟩,
    by decide +kernel, ?_⟩
  rintro _ ⟨⟩ _ ⟨⟩
  exact ⟨⟨by decide +kernel, rfl, rfl⟩, by decide +kernel, rfl, rfl⟩
open Witness in
theorem gate_store : ∃ x : alloc.vec.Vec U64, Stands gate ⟨v [.Words x, .None], v [.None, .None], v [], v [.None], v []⟩
    ⟨fun i => if i = 0 then .k [0] else .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩ := by
  have b : deg gate ≤ 8 := (degree_of gate_ok.terms).1.bounds.2.1
  have big := @usize_big
  refine ⟨.from (List.replicate (deg gate * ((1 + 63) / 64)) 0#u64) (by simp; omega),
    ⟨rfl, fun i hi => ?_⟩, ⟨rfl, fun i hi => ?_⟩, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, ⟨rfl, fun i hi => ?_⟩, .nil, fun i _ k l => ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
    · exact ⟨rfl, Planes.zero _ _ 1⟩
    · trivial
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
    all_goals trivial
  · obtain rfl : i = 0 := by change i < 1 at hi; omega
    trivial
  · dsimp only
    split <;> nofun
open Witness in
theorem partsMet_holds : PartsMet := by
  intro W inside
  obtain ⟨e, -, he⟩ := spec_imp_exists (small_spec gate.terms gate_ok.terms)
  obtain ⟨x, hx⟩ := gate_store
  let z : Array U8 64#usize := .repeat 64#usize 0#u8
  refine ⟨⟨gate, if inside then u 0 else u 1, z, e, z, z, .Joined, u 0, _, none, v [], none, v [], v [], v [], v [], v [], v [], v [], v [], v [],
    w 0, none, none, none, ⟨.repeat 32#usize 0#u8⟩⟩, _, gate_ok, he, ?_, hx, ?_, ?_, rfl, u 0, rfl, nofun⟩
  · show (if inside then u 0 else u 1).val < gate.terms.n.val
    cases inside <;> decide +kernel
  · show (members (step gate 0).unseen.val).card = gate.terms.f.val
    decide +kernel
  · show (step gate 0).unseen.val.testBit (if inside then u 0 else u 1).val = inside
    cases inside <;> decide +kernel

theorem takesParts_holds : TakesParts :=
  ⟨partHashes_holds, takesPart_holds, closesParts_holds, readsAll_holds, partShares_holds, partsFit_holds, partsMet_holds⟩

end Refine.SeedEngine.Batch.Proof.Parts
