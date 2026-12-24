import Refine.GyreHelpedBatch.Witness.Sound
import Refine.GyreHelpedBatch.Main.Sound
import Refine.GyreHelpedBatch.Main.Hash
/-! # Two translated helpers pass a batch -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)
namespace Witness.Pair

theorem small : ∀ b ∈ msgs, b.length < 2 ^ 32 := by
  simp only [msgs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, zero32, delivery, opened, lanes, routed,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.length_append, le_length, wire_length, List.length_replicate,
    List.length_nil]
  omega

/-- **The premises of `Joined` can be met with a pass**, under any public value, for two translated helpers and no group. -/
theorem joined_met (hw : Wide) {P : Setting} {p} (hp : IsPublic p P) (bad : List (Input 1) → Finset (Ext Fq)) (hb : ∀ V, #(bad V) ≤ 2 ^ 25) :
    ∃ (X : Streams) (O : Oracles) (geo : pack.Geometry) (s : Fin 2 → Given) (x : Fin 2 → _), Draws X O ∧ IsGeometry geo pair ∧
      let w a := Given.part (g := pair) P 0 a (s a)
      let l a := (s a).msgs.map fun b => bytes b.val
      Authentic (g := pair) O ∅ w l ∧ ¬ Clash (g := pair) O ∅ w l ∧ ∀ a, Given.Fits (g := pair) 0 a (s a) p ∧
        (((w a).after O (l a)).held O (w a) 0).1 = 0 ∧ (((w a).after O (l a)).held O (w a) 1).1 = 0 ∧ (s a).drive geo p = ok (x a) ∧
        (x a).step = .Passed ∧ ∀ V r, V ++ [.coin r] <+: ((w a).after O (l a)).view → r ∉ bad V := by
  obtain ⟨γ, ρ, δ, node, h⟩ := coins_met (P.a.2, P.kid) bad hb
  obtain ⟨X, hX, -⟩ := (streamed hw).2 (oracles γ ρ δ) 0 ⟨fun _ => fail .panic, fun _ _ => fail .panic, fun _ _ => fail .panic⟩
  obtain ⟨r, -, hr⟩ := WP.spec_imp_exists ((packs hw).1 2#usize 0#usize 1#usize)
  obtain ⟨geo, hg⟩ : ∃ geo, IsGeometry geo pair := by
    cases r with
    | none => exact absurd pair_valid hr
    | some geo => exact ⟨geo, hr⟩
  have max : 2 ^ 32 ≤ Usize.max := by rw [hw.max]; omega
  let slice (b : {b // b ∈ msgs}) : Slice U8 := .from (unbytes b.1) (by have := small _ b.2; rw [unbytes_length]; omega)
  have sv (b) : (slice b).val = unbytes b.1 := by simp [slice]
  let z : Array U8 32#usize := arr _ 0
  have hz : bytes z.val = zero32 := (bytes_arr _ _).trans (List.ofFn_const 32 0)
  let view : shows.View := ⟨.from [1#u32] (by simp; omega)⟩
  let s (a : Fin 2) : Given := ⟨view, .from [] (by simp), if a = 0 then 0#usize else 1#usize, .from [z, z] (by simp; omega), z, z,
    msgs.attach.map slice⟩
  have hl (a) : ((s a).msgs.map fun b => bytes b.val) = msgs := by
    show (msgs.attach.map slice).map _ = _
    rw [List.map_map]
    exact (List.map_congr_left fun b _ => (congrArg bytes (sv b)).trans (bytes_unbytes b.1)).trans (List.attach_map_subtype_val msgs)
  have hw' (a) : Given.part (g := pair) P 0 a (s a) = part (P.a.2, P.kid) a := by
    have e : sizes 1 0 = ⟨0, 0, 0⟩ := by simp only [sizes, Nat.zero_mul]
    have k : (fun b : Fin 2 => bytes ((s a).keys.val[b.val]!).val) = fun _ => zero32 := _root_.funext (Fin.forall_fin_two.2 ⟨hz, hz⟩)
    show (⟨a, fun b : Fin 2 => bytes ((s a).keys.val[b.val]!).val, P.kid, bytes z.val, bytes z.val, sizes 1 0, _⟩ : Part pair Res) = _
    rw [e, hz, k]
    rfl
  have fits (a) : Given.Fits (g := pair) 0 a (s a) p := by
    have hv : IsView 1 view (helperPt a) := by simp [IsView, GyreHelped.Holds, view, laneBasis, nats]; rfl
    obtain ⟨y, hy, -⟩ := WP.spec_imp_exists (prepares hw P p hp 1 _ view le_rfl (by omega) hv)
    refine ⟨by fin_cases a <;> rfl, rfl, hv, ⟨y, hy, rfl⟩, fun b hb => ?_⟩
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    exact ((congrArg List.length (sv c)).trans (unbytes_length _)).trans_lt (small _ c.2)
  choose x hx ht using fun a => WP.spec_imp_exists (drive_tells follows prepares hw hX hg hp (by omega) (fits a))
  refine ⟨X, _, geo, s, x, hX, hg, ?_⟩
  simp only [hw', hl] at ht ⊢
  exact ⟨authentic node, no_clash node, fun a => ⟨fits a, held_zero _ _, held_zero _ _, hx a,
    ((WP.spec_ok _).1 (ht a).step).1.2 (h a).1, (h a).2⟩⟩
end Witness.Pair
end Refine.GyreHelpedBatch
