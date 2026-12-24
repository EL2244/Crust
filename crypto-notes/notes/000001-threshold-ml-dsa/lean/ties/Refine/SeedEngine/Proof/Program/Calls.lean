import Refine.SeedEngine.Statement.Program
import Refine.SeedEngine.Proof.Program.More
import Refine.SeedEngine.Proof.Program.Shape
import Refine.SeedEngine.Proof.Program.Shape.Under
/-! # All calls of the builder -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof

theorem calls_can : CallsUnder Can := by
  refine fun W => ⟨new_eq' W, fun c => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => concat_eq W, ?_, fun _ _ _ => keep_eq W,
    fun _ _ _ => open_eq W, ?_, ?_, ?_, fun _ => claim_eq W, ?_, ?_, fun _ _ _ => numbers_eq W, ?_, ?_, ?_, ?_,
    ⟨fun b _ => checkRing_eq c b, ?_, ?_, ?_, ?_, fun _ _ _ _ => keepUnder_eq W⟩, fun w hw => ⟨ready_at c w hw, count_at c w hw⟩, readyPublic_at c⟩⟩
  · rintro s ⟨n, -, o, -⟩; exact turnTo_eq o
  · rintro w ⟨n, -, o, -⟩; exact output_eq o.1
  · rintro y r k ⟨n, b, o, m⟩; exact source_eq W b y o k (by simp only [Call.cost] at m; omega)
  · rintro k ⟨n, b, -, m⟩; exact paired_eq W b k (by simp only [Call.cost] at m; omega)
  · rintro r k t U ⟨n, b, o, -⟩; exact given_eq b o ..
  · rintro U k t ⟨n, b, -, -⟩; exact ofSet_eq W b ..
  · rintro k t ⟨n, b, -, -⟩; exact givenPublic_eq b ..
  · rintro x y ⟨n, b, o, -⟩; exact xor_eq b o.1.1 o.2.1
  · rintro x ⟨n, b, o, -⟩; exact not_eq b o.1
  · rintro x p ⟨n, b, o, -⟩; exact withPublic_eq b o.1.1 o.2 _
  · rintro x p ⟨n, b, o, -⟩; exact withPublic_eq b o.1.1 o.2 _
  · rintro j r k t ⟨n, b, o, m⟩; exact input_eq W b j o k t (by simp only [Call.cost] at m; omega)
  · rintro r k v U t ⟨n, b, o, m⟩; exact loose_eq W b o k v U t (by simp only [Call.cost] at m; omega)
  · rintro U k t ⟨n, b, -, -⟩; exact sum_eq b ..
  · rintro U k x t ⟨n, b, -, m⟩; exact cut_eq W b U k x t (by simp only [Call.cost] at m; omega)
  · rintro w ⟨n, b, o, -⟩; exact tie_eq b o.1
  · rintro k t ⟨n, b, -, -⟩; exact factors_eq b ..
  · rintro k ⟨n, b, -, m⟩; exact everywhere_eq W b k m
  · rintro l x ⟨n, b, o, -⟩; exact sumOf_code b l x o.1 fun y hy => (o.2 y hy).1
  · rintro k ⟨n, b, -, -⟩; exact zeros_code b k
  · rintro j k t ⟨n, b, -, -⟩; exact note_code b j k t
  · rintro k ⟨n, b, -, m⟩; exact sourceUp_eq W b k (by simp only [Call.cost] at m; omega)
  · rintro k ⟨n, b, -, m⟩; exact sourceDown_eq W b k (by simp only [Call.cost] at m; omega)
  · rintro k ⟨n, b, -, m⟩; exact sourceSmall_code W b k m
  · rintro a ⟨n, b, o, -⟩; exact low_eq b o.1
theorem calls_under {M : Program → Call → Prop} (h : ∀ c x, M c x → Can c x) : CallsUnder M := fun W => ⟨(calls_can W).1, fun c => by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
    ⟨b1, b2, b3, b4, b5, b6⟩, d⟩ := (calls_can W).2 c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, d⟩ <;>
    intros <;> apply_assumption <;> exact h _ _ ‹_›⟩
theorem calls_holds : Calls := calls_under fun _ _ => May.can

end Refine.SeedEngine.Batch.Build.Code
