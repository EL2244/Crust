import Refine.MoulinMajorityFull.Proof.PackedProgSendLandFields
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandLanded
open Common
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed}
  {to_s to_w clear : Slice field.Fp} {reads : Slice (alloc.vec.Vec field.Fp)}
  {c0 : packed.program.Packed} {ms0 : Prog} {r : packed.program.Packed} {p : program.Program}
  {vals : List field.Fp} {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem placed_append (p0 : ℕ) (a b : List Reveal) :
    placed p0 (a ++ b) = placed p0 a ++ placed (p0 + (flat a).length) b := by
  induction a generalizing p0 with
  | nil => simp [placed, flat]
  | cons s a ih => simp [placed, ih, flat, Nat.add_assoc]

theorem landW_places (V' : Dealt) (r : Broadcast G) (seat : Bool) (n : ℕ) (mw : Prog) :
    (landW t seat V' r n mw).landed = mw.count ∧
      (landW t seat V' r n mw).values = mw.values ++ (List.range (Packed.openedIn t n)).map (landedAt t V' r n) ∧
      (landW t seat V' r n mw).count = mw.count ∧ (landW t seat V' r n mw).dealt = mw.dealt := by
  unfold landW
  split_ifs <;> simp [Prog.land, Prog.given, Prog.node, Prog.count]

theorem LandCtx.isPlaces (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    c'.places.val = placesTo t (n + 1) ∧ (landW t seat V' (γ 3) n mw).landed = placesTo t (n + 1) ∧
      (landW t seat V' (γ 3) n mw).values = landedTo t V' (γ 3) (n + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, fP, -, -, -, -, -, -, -, -, -, -, cP, -⟩ := H.fields
  have I := H.hI0
  have h3 := I.round.1
  have hn := H.hn
  obtain ⟨e1, e2, -, -⟩ := landW_places (t := t) V' (γ 3) seat n mw
  have hcnt := H.hB0.count
  refine ⟨?_, ?_, ?_⟩
  · rw [fP, H.i2_eq, cP, I.places.1, placesTo_succ' h3]
  · rw [e1, hcnt, I.places.2.1, placesTo_succ' h3]
  · rw [e2, I.places.2.2, landedTo_succ _ _ h3, landedTo_agree I.okT (γ 3) H.hV (by omega)]

theorem LandCtx.isShows (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    flat c'.reveals.val = roundsTo t (γ 3) (n + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, cS, -, -, -, -, -, -, -, -, -, rS, -⟩ := H.fields
  rw [H.shows, rS, cS, roundsTo_succ _ H.hI0.round.1, ← H.hI0.shows, ← H.hflat]
  simp [flat, List.flatMap_append]

theorem LandCtx.isNamed (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    c'.next.val ≤ c'.named.val.length ∧ (c'.named.val.map (·.1.val)).Pairwise (· < ·) ∧
      (∀ e ∈ c'.named.val, EndsFit e.2.1.kind e.2.2) ∧
      (∀ e ∈ c'.named.val.take c'.next.val, e.1.val < c'.places.val) ∧ (∀ e ∈ c'.named.val.drop c'.next.val, c'.places.val ≤ e.1.val) ∧
      (c'.named.val.filterMap fun e => outNumber e.2.2) = List.range c'.outs.val.length := by
  obtain ⟨-, -, -, -, -, -, -, fN, fNx, -, -, -, -, -, -, -, -, fO, -, -, -, cP, -, -, -, -, -, cO, -, -, -, -, -⟩ := H.fields
  have hpl := H.isPlaces.1
  rw [placesTo_succ' H.hI0.round.1] at hpl
  have I := H.hI0
  have hO : c'.outs.val.length = c0.outs.val.length := by
    rw [fO, H.later.outs.1]; show c.outs.val.length = _; rw [cO]
  rw [fN, fNx, hpl, hO]
  refine ⟨H.hnx, I.named.2.1, I.named.2.2.1, ?_, ?_, I.named.2.2.2.2.2⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    simp only [List.length_take] at hi
    rw [List.getElem_take]
    by_cases h0 : i < c0.next.val
    · have := I.named.2.2.2.1 _ (List.mem_take_iff_getElem.2 ⟨i, by simp; omega, rfl⟩)
      rw [I.places.1] at this; omega
    · exact H.hbef i (by omega) (by omega) _ (List.getElem?_eq_getElem _)
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    simp only [List.length_drop] at hi
    rw [List.getElem_drop]
    exact H.haft _ (by omega) _ (List.getElem?_eq_getElem _)
end Refine.MoulinMajorityFull.Packed
