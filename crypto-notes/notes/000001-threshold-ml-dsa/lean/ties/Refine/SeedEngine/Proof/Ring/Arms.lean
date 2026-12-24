import Refine.SeedEngine.Proof.Ring
import Refine.SeedEngine.Proof.Ring.Ends
/-! # The calls of check.rs in the ring over 2^n -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blocks Parts Factor blend inSlot)
open Refine.SeedEngine.Batch.Check.Wide
open Refine.Mldsa (Gives read)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
variable {w n : ℕ} {val : W → ℕ} {P : Plan} {f : Folds} {s : store.Store}

variable (w64' : Words64) {N : Usize} (ring : f.ring = .L N) (h41 : N.val ≤ 41) (hf : Check.WideOn P f N.val) {y : Mem} (hs : Stands P s y)
include w64' ring h41 hf hs

theorem arm_batch {st t i σ j} (without : U64) (b0 : f.by_slot.val = []) (a0 : f.alone = false) (ht : Check.RowsThere P f y) (g : Gives st t i) (e : Check.batch P f y t i = some (σ, j)) :
    check.Claim.batch P f s st without ⦃ c st' => Check.Claims P f 0 c σ ∧ Gives st' t j ⦄ := by
  simp only [Check.batch, ring, ← seen_eq hf.ring.ring.2.1 hs] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  unfold check.Claim.batch
  simp only [ring, alloc.vec.Vec.is_empty, b0, List.isEmpty_nil, bind_tc_ok, if_true]
  split
  · next k =>
    have k : N.val ≤ 32 := by scalar_tac
    refine spec_bind (((ringChecked_holds w64').1 _ k P f s hf.ring).1 st t i without a0 (rows_there hf hs ht) g) ?_
    rintro ⟨c, st'⟩ hc
    exact (spec_ok _).2 ⟨⟨⟨N, ring, rfl, k⟩, hc.1⟩, hc.2⟩
  · next k =>
    have k : 32 < N.val := by scalar_tac
    refine spec_bind (((ringChecked_holds w64').2 _ (by omega) P f s hf.ring).1 st t i without a0 (rows_there hf hs ht) g) ?_
    rintro ⟨c, st'⟩ hc
    exact (spec_ok _).2 ⟨⟨⟨N, ring, rfl, k⟩, hc.1⟩, hc.2⟩

variable {I : lam.Word W} {most : ℕ} (A : CallsOn val I most) (hn : N.val ≤ most) {c : check.ring.Side W} {σ : Side (Lam N.val)}
include A hn
omit w64' in
theorem arm_values {l : ℕ} (hl : l < f.blocks.val.length) (hc : Carries N.val P f val l c σ) (hg : Check.GroupsThere P f y l) (b : Usize)
    (hb : b.val = blocks f l) : check.ring.Side.values I c s b ⦃ d =>
      IsVec (deg P) 1 f.ring (2 * blocks f l - 2) d (Check.values P f y l (.two ⟨N.val, σ⟩)) ⦄ :=
  spec_mono (((A _ hn P f s hf.ring).2.1 l c σ hl hc (groups_there hf hs hl hg)).1 b hb) fun d hd => by
    rw [ring, Check.values, ← seen_eq hf.ring.ring.2.1 hs, ← hb]
    exact vec_of_lams hf.ring.ring.2.1 h41 hd (by simp [Side.values, Parts.values])
open Classical in
omit ring in
theorem arm_fold {β : Type} {l : ℕ} (hl : l < f.blocks.val.length) (hc : Carries N.val P f val l c σ) (hg : Check.GroupsThere P f y l) {st t i r j}
    (hk : Check.KeptThere P f y l) (g : Gives st t i) (e : Check.foldAt P f y l t i (.two ⟨N.val, σ⟩) = some (r, j)) {d : store.Data}
    (hd : IsVec (deg P) (deg P) (checkL N.val).whole (2 * blocks f l - 2) d (Check.keptAt P y (nats f.levels.val)[l]!))
    {k : Bool → check.ring.Side W → mldsa.keccak.Stream → Result β} {post : β → Prop}
    (h : ∀ b c' st', Gives st' t j → (r = none ∧ b = false ∧ c' = c ∨ ∃ σ', r = some (.two ⟨N.val, σ'⟩) ∧ b = true ∧
      Carries N.val P f val (l + 1) c' σ') → k b c' st' ⦃ post ⦄) :
    (do let v ← store.Data.l d
        let (z, st') ← lam.Lam.draw st N
        let (b, c') ← check.ring.Side.fold I c s v z
        k b c' st') ⦃ post ⦄ := by
  obtain ⟨v, rfl, lv, ev'⟩ := vec_L (n := N.val) hd hk
  refine spec_bind (Batch.Proof.dataL_spec _) fun u eu => spec_bind (lam_draw w64' N (by omega) g) ?_
  rintro ⟨z, st'⟩ ⟨hz, g'⟩
  have eu : u.val = v.val := eu
  refine spec_bind (((A _ hn P f s hf.ring).2.1 l c σ hl hc (groups_there hf hs hl hg)).2 u z (eu ▸ lv)) ?_
  rintro ⟨b, c'⟩ hr
  have ez : (drawL N.val t 1 i).getD 0 0 = elL N.val z := by simp [drawL, hz.2]
  simp only [Check.foldAt, ez, ev', ← eu, ← seen_eq hf.ring.ring.2.1 hs] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  refine h b c' st' g' ?_
  split at hr
  · next m => exact .inl ⟨if_pos m, hr⟩
  · next m => exact .inr ⟨_, if_neg m, hr⟩
omit w64' in
theorem arm_left (hc : Carries N.val P f val f.blocks.val.length c σ) (h0 : f.blocks.val ≠ []) :
    check.ring.Side.left I c ⦃ d => IsVec (deg P) 1 f.ring 1 d (Check.left P y (.two ⟨N.val, σ⟩)) ⦄ :=
  spec_mono (((A _ hn P f s hf.ring).2.2 c σ hc).1 h0) fun d hd => by
    rw [ring, Check.left, ← seen_eq hf.ring.ring.2.1 hs]
    exact vec_of_lams hf.ring.ring.2.1 h41 hd rfl
omit w64' in
theorem arm_tested (hP : Batch.Regular P) (hc : Carries N.val P f val f.blocks.val.length c σ) (ho : Check.OpenThere P f y) :
    check.ring.Side.tested I c P f s ⦃ d => IsVec (deg P) 1 f.ring (Check.testedCount f) d (Check.tested P f y (.two ⟨N.val, σ⟩)) ⦄ :=
  spec_mono (((A _ hn P f s hf.ring).2.2 c σ hc).2 (open_there hf hs hP ho)) fun d hd => by
    rw [ring, Check.tested, ← seen_eq hf.ring.ring.2.1 hs]
    refine vec_of_lams hf.ring.ring.2.1 h41 hd ?_
    have o : Check.order f ≠ [] := by simp [Check.order, nats, hf.small]
    unfold Side.tested Check.testedCount
    cases f.last <;> simp [o, hc.others.2, Nat.add_comm]

end Refine.SeedEngine.Polys.Ring
