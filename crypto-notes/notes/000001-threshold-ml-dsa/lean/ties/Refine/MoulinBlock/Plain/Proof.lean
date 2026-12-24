import Refine.MoulinBlock.Plain.Statement
import Refine.MoulinBlock.Proof.Joint
import Refine.MoulinBlock.Proof.SignStart
import Refine.MoulinUnaided.Spent.Proof
import Block.Plain.Main
/-! # The win reads the log alone, and the calls spend as the specification does -/
noncomputable section
namespace Refine.MoulinBlock.Plain
section
open Common Common.Threshold _root_.Moulin Refine.Feed
open Refine.MoulinUnaided.Wire (Wide)
open _root_.Block.Joined
open _root_.Block.Plain (early won Unsigned)
theorem same (wide : Wide) [Grade] (σ T Q Z C R n) (A : Attacker Q Z C R) (ok : σ.lenient) :
    Joint.chance σ T Q (early _) n A = Block.Plain.joined Q n A :=
  Joint.chance_eq σ T Q ok (funext (Joint.layout_eq wide σ T Z C R)) (win := early _) (fun f w w' e => by
    simp only [early, won, Unsigned, e.log, Log.Born, party_back, started_back, noted_back, answered_back, corrupt_back]) n A
theorem whole (wide : Wide) [Grade] {κ e} (h : Block.Plain.Whole κ e) : Whole κ e := fun σ T Q Z C R n A k M r m c a b d f g i j Y y =>
  same wide σ T Q Z C R n A c.1 ▸ h Q Z C R n A k M r m c.2.1 a b d (by have := c.2.2.1; omega) c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1
    c.2.2.2.2.2.2 f g i j Y y
theorem priced : Priced := fun w => ⟨@whole w ⟨.small⟩ _ _ Block.Plain.priced.1, @whole w ⟨.large⟩ _ _ Block.Plain.priced.2⟩
theorem apart : Apart := fun G D f y => by
  refine ⟨fun k r => if k < 64 then f k r else fun i => y (.ofNat 18 (k - 64)) (.ofNat _ i), Prod.ext ?_ ?_⟩
  · funext r s n
    have : (Engine.place D.T n s).1 < 64 := by cases s <;> simp [Engine.place]
    simp only [Engine.coin1, if_pos this]
  · funext a i
    simp only [Engine.coin1, if_neg (show ¬ 64 + a.val < 64 by omega), Nat.add_sub_cancel_left, Fin.ofNat_val_eq_self]
end
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical
open Refine.MoulinUnaided.Wire hiding PreparedIs SigningIs signs
open Refine.MoulinUnaided.Wire.Spent (isSome_rel took_call)
theorem once : Once := fun wide H reads p b pb => by
  have left {c ns} {q : sign.Prepared} (t : Took b (b.call calls c).2 (b.call calls c).1 ns) (hq : PreparedIs q (b.call calls c).2) (n) :
      (q.attempts.val.getD n none).isSome ↔ (p.attempts.val.getD n none).isSome ∧ n ∉ ns := by
    rw [isSome_rel hq.attempts, isSome_rel pb.attempts, t.2.2.1 n]
    split_ifs with e <;> simp [e]
  have s := (signs wide).2.1 H reads p b pb
  refine ⟨fun k y m => WP.spec_mono (s.1 k y m) fun r hr => ?_, fun k y => WP.spec_mono (s.2.1 k y) fun r hr => ?_⟩
  · obtain ⟨ns, t⟩ := took_call calls b (.sign (bytes k.val) (bytes y.val) (bytes m.val))
    exact ⟨ns, t, hr.1, hr.2, left t hr.2⟩
  · obtain ⟨ns, t⟩ := took_call calls b (.keyFile (bytes k.bytes.val) (bytes y.val))
    exact ⟨ns, t, hr.1, hr.2, left t hr.2⟩
theorem drawn {d f f' i} (h : f (i % 4) = f' (i % 4)) : wideDraw d f i = wideDraw d f' i := by simp only [wideDraw, h]
theorem dithered : Dithered := by
  refine ⟨fun ε ω O ch s kept g hk => ?_, fun d u => ?_⟩
  · let r (x : List Bytes) : Stream := if h : ∃ y : Fin 238 × Bool × Fin 4, x[1]? = some (MoulinUnaided.Wire.le 2 (4 * (2 * y.1 + y.2.1.toNat) + y.2.2)) then
      g h.choose.1 h.choose.2.1 h.choose.2.2 else 0
    have reads (a : Fin 238) (b : Bool) (i : ℕ) : r [ascii "dither", MoulinUnaided.Wire.le 2 (4 * (2 * a + b.toNat) + i % 4), ch.dg] = g a b (i % 4) := by
      have h : ∃ y : Fin 238 × Bool × Fin 4, [ascii "dither", MoulinUnaided.Wire.le 2 (4 * (2 * a + b.toNat) + i % 4), ch.dg][1]? =
          some (MoulinUnaided.Wire.le 2 (4 * (2 * y.1 + y.2.1.toNat) + y.2.2)) := ⟨(a, b, ⟨i % 4, by omega⟩), rfl⟩
      have e := Option.some.inj h.choose_spec
      simp only [r, dif_pos h]
      generalize h.choose = y at e
      obtain ⟨a', b', j⟩ := y
      have := b.toNat_le; have := b'.toNat_le
      have := le_inj (w := 2) (x := 4 * (2 * a + b.toNat) + i % 4) (y := 4 * (2 * a' + b'.toNat) + j) (by omega) (by omega) e
      dsimp only
      obtain rfl : a' = a := Fin.ext (by omega)
      obtain rfl : b' = b := by cases b <;> cases b' <;> first | rfl | (simp at this; omega)
      rw [show j.val = i % 4 by omega]
    obtain ⟨dk, e⟩ : ∃ dk, (if kept.2 = [] then pure [] else due (s.coins.key .dither) : Except Abort Bytes) = .ok dk := by
      split_ifs
      · exact ⟨_, rfl⟩
      · obtain ⟨dk, e⟩ := Option.ne_none_iff_exists'.1 hk; exact ⟨dk, by rw [e]; rfl⟩
    refine ⟨{ O with prf := fun k p => if p = purpose "draw" then r else O.prf k p }, rfl, fun k p h => if_neg h, _, by
      rw [Blocking.loadedShares, e]; rfl, fun a => Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · dsimp only
      refine drawn ?_
      rw [if_pos rfl, ← reads a false i, Bool.toNat_false, Nat.add_zero]
    · dsimp only
      refine drawn ?_
      rw [if_pos rfl, ← reads a true i, Bool.toNat_true]
  · let L := (Sampler.weights d.1 d.2).length
    refine ⟨fun j n => u (4 * (n / 16 / L) + j) (n / 16 % L) (n % 16), fun i => Finset.sum_congr rfl fun t _ => congrArg _ ?_⟩
    have pos : 0 < L := t.pos
    have (b : Fin 16) : u (4 * ((16 * (L * (i / 4) + t) + b) / 16 / L) + i % 4) ((16 * (L * (i / 4) + t) + b) / 16 % L)
        ((16 * (L * (i / 4) + t) + b) % 16) = u i t (16 * 0 + b) := by
      rw [show (16 * (L * (i / 4) + t) + b) / 16 = L * (i / 4) + t by omega, Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt t.2,
        Nat.mod_eq_of_lt t.2, show 4 * (i / 4 + 0) + i % 4 = i by omega, show (16 * (L * (i / 4) + t) + b) % 16 = 16 * 0 + b by omega]
    simp only [tableDraw, L] at this ⊢
    simp only [this]
theorem sliced : Sliced := by
  intro _ ε ω O ch s kept x h nd z k
  rw [Blocking.loadedShares] at h
  generalize (if kept.2 = [] then pure [] else due (s.coins.key .dither) : Except Abort Bytes) = o at h
  cases o with
  | error => cases h
  | ok dk =>
    obtain rfl := Except.ok.inj h
    have e : kept.2.idxOf kept.2[k] = k := nd.idxOf_getElem ..
    constructor <;> intro c <;> simp only [e, chunk, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.mul_zero, Nat.zero_add, z, Nat.add_assoc]
end Refine.MoulinBlock.Plain
