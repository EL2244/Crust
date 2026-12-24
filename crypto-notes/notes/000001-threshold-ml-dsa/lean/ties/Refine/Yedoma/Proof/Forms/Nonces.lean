import Refine.Yedoma.Statement.BatchForms
import Refine.Yedoma.Proof.Batch.Base
import Refine.Yedoma.Proof.Deal.Steps
/-! # The residues of a new part -/
namespace Refine.Yedoma.Proof.Forms
open Aeneas Aeneas.Std Rust yedoma Points Play Batch
open Common (q Fq)

theorem number_lt {y : Replies} {l k t} (h : Pieces.number y l k = some t) : t < 2 ^ l.length := by
  unfold Pieces.number at h
  split at h
  swap
  · cases h
  obtain ⟨d, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := mapM_some e
  rw [← h1]
  refine Nat.ofDigits_lt_base_pow_length (by omega) fun x m => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  have := h2 i (h1 ▸ hi)
  rw [getElem!_pos d i hi] at this
  obtain ⟨w, -, e⟩ := Option.bind_eq_some_iff.1 this
  split at e
  · rw [← Option.some.inj e]; exact Bool.toNat_lt _
  · cases e
theorem shift_cast (k : Code) {t : ℕ} (h : t < 8) : (((k.nonceConstant + q - 2 ^ 19 + 1 + q - t * 2 ^ 20) % q : ℕ) : Fq) =
    k.offset 23 + k.gap - 2 ^ 20 * t - 524288 + 1 := by
  have e : k.nonceConstant + q - 2 ^ 19 + 1 + q - t * 2 ^ 20 + (t * 2 ^ 20 + 524288) = k.nonceConstant + 1 + q + q := by
    simp only [q]; omega
  have := congrArg (Nat.cast : ℕ → Fq) e
  simp only [Code.nonceConstant, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, Nat.cast_mul] at this ⊢
  push_cast at this ⊢
  linear_combination this

theorem _root_.Refine.Yedoma.Proof.nonceForms : NonceForms := by
  intro X b l x a mixed words own lines r h r' run c
  simp only [Mind.newPart, run_bind, run_entry, run_need, run_may] at run
  obtain ⟨U, s, eU, y, s', ey, z, _, ⟨hz, e1⟩, _, _, ⟨⟨-, top⟩, e2⟩, shifts, _, ⟨es, e3⟩, e, -⟩ := run
  obtain rfl : s = r := by obtain ⟨-, -, -, e⟩ := Deal.reads_iff.1 eU; exact e
  cases ey; cases e1; cases e2
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨Y, eY, W, eW, e⟩ := e
  obtain ⟨O, eO, rfl⟩ : ∃ O, (if b.p.leaders = 0 then some [] else gathered own lines shifts
      (if (panel U (b.o.news x.kind)[x.first + a].turn b.p.leaders).val.testBit b.me then 0 else 1)) = some O ∧ h = ⟨Y, W, O⟩ := by
    split at e <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at e <;> obtain ⟨O, e, rfl⟩ := e <;> exact ⟨O, by simp [*], rfl⟩
  obtain ⟨s1, s2⟩ := mapM_some es
  obtain ⟨-, -, -, -, y1, y2⟩ := gathered_range eY
  obtain ⟨w1, w2⟩ := mapM_some eW
  simp only [List.length_range] at w1 w2
  have word (w) (hw : w < b.p.leaders) : gathered words[w]! lines shifts 0 = some W[w]! := by
    have := w2 w hw
    simp only [getElem!_pos (List.range b.p.leaders) w (by simpa using hw), List.getElem_range, Option.bind_eq_some_iff] at this
    obtain ⟨v, ev, g⟩ := this
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 ev
    rwa [getElem!_pos words w lt]
  refine ⟨y1, w1, fun n hn => ?_⟩
  have sh := s2 n hn
  have hy := y2 n hn
  dsimp only
  split
  · next k0 =>
    rw [if_pos k0] at hy
    refine ⟨hy, ?_, fun w m => ?_⟩
    · split at eO
      · cases eO; rfl
      · simpa [k0] using (gathered_range eO).2.2.2.2.2 n hn
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      have := (gathered_range (word i (w1 ▸ hi))).2.2.2.2.2 n hn
      rwa [if_pos k0, getElem!_pos W i hi] at this
  next k0 =>
  rw [if_neg k0] at hy sh
  obtain ⟨t, et, es⟩ := Option.map_eq_some_iff.1 sh
  have t8 : t < 8 := (number_lt et).trans_le (Nat.pow_le_pow_right (by omega) top)
  have cast : (shifts[n]! : Fq) = c.offset 23 + c.gap - 2 ^ 20 * t - 524288 + 1 := by rw [← es]; exact shift_cast _ t8
  have main : (Y[n]! : Fq) = mixed[lines[n]!]! + shifts[n]! := by rw [hy.2]; simp
  refine ⟨t, et, by rw [main, cast]; ring, fun s u e fit t0 => ?_, fun w hw => ?_, fun f0 => ⟨U, eU, fun v ev => ?_⟩⟩
  · rw [← (fit.2 t0).2.2.1, main, cast, e]; ring
  · obtain ⟨-, u1, -, -, -, u2⟩ := gathered_range (word w hw)
    have := u2 n hn
    rw [if_neg k0] at this
    rw [this.2, mul_zero, add_zero, Nat.mod_eq_of_lt (u1 _ (by rw [getElem!_pos words[w]! _ this.1]; exact List.getElem_mem _))]
  · rw [if_neg (by omega)] at eO
    have := (gathered_range eO).2.2.2.2.2 n hn
    rw [if_neg k0] at this
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 ev
    rw [this.2, main]
    split <;> simp [*]

end Refine.Yedoma.Proof.Forms
