import Refine.GlazeSamples.Statement.Vector
import Refine.GlazeLasting.Proof.Many.Fill
/-! # Four streams of leaves, word by word -/
noncomputable section
namespace Refine.GlazeSamples.Vector.Four
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical
open Glaze (Flow)
open GlazeLasting (IsPrefix AtBlock turbo Sponges.Laws)
open GlazeLasting.Many (setSlice_get)
variable [S : Sponges.Laws]

theorem new_spec {p pre} (names : Array U64 4#usize) (nodes : Array (Array U64 4#usize) 4#usize) (h : IsPrefix p pre) : hash.Four.new p names nodes ⦃ r =>
    Reads r (fun l => turbo pre names.val[l]!.val ((List.range 4).flatMap fun w => le 8 (nodes.val[w]!.val[l]!).val)) 0 ⦄ := by
  unfold hash.Four.new
  refine spec_bind (S.empty _) fun s _ => spec_bind (S.start s names nodes h) fun r hr => (spec_ok _).2 ⟨by simp, 0, by simp, fun l hl => hr l (by simpa using hl)⟩
theorem words_spec {x f n} (out : Slice U64) (h : Reads x f n) : hash.Four.words x out ⦃ r => Reads r.1 f (n + out.length / 4) ∧ r.2.length = out.length ∧
    ∀ i < out.length, if i < 4 * (out.length / 4) then r.2.val[i]!.val = word (f (i % 4)) (n + i / 4) else r.2.val[i]! = out.val[i]! ⦄ := by
  have hW : hash.WORDS.val = 17 := by simp [hash.WORDS]
  unfold hash.Four.words hash.Four.words_loop
  step as ⟨m, hm⟩
  have hm : m.val = out.length / 4 := by simpa using hm
  refine index_loop _ (fun k (s : hash.Four × Slice U64) => Reads s.1 f (n + k) ∧ s.2.length = out.length ∧
    ∀ i < out.length, if i < 4 * k then s.2.val[i]!.val = word (f (i % 4)) (n + i / 4) else s.2.val[i]! = out.val[i]!) _ _ _ _ (by simp) ⟨h, rfl, by simp⟩ ?_ ?_
  · intro row it it' ⟨y, o⟩ hr e ⟨⟨le17, k, ek, at'⟩, lo, I⟩
    dsimp only at le17 ek at' lo I
    simp only [hash.Four.words_loop.body, e, bind_tc_ok, lift]
    have first : (if y.at = hash.WORDS then do let s1 ← glaze_lasting.lanes.Sponges.next y.sponges; ok (s1, 0#usize) else ok (y.sponges, y.at)) ⦃ z =>
        z.2.val < 17 ∧ ∃ k, n + row.val = 17 * k + z.2.val ∧ ∀ l < 4, AtBlock z.1 l (f l) k ⦄ := by
      split
      · next c =>
        refine spec_bind (S.next _) fun s hs => (spec_ok _).2 ⟨by simp, k + 1, ?_, fun l hl => hs l (by simpa using hl) _ _ (at' l hl)⟩
        rw [c, hW] at ek; simp; omega
      · next c => exact (spec_ok _).2 ⟨by have : y.at.val ≠ 17 := fun q => c (UScalar.eq_of_val_eq (by rw [q, hW])); dsimp only; omega, k, ek, at'⟩
    step with first as ⟨s, i, lt, k', ek', at''⟩
    have lo' : o.val.length = out.val.length := lo
    have : 4 * row.val + 4 ≤ out.val.length := by have : out.length = out.val.length := rfl; omega
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨s1, back, e1, l1, hb⟩
    step as ⟨a, ha⟩
    have la : a.val.length = 4 := a.property
    step as ⟨s3, h4⟩
    step as ⟨i4, h5⟩
    refine ⟨_, rfl, ⟨by dsimp only; omega, k', by dsimp only; omega, at''⟩, ?_, fun j hj => ?_⟩
    · show (back s3).val.length = _
      rw [hb, Slice.setSlice!_val, List.length_setSlice!]; exact lo
    · show if j < 4 * (row.val + 1) then (back s3).val[j]!.val = _ else (back s3).val[j]! = _
      have es : s3.val = a.val := by rw [h4]; simp
      rw [hb, Slice.setSlice!_val, es, setSlice_get _ _ _ (by omega), la, h1]
      have := I j hj
      by_cases c : 4 * row.val ≤ j ∧ j < 4 * row.val + 4
      · rw [if_pos (by omega), if_pos c]
        have w := S.words (at'' (j % 4) (by omega)) lt
        rw [getElem!_pos s.state.val _ (by simp; omega), ← ha] at w
        rw [show j - 4 * row.val = j % 4 by omega, w, word]; congr 2; omega
      · rw [if_neg c]; split <;> split at this <;> first | exact this | omega
  · intro it it' ⟨y, o⟩ e I
    simp only [hash.Four.words_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ I⟩

end Refine.GlazeSamples.Vector.Four
