import Refine.Frazil.Witness.Batch
import Refine.Frazil.Proof.Moved
/-! # A holder, a layout and runs that meet the premises on key generation

The row (3, 4) in three rounds. Wire 2c holds c zeros, wire 2c + 1 takes c points, and public vector c holds c zeros, but vector 0 holds four. -/
noncomputable section
namespace Refine.Frazil.Keygen.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open Refine.SeedEngine hiding RedP
open frazil.keygen (Layout Work)
open seed_engine.program (Plan)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Script (word)
open Batch (toVec_val word_val)
open Batch.Witness (row zero listed)
open Refine.SeedEngine.Large (RedP)
set_option maxRecDepth 100000

abbrev vec {α : Type} (l : List α) := Script.vec l
def nil (n : ℕ) : alloc.vec.Vec U64 := vec (List.replicate n 0#u64)
def rd (c : ℕ) : Usize := word (2 * c)
def gv (c : ℕ) : Usize := word (2 * c + 1)
def trio (a b c : ℕ) : Factors := .make 3#usize [gv a, gv b, gv c]
def layout : Layout := ⟨vec (List.replicate 4 (rd 1408, rd 1408, word 1408)), (rd 134, word 134), vec (List.replicate 4 (gv 704, word 704)),
  (trio 2816 2816 128, rd 128), (.make 2#usize [gv 256, gv 1], rd 1), vec [(trio 42 42 42, rd 42), (trio 18 18 18, rd 18), (trio 6 6 6, rd 6)],
  (trio 6 6 6, word 6), (gv 2, word 2), vec ([188, 92, 44, 20, 12, 4].map fun c => (trio c c c, rd c)), (.make 2#usize [gv 1, gv 1], word 1),
  word 0, vec (List.replicate 4 (gv 384, word 384))⟩
def node (w : ℕ) : seed_engine.program.Node :=
  ⟨if w = 769 then .Residue else .Large, word (w / 2), 14#usize, 0#u32, false, 0#usize, false, if w % 2 = 0 then .Zero else .Given⟩
def shownAt (c : ℕ) : Data := if c = 0 then .Words (nil 4) else if c = 384 then .Residues (vec (List.replicate 384 0#u32)) else .Wide (nil c)
def plan : Plan := { Batch.Witness.plan with nodes := vec ((List.range 6000).map node) }
def run (d : ℕ) : Run := { Batch.Witness.run with
  plan := plan, done := word d
  store := ⟨vec ((List.range 6000).map fun w => .Wide (nil (w / 2))), vec [], vec ((List.range 3000).map shownAt), vec [], vec []⟩ }

theorem table {α : Type} {n i : ℕ} (f : ℕ → α) (h : i < n) (hn : n < 2 ^ 32 := by norm_num) : (vec ((List.range n).map f)).val[i]? = some (f i) := by
  rw [toVec_val (by simpa using hn), List.getElem?_map, List.getElem?_range h, Option.map_some]
theorem len {α : Type} (n : ℕ) (f : ℕ → α) (hn : n < 2 ^ 32 := by norm_num) : (vec ((List.range n).map f)).val.length = n := by
  rw [toVec_val (by simpa using hn), List.length_map, List.length_range]
theorem zeros_red {c : ℕ} (h : c < 3000) : (nil c).val.length = c ∧ RedP (nil c).val := by
  rw [nil, Batch.Witness.short _ _ (by omega)]
  exact ⟨List.length_replicate, fun x hx => by rw [List.eq_of_mem_replicate hx]; decide⟩
variable {d c : ℕ}
theorem has (h : c < 3000) : Has (run d) (rd c, c) := by
  have e : (rd c).val = 2 * c := word_val (by omega)
  have p : (run d).store.points.val[2 * c]? = _ := table _ (by omega)
  have n : (run d).plan.nodes.val[2 * c]? = _ := table _ (by omega)
  rw [Nat.mul_div_cancel_left c two_pos] at p
  unfold Has
  simp only [e, p, n, wideIn]
  exact ⟨(zeros_red h).1, (zeros_red h).2, fun x hx => by rw [← Option.some.inj hx]; simp [node]⟩
theorem shows (h : c < 3000) (h0 : c ≠ 0) (h1 : c ≠ 384) : Shows (run d) (word c, c) := by
  have p : (run d).store.publics.val[c]? = _ := table _ h
  unfold Shows
  simp only [word_val (n := c) (by omega), p, shownAt, if_neg h0, if_neg h1, wideIn]
  exact zeros_red h
theorem takes (hd : d ≤ 14) (h : c < 3000) : Takes (run d) (if c = 384 then .Residue else .Large) (gv c, c) := by
  have e : (gv c).val = 2 * c + 1 := word_val (by omega)
  have n : (run d).plan.nodes.val[2 * c + 1]? = _ := table _ (by omega)
  have l : (run d).store.points.val.length = 6000 := len 6000 fun w => Data.Wide (nil (w / 2))
  refine ⟨.inl rfl, by rw [e, l]; omega, node (2 * c + 1), by rw [e]; exact n, ?_, if_neg (by omega), ?_, ?_⟩
  · exact if_congr (by omega) rfl rfl
  · show (word _).val = c
    rw [word_val (by omega)]; omega
  · show (word d).val ≤ 14
    rw [word_val (by omega)]; exact hd
theorem large (hd : d ≤ 14) (h : c < 3000) (h1 : c ≠ 384) : Takes (run d) .Large (gv c, c) := by simpa [h1] using takes hd h
theorem rho : HasRho (run d).store.publics.val layout := by
  have p : (run d).store.publics.val[0]? = _ := table _ (by omega)
  have e : layout.rho.val = 0 := word_val (by omega)
  simp only [HasRho, e, p, shownAt, if_true, wordsIn, (zeros_red (c := 4) (by omega)).1, le_refl]
theorem lists : layout.trits.val = List.replicate 4 (rd 1408, rd 1408, word 1408) ∧ layout.moved.val = List.replicate 4 (gv 704, word 704) ∧
    layout.t.val = List.replicate 4 (gv 384, word 384) ∧ layout.picks.val = [(trio 42 42 42, rd 42), (trio 18 18 18, rd 18), (trio 6 6 6, rd 6)] ∧
    layout.tests.val = [188, 92, 44, 20, 12, 4].map fun c => (trio c c c, rd c) :=
  ⟨Batch.Witness.short _ _, Batch.Witness.short _ _, Batch.Witness.short _ _, toVec_val (by simp), toVec_val (by simp)⟩

theorem serves (hd : d ≤ 14) : Serves (row .Three) layout (run d) := by
  obtain ⟨l0, l1, l2, l3, l4⟩ := lists
  have e : (run d).done.val = d := word_val (by omega)
  have g : layout.bits = (rd 134, word 134) ∧ layout.gamma = (trio 2816 2816 128, rd 128) ∧ layout.spread = (.make 2#usize [gv 256, gv 1], rd 1) ∧
      layout.picked = (trio 6 6 6, word 6) ∧ layout.masked = (gv 2, word 2) ∧ layout.verdict = (.make 2#usize [gv 1, gv 1], word 1) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have n : (row .Three).n.val = 4 := rfl
  have last : Takes (run d) .Residue (gv 384, 384) := by simpa using takes (c := 384) hd (by omega)
  unfold Serves
  simp only [e]
  refine ⟨?_, ?_, ?_, fun _ => rho⟩ <;> interval_cases d <;>
    simp [reads, sees, gives, keptAt, factorsAt, formCount, shape, products, sized, size, cut, n, l0, l1, l2, l3, l4, g, trio, has, shows, large,
      last, List.replicate]
theorem ends : Ends layout (run d) := by
  have p : (run d).store.publics.val[384]? = _ := table _ (by omega)
  have l : (run d).store.publics.val.length = 3000 := len 3000 shownAt
  have w : (word 384).val = 384 := word_val (by omega)
  have t : tIn (run d).store.publics.val layout = (List.replicate 4 (List.replicate 384 0)).flatten := by
    rw [tIn, lists.2.2.1, List.flatMap_replicate, w, p, shownAt, if_neg (by omega), if_pos rfl, residuesIn, Batch.Witness.short 384, nats, List.map_replicate]; rfl
  refine ⟨rho, ⟨fun x hx => ?_, by rw [t, List.length_flatten, List.map_replicate, List.length_replicate, List.sum_replicate]; rfl, fun x hx => ?_⟩,
    has (by omega)⟩
  · rw [lists.2.2.1] at hx
    rw [List.eq_of_mem_replicate hx, l, w]; omega
  · rw [t] at hx
    obtain ⟨v, hv, hx⟩ := List.mem_flatten.1 hx
    rw [List.eq_of_mem_replicate hv] at hx
    rw [List.eq_of_mem_replicate hx]; decide

variable [X : Ext]
/-- After each round some state of the code holds masks, bits and a level. -/
theorem holds {aes : Cipher} (hX : Real X aes) {k p} (rid : Array U8 64#usize) (hk : Fit k) (hp : Listed p)
    (sv : Frazil.Serves k.terms p) (d : ℕ) : ∃ w h, Holds (ofMove aes k (bytes rid.val)) p d w h := by
  obtain ⟨drawn, moved⟩ := moves_holds X aes hX p hp
  obtain ⟨x, -, covers, masked⟩ := spec_imp_exists (drawn k rid hk sv)
  have cut : (ofMove aes k (bytes rid.val)).Masked p { x with large := vec [] } := ⟨masked.long, masked.ring⟩
  have dv : (nil 2816).deref.val = (nil 2816).val := by simp [alloc.vec.Vec.deref]
  obtain ⟨y, -, gone, hy⟩ := spec_imp_exists (moved _ _ (nil 2816).deref hk.seeded sv cut
    (by rw [dv]; exact (zeros_red (c := 2816) (by omega)).1.ge) (by rw [dv]; exact (zeros_red (c := 2816) (by omega)).2))
  obtain ⟨o, hy⟩ : ∃ o, (ofMove aes k (bytes rid.val)).Moved p o y := ⟨_, hy⟩
  have none : (vec ([] : List U64)).val = [] := toVec_val (by simp)
  let n := if d = 0 then 0 else if d < 5 then 134 else 232
  have hn : n < 2 ^ 32 := by simp only [n]; split_ifs <;> omega
  have hs : (shape d).1 ≤ 49 ∧ (shape d).2 ≤ 6 := by
    by_cases c : d < 11
    · interval_cases d <;> decide
    · rw [shape, List.getD_eq_default _ _ (by simp; omega)]; decide
  generalize e : shape d = s at hs
  refine ⟨⟨if d < 2 then x else if d < 3 then { x with large := vec [] } else y, ⟨nil n⟩,
    ⟨word s.1, vec (List.replicate (s.2 * s.1) (.make 2#usize [0#u64, 0#u64]))⟩⟩,
    ⟨o, List.replicate n 0, ⟨s.1, List.replicate s.2 (List.replicate s.1 (0, 0))⟩⟩, ⟨hk.seeded, sv⟩, ?_, ?_, ⟨?_, List.length_replicate⟩,
    ⟨⟨word_val (by omega), fun r hr => by rw [List.eq_of_mem_replicate hr, List.length_replicate]⟩, ?_⟩, by rw [e, List.length_replicate]⟩
  · split_ifs
    exacts [covers, none, gone ▸ none]
  · split_ifs
    exacts [masked, cut, by omega, hy]
  · show nats (nil n).val = _
    rw [nil, Batch.Witness.short _ _ hn, nats, List.map_replicate, List.map_replicate]; rfl
  · show List.map _ (vec _).val = _
    rw [Batch.Witness.short _ _ (by nlinarith [hs.1, hs.2]), List.flatten_replicate_replicate, List.map_replicate, List.map_replicate]; rfl

theorem met_holds : Met := fun aes hX => by
  obtain ⟨sh, k, -, hk, on, e1, -⟩ := Frazil.Witness.shares_met hX.words (row .Three) (listed _) 0#usize (by decide)
  have sv : Frazil.Serves k.terms (row .Three) := e1 ▸ on.1
  obtain ⟨l0, l1, l2, l3, l4⟩ := lists
  refine ⟨⟨row .Three, layout, .make 2#usize [138100#u64, 1912958658#u64], ⟨vec (unbytes (digest "frazil/stored" (stored k)))⟩, none, none, none⟩,
    k, plan, ⟨listed .Three, ⟨by rw [l0]; rfl, by rw [l1]; rfl, by rw [l2]; rfl, by rw [l3]; rfl, by rw [l4]; rfl⟩, rfl⟩, hk, ?_, sv, fun d hd => ?_, ?_⟩
  · show bytes (vec _).val = _
    rw [toVec_val (by simp [unbytes, digest, Refine.Mldsa.read]), bytes_unbytes, hk.plain]; rfl
  · obtain ⟨w, h, hw⟩ := holds hX zero hk (listed _) sv (d - 1)
    have e : (run d).done.val = d := word_val (by omega)
    by_cases c : d = 0
    · exact ⟨none, run d, _, rfl, e, by rw [Before, if_pos (e.trans c)]; exact ⟨rfl, rfl⟩, serves hd⟩
    · exact ⟨some w, run d, h, rfl, e, by rw [Before, if_neg (by rw [e]; exact c), e]; exact ⟨w, rfl, hw⟩, serves hd⟩
  · obtain ⟨w, h, hw⟩ := holds hX zero hk (listed _) sv 15
    exact ⟨w, run 15, h, rfl, hw, word_val (by omega), ends⟩

end Refine.Frazil.Keygen.Witness
