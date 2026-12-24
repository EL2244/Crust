import Refine.SeedEngineFirm.Witness.Plays.Rounds
import Refine.SeedEngineFirm.Proof.Honest.Pair.Ranks
/-! # The coordinator answers the three rounds -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Plays
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest
open Refine.SeedEngineFirm.Desk (shownAt partAt)
variable {id g : Bytes} {pubs : ℕ → Vec} {log : List (List Bytes)} {cs : List Bytes} {p : Option Bool}

theorem desk1 {a : K} {own : Bytes} (l : own.length = 64) : let out := putPoints 4 .Bit (.k [a]) ++ own
    ∃ r1 r2 r3 r4, r1.length = 64 ∧ r2.length = 64 ∧ r3.length = 64 ∧ (decode .Bit 1 r4).isSome ∧
      let b := r1 ++ (r2 ++ (r3 ++ r4)); let g' := digest "seed-engine/chain" (le 2 1 ++ g ++ rebuilt B 1 0 b own)
      ∃ rest pubs', coordinateFirm B (desk g (some 1) pubs [id] log cs p) [out, out, out, out] =
        (.ok (b :: rest), desk g' (some 2) pubs' [id, g'] (log ++ [[out, out, out, out]]) cs none) := by
  intro out
  obtain ⟨l1, t1⟩ := Pair.points_read (m := 4) (l := bundle1) (v := .k [a]) (.inr (.inl rfl))
    ⟨.inl (.inl rfl), by simp [bundle1, cap], by simp [bundle1, ringBytes]⟩ ⟨⟨rfl, rfl⟩, nofun⟩
  replace l1 : (putPoints 4 .Bit (.k [a])).length = 1 := l1
  obtain ⟨v, e⟩ := bits512 l
  have p0 : piece out 0 1 = putPoints 4 .Bit (.k [a]) := List.take_left' l1
  have p1 : piece out 1 64 = own := by rw [piece, List.drop_left' l1, List.take_of_length_le l.le]
  have good : ∀ i < 5, ∀ j ∈ Desk.sendersAt B 1 i, partAt B [out, out, out, out] 1 i j ≠ none := by
    simp [Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one, Desk.sendersAt, partAt, b1, b2, b3, b6, holder, bundle1, note, loadAt, InPoints,
      Load.Packed, Load.Plain, Desk.sole, Load.places, noteStep, List.filter_cons, Nat.testBit, p0, p1, e]
    exact Option.isSome_iff_ne_none.1 t1
  have len (p) (hp : p ∈ places B 1) := Proof.Desk.shown_length (m := [out, out, out, out]) firmB.carried le_rfl (by simp [b1]) hp
  have s0 : shownAt B [out, out, out, out] 1 0 = own := by
    have := (Proof.Desk.list_shown (m := [out, out, out, out]) (i := 1) (j := 0) (p := 0) firmB.carried le_rfl (by simp [b1]) (by simp [b3]) (by simp [b3, note])
      (by simp [Desk.sendersAt, b3, b6, holder, note]) (good 1 (by omega) 0 (by simp [Desk.sendersAt, b3, b6, holder, note]))).1
    simpa [b3, b6, holder, loadAt, bundle1, note, p1] using this
  simp only [b1, List.forall_mem_cons] at len
  simp [b2, noteStep, keptStep, Batch.size, ringBytes] at len
  refine ⟨shownAt B [out, out, out, out] 1 1, shownAt B [out, out, out, out] 1 2, shownAt B [out, out, out, out] 1 3, shownAt B [out, out, out, out] 1 4,
    len.2.1, len.2.2.1, len.2.2.2.1, ?_, ?_⟩
  · simpa [b2, keptStep] using Pair.shown_reads (m := [out, out, out, out]) (p := 4) firmB le_rfl (by simp [b1]) (by simp [b1])
  · have lo : out.length = 65 := by simp [out, l1, l]
    have n1 (x next) : Desk.naming B x (fun j => [out, out, out, out][j]!.length ≠ sentFirm B 1 (holder B j)) next = next :=
      if_neg (by simp [b6, holder, sentFirm, b3, loadAt, bundle1, note, lo, List.filter_cons, Nat.testBit])
    have n2 (x next) : Desk.naming B x (fun j => ∃ i < (loads B 1).length, j ∈ Desk.sendersAt B 1 i ∧ partAt B [out, out, out, out] 1 i j = none) next = next :=
      if_neg fun ⟨j, _, i, hi, a, b⟩ => good i (by simpa [b3] using hi) j a b
    simp only [coordinateFirm, desk, Desk.round, n1, n2]
    simp [b1, b2, b4, b5, b6, holder, Gets, noteStep, keptStep, word_val, s0, rebuilt, portions, rebuild, Batch.size, ringBytes, len, l,
      List.take_of_length_le, Except.toBool]
theorem desk2 {g1 e d} : let label := tallyName id 0 0; let g' := digest "seed-engine/chain" (le 2 2 ++ g1); let m := commits label g1 e d
    coordinateFirm B (desk g1 (some 2) pubs [id, g1] log cs p) m =
      (.ok (.replicate 4 (rootOf label g1 m)), desk g' (some 3) pubs [id, g1, g'] (log ++ [m]) m none) := by
  simp [coordinateFirm, desk, Desk.round, Desk.naming, b1, b3, b4, b5, b6, commits, sentFirm, loadAt, commitOf, Except.toBool]
theorem desk3 {g1 e d a b} (he : IsEntry a e) (hd : IsEntry b d) (ne : a ≠ b) :
    let label := tallyName id 0 0; let g' := digest "seed-engine/chain" (le 2 3 ++ g)
    ∃ rest, coordinateFirm B (desk g (some 3) pubs [id, g1, g] log (commits label g1 e d) p) [e, d, d, d] =
      (.ok ((d ++ (d ++ d)) :: rest), desk g' none pubs [id, g1, g, g'] (log ++ [[e, d, d, d]]) (commits label g1 e d) (some false)) := by
  simp [coordinateFirm, desk, Desk.round, Desk.naming, b1, b3, b4, b5, b6, sentFirm, loadAt, he.reads.1, hd.reads.1, listed_is he hd, ne, Desk.others,
    List.range_succ, Except.toBool]

end Refine.SeedEngineFirm.Met.Plays
