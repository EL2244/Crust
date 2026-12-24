import Refine.SeedEngine.Statement.LinkChecked
import Refine.SeedEngine.Proof.Honest.LinkGap
/-! # The link, as the check reads it -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Joined
open Aeneas Aeneas.Std Rust seed_engine Finset Classical Function
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open Refine.SeedEngine.Batch.Proof.Link
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf hat AcceptsAt extend extendIndex)
open Common (Bytes)
variable {P : Plan} {x v : Mem} {d : Dealer} {y : Linked} {χ : ℕ → Expo} {g : Bytes}

theorem rowsInLines : RowsInLines := by
  intro P y g χ v ha d hd L L' a0 b0 a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 x
  obtain ⟨e1, e2, e3, e4⟩ := rows_at (y := y) (g := g) (χ := χ) ha hd v
  refine and_congr ?_ (Eq.congr_left ?_)
  · rw [e1, e2, e3]
    simp only [rowOf, Vec.mul, Vec.k.injEq, List.zipWith_map, List.zipWith_self, List.map_inj_left, List.mem_range]
    refine forall₂_congr fun i hi => ?_
    simp [Check.row, Check.plain, Check.entry, Check.checkK, a0, a1, a2, a3, a4, a5, x, e1, e2, e3, rowOf, Vec.ks, List.getD_eq_getElem?_getD, hi,
      ← sub_eq_add_neg, sub_eq_zero]
  · rw [e4, Vec.ks, list_range]
    refine sum_congr rfl fun s hs => ?_
    simp [Check.row, Check.plain, Check.entry, Check.checkK, b0, b1, b2, b3, b4, b5, x, e4, Vec.ks, List.getD_eq_getElem?_getD, mem_range.1 hs]

theorem gapVanishes : GapVanishes := by
  intro P y x v S f κ h ht hs hd hu On hν h1 hw
  obtain ⟨z0, z1⟩ := gap_zero (y := y) h1 (fun i hi w c => (hw i hi w c).2) h ht hs hd
  refine ⟨fun H => ⟨fun j _ => by simp [linkGap, Vec.fs], fun s _ => gapOf P y v s, fun i hi => ⟨z0 H, fun s hs => ?_⟩⟩,
    fun H => ⟨fun j _ => by simp [linkGap, Vec.ts], fun s _ => gapOfP P y v s, fun i hi => ⟨z1 H, fun s hs => ?_⟩⟩⟩ <;>
    obtain rfl : i = 0 := by omega
  · refine (gapShares hu (fun d c w e i => ((hν d c w e).2.2 i).2.2) (fun i hi w c a => ((hw i hi w c).1.2.2 a).2.2) s).congr
      (fun j _ => ?_) rfl
    simp [linkGap, Vec.fs, List.getD_eq_getElem?_getD, hs]
  · refine (gapSharesP hu (fun d c w e => shares_tens (hν d c w e)) (fun i hi w c => shares_tens (hw i hi w c).1) s).congr
      (fun j _ => ?_) rfl
    simp [linkGap, Vec.ts, List.getD_eq_getElem?_getD, hs]

theorem filter_one {α : Type} (f : α → ℕ) : ∀ {l : List α}, (l.map f).Nodup → ∀ {a}, a ∈ l → l.filter (f · = f a) = [a]
  | b :: l, h, a, ha => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | c
    · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2 fun x hx e => h.1 (List.mem_map.2 ⟨x, hx, by simpa using e⟩)]
    · rw [List.filter_cons_of_neg (by simpa using fun e => h.1 (List.mem_map.2 ⟨a, c, e.symm⟩)), filter_one f h.2 c]
theorem dealsOnce : DealsOnce := fun P h d hd f x => by rw [asDealer, filter_one (·.owner.val) h hd]; rfl

end Joined
theorem rowsInLines_holds : RowsInLines := Joined.rowsInLines
theorem gapVanishes_holds : GapVanishes := Joined.gapVanishes
theorem dealsOnce_holds : DealsOnce := Joined.dealsOnce
theorem linkChecked_holds : LinkChecked := ⟨rowsInLines_holds, gapVanishes_holds, dealsOnce_holds⟩

end Refine.SeedEngine.Batch.Proof
