import Refine.SeedEngineFirm.Proof.HonestSearch.Base
import Refine.SeedEngineFirm.Proof.Dispute.Bounds.Steps
import Refine.SeedEngineFirm.Proof.Honest.Blame
import Refine.SeedEngineFirm.Proof.Honest.Fit
/-! # The step on a key names no honest holder -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)

theorem bits_sum : ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ j, (l.map (2 ^ ·)).sum.testBit j ↔ j ∈ l := fun {l} h j => by
  rw [← List.sum_toFinset _ (h.imp ne_of_lt), ← List.mem_toFinset, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
/-- The members of a named set, in order. -/
theorem listed_names (U : ℕ) (p : ℕ → Prop) : listed (names U p) = ((listed U).zipIdx.filter fun a => p a.2).map (·.1) := by
  have s : (((listed U).zipIdx.filter fun a => p a.2).map (·.1)).Pairwise (· < ·) :=
    (listed_sorted U).sublist (by simpa using (List.filter_sublist (l := (listed U).zipIdx)).map (·.1))
  refine List.Pairwise.eq_of_mem_iff (listed_sorted _) s fun j => ?_
  rw [mem_listed, names, show (fun a : ℕ × ℕ => 2 ^ a.1) = (2 ^ ·) ∘ (·.1) from rfl, ← List.map_map, bits_sum s]
  refine ⟨(·.2), fun m => ⟨?_, m⟩⟩
  obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
  exact (mem_listed.1 (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 ma).1)).1
/-- The points of 32 bytes stand in the order of their holders. -/
theorem point_at : ∀ (l : List ℕ) (y : List (Option Bytes)) (n : ℕ) (f : ℕ → Option Bytes), l.length = y.length → (∀ i < y.length, f (n + i) = y[i]!) →
    ∀ j x, j ∈ l → y[l.idxOf j]? = some (some x) → x.length = 32 → (y.reduceOption.filter (·.length = 32))[
      (((l.zipIdx n).filter fun a => ∃ z ∈ f a.2, z.length = 32).map (·.1)).idxOf j]! = x
  | [], _, _, _, _, _, _, _, m, _, _ => by simp at m
  | a :: l, [], _, _, h, _, _, _, _, _, _ => by simp at h
  | a :: l, z :: y, n, f, h, hf, j, x, m, e, lx => by
    have f0 : f n = z := by simpa using hf 0 (by simp)
    have ih := point_at l y (n + 1) f (by simpa using h) fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1] using hf (i + 1) (by simpa using hi)
    by_cases c : a = j
    · subst c
      obtain rfl : z = some x := by simpa using e
      simp [f0, lx]
    · have k := ih j x (by simpa [Ne.symm c] using m) (by simpa [List.idxOf_cons, c] using e) lx
      cases z with
      | none => simpa [f0] using k
      | some w => by_cases g : w.length = 32 <;> simpa [f0, g, List.idxOf_cons, c] using k

theorem _root_.Refine.SeedEngineFirm.Proof.keySpared_holds : KeySpared := by
  intro R T _ C v setup seed A k kid log W board q a b U answers hA O ok hw hq hp hc hy V e
  have hn := hA.1.2.2.1
  have w := ok.wait
  simp only [hw] at w
  unfold take at e
  dsimp only at e
  split at e
  · simp [stop] at e
  next g =>
  have lu : answers.length = (members U).card := by by_contra c; exact g (.inl c)
  have hU : U < 2 ^ v.P.terms.n.val := by by_contra c; exact g (.inr (not_lt.1 c))
  simp only [hw, stop] at e
  have miss : ∀ p : ℕ → Prop, (∀ l ∈ members U ∩ members A, ¬ p ((listed U).idxOf l)) → Disjoint (members (names U p)) (members A) := fun p h =>
    Finset.disjoint_left.2 fun l m m' => let t := names_bit (mem_members.1 m).2
      h l (Finset.mem_inter.2 ⟨mem_members.2 (mem_listed.1 t.1), m'⟩) t.2
  have at' : ∀ l ∈ members U ∩ members A, answers[(listed U).idxOf l]! = some (kBytes (keyPoint (k l) kid q.set)) := fun l m => by
    simp [hy l m]
  have bad := miss (fun j => ∃ y ∈ answers[j]!, y.length ≠ 32) fun l m => by simp [at' l m, kBytes]
  have late := miss (answers[·]! = none) fun l m => by simp [at' l m]
  have true' : ∀ e ∈ [a, b], e.by' ∈ members A → e.values = Honest.trueValue v.P.terms setup kid seed q := fun e m mA => by
    obtain ⟨c, o, cr, me, su, pa, co, tr⟩ := hc e m mA
    simp only [Truthful, hw] at tr
    obtain ⟨mq, own⟩ := tr.2 e m
    obtain ⟨key, mk, ev⟩ := own me.symm
    obtain ⟨-, kt, km, -⟩ := O.2 _ mA
    rw [ev, su, Honest.trueValue, ← (Proof.keysShared _ _ _ _ _ kid O _ hq).2 _ mA (mem_members.1 mq).2]
    congr 1
    rcases List.mem_append.1 mk with mk | mk
    · rw [co, cr.covers, List.zip_map_right] at mk
      obtain ⟨⟨x, y⟩, mz, ez⟩ := List.mem_map.1 mk
      obtain rfl : x = y := by rw [List.zip_eq_zipWith, List.zipWith_self] at mz; obtain ⟨_, -, h⟩ := List.mem_map.1 mz; cases h; rfl
      cases ez; rfl
    · obtain ⟨l, ml, el⟩ := List.mem_map.1 mk
      obtain ⟨e1, e2⟩ := Prod.mk.inj el
      have bl := (mem_listed.1 ml).2
      have ln : l < v.P.terms.n.val := by
        by_contra c
        rw [Nat.testBit_lt_two_pow (hp.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.1 c)))] at bl; cases bl
      have ne : l ≠ e.by' := fun h => by
        have one : ∀ x ∈ [a, b], x.by' = e.by' + 1 := fun x mx => by
          have := (mem_members.1 (tr.2 x mx).1).2
          rw [← e1, me, h, ← two_mul, ← pow_succ', Nat.testBit_two_pow] at this
          simpa [eq_comm] using this
        exact tr.1 ((one a (by simp)).trans (one b (by simp)).symm)
      rw [← e2, pa l ln, cr.pairs, byPair, getElem!_pos _ l (by simp [kt, ln]), List.getElem_map, List.getElem_range, if_pos ⟨bl, by rwa [km]⟩, km, ← e1, me]
  unfold onKey at e
  dsimp only at e
  split at e
  · next S eS =>
    obtain rfl := Next.named.inj (e.resolve_right nofun)
    have held := names_lt hn hU fun j => ∃ y ∈ answers[j]!, y.length = 32
    have sp := (Proof.keySpares _ setup seed A k kid q [a, b] _ (answers.reduceOption.filter (·.length = 32)) hA O hq held
      (fun e m => by rcases List.mem_pair.1 m with rfl | rfl; exacts [w.2.1, w.2.2]) fun l m => by
        obtain ⟨m1, m2⟩ := Finset.mem_inter.1 m
        have t := names_bit (mem_members.1 m1).2
        rw [listed_names]
        exact point_at _ answers 0 (answers[·]!) ((listed_length U).trans lu.symm) (fun i _ => by rw [zero_add]) l _ t.1
          (hy l (Finset.mem_inter.2 ⟨mem_members.2 (mem_listed.1 t.1), m2⟩)) (by simp [kBytes])).2.1 S eS
    refine Finset.disjoint_left.2 fun l m mA => ?_
    have bit := (mem_members.1 m).2
    rw [Nat.testBit_or, Bool.or_eq_true] at bit
    rcases bit with c | c
    · have ln : l < v.P.terms.n.val := by
        by_contra g
        have := (mem_members.1 mA).2
        rw [Nat.testBit_lt_two_pow (hA.2.2.1.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.1 g)))] at this; cases this
      obtain ⟨x, mx, rfl, ne⟩ := (sp l ln).2 mA c
      exact ne (true' x mx mA)
    · exact Finset.disjoint_left.1 bad (mem_members.2 ⟨(mem_members.1 m).1, c⟩) mA
  · split at e
    · exact Next.named.inj (e.resolve_right nofun) ▸ bad
    split at e
    · exact Next.late.inj (e.resolve_left nofun) ▸ late
    · simp at e

end Refine.SeedEngineFirm.Dispute
