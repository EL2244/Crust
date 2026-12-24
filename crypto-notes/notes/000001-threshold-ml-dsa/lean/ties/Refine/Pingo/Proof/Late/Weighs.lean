import Refine.Pingo.Statement.Late
import Refine.Pingo.Proof.Entries
import Pingo.Relation.Proof.Affine
import Pingo.Relation.Proof.Batch
import Pingo.Squares.Proof.Meets
/-! # The error of the late claim -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Finset
open _root_.Pingo.Relation (Shared Rule)
namespace Late
theorem shifted (r P) (s : Shared F) (ρ x) (w : ℕ → F) : let g := Folding.claimOf r P s x (w ·); let c := claimOf r P s ρ x w
    ∑ i ∈ range 512, c.X i * c.Y i - c.Z = ∑ i ∈ range 512, g.X i * g.Y i - g.Z -
      (∑ l ∈ range 16, (least l : F) * g.X (405 + l)) * g.Y 434 + w 37 * (∑ l : Fin 16, g.X (405 + l) * ρ l - s.later .radius) := by
  intro g c
  generalize hl : ∑ l ∈ range 16, (least l : F) * g.X (405 + l) = lo
  have e : ∀ i, c.X i * c.Y i = g.X i * g.Y i - (if i = 434 then lo * g.Y 434 else 0) +
      if 405 ≤ i ∧ i < 421 then w 37 * (g.X i * (List.ofFn ρ)[i - 405]!) else 0 := fun i => by
    show (if i = 434 then g.X i - ∑ l ∈ range 16, (least l : F) * g.X (405 + l) else g.X i) *
      (if 405 ≤ i ∧ i < 421 then g.Y i + w 37 * (List.ofFn ρ)[i - 405]! else g.Y i) = _
    rw [hl]
    by_cases a : i = 434
    · subst a; simp only [if_true, show ¬ (405 ≤ 434 ∧ 434 < 421) by omega, if_false]; ring
    · rw [if_neg a, if_neg a]; split_ifs <;> ring
  have s1 : ∑ i ∈ range 512, (if i = 434 then lo * g.Y 434 else 0) = lo * g.Y 434 := by rw [sum_ite_eq']; simp
  have s2 : ∑ i ∈ range 512, (if 405 ≤ i ∧ i < 421 then w 37 * (g.X i * (List.ofFn ρ)[i - 405]!) else 0) =
      w 37 * ∑ l : Fin 16, g.X (405 + l) * ρ l := by
    rw [← sum_filter, show (range 512).filter (fun i => 405 ≤ i ∧ i < 421) = Ico 405 421 by ext i; simp; omega, sum_Ico_eq_sum_range, mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun l => w 37 * (g.X (405 + l) * (List.ofFn ρ)[405 + l - 405]!))]
    exact sum_congr rfl fun l _ => by rw [Nat.add_sub_cancel_left, getElem!_pos _ _ (by simp), List.getElem_ofFn]
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_sub_distrib, s1, s2]
  show _ - (g.Z + w 37 * s.later .radius) = _
  ring

theorem weighed (r P) (s : Shared F) (ρ x) (w : ℕ → F) : let c := claimOf r P s ρ x w
    Folding.dot 512 c.X c.Y - c.Z = ∑ q : Rule, w q.index * (q.sign * (leftOf r P s q - Relation.right r P s q)) +
      w 37 * (∑ l, s.e l * ρ l - s.later .radius) := by
  intro c
  have e := shifted r P s ρ x w
  obtain ⟨h, hh⟩ : ∃ h, h = Folding.claimOf r P s x (w ·) := ⟨_, rfl⟩
  have ix (q : Rule) : (Fin.ofNat 37 q.index).val = q.index := Nat.mod_eq_of_lt (by cases q <;> simp only [Rule.index] <;> omega)
  have batch : ∑ i ∈ range 512, h.X i * h.Y i - h.Z = ∑ q : Rule, w q.index * (q.sign * Relation.residue r P s q) := by
    have e : ∑ i ∈ range 512, h.X i * h.Y i = ∑ p, Relation.X P s x p * Relation.Y P s (fun q => w q.index) p :=
      (Fin.sum_univ_eq_sum_range (fun i => h.X i * h.Y i) 512).symm.trans (sum_congr rfl fun p _ => by simp only [hh, Folding.claimOf, dif_pos p.2, ix])
    have z : h.Z = Relation.Z r P s fun q => w q.index := by simp only [hh, Folding.claimOf, ix]
    rw [e, z]
    exact Relation.batch_holds.2 F r P s _ x
  have y1 : h.Y 434 = 4 * w 1 * (s.lastRank - s.rank P) := by
    simp only [hh, Folding.claimOf, Relation.Y]
    simp [Relation.ys, -List.ofFn_succ, Rule.index, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  have x1 (l : Fin 16) : h.X (405 + l) = s.e l := by
    have := l.2
    simp only [hh, Folding.claimOf, Relation.X, dif_pos (show 405 + l.val < 512 by omega), Relation.xs, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [-List.ofFn_succ]; omega), List.getElem?_append_left (by simp [-List.ofFn_succ]; omega),
      List.getElem?_append_right (by simp [-List.ofFn_succ])]
    simp [-List.ofFn_succ]
  have lo : ∑ l ∈ range 16, (least l : F) * h.X (405 + l) = ∑ l : Fin 16, s.e l * least l := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => (least l : F) * h.X (405 + l)) 16]
    exact sum_congr rfl fun l _ => by rw [x1, mul_comm]
  simp only [← hh, batch, lo, y1, x1] at e
  rw [Folding.dot, e, Relation.sum_rule, Relation.sum_rule]
  simp only [Relation.residue, leftOf, Relation.left, Rule.sign, Rule.index]
  ring

theorem weighs : Weighs := ⟨weighed, fun r P x ρ hr hx s hs y w => by
  obtain ⟨s1, s2, s3⟩ := Squares.Secrets.shell_mem x P
  obtain ⟨k4, k5⟩ := x.rank_mem P
  have t : ∀ l < 16, (Scores.start l : ℤ) - least l ≤ 2 ^ 30 := by decide +kernel
  have t := t _ s1
  have all : (∀ q, leftOf r P s q = Relation.right r P s q) ∧ ∑ l, s.e l * ρ l = s.later .radius := by
    unfold entriesOf Squares.Secrets.entries at hs
    dsimp only at hs
    generalize ha : (x.rank P - least (x.shell P)) * (Scores.start (x.shell P) - 1 - x.rank P) = a at hs
    have a0 : 0 ≤ a := ha ▸ mul_nonneg (by unfold least; omega) (by omega)
    have a1 : a < 2 ^ 62 := by rw [← ha]; unfold least at t ⊢; nlinarith
    have u := (Squares.fourSquares (4 * a + 1) (by omega) (by omega) (by omega)).1.1
    generalize Squares.four _ = v at hs u
    split_ifs at hs with c p
    any_goals cases hs
    have m := (Squares.meets_proof r P x hr hx p).1
    refine ⟨fun q => ?_, ?_⟩
    · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | l | l
      · exact m .r1
      rotate_left
      · exact m .r4
      · exact m .r5
      · exact m .r6
      · exact m .r7
      · exact m .r8
      · exact m .r9
      · exact m (.r2 l)
      · exact m (.r10 l)
      refine .trans ?_ u.symm
      show 4 * (((x.filled r P).rank P - ∑ l : Fin 16, (x.filled r P).e l * least l) * ((x.filled r P).lastRank - (x.filled r P).rank P)) + 1 = _
      rw [Squares.Secrets.filled_rank, Shared.lastRank, Squares.Secrets.sum_e fun l => Scores.start l - 1, ← ha]
      simp only [Squares.Secrets.sum_e least]
    · refine .trans ?_ c
      rw [← Squares.Secrets.sum_e (x := x) (r := r) (P := P) fun l => (List.ofFn ρ)[l]!]
      exact sum_congr rfl fun l _ => by rw [getElem!_pos _ _ (by simp), List.getElem_ofFn]; rfl
  have e (l : Fin 16) : (s.map (Int.cast : ℤ → F)).e l = (s.e l : ℤ) := by
    refine Fin.cases ?_ (fun l => rfl) l
    simp [Shared.e, Shared.map]
  have mp := (Relation.maps_holds ℤ F (Int.castRingHom F) r P s 0 0).1
  refine sub_eq_zero.1 ((weighed r P _ _ y w).trans ?_)
  rw [sum_eq_zero fun q _ => ?_, show (s.map (Int.cast : ℤ → F)).later .radius = (s.later .radius : ℤ) from rfl, ← all.2]
  · simp [e]
  have : leftOf r P (s.map Int.cast) q = ((leftOf r P s q : ℤ) : F) := by
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | l | l
    · exact (mp .r1).1
    rotate_left
    · exact (mp .r4).1
    · exact (mp .r5).1
    · exact (mp .r6).1
    · exact (mp .r7).1
    · exact (mp .r8).1
    · exact (mp .r9).1
    · exact (mp (.r2 l)).1
    · exact (mp (.r10 l)).1
    simp only [leftOf, e, Shared.lastRank, Shared.rank]
    push_cast
    rfl
  rw [this, show Relation.right r P (s.map Int.cast) q = ((Relation.right r P s q : ℤ) : F) from (mp q).2, all.1, sub_self, mul_zero, mul_zero]⟩

end Late
end Refine.Pingo
