import Gyre.Party.Many.Proof.SeedFresh
/-! # What a disclosed seed opens -/
noncomputable section
namespace Gyre.Party.Many.Seeds
open Common Classical Finset Member Gyre.Party.Seeds
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open scoped ENNReal
variable {p : Setup} {κ : Fixed} {ids : Fin p.N → Seed}

def cellOf (x : Pr p) (i : ℕ) : Bytes := List.ofFn x.member.2.seed ++ (x.member.1.batch.sid ++ word x.member.1.me) ++ word i
theorem cell_len {x : Pr p} (h : x.member.1.batch.sid.length = 64) (i) : (cellOf x i).length = 104 := by
  simp only [cellOf, List.length_append, List.length_ofFn, word_len, h]
theorem cell_take {x : Pr p} (h : x.member.1.batch.sid.length = 64) (i) :
    (cellOf x i).take 100 = List.ofFn x.member.2.seed ++ x.member.1.batch.sid ++ word x.member.1.me ∧ (cellOf x i).drop 100 = word i := by
  have : (List.ofFn x.member.2.seed ++ (x.member.1.batch.sid ++ word x.member.1.me)).length = 100 := by
    simp only [List.length_append, List.length_ofFn, word_len, h]
  exact ⟨by rw [cellOf, List.take_left' this, List.append_assoc], List.drop_left' this⟩
theorem opened_some {s : Drawn.State p} {l b v} (h : Drawn.opened κ ids s l b = some v) : ∃ (n : ℕ) (x : Pr p) (i : ℕ) (j : Fin p.N), s.procs[n]? = some x ∧
    Shown x.member.1 ∧ party κ (publics κ ids) x.record i = some j ∧ b = cellOf x i ∧ v = if l = .dealtKey then x.member.2.keys j else x.member.2.coins j := by
  obtain ⟨h, c⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨n, hx⟩ := List.getElem?_of_mem hx
  split at h <;> [skip; cases h]
  split at h <;> [skip; cases h]
  rename_i r hr c'; obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨n, x, _, j, hx, ⟨r, hr, c'.1⟩, hj, ?_, rfl⟩
  simp only [decide_eq_true_eq] at c
  rw [cellOf, ← List.append_assoc, ← c'.2, word_number (by simp [c.2]), List.take_append_drop]
theorem opened_none {s : Drawn.State p} {l i j} {n : ℕ} {x} (hl : l = .dealtKey ∨ l = .spareCoins) (hx : s.procs[n]? = some x) (sh : Shown x.member.1)
    (f : Fine x) (hj : party κ (publics κ ids) x.record i = some j) : Drawn.opened κ ids s l (cellOf x i) ≠ none := fun h => by
  have ln := (f.fit.dealt (not_waits.1 (shown_dealt sh))).2.2
  have := all_le f.small (party_mem hj)
  rw [Drawn.opened, Option.filter_eq_none_iff] at h
  obtain ⟨r, hr, hv⟩ := sh
  generalize hf : List.findSome? _ s.procs = o at h
  cases o with
  | some v => exact h v rfl (by simp [hl, cell_len ln])
  | none =>
    have := List.findSome?_eq_none_iff.1 hf x (List.mem_of_getElem? hx)
    simp only [hr, hv, show 32 + 64 + 4 = 100 from rfl, (cell_take ln i).1, (cell_take ln i).2, and_self, if_true,
      number_word (show i < 2 ^ 32 by omega), hj] at this
    cases this
theorem opened_reseed {f : ℕ → Seed32} {s : Drawn.State p} (h : ∀ (n : ℕ) y, s.procs[n]? = some y → ¬ Waits y.member.1 → f n = y.member.2.seed) (l b) :
    Drawn.opened κ ids (reseed f s) l b = Drawn.opened κ ids s l b := by
  unfold Drawn.opened reseed
  congr 1
  refine findSome_mapIdx _ _ _ _ fun n y hy => ?_
  dsimp only
  split <;> rename_i r hr
  · have : ¬ Waits y.member.1 := fun ⟨b, e⟩ => by simp [e] at hr
    rw [h n y hy this]
  · rfl
theorem reply_reseed {f : ℕ → Seed32} {s : Drawn.State p} (h : ∀ (n : ℕ) y, s.procs[n]? = some y → ¬ Waits y.member.1 → f n = y.member.2.seed)
    (G : Table) (x) : Drawn.reply κ ids G (reseed f s) x = Drawn.reply κ ids G s x := by
  obtain ⟨l, b⟩ := x; cases l <;> simp only [Drawn.reply, opened_reseed h]
end Gyre.Party.Many.Seeds
