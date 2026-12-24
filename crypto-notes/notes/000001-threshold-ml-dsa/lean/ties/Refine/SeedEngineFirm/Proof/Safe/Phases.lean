import Refine.SeedEngineFirm.Proof.Safe.Take
/-! # Firm parties: the rules of the phases -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {x : Member} {aes : Cipher} {k : keys.Keys}

theorem bind_ok {α β : Type} {a : Halts α} {f : α → Halts β} {b} (h : a >>= f = .ok b) : ∃ r, a = .ok r ∧ f r = .ok b := by
  cases a with
  | ok r => exact ⟨r, rfl, h⟩
  | error _ => cases h
theorem reveal_once {b y} (h : x.reveal = (.ok b, y)) : (∃ p ∈ x.tally, p.root.isSome ∧ p.entry = b) ∧ y.reveal.1 = .error .Order := by
  unfold Member.reveal at h
  split at h
  swap
  · cases h
  rename_i p e
  split at h <;> cases h
  rename_i c
  exact ⟨⟨p, e, c.1, rfl⟩, by simp [Member.reveal]⟩
/-- A reply locks only by the pass of a tally. -/
theorem taken_locks {b a} (p : x.phase = .Working) (h : x.taken b = .ok a) (l : a.2.phase = .Locked) :
    x.plan.run = false ∧ ∃ c, revealIn x.plan (x.done + 1) = some c ∧ a.2.passed[c]? = some true := by
  unfold Member.taken at h
  dsimp only at h
  iterate 3
    split at h
    · cases h; exact nomatch p.symm.trans l
  obtain ⟨o, -, h⟩ := bind_ok h
  generalize hy : Member.takeTail _ _ _ = z at h
  obtain ⟨t, s, f, e, q⟩ := hy ▸ takeTail_keeps _ (x.done + 1) _
  have : a.2.phase = f ∧ a.2.passed = s := by
    split at h
    · cases h; rw [e]; exact ⟨rfl, rfl⟩
    · obtain ⟨r, -, h⟩ := bind_ok h
      cases h; rw [e]; exact ⟨rfl, rfl⟩
  rw [this.1] at l
  rw [this.2]
  rcases q with q | q | q
  exacts [absurd ((l.symm.trans q).trans p) nofun, absurd (l.symm.trans q.1) nofun, q.2]
theorem phases : Phases := fun aes k x => by
  refine ⟨fun _ _ => reveal_once, fun j w => ⟨fun b => by rw [Member.take, if_neg (by simp [j, w])]; rfl, fun l => ?_⟩,
    fun b a n e l => ?_, fun e => ?_⟩
  · simp only [Member.send, j, w, l, false_and, if_false, ite_self]; rfl
  · obtain ⟨-, p⟩ := now_eq n nofun
    obtain ⟨ns, l⟩ := now_eq l nofun
    unfold Member.take at e
    split at e
    swap
    · cases e; exact nomatch p.symm.trans l
    rw [if_neg (by simp [n])] at e
    cases q : x.taken b with
    | error _ => rw [q] at e; cases e
    | ok z =>
      rw [q] at e
      cases e
      dsimp only at l ⊢
      split at l
      · rename_i t
        obtain ⟨_ | _, y⟩ := z <;> exact nomatch (l.symm.trans t).trans p
      · rw [if_neg ‹_›]; exact taken_locks p q l
  · unfold Member.openBatch at e ⊢
    split
    swap
    · rw [if_neg ‹_›] at e; cases e
    rename_i c
    have ns : x.stage ≠ .Stopped := c.2.elim (fun t => (now_eq t nofun).1) fun t => (now_eq t nofun).1
    refine ⟨if_neg ns, rfl, ?_, ?_⟩ <;> rcases c.2 with t | t <;> simp [t]

end Refine.SeedEngineFirm.Proof.Safe
