import Refine.SeedEngineFirm.Witness.Last.Play
/-! # The values of the wires, the commit of the check, and the reveal -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Last
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Fit
open Met.Plans Honest
open Met.Plays (noteStep bundle1 m15 nothing IsEntry digest_length)
open Met.Whole (Mine zero asked)
open Honest.Whole (drawn_shared kitB)
open seed_engine.firm.crew (Crew)
variable {aes : Cipher} {k : ℕ → keys.Keys} {id setup : Bytes} {seed : ℕ → Bytes} {e : ℕ → Vec} {D : Desk}

theorem keys_exist : ∃ setup seed k, ∃ c : ℕ → Crew, OneSetup G.terms setup seed (preparers G) k ∧ ∀ j < 4, Either (k j) ∧ Mine (k j) j ∧
    (k j).«name» = (k 0).«name» ∧ IsCrew (k j) (bytes zero.val) 15 (c j) := Whole.keys_exist
/-- Points share one value at most. -/
theorem unique {ring c s y v v'} (hr : ring = .K ∨ ring = .Bit) (a : Shared G ring c s 15 1 y v) (b : Shared G ring c s 15 1 y v') : v = v' := by
  have lt j (hj : j ∈ members 15) : j < G.terms.n.val := mem15.1 hj
  have q := fun a ha b hb => apartE firmG.terms (lt a ha) (lt b hb)
  have n : 1 < (members 15).card := by simp [m15]
  have has {v} (h : Values ring c v) : v.Has ring c := (Round.Values.told (m := deg G) h (by rcases hr with rfl | rfl; exacts [okK, okBit])).has
    firmG.toFramed.degree
  let L := Round.lensK firmG.terms hr
  exact L.ext (has a.1) (has b.1) fun i hi => (((L.shared _ _ _ _ _ _ a).2 i hi).interp q n).symm.trans (((L.shared _ _ _ _ _ _ b).2 i hi).interp q n)
/-- The points of the source share the value that holder 0 knows. -/
theorem source (O : OneSetup G.terms setup seed (preparers G) k) :
    Shared G .Bit 1 0 15 1 (fun j => (base aes (k j) id).points 0) ((base aes (k 0) id).values 0) := by
  have n := c7.2.2.1
  have v := (Proof.drawsShare aes G setup seed _ k id (fun r => (region G r).stream = .Source) (fun _ => nothing) firmG O 0 (by simp [sizes]) _ _
    (by rw [n]; rfl) (by simp [c7, word_val])).2.2 0 (mem15.2 (by decide)) (by simp [c7, word_val, Owns])
  have s := drawn_shared (aes := aes) (rid := id) (w := 0) firmG O (by simp [sizes]) (by rw [n]; rfl) fun j _ => base_eq.1
  rw [← show _ = allPieces aes G.terms setup seed id _ _ _ _ from v] at s
  simpa [base, Batch.drawn, drawnOn, c7, one, word_val, c1, Plans.four] using s
theorem carries {w v} (h : w < 5) : Honest.Carries (table aes k id e) G w v ↔ Shared G (node G w).ring 1 0 15 1 (fun j => pts aes (k j) id (e 4) w) v := by
  rw [Honest.Carries, if_neg (notLast w)]
  interval_cases w <;> simp [c7, one, c1, Plans.four, word_val, table]
theorem valued (O : OneSetup G.terms setup seed (preparers G) k) : Valued (table aes k id e) G := fun w hw v h => by
  rw [sizes.2.1] at hw
  rw [carries hw] at h
  have r : (node G w).ring = .K ∨ (node G w).ring = .Bit := by interval_cases w <;> simp [c7, one]
  by_cases c : 2 ≤ w
  · exact ((if_neg (by omega)).trans (if_pos ⟨c, hw⟩)).trans (unique r (epsilon_spec ⟨v, h⟩) h)
  · refine unique r ?_ h
    interval_cases w <;> simpa [c7, one, table, pts] using source O
theorem givenOn (O : OneSetup G.terms setup seed (preparers G) k) : GivenOn (table aes k id e) G := by
  simpa [GivenOn, SharedIn, c1, c7, one, Plans.four, sizes, table, pts] using source O
theorem bit (O : OneSetup G.terms setup seed (preparers G) k) : ∃ b, (base aes (k 0) id).values 0 = .k [bitK b] := by
  obtain ⟨⟨a, l⟩, h⟩ := (kitB firmG.terms).values.1 (source (aes := aes) (id := id) O).1
  obtain ⟨u, c⟩ := List.length_eq_one_iff.1 l
  obtain ⟨b, rfl⟩ := h u (show u ∈ Vec.ks _ by simp [c])
  exact ⟨b, c ▸ a⟩
theorem square (b : Bool) : bitK b * bitK b + bitK b = 0 := by cases b <;> simp [bitK, CharTwo.add_self_eq_zero]
theorem claimsTrue (O : OneSetup G.terms setup seed (preparers G) k) : ClaimsTrue (table aes k id e) G := by
  simp only [ClaimsTrue, c4, List.mem_singleton, forall_eq]
  intro u h i hi
  obtain ⟨a, b, -⟩ := h i hi
  obtain ⟨x, ex⟩ := bit (aes := aes) (id := id) O
  obtain rfl | rfl : i = 0 ∨ i = 1 := by simpa [order] using a
  · exact (b keptStep (by simp [steps]) (by simp [c7, Honest.Repeats, keptLine, keptStep, Build.Rowed])).elim
  · simp [c7, claimLine, bitForm, ringOf, fieldK, Check.checkK, Field.on, Check.row, Check.plain, Check.entry, vec_val, word_val, Table.mem, table, ex,
      Vec.ks, square]

/-! ## The tally -/
/-- The coordinator answers any four commits with their root. -/
theorem desk2 (n : D.next = some 2) (v : D.views = [id, D.g]) (f : ℕ → Bytes) (l : ∀ j, (f j).length = 64) :
    let M := (listed (preparers G)).map f; let g := digest "seed-engine/chain" (le 2 2 ++ D.g)
    coordinateFirm G D M = (.ok ((listed (preparers G)).map fun _ => rootOf (tallyName id 0 0) D.g M),
      { D with g, next := some 3, views := [id, D.g, g], log := D.log ++ [M], commits := M, passed := none }) := by
  simp [coordinateFirm, n, v, Desk.round, Desk.naming, c1, c3, c4, c5, c6, l15, sentFirm, loadAt, l, Except.toBool]

theorem passesMet : PassesMet := fun W => by
  obtain ⟨setup, seed, k, c, O, H⟩ := keys_exist
  obtain ⟨X, A, L⟩ : Lawful default := Witness.aligned _
  generalize (default : Cipher) = aes at A
  obtain ⟨id, key, u, D, m, e, sent, -, -, n, v, -, h, play⟩ := commits W A L O H
  have cv j hj := (h j hj).1.covers (H j hj).2.1 (.inr rfl)
  obtain ⟨⟨x, ex, last⟩, -⟩ := (play.reply (desk2 n v _ fun _ => digest_length ..) (fun j hj => ⟨by
    rw [at_rank _ hj]; exact take2 (H j hj).2.1 (digest_length ..), cv j hj⟩) fun _ => ⟨rfl, rfl⟩).send
      (fun j hj => ⟨send3 (H j hj).2.1 (h j hj).1.4, cv j hj⟩) fun _ => ⟨rfl, rfl⟩
  exact ⟨aes, G, 0, k, _, x, _, _, ⟨X, A, L⟩, mixed, ⟨⟨⟨_, _, O⟩, fun j hj => (H j (mem15.1 hj)).1⟩, slotted, last⟩, sited,
    fun j hj => by rw [ex j (mem15.1 hj), c1.1]; rfl, valued O, givenOn O, claimsTrue O, by simp [TiesTrue, sizes]⟩

end Refine.SeedEngineFirm.Met.Last
