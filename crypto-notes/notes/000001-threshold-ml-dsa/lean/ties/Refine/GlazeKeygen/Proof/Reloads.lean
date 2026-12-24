import Refine.GlazeKeygen.Proof.Late.Keys
/-! # The string of any run loads -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (take num done need orElse ends within run_bind run_need run_orElse run_ends run_done run_take run_pure run_map run_within)
open Refine.Pingo.Witness (Eats)
open Hon
open Late

namespace Late
theorem took {n s v} (h : (take n s).run = some (.ok v)) : v.1.length = n := by
  rw [run_take] at h
  split at h <;> cases h
  exact List.length_take_of_le ‹_›
theorem needed {c e s v} (h : (need c e s).run = some (.ok v)) : c := by
  rw [run_need] at h
  split at h <;> cases h
  assumption
theorem fold_keeps {σ ι : Type} {f : σ → ι → P σ} {Q : σ → Prop} (h : ∀ a j s v, Q a → (f a j s).run = some (.ok v) → Q v.1) (l : List ι) {a s v}
    (ha : Q a) (e : (l.foldlM f a s).run = some (.ok v)) : Q v.1 := by
  induction l generalizing a s with
  | nil => cases e; exact ha
  | cons j l ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨x, e1, e⟩ := Pingo.Kg.bind_ok e
    exact ih (h _ _ _ _ ha e1) e
/-- What holds of each run that is reached. -/
structure Inv (C : Crypto) (r : Run) : Prop where
  setup : (setup C r.s.desc []).run = some (.ok (r.s, [])) ∧ r.k.c = r.s.c ∧ r.k.i < r.s.c.N ∧ 1 ≤ r.round
  seeds : ∀ H ∈ r.k.held, (r.k.seed H).length = 32
  sid : 2 ≤ r.round → r.k.sid.length = 64
  tossed : 3 ≤ r.round → r.k.salt.length = 64 ∧ r.rho.length = 32 ∧ r.k.Checked
theorem inv {C r} (h : Reached C r) : Inv C r := by
  induction h with
  | first e =>
    unfold begin at e
    obtain ⟨s, e1, e⟩ := Pingo.Kg.bind_ok e
    obtain ⟨_, e2, e⟩ := Pingo.Kg.bind_ok e
    obtain ⟨⟨_, _⟩, -, e⟩ := Pingo.Kg.bind_ok e
    cases e
    have S := setup_ok e1
    refine ⟨⟨S.2.1 ▸ S.2.2.2.2.2.2.2 [], rfl, (needed e2).1, le_rfl⟩, fun H _ => ?_, fun c => absurd c (by decide : ¬ 2 ≤ 1), fun c => absurd c (by decide : ¬ 3 ≤ 1)⟩
    show List.length (ite ..) = 32
    split
    · exact Pingo.Rl.hashed_length ..
    · simp
  | @next r m r' out rest _ e ih =>
    unfold Run.reply at e
    split at e
    · rw [← bind_pure_comp] at e
      replace e := Pingo.Kg.bind_ok e
      obtain ⟨⟨⟨x, o⟩, m'⟩, e, e'⟩ := e
      cases e'
      split at e
      · rename_i c
        unfold Run.compare at e
        obtain ⟨l, -, e⟩ := Pingo.Kg.bind_ok e
        obtain ⟨⟨⟨σ, got⟩, s⟩, e1, e⟩ := Pingo.Kg.bind_ok e
        obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
        cases e
        refine ⟨⟨ih.setup.1, ih.setup.2.1, ih.setup.2.2.1, Nat.le_add_left ..⟩, ?_, fun _ => Pingo.Rl.hashed_length .., fun g => absurd g (by simp [c])⟩
        refine fold_keeps (Q := fun a : (ℕ → Bytes) × List (Bytes × Bytes) => ∀ H ∈ r.k.held, (a.1 H).length = 32) ?_ _ ih.seeds e1
        intro a j s v ha e H hH
        obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
        obtain ⟨x, e2, e⟩ := Pingo.Kg.bind_ok e
        obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
        obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
        obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
        cases e
        dsimp only
        split
        · rename_i g
          have := List.idxOf_lt_length_iff.2 g
          rw [slice, List.length_take, List.length_drop, xor_length, took e2]; omega
        · exact ha H hH
      · split at e
        · rename_i c
          unfold Run.commit at e
          obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
          obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
          obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
          obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
          obtain ⟨_, e1, e⟩ := Pingo.Kg.bind_ok e
          obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
          cases e
          exact ⟨⟨ih.setup.1, ih.setup.2.1, ih.setup.2.2.1, Nat.le_add_left ..⟩, ih.seeds, fun _ => ih.sid c.ge, fun _ =>
            ⟨by simp [toss, Pingo.Rl.hashed_length], by simp [toss, Pingo.Rl.hashed_length], needed e1⟩⟩
        · have := ih.setup.2.2.2
          unfold Run.open at e
          obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
          obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
          obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
          obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
          cases e
          exact ⟨⟨ih.setup.1, ih.setup.2.1, ih.setup.2.2.1, Nat.le_add_left ..⟩, ih.seeds, fun _ => ih.sid (by omega), fun _ => ih.tossed (by omega)⟩
    · rw [← bind_pure_comp] at e
      obtain ⟨y, -, e⟩ := Pingo.Kg.bind_ok e
      cases e
end Late

theorem reloads : Reloads := by
  intro C r m record stored sig rest cert hr e hc hv
  have I := inv hr
  unfold Run.reply at e
  split at e
  · rw [← bind_pure_comp] at e
    obtain ⟨y, -, e⟩ := Pingo.Kg.bind_ok e
    cases e
  rename_i c
  rw [← bind_pure_comp] at e
  replace e := Pingo.Kg.bind_ok e
  obtain ⟨⟨z, m'⟩, e, e'⟩ := e
  obtain ⟨rfl, rfl⟩ : z = (record, stored, sig) ∧ m' = rest := by cases e'; exact ⟨rfl, rfl⟩
  unfold Run.certify at e
  obtain ⟨b, e1, e⟩ := Pingo.Kg.bind_ok e
  obtain ⟨_, -, e⟩ := Pingo.Kg.bind_ok e
  cases e
  unfold Setup.record at e1
  obtain ⟨v, -, e1⟩ := Pingo.Kg.bind_ok e1
  obtain ⟨_, -, e1⟩ := Pingo.Kg.bind_ok e1
  obtain ⟨_, -, e1⟩ := Pingo.Kg.bind_ok e1
  cases e1
  obtain ⟨s, lasting, run, round, ⟨c', sid, salt, i, σ⟩, sent, own, listed, rho, opening⟩ := r
  obtain ⟨⟨su, ec, hi, -⟩, seeds, h2, h3⟩ := I
  obtain rfl : c' = s.c := ec
  obtain ⟨-, -, ⟨_, _, cl⟩, -, -, -, -, su⟩ := setup_ok su
  have h3 := h3 (by omega)
  let u (e : ℕ) := (v.1.map (·.1 e)).sum
  let y : Kept := ⟨s, sid, hashed "glaze/key-list" (sid ++ listed) 64, salt, rho, i, σ, u,
    fun e => through s.c.T (fun j => v.1[j]!.2 e) 0 - if s.c.Recentred then s.c.image rho u e else 0⟩
  have ok : y.Ok := ⟨facts cl, hi, seeds, ⟨h2 (by omega), Pingo.Rl.hashed_length .., h3.1, h3.2.1⟩, h3.2.2⟩
  exact ⟨y.store, ok.loaded su (ok.certified hc hv), rfl, rfl, h3.2.2, ok.keys⟩

end Refine.GlazeKeygen
