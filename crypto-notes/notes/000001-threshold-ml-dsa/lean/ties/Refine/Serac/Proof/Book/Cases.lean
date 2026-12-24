import Refine.Serac.Proof.Book.Spend
/-! # The cases of the steps after Next -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open Refine.NunatakCores (Ident Stand out block atCore)
open Common (Bytes)
variable {π : MoulinCores.Profile} {η : Naming π} {sh : key.Share} {j : π.Party} {C : Finset π.Party} {N : Counts} {B B' : Book π}
  {m m' : Memory Flying} {w : Option (ℕ × order.Order)} {i : ℕ} {a : Opened Flying} {x x' : Flying}
open Signing
open Refine.NunatakCores (need)
variable {P : party.Party} {secrets : ℕ → Bytes → ℕ → Secrets} {σ σ' : State}

theorem release_cases {res} (e : release P secrets σ i a x = some (res, σ')) : σ'.failed = σ.failed ∧
    (σ'.mem = σ.mem ∧ (∀ s, res = .ok s → x.sent ≠ stages P.share.group.profile + 1) ∨
      x.sent = stages P.share.group.profile + 1 ∧ ∃ h, σ.mem.spend i 0 = some (h, σ'.mem)) := by
  unfold release at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨rfl, .inl ⟨rfl, by simp⟩⟩
  split_ifs at e with c
  · split at e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨rfl, .inl ⟨rfl, by simp⟩⟩
    · rename_i h m sp
      obtain ⟨_, _, q⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨-, rfl⟩ := Prod.mk.inj q
      exact ⟨rfl, .inr ⟨c, h, sp⟩⟩
  · obtain ⟨_, _, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨-, rfl⟩ := Prod.mk.inj q
    exact ⟨rfl, .inl ⟨rfl, fun _ _ => c⟩⟩
theorem stage_cases {res} (e : stage P σ i a x = some (res, σ')) : σ'.failed = σ.failed ∧
    (σ'.mem = σ.mem ∧ (∀ s, res ≠ .ok s) ∨ ∃ h, σ.mem.spend i x.sent = some (h, σ'.mem) ∧
      ∀ s x', res = .ok (s, x') → ∃ u v, x' = { x with rest := u, own := v }) := by
  unfold stage at e
  split at e
  · rename_i m sp
    suffices h : ∃ s u v, res = .ok (s, { x with rest := u, own := v }) ∧ σ' = { σ with mem := m } by
      obtain ⟨s, u, v, rfl, rfl⟩ := h
      exact ⟨rfl, .inr ⟨_, sp, fun _ _ q => ⟨_, _, (Prod.mk.inj (Except.ok.inj q)).2.symm⟩⟩⟩
    simp only [Option.bind_eq_bind, Option.pure_def] at e
    split_ifs at e <;> simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Option.bind_some] at e
    all_goals
      obtain ⟨_, -, e⟩ := e
      first
      | exact ⟨_, _, _, e.1.symm, e.2.symm⟩
      | obtain ⟨_, -, e⟩ := e
        first
        | exact ⟨_, _, _, e.1.symm, e.2.symm⟩
        | obtain ⟨_, -, e⟩ := e
          exact ⟨_, _, _, e.1.symm, e.2.symm⟩
  · rename_i sp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨rfl, .inr ⟨_, sp, by simp⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨rfl, .inl ⟨rfl, by simp⟩⟩
theorem takeKit_cases {b : Bytes} (e : takeKit P σ i a x b = .ok (x', σ')) : ∃ k κ, σ.mem.kits[k]? = some κ ∧ κ.2.signers.val = a.signers ∧
    (∃ n h y pool, σ.mem.bound i 0 = some n ∧ σ.mem.items[n]? = some h ∧ h.item = .Nonce y pool ∧ ∀ g ∈ pool, bytes g.val = κ.1.1) ∧
    (∃ d p, x' = { x with kit := some κ, d := d, point := p }) ∧ σ' = { σ with mem.kits := out σ.mem.kits k } := by
  unfold takeKit at e
  by_cases c : 10 ≤ b.length
  swap
  · simp [need, c, Bind.bind, Except.bind] at e
  cases h1 : σ.mem.kit (b.take 8) (number ((b.drop 8).take 2)) with
  | none => simp [need, c, h1, orElse, Bind.bind, Except.bind] at e
  | some k =>
  cases h2 : σ.mem.kits[k]? with
  | none => simp [need, c, h1, h2, orElse, Bind.bind, Except.bind] at e
  | some κ =>
  simp only [need, c, h1, h2, orElse, Bind.bind, Except.bind, if_true] at e
  split at e
  · rename_i y pool h3
    obtain ⟨h, h4, h5⟩ := Option.map_eq_some_iff.1 h3
    obtain ⟨n, h6, h7⟩ := Option.bind_eq_some_iff.1 h4
    split_ifs at e with c'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
      exact ⟨k, κ, h2, c'.1, ⟨n, h, y, pool, h6, h7, h5, c'.2⟩, ⟨_, _, rfl⟩, rfl⟩
  · simp at e

end Refine.Serac.Model
