import Aggregate.Unregistered.Proof.Key.BlockSys

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Rows

open Aggregate.Circuit.Rounds.Circ

def unfw (w : ℕ) : ℕ := if 3584 ≤ w then w - 3584 else 372 + 8 * (w / 128) + (w % 128 - 120)

def dec (i p : ℕ) : Var :=
  if i < 105 then .val 1 (8 * (i / 3) + p / 8) (8 * (i % 3) + p % 8)
  else if i < 123 then .p3 (16 * (i - 105) + 8 * (p % 2) + p / 8) (p % 8 / 2)
  else if i < 128 then .tk 0 (64 * (i - 123) + p)
  else if i < 236 then .val 2 (cell 2 (i - 128) p).1 (cell 2 (i - 128) p).2
  else if i < 245 then .p4 (32 * (i - 236) + 8 * (p % 4) + p / 8) (p % 8 / 4)
  else if i < 250 then .tk 1 (64 * (i - 245) + p)
  else if i < 256 then .val 4 (256 + p % 16) (4 * (i - 250) + p / 16)
  else if i < 348 then .val 4 (64 * ((i - 256) % 4) + p) ((i - 256) / 4)
  else if i < 357 then .val 3 (256 + 8 * ((i - 348) / 3) + p / 8) (8 * ((i - 348) % 3) + p % 8)
  else if i < 358 then .high
  else if i < 363 then .tk 2 (64 * (i - 358) + 8 * (p % 8) + p / 8)
  else if i < 368 then .tk 3 (64 * (i - 363) + 8 * (p % 8) + p / 8)
  else if i < 372 then .tk 4 (64 * (i - 368) + p)
  else if i < 468 then .val 3 (cell 3 (i - 372) p).1 (cell 3 (i - 372) p).2
  else if i < 503 then .p1 (8 * (i - 468) + p / 8) (p % 8)
  else if i < 538 then .p2 (8 * (i - 503) + p / 8) (p % 8)
  else .cnt ((i - 538) / 5) (64 * ((i - 538) % 5) + p)

def decW (w p : ℕ) : Var :=
  if 3968 ≤ w then .val 5 (64 * ((w - 3968) % 4) + p) ((w - 3968) / 4) else dec (unfw w) p

def workB (w : ℕ) : Bool :=
  (decide (unfw w < 563) && decide (fw (unfw w) = w)) || (decide (3968 ≤ w) && decide (w < 4060))

theorem work_of (w : ℕ) (h : workB w = true) : Work w := by
  simp only [workB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨unfw w, h1, h2.symm⟩
  · exact Or.inr ⟨h1, h2⟩

def good (x : Var) : Bool :=
  decide ((loc x).2 < 64) && workB (loc x).1 && decide (decW (loc x).1 (loc x).2 = x)

def allGood (n m : ℕ) (f : ℕ → ℕ → Var) : Bool := (List.range n).all fun a => (List.range m).all fun k => good (f a k)

theorem good_of {n m : ℕ} {f : ℕ → ℕ → Var} (h : allGood n m f = true) (a : ℕ) (ha : a < n) (k : ℕ) (hk : k < m) :
    good (f a k) = true := by
  simp only [allGood, List.all_eq_true, List.mem_range] at h
  exact h a ha k hk

end Aggregate.Circuit.Unregistered.Rows
