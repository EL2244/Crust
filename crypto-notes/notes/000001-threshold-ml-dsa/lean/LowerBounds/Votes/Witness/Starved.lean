import LowerBounds.Votes.Proof.Starved
/-! # Starved nodes: a holder that forwards meets the bound, and the checks of all parties count

There are 7 parties and `f = 2`. Parties 0 and 1 are victims, 2 is the holder, 3 and 4 are corrupt, 3 leads, and 5 and 6
are slow. A unit is one step and time -1 is step 1. A vote has `n` bits. Each party sends its vote to all, and party 0
needs the vote of party 4 for its quorum of 5. -/
noncomputable section
namespace LowerBounds.Votes.Starved.Witness
open Classical Finset Common Network
open scoped ENNReal

abbrev Word (n : ℕ) := Fin n → Bool
/-- A batch is empty, a vote, or a certificate. -/
abbrev Batch (n : ℕ) := Option (Word n ⊕ (Fin 7 → Option (Word n)))
variable {n : ℕ}

def roles : Roles 7 2 where
  l := 3
  v := 0
  slow := {5, 6}
  corrupt := {3, 4}
  holders := {2}
  unit := 1
  start := 1
  calm := ⟨fun t x _ => if (x = 5 ∨ x = 6) ∧ 1 ≤ t then t + 3 else t + 1, fun _ _ _ => by split_ifs <;> omega⟩
  size := rfl
  card_slow := rfl
  card_corrupt := rfl
  apart := by decide
  victim := by decide
  unit_pos := le_rfl
  link _ _ _ := by dsimp only; split_ifs <;> omega
  late t x _ hx ht := by dsimp only; rw [if_pos ⟨by simpa using hx, ht⟩]; omega

/-- The vote in a batch that has come. -/
def vote : Option (ℕ × Batch n) → Option (Word n)
  | some (_, some (.inl a)) => some a
  | _ => none

/-- Each party sends its vote at steps 0 and 1, once it has cast it. At step 2 the party `g` sends `extra`, and at any
step a party's output lists the votes that it holds. -/
def code (g : Fin 7) (extra : Inbox 7 (Batch n) → Checks 7 (Word n) → Batch n) (x : Fin 7) (t : ℕ)
    (v : Inbox 7 (Batch n)) (a : Word n) (O : Checks 7 (Word n)) (y : Fin 7) : Batch n :=
  if t = 0 ∧ x ≠ 3 then none
  else if y = x then some (.inr fun i => if i = x then some a else if i = 3 then vote (v 0 3)
    else if i = 4 then vote (v 2 g) else vote (v 1 i))
  else if t ≤ 1 then some (.inl a) else if x = g ∧ t = 2 then extra v O else none

def cert : Batch n → Fin 7 → Option (Word n)
  | some (.inr c) => c
  | _ => fun _ => none

/-- The holder forwards the vote of party 4, and nobody checks anything. -/
def forward (n : ℕ) : Rule 7 (Word n) (Batch n) where
  code := code 2 fun v _ => (vote (v 1 4)).map .inl
  cert := cert
  asks _ _ _ _ _ := ∅
  budget _ _ := 0
  asks_le _ _ _ _ _ := le_rfl
  reads_asks _ _ _ _ _ _ _ := rfl

/-- The other victim finds the vote of party 4 by checking every string, and sends it on. -/
def search (n : ℕ) : Rule 7 (Word n) (Batch n) where
  code := code 1 fun _ O => if h : ∃ y, O 4 y then some (.inl h.choose) else none
  cert := cert
  asks x t _ _ _ := if x = 1 ∧ t = 2 then univ.image (Prod.mk 4) else ∅
  budget x t := if x = 1 ∧ t = 2 then 2 ^ n else 0
  asks_le x t _ _ _ := by
    split_ifs
    · exact card_image_le.trans (by simp)
    · rfl
  reads_asks x t v a O O' h := by
    funext y
    by_cases e : x = 1 ∧ t = 2
    · have : O' 4 = O 4 := funext fun b => propext (h (4, b) (by simp [e])).symm
      simp only [code, this]
    · simp only [code, if_neg e]

/-- A batch as a string of bits: a vote takes one bit more than its length. -/
def spell : Batch n → List Bool
  | none => []
  | some (.inl a) => false :: List.ofFn a
  | some (.inr c) => true :: List.replicate (Fintype.equivFin _ c) true

/-- The window holds one batch. -/
def bits (w : Fin roles.unit → roles.holders → Batch n) : List Bool := spell (w ⟨0, Nat.one_pos⟩ ⟨2, by decide⟩)

theorem bits_injective : Function.Injective (bits (n := n)) := by
  intro w w' h
  have hs : Function.Injective (spell (n := n)) := by
    rintro (_ | a | a) (_ | b | b) e <;> simp only [spell, List.cons.injEq, reduceCtorEq, false_and, true_and] at e
    · rfl
    · rw [List.ofFn_injective e]
    · have : a = b := (Fintype.equivFin _).injective (Fin.ext (by simpa using congrArg List.length e))
      rw [this]
  funext j z
  obtain rfl : j = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : z = ⟨2, by decide⟩ := Subtype.ext (mem_singleton.1 z.2)
  exact hs h

theorem casts (g extra) (x : Fin 7) (t : ℕ) (v) (a a' : Word n) (O) (hx : x ≠ 3) (ht : t < 1) :
    code g extra x t v a O = code g extra x t v a' O := by
  funext y
  simp only [code, if_pos (And.intro (Nat.lt_one_iff.1 ht) hx)]

theorem held {c : Code 7 (Batch n)} {S : Schedule 7} {t s : ℕ} {x z : Fin 7} (h : z ≠ x) (ha : S.arr s z x ≤ t) :
    inbox c S t x s z = some (S.arr s z x, run c S s z x) := if_pos ⟨h, ha⟩

theorem out_eq (g extra v) (a : Word n) (O) : code g extra 0 3 v a O 0 = some (.inr fun i => if i = 0 then some a
    else if i = 3 then vote (v 0 3) else if i = 4 then vote (v 2 g) else vote (v 1 i)) := by simp [code]

/-- What party 0 outputs under the attack, given what `g` sends it at step 2. -/
theorem onTime (R : Rule 7 (Word n) (Batch n)) (g extra) (hg : g = 1 ∨ g = 2) (hc : R.code = code g extra)
    (hd : R.cert = cert) (ν : Fin 7 → Word n) (h : R.sends roles.starve ν 2 g 0 = some (.inl (ν 4))) :
    R.OnTime roles ν := by
  refine le_trans (by decide) (card_le_card (s := {0, 1, 2, 3, 4}) fun i hi => ?_)
  simp only [Rule.sends, hc] at h
  simp only [Rule.sends, hc, hd, mem_insert, mem_singleton, mem_filter, mem_univ, true_and] at hi ⊢
  rw [run_eq]
  show cert (code g extra 0 3 (inbox _ roles.starve 3 0) (ν 0) _ 0) i = _
  rw [out_eq]
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp only [cert] <;> norm_num [Fin.ext_iff]
  · rw [held (by decide) (by simp [roles, Roles.starve]), run_eq]
    simp [code, vote]
  · rw [held (by decide) (by simp [roles, Roles.starve]), run_eq]
    simp [code, vote]
  · rw [held (by decide) (by simp [roles, Roles.starve]), run_eq]
    simp [code, vote]
  · rw [held (by rcases hg with rfl | rfl <;> decide) (by rcases hg with rfl | rfl <;> simp [roles, Roles.starve]), h]
    rfl

theorem forward_sends (S : Schedule 7) (h : S.arr 1 4 2 ≤ 2) (ν : Fin 7 → Word n) :
    (forward n).sends S ν 2 2 0 = some (.inl (ν 4)) := by
  rw [Rule.sends, run_eq]
  show (vote (inbox _ S 2 2 1 4)).map _ = _
  rw [held (by decide) h, run_eq]
  rfl

/-- **The bound is met within four bits.** All premises hold with no checks, and the victim is always on time on a
window of `n + 1` bits. The bound is `4 · 2^(B+1) / 2^n`, which is below 1 for `B < n - 3`. -/
theorem forward_meets (n : ℕ) : (forward n).CastsLate roles ∧ (forward n).ChecksAtMost roles 0 ∧
    ∀ ν, (forward n).OnTime roles ν ∧ (bits ((forward n).window roles roles.calm ν)).length = n + 1 := by
  refine ⟨casts _ _, by simp [Rule.ChecksAtMost, forward], fun ν => ⟨onTime _ 2 _ (Or.inr rfl) rfl rfl ν ?_, ?_⟩⟩
  · exact forward_sends _ (by simp [roles, Roles.starve]) ν
  · show (spell ((forward n).sends roles.calm ν 2 2 0)).length = _
    rw [forward_sends _ (by simp [roles]) ν]
    simp [spell]

/-- **The checks of all parties count.** The victim makes no check and the window is empty, yet the victim is always on
time, since the other victim makes `2^n` checks. -/
theorem search_passes (n : ℕ) : (search n).CastsLate roles ∧ (∀ t, (search n).budget 0 t = 0) ∧
    ∀ ν, (search n).OnTime roles ν ∧ bits ((search n).window roles roles.calm ν) = [] := by
  refine ⟨casts _ _, by simp [search], fun ν => ⟨onTime _ 1 _ (Or.inl rfl) rfl rfl ν ?_, ?_⟩⟩
  · rw [Rule.sends, run_eq]
    simp [search, code]
  · show spell ((search n).sends roles.calm ν 2 2 0) = _
    rw [Rule.sends, run_eq]
    simp [search, code, spell]

end LowerBounds.Votes.Starved.Witness
