import Mathlib.Data.Set.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SealedHandleScan

section Scan
/-- Window parameters of one channel: start block, gap, deadline, idle life. -/
structure Par where
  st : ℕ
  g : ℕ
  D : ℕ
  L : ℕ

/-- The window test for a pair p = (e, m) in a block of epoch e0, given the pairs accepted earlier. -/
def ok (W : ℕ) (P : Par) (A : Set (ℕ × ℕ)) (e0 : ℕ) (p : ℕ × ℕ) : Prop :=
  e0 ≤ p.1 ∧ p.1 ≤ e0 + W ∧ (p.1 < P.D ∨ ∃ q ∈ A, p.1 < q.1 + P.L) ∧
    (p.2 < P.g ∨ ∃ q ∈ A, q.1 = p.1 ∧ p.2 ≤ q.2 + P.g)

variable (W : ℕ) (ep : ℕ → ℕ) (blk : ℕ → Set (ℕ × ℕ))

/-- Pairs accepted in blocks below b. blk b holds the pairs on which Try passes for a record of block b. -/
def acc (P : Par) : ℕ → Set (ℕ × ℕ)
  | 0 => ∅
  | b + 1 => acc P b ∪ {p | p ∈ blk b ∧ P.st ≤ b ∧ ok W P (acc P b) (ep b) p}

/-- p is accepted in block b -/
def hit (P : Par) (b : ℕ) (p : ℕ × ℕ) : Prop :=
  p ∈ blk b ∧ P.st ≤ b ∧ ok W P (acc W ep blk P b) (ep b) p

lemma ok_mono {P Q : Par} (hg : P.g ≤ Q.g) (hD : P.D ≤ Q.D) (hL : P.L ≤ Q.L)
    {A B : Set (ℕ × ℕ)} (h : A ⊆ B) {e0 : ℕ} {p : ℕ × ℕ} (H : ok W P A e0 p) : ok W Q B e0 p := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  refine ⟨h1, h2, ?_, ?_⟩
  · rcases h3 with h3 | ⟨q, hq, h3⟩
    · left; omega
    · right; exact ⟨q, h hq, by omega⟩
  · rcases h4 with h4 | ⟨q, hq, h4, h5⟩
    · left; omega
    · right; exact ⟨q, h hq, h4, by omega⟩

lemma acc_mono {P Q : Par} (hs : Q.st ≤ P.st) (hg : P.g ≤ Q.g) (hD : P.D ≤ Q.D) (hL : P.L ≤ Q.L) :
    ∀ b, acc W ep blk P b ⊆ acc W ep blk Q b
  | 0 => fun _ h => h
  | b + 1 => by
    rintro p (h | ⟨h1, h2, h3⟩)
    · exact Or.inl (acc_mono hs hg hD hL b h)
    · exact Or.inr ⟨h1, by omega, ok_mono W hg hD hL (acc_mono hs hg hD hL b) h3⟩

/-- An earlier start or wider windows accept a superset, block by block. -/
theorem scan_mono {P Q : Par} (hs : Q.st ≤ P.st) (hg : P.g ≤ Q.g) (hD : P.D ≤ Q.D) (hL : P.L ≤ Q.L)
    (b : ℕ) (p : ℕ × ℕ) (h : hit W ep blk P b p) : hit W ep blk Q b p :=
  ⟨h.1, by have := h.2.1; omega, ok_mono W hg hD hL (acc_mono W ep blk hs hg hD hL b) h.2.2⟩

lemma hit_mem (P : Par) {b : ℕ} {p : ℕ × ℕ} (h : hit W ep blk P b p) :
    ∀ c, b < c → p ∈ acc W ep blk P c := by
  intro c hc
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases hb : b = c
    · subst hb; exact Or.inr h
    · exact Or.inl (ih (by omega))

/-- Completeness. Hn b p says that the honest payer's note p lies in block b. The blocks may hold
any further pairs (copies, dust made with the channel key). -/
theorem scan_complete (P : Par) (Hn : ℕ → ℕ × ℕ → Prop)
    (rule : ∀ b p, Hn b p → p ∈ blk b ∧ P.st ≤ b ∧ ep b ≤ p.1 ∧ p.1 ≤ ep b + W ∧
      (p.1 < P.D ∨ ∃ b' < b, ∃ q, Hn b' q ∧ p.1 < q.1 + P.L) ∧
      (p.2 < P.g ∨ ∃ b' < b, ∃ q, Hn b' q ∧ q.1 = p.1 ∧ p.2 ≤ q.2 + P.g)) :
    ∀ b p, Hn b p → hit W ep blk P b p := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rule b p hp
    refine ⟨h1, h2, h3, h4, ?_, ?_⟩
    · rcases h5 with h | ⟨b', hb, q, hq, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, hit_mem W ep blk P (ih b' hb q hq) b hb, h⟩
    · rcases h6 with h | ⟨b', hb, q, hq, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, hit_mem W ep blk P (ih b' hb q hq) b hb, h⟩

/-- The search of the gap lemma over a set S of counters: probe 0..g-1, then the g counters above each hit. -/
inductive Probed (g : ℕ) (S : Set ℕ) : ℕ → Prop
  | base {n} : n < g → Probed g S n
  | step {m n} : Probed g S m → m ∈ S → m < n → n ≤ m + g → Probed g S n

lemma Probed.down {g : ℕ} {S : Set ℕ} {n : ℕ} (h : Probed g S n) : ∀ x ≤ n, Probed g S x := by
  induction h with
  | base h => exact fun x hx => .base (by omega)
  | @step m n h hm _ h2 ih =>
    intro x hx
    by_cases hxm : x ≤ m
    · exact ih x hxm
    · exact .step h hm (by omega) (by omega)

lemma mem_acc (P : Par) {p : ℕ × ℕ} : ∀ c, p ∈ acc W ep blk P c → ∃ b < c, hit W ep blk P b p
  | 0, h => h.elim
  | c + 1, h => h.elim (fun h => let ⟨b, hb, k⟩ := mem_acc P c h; ⟨b, by omega, k⟩) fun h => ⟨c, by omega, h⟩

/-- Gap: for each epoch, the search reaches every counter that the scan accepts. -/
theorem scan_gap (P : Par) (e : ℕ) :
    ∀ b m, hit W ep blk P b (e, m) → Probed P.g {m | ∃ b, hit W ep blk P b (e, m)} m := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro m h
    rcases h.2.2.2.2.2 with k | ⟨⟨e', m'⟩, hq, rfl, k⟩
    · exact .base k
    · obtain ⟨b', hb, h'⟩ := mem_acc W ep blk P b hq
      by_cases hx : m ≤ m'
      · exact (ih b' hb m' h').down _ hx
      · exact .step (ih b' hb m' h') ⟨b', h'⟩ (by omega) k

/-- A channel with no open pair in some block has none later, so the scan may drop it. -/
theorem scan_closed (P : Par) (hg : 0 < P.g) (mono : Monotone ep) (b : ℕ)
    (h : ∀ p, ¬ ok W P (acc W ep blk P b) (ep b) p) :
    ∀ c, b ≤ c → ∀ p, ¬ ok W P (acc W ep blk P c) (ep c) p := by
  have key : ∀ c, b ≤ c → ∀ p, ¬ ok W P (acc W ep blk P b) (ep c) p := fun c hc p k => by
    have e := mono hc
    refine h (ep b, 0) ⟨le_rfl, by simp, ?_, Or.inl hg⟩
    have := k.1
    rcases k.2.2.1 with k | ⟨q, hq, k⟩
    · left; simp only; omega
    · right; exact ⟨q, hq, by simp only; omega⟩
  have same : ∀ c, b ≤ c → acc W ep blk P c = acc W ep blk P b := fun c hc => by
    induction c, hc using Nat.le_induction with
    | base => rfl
    | succ c hc ih =>
      rw [acc, ih]
      exact Set.union_eq_left.2 fun p k => (key c hc p k.2.2).elim
  exact fun c hc p => same c hc ▸ key c hc p

/-- The page's constants for a handle of epoch 0, with start block 1 and reach 1. Blocks hold every pair, except that two lines
hold only (5, 2) in block 1 and the last line has empty blocks. Each line but the last is one rule of the scan, with the last
pair that it accepts and the first that it refuses; the last line shows that empty blocks accept nothing. -/
theorem scan_example :
    let P : Par := ⟨1, 4, 32, 128⟩
    let H := fun (ep : ℕ → ℕ) (blk : ℕ → Set (ℕ × ℕ)) => hit 1 ep blk P
    (H (fun _ => 5) (fun _ => .univ) 1 (5, 0) ∧ ¬ H (fun _ => 5) (fun _ => .univ) 0 (5, 0)) ∧
    (H (fun _ => 5) (fun _ => .univ) 1 (5, 3) ∧ ¬ H (fun _ => 5) (fun _ => .univ) 1 (5, 4)) ∧
    (H (fun _ => 5) (fun _ => .univ) 1 (6, 0) ∧ ¬ H (fun _ => 5) (fun _ => .univ) 1 (7, 0) ∧ ¬ H (fun _ => 5) (fun _ => .univ) 1 (4, 0)) ∧
    (H (fun _ => 31) (fun _ => .univ) 1 (31, 0) ∧ ¬ H (fun _ => 31) (fun _ => .univ) 1 (32, 0)) ∧
    (let blk := fun b => if b = 1 then {(5, 2)} else .univ
     H (fun _ => 5) blk 2 (5, 6) ∧ ¬ H (fun _ => 5) blk 2 (5, 7) ∧ ¬ H (fun _ => 5) blk 2 (6, 4)) ∧
    (let blk := fun b => if b = 1 then {(5, 2)} else .univ
     let ep := fun b => if b ≤ 1 then 5 else 132
     H ep blk 2 (132, 0) ∧ ¬ H ep blk 2 (133, 0)) ∧
    ¬ H (fun _ => 5) (fun _ => ∅) 1 (5, 0) := by
  simp [hit, acc, ok]
end Scan

section Tree
variable {V X : Type*} (Lf : ℕ → X → V) (N : ℕ → ℕ → (Fin 4 → V) → V) (z : V) (B : ℕ) (y : ℕ → X)

/-- Canonical value at (l, i) of the 4-ary tree on B leaves; absent positions hold z. -/
def val : ℕ → ℕ → V
  | 0, i => if i < B then Lf i (y i) else z
  | l + 1, i => if i * 4 ^ (l + 1) < B then N (l + 1) i fun c => val l (4 * i + c) else z

def digit (p l : ℕ) : Fin 4 := ⟨p / 4 ^ l % 4, Nat.mod_lt _ (by decide)⟩

/-- Value the verifier computes at level l from the leaf input x and the siblings. -/
def climb (p : ℕ) (x : X) (sib : ℕ → Fin 4 → V) : ℕ → V
  | 0 => Lf p x
  | l + 1 => N (l + 1) (p / 4 ^ (l + 1)) (Function.update (sib l) (digit p l) (climb p x sib l))

/-- If the verifier's value at level d is canonical, then its leaf value is canonical, or its own
input at some level differs from the canonical input and has the same value. -/
theorem path_extract (p : ℕ) (hp : p < B) (x : X) (sib : ℕ → Fin 4 → V) (d : ℕ)
    (h : climb Lf N p x sib d = val Lf N z B y d (p / 4 ^ d)) :
    Lf p x = Lf p (y p) ∨ ∃ l < d,
      Function.update (sib l) (digit p l) (climb Lf N p x sib l)
        ≠ (fun c : Fin 4 => val Lf N z B y l (4 * (p / 4 ^ (l + 1)) + c)) ∧
      N (l + 1) (p / 4 ^ (l + 1)) (Function.update (sib l) (digit p l) (climb Lf N p x sib l))
        = N (l + 1) (p / 4 ^ (l + 1)) fun c : Fin 4 => val Lf N z B y l (4 * (p / 4 ^ (l + 1)) + c) := by
  induction d with
  | zero => left; simpa [climb, val, hp] using h
  | succ d ih =>
    by_cases hd : climb Lf N p x sib d = val Lf N z B y d (p / 4 ^ d)
    · rcases ih hd with h' | ⟨l, hl, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨l, by omega, h'⟩
    · have hpres : p / 4 ^ (d + 1) * 4 ^ (d + 1) < B :=
        lt_of_le_of_lt (Nat.div_mul_le_self _ _) hp
      refine Or.inr ⟨d, by omega, fun he => hd ?_, ?_⟩
      · have := congrFun he (digit p d)
        rw [Function.update_self] at this
        rw [this, digit, pow_succ, ← Nat.div_div_eq_div_mul]
        simp only [Nat.div_add_mod]
      · rw [val, if_pos hpres] at h; exact h

/-- The honest path, whose siblings are the canonical values, reaches the canonical value. -/
theorem path_complete (p : ℕ) (hp : p < B) (d : ℕ) :
    climb Lf N p (y p) (fun l c => val Lf N z B y l (4 * (p / 4 ^ (l + 1)) + c)) d = val Lf N z B y d (p / 4 ^ d) := by
  induction d with
  | zero => simp [climb, val, hp]
  | succ d ih =>
    rw [climb, val, if_pos (lt_of_le_of_lt (Nat.div_mul_le_self _ _) hp), ih]
    congr 1
    refine Function.update_eq_self_iff.2 ?_
    rw [digit, pow_succ, ← Nat.div_div_eq_div_mul]
    simp only [Nat.div_add_mod]
end Tree
end SealedHandleScan
#print axioms SealedHandleScan.scan_mono
#print axioms SealedHandleScan.scan_complete
#print axioms SealedHandleScan.scan_gap
#print axioms SealedHandleScan.scan_closed
#print axioms SealedHandleScan.scan_example
#print axioms SealedHandleScan.path_extract
#print axioms SealedHandleScan.path_complete
