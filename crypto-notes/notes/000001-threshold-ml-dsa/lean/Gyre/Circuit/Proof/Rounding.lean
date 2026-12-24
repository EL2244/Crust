import Gyre.Circuit.Proof.Base
/-! # The run of rounds 4 to 10, coefficient by coefficient -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
variable {α : Type}

/-- The masked products of `n` groups from group `g₀` on. -/
def block (P : ℕ → ℕ → Fq) (l : ℕ → Fq) (g₀ n : ℕ) : List Fq :=
  (List.range (n * 1536)).map fun i => P (g₀ + i / 1536) (i % 1536) - l (g₀ * 1536 + i)
/-- The circuit opens `os`, and its result meets `post`. -/
def Gives (c : Circ Fq α) (os : List (List Fq)) (post : α → Prop) : Prop := c.run.1 = os ∧ post c.run.2
theorem gives_products (P : ℕ → ℕ → Fq) {l : ℕ → Fq} {g₀ n : ℕ} {xy : ℕ → ℕ → Fq × Fq} {k : ℕ} {v : ℕ → Fq}
    {f : (ℕ → ℕ → Fq) × (ℕ → Fq) → Circ Fq α} {os post}
    (hP : ∀ g < n, ∀ c < 1536, (xy g c).1 * (xy g c).2 = P (g₀ + g) c)
    (h : ∀ pr pl, (∀ g < n, ∀ c < 1536, pr g c = P (g₀ + g) c) → (∀ c < k, pl c = v c) → Gives (f (pr, pl)) os post) :
    Gives (products l g₀ n xy k v >>= f) ((block P l g₀ n ++ (List.range k).map v) :: os) post := by
  unfold products Gives
  rw [bind_assoc, run_opens]
  simp only [pure_bind]
  refine (h _ _ ?_ ?_).imp_left fun e => ?_
  · intro g hg c hc
    have h : g * 1536 + c < n * 1536 := by nlinarith
    rw [seen_gate h, show (g * 1536 + c) / 1536 = g by omega, show (g * 1536 + c) % 1536 = c by omega,
      show g₀ * 1536 + (g * 1536 + c) = (g₀ + g) * 1536 + c by ring, held_gate, hP g hg c hc]
  · intro c hc
    exact seen_plain hc
  · rw [e]
    congr 1
    unfold shown block
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [← hP _ (by omega) _ (Nat.mod_lt _ (by norm_num))]; rfl

section Coefficient
variable (d : Fq) (u b : ℕ → Fq)
def pair (g : ℕ) : Fq := if g < 3 then u (g + 1) * b (g + 1) else b (2 * g + 4) * b (2 * g + 3)
def cmp (f : ℕ → ℕ → Prop) (j : ℕ) : Fq :=
  twoBits (f (cell d / 2 ^ (2 * j + 1) % 4)) (b (2 * j + 10)) (b (2 * j + 9)) (pair u b (3 + j))
def above (j : ℕ) : Fq := cmp d u b (· < ·) j
def equal (j : ℕ) : Fq := cmp d u b (· = ·) j
def same (i : ℕ) : Fq := 1 - u i - b i + 2 • pair u b (i - 1)
def gap (i : ℕ) : Fq := b i - u i
def w10 : Fq := equal d u b 0 * if cell d % 2 = 0 then 1 else b 8
def w15 : Fq := same u b 1 * gap u b 0
def w16 : Fq := equal d u b 1 * (above d u b 0 + w10 d u b)
def w17 : Fq := same u b 2 * (gap u b 1 + w15 u b)
def w18 : Fq := equal d u b 2 * (above d u b 1 + w16 d u b)
def w19 : Fq := same u b 3 * (gap u b 2 + w17 u b)
def sign : Fq := gap u b 3 + w19 u b
def w20 : Fq := equal d u b 4 * equal d u b 3 * (above d u b 2 + w18 d u b)
def w22 : Fq := equal d u b 6 * equal d u b 5 * (above d u b 4 + equal d u b 4 * above d u b 3 + w20 d u b)
def wrap : Fq := above d u b 6 + equal d u b 6 * above d u b 5 + w22 d u b
/-- The true product of each of the 24 groups. -/
def wire : ℕ → Fq
  | 10 => w10 d u b | 11 => equal d u b 4 * above d u b 3 | 12 => equal d u b 4 * equal d u b 3
  | 13 => equal d u b 6 * above d u b 5 | 14 => equal d u b 6 * equal d u b 5 | 15 => w15 u b
  | 16 => w16 d u b | 17 => w17 u b | 18 => w18 d u b | 19 => w19 u b | 20 => w20 d u b
  | 21 => sign u b * sign u b | 22 => w22 d u b | 23 => (1 - sign u b * sign u b) * (1 - wrap d u b)
  | g => pair u b g
/-- The value `E`. -/
def digit : Fq := number u 0 4 - number b 0 4 + wrap d u b + 8 • (sign u b * sign u b + sign u b) +
  16 • ((1 - sign u b * sign u b) * (1 - wrap d u b))
end Coefficient

/-- The openings of rounds 4 to 10, from the true products, the masks and `D`. -/
def lateOpenings (P : ℕ → ℕ → Fq) (l D : ℕ → Fq) : List (List Fq) :=
  [block P l 0 10 ++ (List.range 1536).map D, block P l 10 6 ++ [], block P l 16 2 ++ [], block P l 18 2 ++ [],
    block P l 20 2 ++ [], block P l 22 1 ++ [], block P l 23 1 ++ []]

theorem rounding_run (l x : ℕ → Fq) (u b : ℕ → ℕ → Fq) (D : ℕ → Fq) (hD : D = fun c => x c - number (b · c) 0 23) :
    Gives (rounding l x u b) (lateOpenings (fun g c => wire (D c) (u · c) (b · c) g) l D) fun r =>
      (∀ c < 1536, r.1 c = digit (D c) (u · c) (b · c)) ∧ ∀ c < 1536, r.2 c = D c := by
  unfold rounding lateOpenings
  rw [← hD]
  refine gives_products _ (fun g hg c _ => by interval_cases g <;> rfl) fun p d hp hd => ?_
  have hp' : ∀ g < 10, ∀ c < 1536, p g c = pair (u · c) (b · c) g := by
    intro g hg c hc; rw [hp g hg c hc]; interval_cases g <;> rfl
  have ht (f : ℕ → ℕ → Prop) (j c : ℕ) (hj : j < 7) (hc : c < 1536) :
      twoBits (f (cell (d c) / 2 ^ (2 * j + 1) % 4)) (b (2 * j + 10) c) (b (2 * j + 9) c) (p (3 + j) c) =
        cmp (D c) (u · c) (b · c) f j := by rw [hd c hc, hp' _ (by omega) c hc]; rfl
  have hs (i c : ℕ) (hi : i < 4) (hc : c < 1536) : 1 - u i c - b i c + 2 • p (i - 1) c = same (u · c) (b · c) i := by
    rw [hp' _ (by omega) c hc]; rfl
  have a0 := ht (· < ·) 0; have a1 := ht (· < ·) 1; have a2 := ht (· < ·) 2; have a3 := ht (· < ·) 3
  have a4 := ht (· < ·) 4; have a5 := ht (· < ·) 5; have a6 := ht (· < ·) 6
  have b0 := ht (· = ·) 0; have b1 := ht (· = ·) 1; have b2 := ht (· = ·) 2; have b3 := ht (· = ·) 3
  have b4 := ht (· = ·) 4; have b5 := ht (· = ·) 5; have b6 := ht (· = ·) 6
  have s1 := hs 1; have s2 := hs 2; have s3 := hs 3
  dsimp only
  refine gives_products _ (fun g hg c hc => ?_) fun r₅ _ h5 _ => ?_
  · interval_cases g
    · rw [b0 c (by omega) hc, hd c hc]; rfl
    · rw [b4 c (by omega) hc, a3 c (by omega) hc]; rfl
    · rw [b4 c (by omega) hc, b3 c (by omega) hc]; rfl
    · rw [b6 c (by omega) hc, a5 c (by omega) hc]; rfl
    · rw [b6 c (by omega) hc, b5 c (by omega) hc]; rfl
    · rw [s1 c (by omega) hc]; rfl
  dsimp only
  refine gives_products _ (fun g hg c hc => ?_) fun r₆ _ h6 _ => ?_
  · interval_cases g
    · rw [if_pos rfl, b1 c (by omega) hc, a0 c (by omega) hc, h5 0 (by omega) c hc]; rfl
    · rw [if_neg one_ne_zero, s2 c (by omega) hc, h5 5 (by omega) c hc]; rfl
  dsimp only
  refine gives_products _ (fun g hg c hc => ?_) fun r₇ _ h7 _ => ?_
  · interval_cases g
    · rw [if_pos rfl, b2 c (by omega) hc, a1 c (by omega) hc, h6 0 (by omega) c hc]; rfl
    · rw [if_neg one_ne_zero, s3 c (by omega) hc, h6 1 (by omega) c hc]; rfl
  dsimp only
  refine gives_products _ (fun g hg c hc => ?_) fun r₈ _ h8 _ => ?_
  · interval_cases g
    · rw [if_pos rfl, a2 c (by omega) hc, h5 2 (by omega) c hc, h7 0 (by omega) c hc]; rfl
    · rw [if_neg one_ne_zero, h7 1 (by omega) c hc]; rfl
  dsimp only
  refine gives_products _ (fun g hg c hc => ?_) fun r₉ _ h9 _ => ?_
  · interval_cases g
    rw [a4 c (by omega) hc, h5 4 (by omega) c hc, h5 1 (by omega) c hc, h8 0 (by omega) c hc]; rfl
  dsimp only
  refine gives_products _ (fun g hg c hc => ?_) fun r₁₀ _ h10 _ => ?_
  · interval_cases g
    rw [a6 c (by omega) hc, h5 3 (by omega) c hc, h8 1 (by omega) c hc, h9 0 (by omega) c hc]; rfl
  refine ⟨rfl, fun c hc => ?_, hd⟩
  show _ - _ + (_ + _ + _) + _ + 16 • r₁₀ 0 c = _
  rw [a6 c (by omega) hc, h5 3 (by omega) c hc, h7 1 (by omega) c hc, h8 1 (by omega) c hc, h9 0 (by omega) c hc,
    h10 0 (by omega) c hc]
  rfl
end Gyre.Circuit
