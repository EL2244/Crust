-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkEngineAt`.
import Moulin.Counted.PhiKept
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealView
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatTask
open Cost Moulin MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Engine
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinMajority.Adaptive.Code.Early MoulinMajority.Adaptive.Code.PkDeal
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g c₁ c₂ c₃ c₄ : Code} {a b j k m m' m'' n s N m₁ m₂ m₃ m₄ β : ℕ}
variable {x : Ctx G} {y : Bool} {l : ℕ → ℕ}

theorem ev_down {f : ℕ → α} {r : _root_.Cost.Rep α} (hn : Ev E v n (upto N) d j) (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v ((List.range n).map f).reverse (many r N) (upToBy d (.num 0) (.pair (.comp c .fst) .snd))
      (N * (m + 4 + 2 * N.size + 17) + 1 + j + 9) :=
  ev_loop (f := fun k => ((List.range k).map f).reverse) (many r N) hn evNil fun i l u p =>
    (((h i l).inRound.two (ev_snd p)).as fun _ ⟨_, _, e, a, b⟩ => by
      rw [e, List.range_succ, List.map_append, List.reverse_append]
      exact (many.cons a b).le (by have := hn.most; simp; omega)).le (by omega)
theorem ev_turn {l : List α} {r : _root_.Cost.Rep α} (h : Ev E v l.reverse (many r k) c m) : Ev E v l (many r k)
    (_root_.Cost.walk c (.num 0) (.pair .snd (.comp .snd .fst))) (m + 1 + k * (5 + k.size + 23) + 16) := by
  simpa using (inferInstance : Ev E v l.reverse.reverse _ _ _)
theorem ev_lit [Data α] {l : List α} {r : _root_.Cost.Rep α} (h : ∀ x ∈ l, r x (code x)) :
    Ev E v l (many r l.length) (quote (code l)) (code l).size := ⟨_, _, run_quote E v _, many_code h, le_rfl⟩

abbrev hv (x : Ctx G) : Affine → Fp := eval x.t x.i x.o
def hvL (x : Ctx G) : Affine →ₗ[Fp] Fp := ⟨⟨hv x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def pt (x : Ctx G) (y : Bool) (n : ℕ) : Fp := (Packed.points x.t x.i x.o y n).1
scoped instance (priority := 1200) evPts [h : Ev E v x pk c m] [h' : Ev E v y (sized b) c' m'] : Ev E v (Packed.points x.t x.i x.o y) vals
    (.ite c' (.comp .snd (.comp (placeCode 4) c)) (.comp .fst (.comp (placeCode 4) c))) (m' + (m + (2 * 4 + 1) + 1 + 1 + 1) + 1) :=
  seek E v ((fun f : Bool → Vals => f y) (Packed.points x.t x.i x.o))
scoped instance (priority := 1200) [h : Ev E v (Packed.points x.t x.i x.o y) vals c m] [h' : Ev E v n (sized b) c' m'] :
    Ev E v (Packed.points x.t x.i x.o y n) twin (ap .get c c') (m + m' + 1 + 2 * b + 1) :=
  h.op .get h' fun _ _ p p' => ⟨p'.1 ▸ p.1.1 n, Nat.mul_le_mul_left 2 p'.2⟩
scoped instance [h : Ev E v (Packed.points x.t x.i x.o y n) twin c m] : Ev E v (pt x y n) fp (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
scoped instance (priority := 1200) [h : Ev E v (Packed.points x.t x.i x.o y n) twin c m] :
    Ev E v (Packed.points x.t x.i x.o y n).2 fq (.comp .snd c) (m + 1 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩
theorem pt_far (h : pk x w) (y : Bool) (e : 2 ^ 22 ≤ n) : pt x y n = 0 := by
  cases y; exacts [congrArg Prod.fst (h.2.1.2 n e), congrArg Prod.fst (h.2.2.1.2 n e)]
scoped instance {t : Task G} [h : Ev E v (Packed.place t y) (lower 12 (upto (2 ^ 22))) c m] [h' : Up E v n N c' m'] [e : Le (N + 1) 12] :
    Ev E v (Packed.place t y n) (upto (2 ^ 22)) (ap .get c c') (m + m' + 1 + 2 * wd N + 1) :=
  ev_at h (h'.ev.as fun _ => upto_sized) (Nat.lt_of_le_of_lt h'.ev.most e.out)
scoped instance {t : Task G} [h : Ev E v (start t) (lower 13 (upto (2 ^ 21))) c m] [h' : Up E v n N c' m'] [e : Le (N + 1) 13] :
    Ev E v (start t n) (upto (2 ^ 21)) (ap .get c c') (m + m' + 1 + 2 * wd N + 1) :=
  ev_at h (h'.ev.as fun _ => upto_sized) (Nat.lt_of_le_of_lt h'.ev.most e.out)
section
variable {t : Task G} {r : _root_.Cost.Rep ℕ} {p e : ℕ}
scoped instance [h : Ev E v (Packed.width t * (polysPerUnit t * (p / polysPerUnit t / Packed.width t) + p % polysPerUnit t) + p / polysPerUnit t % Packed.width t) r c m] :
    Ev E v (mixAt t p) r c m := h
scoped instance [h : Ev E v (Packed.width t * (t.slots * (n / Packed.width t) + s) + n % Packed.width t) r c m] : Ev E v (tieAt t n s) r c m := h
scoped instance [h : Ev E v (44 * polysPerUnit t * (n * (p / (44 * polysPerUnit t)) + e) + p % (44 * polysPerUnit t)) r c m] :
    Ev E v (inBlock t n e p) r c m := h
scoped instance [h : Ev E v (if n = 5 ∨ n = 6 then polysPerVector t else 0) r c m] : Ev E v (ahead t n) r c m := h
def tiedBy (t : Task G) (l : ℕ → ℕ) (n j : ℕ) : ℕ :=
  if n = 6 then 11 * polysPerUnit t * l (j / (11 * polysPerUnit t)) + j % (11 * polysPerUnit t) else 11 * polysPerUnit t * t.candidates + j - 2 * attemptGroups t
def coverBy (t : Task G) (l : ℕ → ℕ) (n j : ℕ) : ℕ := if n = 5 ∧ j < polysPerVector t then mixAt t j
  else if j < ahead t n ∨ n = 11 ∧ 2 * attemptGroups t ≤ j then Packed.width t * mixing t + tiedBy t l n j
  else Packed.width t * (mixing t + tied t) + start t n + j - ahead t n
scoped instance [h : Ev E v (if n = 6 then 11 * polysPerUnit t * l (j / (11 * polysPerUnit t)) + j % (11 * polysPerUnit t)
    else 11 * polysPerUnit t * t.candidates + j - 2 * attemptGroups t) r c m] : Ev E v (tiedBy t l n j) r c m := h
end
abbrev lives : _root_.Cost.Rep (ℕ → ℕ) := table (sized 8)

def vA (x : Ctx G) (n : ℕ) : Fp := pt x false (rest x.t false + n)
def vG (x : Ctx G) (y : Bool) (n g : ℕ) : Fp := pt x y (Packed.place x.t y n + g)
def vKept (x : Ctx G) (n : ℕ) : Fp := pt x true (rest x.t true + n)
def vOut (x : Ctx G) (n j : ℕ) : Fp := vA x (start x.t n + j) + vG x false n (if n = 5 then polysPerVector x.t + j else j)
def vMixed (x : Ctx G) (p : ℕ) : Fp := pt x false (mixAt x.t p) + vG x false 5 p
def vTie (x : Ctx G) (l : ℕ → ℕ) (n j s : ℕ) : Fp := pt x true (tieAt x.t (tiedBy x.t l n j) s)
def vNx (x : Ctx G) (l : ℕ → ℕ) (p s : ℕ) : Fp := vTie x l 6 p s + vG x true 6 (x.t.slots * p + s)
section
variable {r : _root_.Cost.Rep Fp} {g : ℕ}
scoped instance [h : Ev E v (pt x false (rest x.t false + n)) r c m] : Ev E v (vA x n) r c m := h
scoped instance [h : Ev E v (pt x y (Packed.place x.t y n + g)) r c m] : Ev E v (vG x y n g) r c m := h
scoped instance [h : Ev E v (pt x true (rest x.t true + n)) r c m] : Ev E v (vKept x n) r c m := h
end
theorem vOut_made : Made 2000 fun g => ∀ (G : Setup) E (x : Ctx G) (n j : ℕ) u₁ u₂ u₃, Has pk x u₁ → Has (upto 11) n u₂ → Has (sized 64) j u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (vOut x n j) fp g 6000 :=
  ⟨_, fun _ E x n j _ _ _ _ _ _ => by unfold vOut; exact (seekAs E _ _ fp).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance [h₁ : Ev E v x pk c₁ m₁] [h₂ : Up E v n N c₂ m₂] [e : Le N 11] [h₃ : Ev E v j (sized b) c₃ m₃] [e' : Le b 64] :
    Ev E v (vOut x n j) fp (.comp vOut_made.code (.pair (.pair c₁ c₂) c₃)) (m₁ + m₂ + m₃ + 6000 + 3) :=
  use3 h₁ h₂.ev h₃ fun _ _ _ p₁ p₂ p₃ => vOut_made.spec G E x n j _ _ _ ⟨p₁⟩ ⟨p₂.1, p₂.2.trans e.out⟩ ⟨sized_le e'.out p₃⟩
theorem vMixed_made : Made 2000 fun g => ∀ (G : Setup) E (x : Ctx G) (p : ℕ) u₁ u₂, Has pk x u₁ → Has (sized 64) p u₂ →
    Ev E (pair u₁ u₂) (vMixed x p) fp g 10000 :=
  ⟨_, fun _ E x p _ _ _ _ => by unfold vMixed; exact (seekAs E _ _ fp).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance [h₁ : Ev E v x pk c₁ m₁] [h₂ : Ev E v j (sized b) c₂ m₂] [e' : Le b 64] :
    Ev E v (vMixed x j) fp (.comp vMixed_made.code (.pair c₁ c₂)) (m₁ + m₂ + 10000 + 2) :=
  use2 h₁ h₂ fun _ _ p₁ p₂ => vMixed_made.spec G E x j _ _ ⟨p₁⟩ ⟨sized_le e'.out p₂⟩
theorem tied_made : Made 2000 fun g => ∀ (G : Setup) E (x : Ctx G) l (n j : ℕ) u₁ u₂ u₃ u₄, Has pk x u₁ → Has lives l u₂ → Has (upto 11) n u₃ →
    Has (sized 40) j u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (tiedBy x.t l n j) (sized 44) g 3000 :=
  ⟨_, fun _ E x l n j _ _ _ _ _ _ _ _ => (seekAs E _ _ (sized 44)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem vTie_made : Made 4000 fun g => ∀ (G : Setup) E (x : Ctx G) l (n j s : ℕ) u₁ u₂ u₃ u₄, Has pk x u₁ → Has lives l u₂ →
    Has (_root_.Cost.both (upto 11) (sized 40)) (n, j) u₃ → Has (sized 40) s u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (vTie x l n j s) fp g 6000 :=
  ⟨_, fun G E x l n j s u₁ u₂ u₃ u₄ _ _ h _ => (hold (fun z => pt x true (tieAt x.t z s)) (use4 (seek E _ x) (seek E _ l)
    (show Ev E (pair (pair (pair u₁ u₂) u₃) u₄) n (upto 11) (.comp .fst (.comp .snd .fst)) 5 from ⟨_, _, rfl, h.out.1, le_rfl⟩)
    (show Ev E (pair (pair (pair u₁ u₂) u₃) u₄) j (sized 40) (.comp .snd (.comp .snd .fst)) 5 from ⟨_, _, rfl, h.out.2, le_rfl⟩)
    fun _ _ _ _ p₁ p₂ p₃ p₄ => tied_made.spec G E x l n j _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩) fun z => seek E _ _).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
scoped instance [h₁ : Ev E v x pk c₁ m₁] [h₂ : Ev E v l lives c₂ m₂] [h : Up E v n N c m] [e : Le N 11] [h₃ : Ev E v j (sized a) c₃ m₃] [e₃ : Le a 40]
    [h₄ : Ev E v s (sized b) c₄ m₄] [e₄ : Le b 40] : Ev E v (vTie x l n j s) fp
      (.comp vTie_made.code (.pair (.pair (.pair c₁ c₂) (.pair c c₃)) c₄)) (m₁ + m₂ + (m + m₃ + 1) + m₄ + 6000 + 4) :=
  use4 h₁ h₂ (ev_pair h.ev h₃) h₄ fun _ _ _ _ p₁ p₂ p₃ p₄ => vTie_made.spec G E x l n j s _ _ _ _ ⟨p₁⟩ ⟨p₂⟩
    ⟨⟨p₃.1.1, p₃.1.2.trans e.out⟩, sized_le e₃.out p₃.2⟩ ⟨sized_le e₄.out p₄⟩
scoped instance {r p} [h : Ev E v (vTie x l 6 p s + vG x true 6 (x.t.slots * p + s)) r c m] : Ev E v (vNx x l p s) r c m := h
theorem cover_made : Made 5000 fun g => ∀ (G : Setup) E (x : Ctx G) l (n j : ℕ) u₁ u₂ u₃ u₄, Has pk x u₁ → Has lives l u₂ → Has (upto 11) n u₃ →
    Has (sized 40) j u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (coverBy x.t l n j) (sized 64) g 8000 :=
  ⟨_, fun _ E x l n j _ _ _ _ _ _ _ _ => by unfold coverBy; exact (seekAs E _ _ (sized 64)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
variable {r : Broadcast G} {p : ℕ}
theorem hv_kept : hv x (keptValue x.t n) = vKept x n := rfl
theorem hv_out : hv x (out x.t n j) = vOut x n j := rfl
theorem hv_mixed : hv x (Packed.mixed x.t p) = vMixed x p := rfl
theorem hv_nx : hv x (nonceSlot x.t r p s) = vNx x (candidateOf x.t r) p s := rfl
end MoulinMajority.Adaptive.Code.Engine
