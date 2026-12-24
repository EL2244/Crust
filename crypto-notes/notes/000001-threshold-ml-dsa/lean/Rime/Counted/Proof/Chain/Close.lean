import Rime.Counted.Proof.Chain.Stop
import Rime.Counted.Proof.Claims.Lend
import Rime.Counted.Proof.Library.LimitCore
import Rime.Counted.Proof.Library.Programs.TopJoin
import Rime.Counted.Proof.Outer.No
open Cost Cost.Circuit Rime.Counted.Library.Programs Rime.Counted.Witness
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted
open Classical Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Cost.Circuit (keyBits lay)
open Rime.Shake (Output)
variable {x : Caps} {D : Val → PMF ℤ} {y : Prices} {i : ℕ} {c : ℕ → ℕ} {I' Q' α' Θ : Type} {R' : Q' → Type} [Cost.Data I'] [Cost.Data Q'] [∀ z, Cost.Data (R' z)]
  [Cost.Data α'] [Nonempty α'] [Cost.Inj Q'] [Cost.Inj α'] {δ : ℝ≥0∞}

def allPort (x : Caps) (y : Prices) (c : ℕ → ℕ) (f : ℕ) : Port (Call x) (Shake.Replies x.ρ x.W Bytes x.L) :=
  ⟨fun z u => u = .inl (code z) ∧ (z.isRight → (code z).size ≤ x.B), fun _ => sized (2 ^ 24),
    fun z => if z.isLeft then steps y c (kind x z) (code z).size - (code z).size else f⟩
def spare : ℕ := 3 * 2 ^ 14
abbrev Whole (x : Caps) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) :=
  Layer (Keys x.ρ x.W) (Shake.Replies x.ρ x.W Bytes x.L) (Output x.ρ x.W Bytes) I' R' α'
structure Fitted (x : Caps) (D : Val → PMF ℤ) (y : Prices) (i : ℕ) (c : ℕ → ℕ) (δ : ℝ≥0∞) (M : Reduction) (L : Whole x I' R' α')
    (e : Θ → L.Z → ℕ × Val) (m : (z : L.Z) → Val → L.V z) (θ₀ : Θ) (bad : L.Z → Bool) (S : Θ → ℕ → Cost.Rep L.σ) (f start out b : ℕ) : Prop where
  turns : Turns (library x D y i) L.ν e m θ₀ bad
  rest : ∀ θ, Cert (library x D y i) δ M Sum.isLeft L (allPort x y c f) (Port.low (library x D y i) R' (2 ^ 23) (e θ) m) (S θ) never
    (sized (x.B + spare)) never (sized b) 0 (fun _ => out) fun _ => 0
  first : Picks (library x D y i) δ M.first (Port.low (library x D y i) R' (2 ^ 23) (e θ₀) m) L.first (sized (2 ^ 24)) (sized (2 ^ 18)) S start
  still : ∀ z, Skips (Sum.elim (fun _ => false) bad) (L.first z)
def Viewed (x : Caps) (D : Val → PMF ℤ) (y : Prices) (i : ℕ) (c : ℕ → ℕ) (δ : ℝ≥0∞) (M : Reduction) (L : Whole x I' R' α')
    (e : Θ → L.Z → ℕ × Val) (m : (z : L.Z) → Val → L.V z) (S : Θ → ℕ → Cost.Rep L.σ) (f out b : ℕ) (φ : Shape) (Φ : Val → ℕ) : Prop :=
  ∀ θ k s t, S θ k s t → (φ.fill t).Holds t ∧ (∀ j < 2, ∀ a g w, ∃ u ∈ lay (lends x i) a g M.ans (.node (site j w) (φ.fill t)),
    ∀ d, u.pre + (u.back d).1 ≤ units c a g j w (perms x j d)) ∧ φ.Writes keyBits (num 0) t (Φ t) ∧ Φ t ≤ room x c ∧
    ∃ S', Cert (library x D y i) δ M Sum.isLeft L (allPort x y c f) (Port.low (library x D y i) R' (2 ^ 23) (e θ) m) S' never
      (sized (x.B + spare)) never (sized b) 0 (fun _ => out) (fun _ => 0) ∧ S' k s t ∧
      ∀ k' s' t', S' k' s' t' → ∃ n, φ.Writes keyBits t t' n ∧ n + Φ t ≤ c 6 + Φ t'
variable {M : Reduction} {L : Whole x I' R' α'} {e : Θ → L.Z → ℕ × Val} {m : (z : L.Z) → Val → L.V z} {θ₀ : Θ} {bad : L.Z → Bool}
  {S : Θ → ℕ → Cost.Rep L.σ} {f start out b T : ℕ} {φ : Shape} {Φ : Val → ℕ} {A : Adversary x} {below : Q' → Bool}
def good (x : Caps) (z : Call x) : Prop := z.isRight → (code z).size ≤ x.B
theorem tops {fee} (c1 : 2 ^ 24 ≤ c 1) : Tops { allPort x y c f with fee := fee } (sized (x.B + spare)) (good x)
    (fun a : Output x.ρ x.W Bytes => (code a).size ≤ x.B) (c 1) :=
  ⟨fun _ h => ⟨rfl, h⟩, fun _ _ _ h => ⟨h.1, h.2.trans c1⟩, fun _ h => ⟨rfl, h.trans (Nat.le_add_right ..)⟩⟩
theorem Brief.fair (h : Brief x A) (vk) : Fair (good x) (fun a => (code a).size ≤ x.B) (A vk) :=
  Fair.of_calls (fun z u v => by simpa [v] using u) (h.2 vk).1 (h.2 vk).2
theorem _root_.Cost.Picks.wide {E : Library} {Q σ : Type} {R : Q → Type} {k J} {p : I' → Prog Q R (Keys x.ρ x.W × σ)} {S : Θ → ℕ → Cost.Rep σ} {a a' : ℕ} {r}
    (h : Picks E δ k J p (sized a) r S start) (l : a ≤ a') : Picks E δ k J p (sized a') r S start :=
  fun i w hw => (h i w hw).mono fun _ _ _ ⟨u, v⟩ => ⟨⟨u.1, u.2.trans l⟩, v⟩
theorem kind_lt (z : Call x) : kind x z < 2 := by rcases z with (_ | _) | _ <;> simp [kind]
theorem le_steps (h : 1 ≤ c 47 ∧ 1 ≤ c 51) (z : Call x) (ℓ : ℕ) : ℓ ≤ steps y c (kind x z) ℓ := by
  have : 1 ≤ c (47 + 4 * kind x z) := by rcases z with (_ | _) | _; exacts [h.1, h.2, h.2]
  have := Nat.mul_le_mul_right ℓ this
  unfold steps; omega
theorem Fitted.ruled (C : Fitted x D y i c δ M L e m θ₀ bad S f start out b) (V : Viewed x D y i c δ M L e m S f out b φ Φ)
    {mk : Val → Bool} (plain : Cost.Plain mk M.ans (c 3)) (hmk : ∀ z : Q', mk (code z) → below z) (c0 : M.size + 16 * φ.text ≤ c 0)
    (c1 : 2 ^ 24 ≤ c 1) (bits : 1 ≤ c 47 ∧ 1 ≤ c 51) (hT : start + 2 ^ 18 + (x.N * (f + x.B) + (out + x.B + b)) ≤ T) (hA : Brief x A) :
    Fast x D y i c Sum.isLeft T A M I' R' α' below ∧
      ∀ z : I', (code z).size ≤ 2 ^ 18 → Close (2 ^ 23) (δ * T) (L.run A z) ((layer x D y i Sum.isLeft M I' R' α').run A z) := by
  obtain ⟨h1, h2⟩ := family C.turns (tops (y := y) (f := f) c1) C.rest (C.first.wide c1) C.still hA.fair (fun vk => Charged.of_calls
    (bad := fun z => z.isRight ∧ x.B < (code z).size) (f := f + x.B) (b := out + x.B + b) (by
      rintro (z | z) u v
      exacts [absurd rfl u, Nat.add_le_add_left (by simpa using v) _]) (hA.1 vk) (hA.2 vk).1
    (spends_more (fun _ _ h => by omega) (hA.2 vk).2)) hT
  refine ⟨⟨φ, Φ, c0, h1 fun θ k s t hS => ?_, M.pointwise _ plain hmk⟩, h2⟩
  obtain ⟨v1, v2, v3, v4, S', C', v5, v6⟩ := V θ k s t hS
  refine ⟨(C.rest θ).quick (tops (y := y) (f := f) c1) low_grounded (fun z hz => ⟨fun u => by cases z; exacts [absurd u Bool.false_ne_true, absurd hz Bool.false_ne_true], ?_⟩) hS, ⟨v3, v4, fun z hz l => ?_⟩,
    fun z _ a _ g w => ⟨v1, v2 _ (kind_lt z) a g w⟩⟩
  · have := le_steps (y := y) bits z (code z).size
    simp only [allPort, if_pos hz]; omega
  · exact Ends.mono (fun _ _ ⟨_, _, ⟨_, k', u, _⟩, _⟩ => v6 k' _ _ u) ((C'.host z _ s t k hz ⟨rfl, fun _ => l⟩ v5).ends low_grounded 0)

def zeros (x : Caps) : Val := pair (code (0 : B 1344)) (code (0 : B x.L))
def zerosC (x : Caps) : Code := .pair (ap .shl (.num 1) (.num (8 * 1344))) (ap .shl (.num 1) (.num (8 * x.L)))
def replyC : Code := .ite (.comp .fst .fst) (.num 0) (.ite (.comp .fst (.comp .snd .fst)) (.comp .snd .snd) (.comp .fst .snd))
theorem run_zeros (h : x.L ≤ 642000) (E : Library) (v : Val) : ∃ n ≤ 2 ^ 23 + 2 ^ 14, run E (zerosC x) v = pure (zeros x, n) := by
  obtain ⟨_, j, e, rfl, l⟩ := (no_zeros (E := E) (v := v) 1344).out
  obtain ⟨_, j', e', rfl, l'⟩ := (no_zeros (E := E) (v := v) x.L).out
  have : (8 * x.L).size ≤ 23 := Nat.size_le.2 (by omega)
  have : (8 * 1344).size ≤ 21 := Nat.size_le.2 (by omega)
  exact ⟨j + j' + 1, by omega, by rw [zerosC, run, e, e']; rfl⟩
theorem run_else {E : Library} {p q r : Code} {v w : Val} {j n : ℕ} (h : run E p v = pure (num 0, j)) (h' : run E r v = pure (w, n)) :
    run E (.ite p q r) v = pure (w, j + n + 1) := by
  rw [run, h]; change Prog.bind (if num 0 = num 0 then _ else _) _ = _; rw [if_pos rfl, h']; rfl
theorem run_then {E : Library} {p q r : Code} {v w : Val} {j n : ℕ} (h : run E p v = pure (num 1, j)) (h' : run E q v = pure (w, n)) :
    run E (.ite p q r) v = pure (w, j + n + 1) := by
  rw [run, h]; change Prog.bind (if num 1 = num 0 then _ else _) _ = _; rw [if_neg (by simp), h']; rfl
theorem reply_ev (h : x.L ≤ 642000) (E : Library) (z : Call x) : Ev E (pair (code z) (zeros x)) (noTop x z) (sized (2 ^ 24)) replyC 14 := by
  rcases z with (z | z) | z
  · exact ⟨_, _, run_else (j := 3) rfl (run_else (j := 5) (n := 3) rfl rfl), ⟨rfl, (b_size (n := 1344) 0).le.trans (by norm_num)⟩, by decide⟩
  · exact ⟨_, _, run_else (j := 3) rfl (run_then (j := 5) (n := 3) rfl rfl), ⟨rfl, (b_size (n := x.L) 0).le.trans (by omega)⟩, by decide⟩
  · cases z <;> exact ⟨num 0, _, run_then (j := 3) (n := 1) rfl rfl, ⟨rfl, by decide⟩, by decide⟩
theorem run_marker (E : Library) (z : Call x) : ∃ j ≤ 4, run E Library.Programs.marker (code z) = pure (code z.isLeft, j) := by
  cases z
  exacts [⟨_, le_rfl, run_else (j := 1) (n := 2) rfl rfl⟩, ⟨_, by decide, run_then (j := 1) (n := 1) rfl rfl⟩]
theorem six_le (z : Hash) : 6 ≤ (code (Sum.inl z : Call x)).size := by
  have (y : Bytes) := Cost.Met.bytes_size y
  rcases z with y | y
  · change 6 ≤ 1 + (1 + (code y).size + 1) + 1; have := this y; omega
  · change 6 ≤ 1 + ((num 1).size + (code y).size + 1) + 1; have := this y; simp only [Val.size]; omega
def halted (x : Caps) (M : Reduction) : Reduction := M.halts x.q Library.Programs.marker replyC (quote (code (blank x))) (zerosC x)
theorem Fitted.printed (C : Fitted x D y i c δ M L e m θ₀ bad S f start out b) {a p Λ : ℕ} (row : x.ρ ∈ Rime.rows) (hq : x.q < 2 ^ 256)
    (hb : (code (blank x)).size ≤ spare) (split : ∀ j < 2, ∀ ℓ, steps y c j ℓ + 2 ≤ a + (p + 1) * ℓ) (bits : 1 ≤ c 47 ∧ 1 ≤ c 51)
    (c0 : M.size + M.ans.size + 2 ^ 16 ≤ c 0) (c1 : 2 ^ 24 ≤ c 1)
    (hT : start + a * x.q + 2 ^ 24 + ((p + 59) * Λ + x.N * (f + 346 + x.B) + (out + spare + 16 + x.B + b)) ≤ T) (hA : Brief x A)
    (hΛ : ∀ vk, Writes Sum.isLeft (A vk) Λ) :
    Fast x D y i c (fun _ => false) T A (halted x M) I' R' α' below ∧ ∀ z : I', (code z).size ≤ 2 ^ 18 → Close (2 ^ 23) (δ * T)
      (L.run (fun vk => Shared.Games.Roster.Core.cut Sum.isLeft (blank x) (A vk) x.q) z) ((layer x D y i (fun _ => false) (halted x M) I' R' α').run A z) := by
  have hL := reach_le x row
  have sq := Nat.size_le.2 hq
  let fee (z : Call x) : ℕ := if z.isLeft then p * (code z).size + 14 else f + 16
  have H (θ) := (C.rest θ).halts (n := x.q) (a := a) (m := 4) (m' := spare) (d := noTop x) (blank := blank x) (fee := fee) (k := zerosC x)
    (K := zeros x) (fun z v h => by cases h.1; exact run_marker _ z) (fun z => by
      have := le_steps (y := y) bits z (code z).size; have := split _ (kind_lt z) (code z).size
      cases z <;> simp only [allPort, fee, Sum.isLeft, if_true, Bool.false_eq_true, if_false, Bool.toNat_true, Nat.add_mul] at * <;> omega)
    (fun z v h => by cases h.1; exact (reply_ev hL _ z).le (by simp only [fee]; split_ifs <;> omega))
    fun v => ⟨_, _, run_quote _ v _, ⟨rfl, hb.trans (Nat.le_add_left ..)⟩, hb⟩
  obtain ⟨h1, h2⟩ := family (L := stopping L Sum.isLeft x.q (noTop x) (blank x)) (T := T) C.turns (tops (y := y) (f := f) c1) H
    ((C.first.wide c1).halts (run_zeros hL _)) (fun z => (C.still z).map _) hA.fair (fun vk => Charged.of_writes (p := Sum.isLeft)
      (m := (!Sum.isLeft ·)) (bad := fun z => z.isRight ∧ x.B < (code z).size) (a := p + 59) (f := f + 346 + x.B) (b := out + spare + 16 + x.B + b)
      (by
        rintro (z | z) - u
        · have := six_le (x := x) z; simp only [fee, Sum.isLeft, if_true, Nat.add_mul]; omega
        · cases u)
      (by
        rintro (z | z) - u
        · exact absurd rfl u
        · refine ⟨rfl, fun v => ?_⟩
          have : (code (Sum.inr z : Call x)).size ≤ x.B := by simpa using v
          simp only [fee, Sum.isLeft, Bool.false_eq_true, if_false]; omega)
      (hΛ vk) (hA.1 vk) (hA.2 vk).1 (spends_more (fun _ _ h => by omega) (hA.2 vk).2)) (by omega)
  refine ⟨⟨nought, fun _ => 0, ?_, h1 fun θ k s t hS => ⟨nofun, ⟨trivial, Nat.zero_le _, fun z hz l => ?_⟩, nofun⟩, nofun⟩,
    fun z hz => Close.left (stopping_alike A z).symm (h2 z hz)⟩
  · have := size_halts M x.q Library.Programs.marker replyC (quote (code (blank x))) (zerosC x)
    have : (x.q + 1).size ≤ 257 := Nat.size_le.2 (by omega)
    have : (8 * x.L).size ≤ 23 := Nat.size_le.2 (by omega)
    have : (8 * 1344).size ≤ 21 := Nat.size_le.2 (by omega)
    simp only [size_quote, zerosC, replyC, halted, spare, Code.size, Shape.text, Val.size, Nat.size_zero, Nat.size_one] at *; omega
  · exact Ends.mono (fun _ _ _ => ⟨0, trivial, Nat.zero_le _⟩) (((H θ).host z _ s t k hz ⟨rfl, fun _ => l⟩ hS).ends low_grounded 0)
end Rime.Counted
