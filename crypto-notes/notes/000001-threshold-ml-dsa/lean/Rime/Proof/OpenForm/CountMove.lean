import Common.Tools.Prog
import Rime.Proof.OpenForm.Spec
import Rime.Proof.Oracle.Lifted.Base
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open Shared.Games.Lifted (leaves_any leaves_map leaves_fixed)
open scoped ENNReal
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} {ℓ : Line} {W : World ℓ.n}

theorem fix_bind (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
theorem fix_via (g : (z : Z') → V' z) {h : (z : Z) → Prog Z' V' (V z)} {g' : (z : Z) → V z}
    (e : ∀ z, fixed g (h z) = .pure (g' z)) (p : Prog Z V α) : fixed g (p.via h) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (fix_bind g (h z) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem avg_le {p : PMF α} {φ : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, φ a ≤ c) : avg p φ ≤ c := by
  calc avg p φ ≤ ∑' a, p a * c := ENNReal.tsum_le_tsum fun a => by
        by_cases m : a ∈ p.support
        · exact mul_le_mul_right (h a m) _
        · simp [(PMF.apply_eq_zero_iff p a).2 m]
    _ = c := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem avg_mono {p : PMF α} {φ φ' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, φ a ≤ φ' a) : avg p φ ≤ avg p φ' :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases m : a ∈ p.support
    · exact mul_le_mul_right (h a m) _
    · simp [(PMF.apply_eq_zero_iff p a).2 m]
theorem avg_add (p : PMF α) (φ φ' : α → ℝ≥0∞) : avg p (fun a => φ a + φ' a) = avg p φ + avg p φ' := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem avg_fix_bind (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) (φ : β → ℝ≥0∞) :
    avg (fixed g (p >>= f)) φ = avg (fixed g p) fun a => avg (fixed g (f a)) φ := by rw [fix_bind, avg_bind]; rfl

def Moves (grow : Prop) (s s' : State ℓ W) : Prop := s'.links = s.links ∨
  (∃ l, l.out = [] ∧ l.drawn = [] ∧ s'.links = s.links ++ [l]) ∨
  ∃ n l l', s.links[n]? = some l ∧ s'.links = s.links.set n l' ∧ l'.out.length ≤ l.out.length + 1 ∧
    (l'.drawn = l.drawn ∨ grow ∧ ∃ f, l'.drawn = f :: l.drawn)
theorem order_drawn {l l' : Wire ℓ W} {o r} (h : l.order o = some (r, l')) : l'.drawn = l.drawn := by
  cases o with
  | offer x => cases h; rfl
  | commit salt S => obtain ⟨u, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; rfl
  | reveal c =>
    simp only [Wire.order, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, _, -, -, rfl⟩ := h; rfl
  | sign sd sig =>
    simp only [Wire.order, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, -, rfl⟩ := h; rfl
def Call.isCarry : Call ℓ W → Bool | .carry .. => true | _ => false
theorem moves (off lie) (x : Call ℓ W) (s : State ℓ W) :
    Leaves (fun y => Moves x.isCarry s y.2) (answer off lie x s) := by
  cases x with
  | ora z => exact leaves_map _ fun _ => .inl rfl
  | start p r => exact leaves_map _ fun _ => .inl (by dsimp only; split <;> rfl)
  | link i p r secret other =>
    refine leaves_any _ fun g' => ?_
    have key : ∀ a : Option (Held (setting ℓ W)), Moves False s (match s.group, g', a with
        | some (_, g), some g', some a => if Holds off .gid (g'.gid = g.gid) then
          { s with links := s.links ++ [⟨i, (p, r), g', a, ⟨none, none⟩, [], [], none, none, none, []⟩] } else s
        | _, _, _ => s) := fun a => by
      split
      · split
        · exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)
        · exact .inl rfl
      · exact .inl rfl
    have key' := fun a => show Moves (false = true) s _ from (by simpa using key a)
    dsimp only; split
    · exact key' _
    · exact leaves_any _ fun a => key' a
  | ask n o =>
    show Moves _ s _
    dsimp only; split
    · next l hl =>
      split
      · next r l' _ h => exact .inr (.inr ⟨n, l, _, hl, rfl, by simp, .inl (order_drawn (l' := l') h)⟩)
      · exact .inl rfl
    · exact .inl rfl
  | carry n k room =>
    rw [answer]; split
    · next l hl =>
      split
      · refine leaves_any _ fun y => leaves_any _ fun e => .inr (.inr ⟨n, l, _, hl, rfl, by simp, ?_⟩)
        dsimp only; split
        · cases y.2.1.offer
          · exact .inl rfl
          · exact .inr ⟨rfl, _, rfl⟩
        · exact .inl rfl
      · exact .inl rfl
    · exact .inl rfl
  | bring n k =>
    rw [answer]; split
    · next l _ hl =>
      split
      · next v _ _ =>
        refine leaves_any _ fun _ => ?_
        split
        · refine leaves_any _ fun ok => ?_
          show Moves _ s _
          dsimp only; split
          · exact .inr (.inr ⟨n, l, _, hl, rfl, by cases v <;> simp [Wire.keep], .inl (by cases v <;> rfl)⟩)
          · exact .inl rfl
        · exact .inl rfl
      · exact .inl rfl
    · exact .inl rfl
  | close n =>
    show Moves _ s _
    dsimp only; split
    · next l hl => exact .inr (.inr ⟨n, l, _, hl, rfl, by simp, .inl rfl⟩)
    · exact .inl rfl
  | drop n _ _ =>
    show Moves _ s _
    dsimp only; split
    · next l hl => exact .inr (.inr ⟨n, l, _, hl, rfl, by simp, .inl rfl⟩)
    · exact .inl rfl
theorem sum_set (f : α → ℕ) {l : List α} {n : ℕ} {a : α} (h : l[n]? = some a) (b : α) :
    ((l.set n b).map f).sum + f a = (l.map f).sum + f b := by
  induction l generalizing n with
  | nil => simp at h
  | cons x l ih =>
    cases n with
    | zero => obtain rfl : x = a := by simpa using h
              simp; omega
    | succ n => have := ih (n := n) (by simpa using h); simp at this ⊢; omega
def weight (c e d : ℕ) (s : State ℓ W) : ℕ := (s.links.map fun l => c + e * l.out.length + d * l.drawn.length).sum
theorem Moves.weight {grow} {s s' : State ℓ W} (h : Moves grow s s') (c e d : ℕ) : Blame.weight c e d s' ≤ Blame.weight c e d s + max c (e + d) := by
  unfold Blame.weight
  rcases h with h | ⟨l, h1, h2, h⟩ | ⟨n, l, l', h1, h, h2, h3⟩
  · rw [h]; omega
  · rw [h]; simp [h1, h2]
  · rw [h]
    have := sum_set (fun l : Wire ℓ W => c + e * l.out.length + d * l.drawn.length) h1 l'
    have h4 : l'.drawn.length ≤ l.drawn.length + 1 := by rcases h3 with h3 | ⟨-, f, h3⟩ <;> simp [h3]
    have := Nat.mul_le_mul_left e h2; have := Nat.mul_le_mul_left d h4
    have := le_max_right c (e + d)
    simp only [Nat.mul_add] at *; omega
end Rime.OpenForm.Blame
