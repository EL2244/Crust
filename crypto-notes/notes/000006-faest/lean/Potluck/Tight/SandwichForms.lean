import Potluck.Tight.Defs
/-! Averages over independent copies of the last hash, and Jensen's inequality for bilinear forms. -/
namespace Faest.Tight.Sandwich
open Quantum
variable {m d : Nat} {α : Type}

theorem Es_swap (L L' : List Query) (f : Fn m → Fn m → Rat) (H H' : Fn m) :
    Es L (fun X => Es L' (f X) H') H = Es L' (fun Y => Es L (fun X => f X Y) H) H' := by
  induction L generalizing H with
  | nil => rfl
  | cons x L ih => simp only [Es_cons, ih, Es_avg]

/-- The values on `D.map r` may be copied from an independent table. -/
theorem Es_copy {r : Query → Query} (hr : ∀ a b, r a = r b → a = b) {D L : List Query} (hD : ∀ q ∈ D, q ∈ L) {G : Fn m}
    {W : Fn m → Fn m} (h1 : ∀ X, ∀ q ∈ D, W X (r q) = X q) (h2 : ∀ X x, x ∉ D.map r → W X x = G x) (f : Fn m → Rat) (H0) :
    Es (D.map r) f G = Es L (fun X => f (W X)) H0 := by
  have dep : ∀ X X' : Fn m, (∀ q ∈ D, X q = X' q) → f (W X) = f (W X') := fun X X' h => congrArg f (funext fun x => by
    by_cases e : x ∈ D.map r
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 e; rw [h1 _ _ hq, h1 _ _ hq, h q hq]
    · rw [h2 _ _ e, h2 _ _ e])
  rw [Es_congr_on (g := fun G' => f (W fun q => G' (r q))) fun G' s => congrArg f (funext fun x => by
      by_cases e : x ∈ D.map r
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 e; rw [h1 _ _ hq]
      · rw [h2 _ _ e, s x e]), Es_rename hr D fun X => f (W X), ← Es_tower hD]
  exact ((Es_congr fun H => Es_base dep D fun q a b => absurd a b).trans (Es_const ..)).symm

def mix (n : Nat) (B : Query → Bool) (X H : Fn m) : Fn m := fun q => if q ∈ pts23 n ∧ B q = true then X q else H q

theorem Es_mix (n B) (f : Fn m → Rat) (H H0) : Es ((pts23 n).filter B) f H = Es (pts23 n) (fun X => f (mix n B X H)) H0 := by
  have := Es_copy (r := id) (fun _ _ h => h) (D := (pts23 n).filter B) (L := pts23 n) (G := H) (W := fun X => mix n B X H)
    (fun q h => (List.mem_filter.1 h).1) (fun X q h => ite_eq_left (List.mem_filter.1 h))
    (fun X x h => ite_eq_right fun k => h (by rw [List.map_id]; exact List.mem_filter.2 k)) f H0
  rwa [List.map_id] at this

theorem resample (n B) (f : Fn m → Rat) (H0) :
    Es (pts23 n) f H0 = Es (pts23 n) (fun X => Es (pts23 n) (fun H => f (mix n B X H)) H0) H0 := by
  rw [Es_swap, ← Es_tower (S := (pts23 n).filter B) (fun q h => (List.mem_filter.1 h).1) f]
  exact Es_congr fun H => Es_mix ..

noncomputable def mean (n : Nat) (H0 : Fn m) (Ψ : Fn m → PState m d) : PState m d := fun H w => Es (pts23 n) (fun X => Ψ X H w) H0

def pin (n : Nat) (B : Query → Bool) (ψ : PState m d) (X : Fn m) : PState m d := fun H => ψ (mix n B X H)

theorem miss_eq (n H0 B) (ψ : PState m d) : miss n B ψ = mean n H0 (pin n B ψ) :=
  funext fun _ => funext fun _ => Es_mix ..

theorem pnorm_pin (n H0 B) (ψ : PState m d) : pnorm n H0 ψ = Es (pts23 n) (fun X => pnorm n H0 (pin n B ψ X)) H0 := resample ..

def comb (a : Rat) (u v : QState d) : QState d := fun w => a * u w + v w

def Lin (f : PState m d → Rat) : Prop := ∀ a ψ χ, f (fun H => comb a (ψ H) (χ H)) = a * f ψ + f χ

theorem Lin.mean {f : PState m d → Rat} (h : Lin f) (n H0 Ψ) : f (mean n H0 Ψ) = Es (pts23 n) (fun X => f (Ψ X)) H0 := by
  unfold Lin comb at h
  have zero : f (fun _ _ => 0) = 0 := by
    have := h 1 (fun _ _ => 0) fun _ _ => 0
    simp only [Rat.mul_zero, Rat.add_zero] at this; clear h; grind
  have sum : ∀ (c : Rat) (g : BitVec m → PState m d) (l : List (BitVec m)),
      f (fun H w => c * lsum l fun a => g a H w) = c * lsum l fun a => f (g a) := fun c g l => by
    induction l with
    | nil => simpa using zero
    | cons a l ih => simp only [lsum_cons, Rat.mul_add]; rw [h, ih]
  unfold Sandwich.mean
  generalize pts23 n = L
  induction L generalizing H0 with
  | nil => rfl
  | cons x L ih =>
    simp only [Es_cons, ← ih, avg, Rat.div_def, Rat.mul_comm (lsum _ _)]
    exact sum _ (fun a H w => Es L (fun X => Ψ X H w) (upd H0 x a)) _

structure Bi (F : PState m d → PState m d → Rat) : Prop where
  left : ∀ χ, Lin fun ψ => F ψ χ
  right : ∀ ψ, Lin (F ψ)

theorem Bi.sub {F G : PState m d → PState m d → Rat} (f : Bi F) (g : Bi G) : Bi fun ψ χ => F ψ χ - G ψ χ :=
  ⟨fun χ a u v => by have := f.left χ a u v; have := g.left χ a u v; grind,
    fun χ a u v => by have := f.right χ a u v; have := g.right χ a u v; grind⟩

theorem Bi.jensen {F : PState m d → PState m d → Rat} (f : Bi F) (pos : ∀ ψ, 0 ≤ F ψ ψ) (n H0 Ψ) :
    F (mean n H0 Ψ) (mean n H0 Ψ) ≤ Es (pts23 n) (fun X => F (Ψ X) (Ψ X)) H0 := by
  have key : ∀ φ ψ, F φ ψ + F ψ φ - F φ φ ≤ F ψ ψ := fun φ ψ => by
    have h := pos fun H => comb (-1) (φ H) (ψ H)
    have a := f.left φ (-1) φ ψ; have b := f.left ψ (-1) φ ψ
    rw [f.right] at h; clear pos; grind
  have := Es_mono (L := pts23 n) (H := H0) fun X => key (mean n H0 Ψ) (Ψ X)
  rw [Es_sub, Es_add, Es_const, ← (f.right _).mean, ← (f.left (mean n H0 Ψ)).mean] at this
  clear key pos; grind

def ip (u v : QState d) : Rat := lsum (List.finRange d) fun w => u w * v w

theorem ip_left (a) (u u' v : QState d) : ip (comb a u u') v = a * ip u v + ip u' v := by
  simp only [ip, comb, ← lsum_mul_left, ← lsum_add]; exact lsum_congr fun _ _ => by grind
theorem ip_right (a) (u v v' : QState d) : ip u (comb a v v') = a * ip u v + ip u v' := by
  simp only [ip, comb, ← lsum_mul_left, ← lsum_add]; exact lsum_congr fun _ _ => by grind
theorem ip_self (u : QState d) : ip u u = qnorm u := (qnorm_eq u).symm

noncomputable def pip (n : Nat) (H0 : Fn m) (ψ χ : PState m d) : Rat := Es (pts23 n) (fun H => ip (ψ H) (χ H)) H0

theorem pip_self (n H0) (ψ : PState m d) : pip n H0 ψ ψ = pnorm n H0 ψ := Es_congr fun _ => ip_self _
theorem pip_bi (n) (H0 : Fn m) : Bi (pip (d := d) n H0) := by
  constructor <;> intro _ _ _ _ <;> simp only [pip, ip_left, ip_right, Es_add, Es_mul_left]
theorem pnorm_pos (n H0) (ψ : PState m d) : 0 ≤ pnorm n H0 ψ := Es_nonneg fun _ => qnorm_nonneg _

theorem miss_le (n H0 B) (ψ : PState m d) : pnorm n H0 (miss n B ψ) ≤ pnorm n H0 ψ := by
  have := (pip_bi n H0).jensen (fun ψ => by rw [pip_self]; exact pnorm_pos ..) n H0 (pin n B ψ)
  simp only [pip_self] at this
  rwa [← miss_eq, ← pnorm_pin] at this

/-- The block `b` is retired. Its two copies were independent on `k` and equal on the rest. -/
theorem retire {F : PState m d → PState m d → Rat} (f : Bi F) {n H0} (pos : ∀ ψ, 0 ≤ F ψ ψ) (le : ∀ ψ, F ψ ψ ≤ pnorm n H0 ψ)
    {k b : Query → Bool} (sub : ∀ q, k q = true → b q = true) (ψ) {S : Rat}
    (hS : S = Es (pts23 n) (fun X => Es (pts23 n) (fun Y => F (pin n b ψ X) (pin n b ψ (mix n k Y X))) H0) H0) :
    F (miss n b ψ) (miss n b ψ) ≤ S ∧ pnorm n H0 (miss n b ψ) - F (miss n b ψ) (miss n b ψ) ≤ pnorm n H0 (miss n k ψ) - S := by
  have m1 : ∀ X Y H : Fn m, mix n k Y (mix n b X H) = mix n b (mix n k Y X) H := fun X Y H => funext fun q => by
    have := sub q; clear pos le hS sub; simp only [mix]; grind
  have m2 : ∀ X Y Z : Fn m, mix n k Z (mix n k Y X) = mix n k Z X := fun X Y H => funext fun q => by
    simp only [mix]; split <;> rfl
  have e1 : ∀ X, pin n b (miss n k ψ) X = mean n H0 fun Y => pin n b ψ (mix n k Y X) := fun X => by
    rw [miss_eq n H0]; funext H w; simp only [pin, mean, m1]
  have e2 : mean n H0 (pin n b (miss n k ψ)) = miss n b ψ := by
    rw [miss_eq n H0 b]; funext H w; simp only [mean, e1]
    rw [Es_swap]; exact (resample n k (fun X => pin n b ψ X H w) H0).symm
  have e3 : S = Es (pts23 n) (fun X => F (pin n b (miss n k ψ) X) (pin n b (miss n k ψ) X)) H0 := by
    rw [hS, resample n k, Es_swap]
    refine Es_congr fun X => ?_
    rw [e1]
    refine Eq.trans (Es_congr fun Y => ?_) ((f.left _).mean ..).symm
    simp only [m2]; exact ((f.right _).mean ..).symm
  have j1 := f.jensen pos n H0 (pin n b (miss n k ψ))
  have j2 := ((pip_bi n H0).sub f).jensen (fun ψ => by
    rw [pip_self]; exact (Rat.le_iff_sub_nonneg _ _).1 (le ψ)) n H0 (pin n b (miss n k ψ))
  simp only [pip_self, Es_sub] at j2
  rw [e2, ← e3] at j1 j2
  rw [← pnorm_pin] at j2
  exact ⟨j1, j2⟩

end Faest.Tight.Sandwich
