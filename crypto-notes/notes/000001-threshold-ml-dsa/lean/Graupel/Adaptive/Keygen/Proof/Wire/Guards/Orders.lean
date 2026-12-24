import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Begin
/-! # From the game over three parts to the game over the tables: an order from its phases -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Links (Tools Seat Order Steps Vow Part Coins Exact)
open Graupel.Keygen.Links.Counts (step_none step_some)
open Graupel.Release (Entry)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}
  {k : Desk Λ} {B : Option (Finset Party)} {g : Config (scheme F T N)} {l : List Entry} {i : Party} {o : Order Λ} {n : ℕ}
  {x : Lower Λ} {y : Tables Λ} {V : Vault Λ}

/-- A step with no message. -/
theorem ends_none {s} (fell : k.fallen = fallen T N F g)
    (c : Core T N h F e P a b { k with seats := update k.seats i s, vault := V } B g n x y) :
    Ends T N h F e P a b k B g l i o n ((none, none, s), V.store, x) ((none, none, s), V, y) := by
  intro u hu
  rw [endR, if_neg (fun c => nomatch c.1), mem_lawWith_pure] at hu
  subst hu
  exact ⟨rfl, rfl, fell, c⟩
theorem ends_idle (fell : k.fallen = fallen T N F g) (c : Core T N h F e P a b k B g n x y) :
    Ends T N h F e P a b k B g l i o n ((none, none, k.seats i), k.vault.store, x) ((none, none, k.seats i), k.vault, y) :=
  ends_none fell (by rw [update_eq_self]; exact c)
theorem Ends.more {n' r r'} (c : Ends T N h F e P a b k B g l i o n r r') (m : n ≤ n') : Ends T N h F e P a b k B g l i o n' r r' :=
  fun u hu => ⟨(c u hu).1, (c u hu).2.1, (c u hu).2.2.1, (c u hu).2.2.2.more m⟩
theorem tested_free {z} (m : Tested k i z) : ¬ Apart N h k B z := by
  rcases z with ⟨n, j, j', _ | _ | _ | _ | _⟩ | z <;> first | exact m.elim | exact tag_free
theorem sum_le (n : ℕ) : 128 * ((n + 128 : ℕ) / 2 ^ 512) + 128 / 2 ^ 256 + (0 + (0 + (n + 128 + 128 : ℕ) / 2 ^ 512)) ≤
    (256 * ((n + 256 : ℕ) / 2 ^ 512) + 128 / 2 ^ 256 : ℝ≥0∞) := by
  rw [zero_add, zero_add, add_right_comm, show (256 : ℝ≥0∞) = 128 + 128 by norm_num, add_mul]
  gcongr
  · omega
  · exact le_mul_of_one_le_left' (by norm_num)
theorem orders_of (hears : Hears) (gathers : Gathers) (speaks : Speaks fun ι => 23 ≤ ι ∧ ι ≤ 31) : Orders fun _ => True := by
  rintro Λ T N h loads E F e P a b fit keep point whole i o n ⟨⟨B, u⟩, x⟩ ⟨⟨k, g, l⟩, y⟩ ⟨eq, fell, c⟩ -
  dsimp only at eq fell c
  subst eq
  by_cases hi : i ∈ honest N k.fallen
  swap
  · rw [left, right, under, under, laid, middle, ← fell, if_pos hi, if_pos hi, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
    exact (Coupled.pure ⟨rfl, rfl, fell, c.more (Nat.le_add_right ..)⟩).mono (fun _ _ => id) le_rfl zero_le
  refine order_on fell hi ?_
  have idle := (Coupled.pure ((ends_idle (l := l) (i := i) (o := o) fell c).more (n.le_add_right 256))).mono (fun _ _ => id) le_rfl
    (zero_le (a := (256 * ((n + 256 : ℕ) / 2 ^ 512) + 128 / 2 ^ 256 : ℝ≥0∞)))
  rcases o with ⟨name, past, names, keys⟩ | ⟨p, sealed, tags⟩
  · by_cases r : (k.seats i).round = 22
    · exact (begins Λ T N h loads E F e P a b fit keep point k i B g l n x y name past names keys (c.midway fell hi) r).mono
        (fun _ _ u => u.more (Nat.le_add_right ..)) le_rfl zero_le
    · rw [Seat.step, if_pos r]; exact idle
  rcases take : (k.seats i).view.take (k.seats i).round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none _ _ take]; exact idle
  have r := Keygen.Whole.Order.take_range take
  rw [step_some _ _ take]
  refine (seq_on (hears Λ T N h loads E F e P a b fit keep point k B g n x y i p tags c hi (by rw [take]; rfl)) ?_).mono
    (fun _ _ => id) le_rfl (sum_le n)
  rintro ⟨ok, _, x₁⟩ ⟨_, V, y₁⟩ ⟨rfl, rfl, vault, gains, hashes, -, size, prints, heard⟩
  dsimp only at vault gains hashes size prints heard ⊢
  have c₁ : Midway T N h F e P a b k B g i (Tested k i) (n + 128) x₁ V y₁ := ⟨fell, hi, vault, gains.answers.1, hashes, size,
    c.order.gain gains.answers.2, c.tags.but.gain gains fun _ _ _ _ _ => id, prints, c.cells.gain gains fun _ => tested_free⟩
  have stop {x y} (c : Midway T N h F e P a b k B g i (Tested k i) (n + 128) x V y) :
      Ends T N h F e P a b k B g l i (.reply p sealed tags) (n + 256) ((none, none, { k.seats i with round := 0 }), k.vault.store, x)
        ((none, none, { k.seats i with round := 0 }), V, y) :=
    c.store ▸ ends_none fell ((c.stop r).more (by omega))
  by_cases pass : ok
  swap
  · rw [if_pos pass]; exact (Coupled.pure (stop c₁)).mono (fun _ _ => id) le_rfl zero_le
  rw [if_neg (not_not.2 pass)]
  refine seq_on (Rel := fun r r' => r.1 = r'.1 ∧ r.2.1 = k.vault.store ∧ r'.2.1 = V ∧
    Midway T N h F e P a b k B g i (Tested k i) (n + 128) r.2.2 V r'.2.2 ∧ r.2.2.2.1.1 = x₁.2.1.1) ?_ ?_
  · split_ifs with q
    exacts [gathers Λ T N h loads E F e P a b fit keep point k i B g _ x₁ V y₁ _ c₁ (heard pass) q, Coupled.pure ⟨rfl, rfl, rfl, c₁, rfl⟩]
  rintro ⟨z, _, x₂⟩ ⟨_, _, y₂⟩ ⟨rfl, rfl, rfl, c₂, same⟩
  dsimp only at c₂ same ⊢
  rw [← c₂.store]
  refine seq_on (take_on (S := fun _ => False) (Keygen.Whole.Order.take_plain take) c₂.answers) fun _ _ ⟨still, reads⟩ => ?_
  obtain ⟨v, x₃, y₃, rfl, rfl, q⟩ := Still.split still
  have c₃ := c₂.quiet q (fun _ => False.elim) fun _ _ _ _ _ => False.elim
  have takes := Keygen.Whole.Order.takes_of_reads take reads
  dsimp only at takes ⊢
  rw [c₂.store]
  by_cases passes : Seat.Passes T N loads { k.seats i with points := z } v (k.seats i).round
  · exact speaks Λ T N h loads E F e P a b fit keep point k i ⟨(takes_low takes).1, r.2⟩ B g l _ x₃ _ y₃ p sealed tags z v c₃
      (by rw [q.left, same]; exact heard pass) takes passes
  · rw [Keygen.Links.Counts.finish, if_pos passes]
    exact (Coupled.pure (stop c₃)).mono (fun _ _ => id) le_rfl zero_le
end Graupel.Adaptive.Keygen.Wire.Guard
