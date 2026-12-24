import Gyre.Records.Witness.Runs
/-! # Encodings, toy primitives and ten parties -/
noncomputable section
namespace Gyre.Records.Witness
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Members)
open Gyre.Reshare (Committee)
open Gyre.Reshare.Witness (honest cast_inj cast_ne)
open Gyre.Keyed (Key Nil dist dist_bind dist_map dist_sample)
variable {p : Setup} {π : Primitives}

section Codes
instance : Countable (Committee p) := Function.Injective.countable (f := fun c => (c.members, c.point, c.T, c.f))
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by simp_all
variable [Countable π.kem.EK] [Countable π.kem.CT]
instance : Countable (Wire p π) := Function.Injective.countable (f := fun w => (w.spare, w.ct, w.c, w.kappa, w.item))
  fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e => by simp_all
instance : Countable (Head p π) := Function.Injective.countable (f := fun h => (h.wires, h.sigma, h.gamma))
  fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simp_all
instance : Countable (Script p π) := Function.Injective.countable (f := fun h => (h.D, h.heads, h.rest))
  fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simp_all
instance : Countable (Record p π) := Function.Injective.countable (f := fun h => (h.label, h.com, h.keys))
  fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simp_all
/-- The steps of a name, newest first. -/
def steps : Label p π → List (Record p π × ℕ × Members p × Script p π × Option (Rho × Vec 6 Fq))
  | .born R r M V rho t => [(R, r, M, V, some (rho, t))]
  | .moved old R r M V => (R, r, M, V, none) :: steps old
instance : Countable (Label p π) := Function.Injective.countable (f := steps) fun a b e => by
  induction a generalizing b with
  | born => cases b <;> simp_all [steps]
  | moved old R r M V ih =>
    cases b <;> simp only [steps, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and] at e
    obtain ⟨⟨rfl, rfl, rfl, rfl, -⟩, e⟩ := e
    rw [ih _ e]
instance : Countable (Job p π) := Function.Injective.countable
  (β := (Record p π × ℕ) ⊕ (Label p π × ℕ × ℕ × ℕ) ⊕ (Label p π × Record p π × ℕ))
  (f := fun | .keygen R r => .inl (R, r) | .sign a w B r => .inr (.inl (a, w, B, r)) | .reshare a R r => .inr (.inr (a, R, r)))
  fun a b e => by cases a <;> cases b <;> simp_all
instance : Countable (Claim p π) := Function.Injective.countable (β := Option (Script p π × Option (List Fq)))
  (f := fun | .vote => none | .vouch V => some (V, none) | .shares V v => some (V, some v))
  fun a b e => by cases a <;> cases b <;> simp_all
instance : Countable (Text p π) := Function.Injective.countable
  (β := ((ℕ × Job p π × π.kem.EK) ⊕ (Batch p π × Head p π) ⊕ (π.kem.EK × Party p)) ⊕ (Batch p π × Claim p π) ⊕
    (Purpose p π × π.kem.EK) ⊕ (Batch p π × Script p π × Parcels p π)) (f := fun
    | .hello n j e => .inl (.inl (n, j, e)) | .head s h => .inl (.inr (.inl (s, h))) | .objection e i => .inl (.inr (.inr (e, i)))
    | .claim s y => .inr (.inl (s, y)) | .link u e => .inr (.inr (.inl (u, e))) | .gift s V a => .inr (.inr (.inr (s, V, a))))
  fun a b e => by cases a <;> cases b <;> simp_all
/-- If keys and ciphertexts are countable, the signed texts have a one-to-one encoding. -/
theorem encodes : ∃ enc : Text p π → Bytes, Function.Injective enc := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Text p π)
  exact ⟨fun t => List.replicate (f t) 0, fun a b e => hf (by simpa using congrArg List.length e)⟩
end Codes

/-- Toy primitives with nine slots and 128 seats. Each signature passes the scheme's check. A link key is a uniform string, a ciphertext is the coin,
and the encapsulated key is their sum, so that only the right slot opens a link. -/
def toy : Primitives where
  sig := ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
  kem := ⟨Key, Key, Key, (fun k => (k, k)) <$> sample (unif Key), fun ek => (fun r => (r, r + ek)) <$> sample (unif Key),
    fun dk c => pure (c + dk)⟩
  checks _ _ _ := True
  opens dk c := c + dk
  wrap ek r := (r, r + ek)
  verify_eq _ _ _ := rfl
  decaps_eq _ _ := rfl
  encaps_eq _ := rfl
  slots := 9
  seats := 128
instance : Countable toy.kem.EK := inferInstanceAs (Countable Key)
instance : Countable toy.kem.CT := inferInstanceAs (Countable Key)
/-- The string with a single 1 at place `n`. -/
def unit (n : ℕ) : Key := fun i => if i.val = n then 1 else 0
theorem unit_inj {a b : ℕ} (ha : a < 256) (e : unit a = unit b) : a = b := by
  by_contra d; simpa [unit, d] using congrFun e ⟨a, ha⟩
def toySeeds (n : ℕ) : Seeds n toy := ⟨fun _ => ((), ()), fun b => (unit b, unit b), fun _ b => ((0 : Key), 0 + unit b), fun _ _ => 0⟩
theorem mem_each {α : Type} {n : ℕ} {f : Fin n → Prog Empty Nil α} {v : Fin n → α} (h : ∀ i, v i ∈ (dist (f i)).support) :
    v ∈ (dist (each n f)).support := by
  induction n with
  | zero => exact (PMF.mem_support_pure_iff ..).2 (funext fun i => i.elim0)
  | succ n ih =>
    simp only [each, dist_bind, PMF.mem_support_bind_iff]
    exact ⟨_, h 0, _, ih fun i => h i.succ, (PMF.mem_support_pure_iff ..).2 (Fin.cons_self_tail v).symm⟩
theorem toy_fine (hT : p.T ≤ 128) : Fine (p := p) (toySeeds p.N) := by
  have u {α : Type} (f : Key → α) (k) : f k ∈ (dist (f <$> sample (unif Key))).support := by
    rw [dist_map, dist_sample]; exact (PMF.mem_support_map_iff ..).2 ⟨k, PMF.mem_support_uniformOfFintype _, rfl⟩
  refine ⟨?_, fun a b e => Fin.ext (unit_inj (a.2.trans (by decide)) e), fun _ _ => rfl,
    fun _ _ => ⟨(), (PMF.mem_support_pure_iff ..).2 rfl, trivial⟩, hT⟩
  simp only [seeds, dist_bind, PMF.mem_support_bind_iff, dist_sample]
  exact ⟨_, mem_each fun _ => (PMF.mem_support_pure_iff ..).2 rfl, _, mem_each fun b => u (fun k => (k, k)) (unit b), _,
    mem_each fun _ => mem_each fun b => u (fun r => (r, r + unit b)) 0, _, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_pure_iff ..).2 rfl⟩

/-- Ten parties, of which 8 and 9 are corrupt. The setting of a job is its number of rows. -/
abbrev ten : Setup := ⟨10, 6, 2, 46674, 13, {8, 9}, fun r _ => (r.getD 0).unpair.1⟩
/-- Four honest members at the points 1 to 4, threshold 3 and bound 1. -/
def first : Committee ten := ⟨{0, 1, 2, 3}, fun j => ((j.val + 1 : ℕ) : Fq), 3, 1⟩
/-- Committees at odd points. Party 3 is also in the first committee, at another point. -/
def odd (members : Finset (Party ten)) (T f : ℕ) : Committee ten := ⟨members, fun j => ((2 * j.val + 1 : ℕ) : Fq), T, f⟩
abbrev second := odd {3, 4, 5, 6, 7} 5 2
/-- The same with one corrupt member. -/
abbrev mixed := odd {3, 4, 5, 6, 7, 8} 5 2
/-- Two corrupt members and the bound 1. -/
abbrev unfit := odd {7, 8, 9} 3 1
theorem first_ok : first.Ok := by
  refine ⟨by decide, by decide, by decide, by decide, fun i _ j _ h => Fin.ext ?_, fun j _ => cast_ne (by omega) (by have := j.2; dsimp at this; omega)⟩
  have := cast_inj (by have := i.2; dsimp at this; omega) (by have := j.2; dsimp at this; omega) h
  omega
theorem odd_ok {m T f} (h : #m ≤ 6 ∧ 2 * f + 1 ≤ T ∧ T ≤ #m ∧ f ≤ 2) : (odd m T f).Ok := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun i _ j _ h => Fin.ext ?_, fun j _ => cast_ne (by omega) (by have := j.2; dsimp at this; omega)⟩
  have := cast_inj (by have := i.2; dsimp at this; omega) (by have := j.2; dsimp at this; omega) h
  omega
theorem room_ten {c : Committee ten} {r v : ℕ} (hr : r ≤ 46674) (h : #(honest c) - c.f = 3) (hv : v ≤ r * 3) : Room c r v := fun _ _ => by
  simp only [h, Option.getD_some, Nat.unpair_pair, min_eq_right hr, hv]
theorem both_ten (hs : 9 ≤ π.slots) {m T f} (h : #m ≤ 6 ∧ 2 * f + 1 ≤ T ∧ T ≤ #m ∧ f ≤ 2) (one : 1 ≤ f) (few : #(honest (odd m T f)) ≤ 5) :
    Both π first (odd m T f) 4830 :=
  ⟨first_ok, le_rfl, odd_ok h, one, by decide, ⟨by simp, by decide, by decide⟩, room_ten (by omega) (by decide) (by omega),
    room_ten (by omega) (by decide) (show 1280 * f ≤ _ by omega), by rw [show #(honest first) = 4 by decide]; omega, by decide⟩
end Gyre.Records.Witness
