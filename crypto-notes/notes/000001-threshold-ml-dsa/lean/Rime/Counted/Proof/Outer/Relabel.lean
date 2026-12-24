import Cost.Proof.ShapeMore
import Cost.Proof.StepCase
import Rime.Counted.Proof.Outer.Base
import Rime.Proof.Shake.TurnString
open Cost Rime.Encoding Rime.Model Rime.Shake
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Outer
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans)
open Cost.Data (code)
open Rime.Counted.Library.Programs (atop port tuple)
open scoped ENNReal
open Rime.Shake (relabel carrier moveString turn called swap Above)
open Function (Injective)
variable {x : Caps} {E : Library} {δ : ℝ≥0∞} {φ : Fees} {θ : Ghost x} {v w t : Val}

set_option maxRecDepth 20000 in
theorem key_fits (x : Caps) : x.C.w.Fits :=
  ⟨bytes_injective 2592, bytes_injective 1568, bytes_injective 1568, bytes_length (n := 2592), bytes_length (n := 1568)⟩
theorem move_length (τ : Equiv.Perm (B 2592)) (y : Bytes) : (moveString x.C τ y).length = y.length :=
  Shake.moveString_length (key_fits x)
theorem move_none (y : Bytes) : moveString x.C 1 y = y := Shake.moveString_one (key_fits x)
theorem size_moved (z : Hash) : (Cost.Data.code (moved θ z)).size = (Cost.Data.code z).size := by
  cases z with
  | inl y => rfl
  | inr y => change _ + (Cost.Data.code (moveString x.C θ.τ y)).size + 1 = _ + (Cost.Data.code y).size + 1; rw [Cost.Met.bytes_size, Cost.Met.bytes_size, move_length]
abbrev Over (x : Caps) := Prog ((Hash ⊕ Model.Move x.ρ x.W) ⊕ _root_.Empty) (Two (Model.Replies (Shake.full x.C)) Nothing)
def onReal (θ : Ghost x) : (z : Hash) → Over x (Ans x.L z) := fun z => .ask (.inl (.inl (moved θ z))) fun r =>
  .ret (match z, r with | .inl _, r => r | .inr _, r => r)
theorem swap_called (z : Hash) : called (Shake.swap x.C θ.τ z) = onReal θ z := by cases z <;> rfl
theorem real_call {z : Hash} (h : (Cost.Data.code z).size ≤ most x φ) : (fullPort θ φ).call (.inl (moved θ z)) (.inl (pair (num 0) (Cost.Data.code z))) :=
  ⟨_, rfl, ⟨rfl, z, rfl, rfl, h⟩, iff_of_true rfl rfl⟩
instance : Handles E δ (atop E (fullPort θ φ)) v x (onReal θ) tagged (x.lam + (hashFee φ x.lam + 70) + 6) :=
  Handles.tagged fun z hz => ⟨real_call (hz.trans (by unfold most; omega)), by
    have := Nat.mul_le_mul_left φ.bit hz
    change hashFee φ (Cost.Data.code (moved θ z)).size + 64 + 6 ≤ _
    rw [size_moved]; unfold hashFee; omega, by cases z <;> exact fun _ _ => id⟩

def Matches {n : ℕ} (vk : Fin n → Option (B 2592)) (xi : Fin n → Option Key) : Prop :=
  (∀ j, vk j = none ↔ xi j = none) ∧ ∀ i j, vk i = vk j ↔ xi i = xi j
theorem carrier_iff {n : ℕ} (vk : Fin n → Option (B 2592)) (xi : Fin n → Option Key) :
    (carrier vk fun j => (xi j).map Shake.Stock.pad).isSome ↔ Matches vk xi := by
  have inj := Option.map_injective Shake.Stock.pad.injective
  rw [Shake.carrier_iff]
  by_cases h : ∃ τ : Equiv.Perm (B 2592), ∀ j, (vk j).map τ = (xi j).map Shake.Stock.pad
  · refine iff_of_true h ?_
    obtain ⟨τ, h⟩ := h
    refine ⟨fun j => by simpa using congrArg (· = none) (h j), fun i j => ⟨fun e => inj (by rw [← h, ← h, e]), fun e => ?_⟩⟩
    exact Option.map_injective τ.injective (by rw [h, h, e])
  · refine iff_of_false h fun ⟨a, b⟩ => h ?_
    let A := {k // ∃ j, vk j = some k}
    have full (k : A) : (xi k.2.choose).isSome := Option.isSome_iff_ne_none.2 fun e => by simpa [k.2.choose_spec] using (a _).2 e
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (α := A) (f := Subtype.val) (g := fun k => Shake.Stock.pad ((xi k.2.choose).get (full k)))
      Subtype.val_injective fun k k' e => by
        have := (b k.2.choose k'.2.choose).2 (Option.get_inj.1 (Shake.Stock.pad.injective e))
        rw [k.2.choose_spec, k'.2.choose_spec] at this
        exact Subtype.ext (Option.some.inj this)
    refine ⟨τ, fun j => ?_⟩
    cases e : vk j with
    | none => rw [(a j).1 e]; rfl
    | some k =>
      have u := hτ ⟨k, j, e⟩
      have : xi j = xi (⟨j, e⟩ : ∃ j, vk j = some k).choose := (b _ _).1 (e.trans (⟨j, e⟩ : ∃ j, vk j = some k).choose_spec.symm)
      rw [Option.map_some, this, ← Option.some_get (full ⟨k, j, e⟩)]
      exact congrArg some u
theorem carrier_spec {n : ℕ} {vk vk' : Fin n → Option (B 2592)} {τ} (h : τ ∈ carrier vk vk') (j : Fin n) : (vk j).map τ = vk' j :=
  Shake.carrier_spec h j
def swapped (θ : Ghost x) (_ : ℕ) : Cost.Rep ((Fin x.ρ.n → Option Key) × Option (Equiv.Perm (B 2592))) := fun s t => s.2.getD 1 = θ.τ ∧
  ∃ vk : Fin x.ρ.n → Option (B 2592), t = Cost.Data.code (s.1, vk, s.2.isSome) ∧ ∀ τ ∈ s.2, ∀ j, (vk j).map τ = θ.vk j
theorem keyed_iff {vk : Fin x.ρ.n → Option (B 2592)} (h : ∀ j, (vk j).map θ.τ = θ.vk j) (p : Description x.G) :
    Keyed θ (Shake.turn θ.τ p) ↔ Injective p.keys ∧ ∀ i, Honest (G := x.G) i → vk i = some (p.keys i) := by
  refine and_congr (θ.τ.injective.of_comp_iff _) (forall_congr' fun i => imp_congr_right fun _ => ?_)
  rw [← h]; exact (Option.map_injective θ.τ.injective).eq_iff (a := vk i) (b := some (p.keys i))
theorem keyed_made (x : Caps) : Made 400 fun c => ∀ E [Fact (x.ρ ∈ Rime.rows)] (vk : Fin x.ρ.n → Option (B 2592)) (k : Fin x.ρ.n → B 2592),
    Ev E (pair (Cost.Data.code vk) (Cost.Data.code k)) (Injective k ∧ ∀ i, Honest (G := x.G) i → vk i = some (k i)) (sized 2) c 630000 := by
  apply Exists.intro; refine ⟨fun E _ vk k => ?_, ?_⟩
  · have : Has (sized _) vk (Cost.Data.code vk) := ⟨rfl, parties_size vk⟩
    have : Has (sized _) k (Cost.Data.code k) := ⟨rfl, parties_size k⟩
    exact Ev.le inferInstance (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem matches_made (x : Caps) : Made 800 fun c => ∀ E [Fact (x.ρ ∈ Rime.rows)] (vk : Fin x.ρ.n → Option (B 2592)) (xi : Fin x.ρ.n → Option Key),
    Ev E (pair (Cost.Data.code xi) (Cost.Data.code vk)) (Matches vk xi) (sized 2) c 1100000 := by
  apply Exists.intro; refine ⟨fun E _ vk xi => ?_, ?_⟩
  · have : Has (sized _) vk (Cost.Data.code vk) := ⟨rfl, parties_size vk⟩
    have : Has (sized _) xi (Cost.Data.code xi) := ⟨rfl, parties_size xi⟩
    unfold Matches
    exact Ev.le inferInstance (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem keys_made (x : Caps) : Made 400 fun c => ∀ E δ φ κ θ [Fact (x.ρ ∈ Rime.rows)] [Scheme E x κ] (xi : Fin x.ρ.n → Option Key),
    Cost.Ex E δ (atop E (fullPort θ φ)) (Cost.Data.code xi) (each x.ρ.n fun j => (xi j).elim (pure none) fun y => some <$> (x.S.key y).via (onReal θ))
           (table (maybe (sized 20738))) c (5 * κ.key + 5 * (x.b * (x.lam + 83)) + 5 * (x.b * hashFee φ x.lam) + 4000) := by
  apply Exists.intro; refine ⟨fun E δ φ κ θ _ _ xi => ?_, ?_⟩
  · have : Has (sized _) xi (Cost.Data.code xi) := ⟨rfl, parties_size xi⟩
    refine Ex.mono inferInstance (fun _ _ => id) ?_
    simp only [wd_small, size_small, Nat.mul_add]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Outer
