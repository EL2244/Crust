import Refine.Yedoma.Proof.Script.ModelSteps
import Refine.Yedoma.Proof.Count
/-! The steps of the model after the last Mark, and the count on lists. -/
noncomputable section
namespace Refine.Yedoma.Sign.Model
open Aeneas Aeneas.Std Rust Classical
open _root_.ExactSeeds (Reply Step tail Shut Decided BandPasses lift doubt sure PerSlot)
open Common (Vec Fq q)

section Tail
variable {Γ : ExactSeeds.Profile} {G : ℕ} {sh : Bool} {w : ℕ → Vec 6 (ZMod 16)} {e : ℕ → Vec 6 ℤ} {a g : ℕ} {more : List ℕ}
  {V m : Vec 6 Fq} {u : List Reply}
/-- What lies between the start of check 1 and Low. -/
def pre (sh : Bool) : List Reply := if sh then [.pass] else [.tick, .pass]
theorem tail_gates (l : List ℕ) (h : G ≤ g) : tail Γ G sh w e l g u = .stop := by
  cases l with
  | nil => rfl
  | cons => exact if_pos h
variable (h : g < G)
include h
theorem tail_nil : tail Γ G sh w e (a :: more) g [] = if sh then .verdict .early a g else .levels a g := by
  cases sh <;> exact (if_neg h.not_ge).trans rfl
theorem tail_tick : tail Γ G false w e (a :: more) g [.tick] = .verdict .first a g := by
  exact (if_neg h.not_ge).trans rfl
theorem tail_pre : tail Γ G sh w e (a :: more) g (pre sh) = .low a g := by
  cases sh <;> exact (if_neg h.not_ge).trans rfl
theorem tail_shut (hs : Shut Γ.setting.B (w a) (e a) (lift V)) :
    tail Γ G sh w e (a :: more) g (pre sh ++ .low V :: u) = tail Γ G sh w e more (g + 1) u := by
  cases sh <;> exact (if_neg h.not_ge).trans (if_pos hs)
variable (hs : ¬ Shut Γ.setting.B (w a) (e a) (lift V))
include hs
theorem tail_second : tail Γ G sh w e (a :: more) g (pre sh ++ [.low V]) = .verdict .second a g := by
  cases sh <;> exact (if_neg h.not_ge).trans (if_neg hs)
theorem tail_decided (hd : Decided Γ.setting.B (w a) (e a) (lift V)) :
    tail Γ G sh w e (a :: more) g (pre sh ++ [.low V, .pass]) = .release a := by
  cases sh <;> exact (if_neg h.not_ge).trans ((if_neg hs).trans ((if_pos hd).trans (if_pos rfl)))
variable (hd : ¬ Decided Γ.setting.B (w a) (e a) (lift V))
include hd
theorem tail_band : tail Γ G sh w e (a :: more) g (pre sh ++ [.low V, .pass]) = .band a g (doubt Γ.setting.B (w a) (e a) (lift V)) := by
  cases sh <;> exact (if_neg h.not_ge).trans ((if_neg hs).trans (if_neg hd))
theorem tail_fails (hb : ¬ BandPasses Γ.setting.B (w a) (e a) (lift V) (lift m)) :
    tail Γ G sh w e (a :: more) g (pre sh ++ .low V :: .pass :: .band m :: u) = tail Γ G sh w e more (g + 1) u := by
  cases sh <;> exact (if_neg h.not_ge).trans ((if_neg hs).trans ((if_neg hd).trans (if_neg hb)))
theorem tail_third (hb : BandPasses Γ.setting.B (w a) (e a) (lift V) (lift m)) :
    tail Γ G sh w e (a :: more) g (pre sh ++ [.low V, .pass, .band m]) = .verdict .third a g ∧
    tail Γ G sh w e (a :: more) g (pre sh ++ [.low V, .pass, .band m, .pass]) = .release a := by
  constructor <;> cases sh <;> exact (if_neg h.not_ge).trans ((if_neg hs).trans ((if_neg hd).trans (if_pos hb)))
end Tail

theorem values_vector {m n : ℕ} [NeZero m] {l : List ℕ} (h : Residues m (n * 256) l) : List.ofFn (fun k => (vector m n l k).val) = l := by
  apply List.ext_getElem (by simp [h.1])
  intro i h1 h2
  simp [vector, List.getD_eq_getElem?_getD, h2, Nat.mod_eq_of_lt (h.2 _ (List.getElem_mem h2))]

section Count
variable {p : Profile} (hp : p.Valid) {v w : List ℕ} (hv : Residues q 1536 v) (hw : Residues 16 1536 w) (e : Vec 6 ℤ)
include hp
theorem range_eq : (p.model.setting.B : ℤ) = p.range := by have := hp; rfl
theorem range_le : p.range ≤ 13299 := by have := hp.sizes; unfold Profile.range; omega
include hv hw
/-- The three results of the count. -/
theorem tally_cases : let (B, W, V) := ((p.model.setting.B : ℤ), vector 16 6 w, vector q 6 v)
    tally v (.ofFn e) w p.range 55 = if Shut B W e (lift V) then .closed else if Decided B W e (lift V) then .decided
      else .band (sure B W e (lift V)).card ((doubtList p.range W e V).map (·.val)) := by
  have := (Proof.countsAsModel.2 p.range (vector 16 6 w) e (vector q 6 v)).1
  rw [values_vector (n := 6) hv, values_vector (n := 6) hw] at this
  simpa only [range_eq hp] using this
/-- The test of Band, where a mask above its value is read as one out of range. -/
theorem banded_iff {m : List ℕ} (hm : ∀ x ∈ m, x < q) :
    let (B, W, V) := ((p.model.setting.B : ℤ), vector 16 6 w, vector q 6 v)
    let d := (doubtList p.range W e V).map (·.val)
    ¬ Shut B W e (lift V) → ¬ Decided B W e (lift V) → d.length ≤ m.length →
    (Banded v (.ofFn e) w (sure B W e (lift V)).card d m p.range 55 ↔ BandPasses B W e (lift V)
      (lift fun k => if ∀ i < d.length, m[i]! ≤ v[d[i]!]! then (m[d.idxOf k.val]! : ℕ) else -1)) := by
  simp only [range_eq hp]
  set W := vector 16 6 w
  set V := vector q 6 v
  set L := doubtList p.range W e V with hL
  intro hs hd len
  have R := range_le hp
  by_cases c : ∀ i < (L.map (·.val)).length, m[i]! ≤ v[(L.map (·.val))[i]!]!
  · simp only [if_pos c]
    set M : Vec 6 Fq := fun k => (m[(L.map (·.val)).idxOf k.val]! : ℕ)
    have key := (Proof.countsAsModel.2 p.range W e V).2 (by omega) hs M
    rw [values_vector (n := 6) hv, values_vector (n := 6) hw] at key
    have nd : (L.map (·.val)).Nodup := (Finset.sort_nodup _ _).map Fin.val_injective
    have each : ∀ i (h : i < L.length), (M L[i]).val = m[i]! := fun i h => by
      have : (L.map (·.val)).idxOf L[i].val = i := by
        have := nd.idxOf_getElem i (by simpa using h)
        rwa [List.getElem_map] at this
      have hi : i < m.length := by simp at len; omega
      simp only [M, this, getElem!_pos m i hi]
      exact ZMod.val_cast_of_lt (hm _ (List.getElem_mem hi))
    have same : ∀ i < (L.map (·.val)).length, (L.map fun k => (M k).val)[i]! = m[i]! := fun i h => by
      have h' : i < L.length := by simpa using h
      simp only [← each i h']; simp [h']
    have : Banded v (.ofFn e) w (sure p.range W e (lift V)).card (L.map (·.val)) m p.range 55 ↔
        Banded v (.ofFn e) w (sure p.range W e (lift V)).card (L.map (·.val)) (L.map fun k => (M k).val) p.range 55 := by
      unfold Banded
      refine and_congr (forall₂_congr fun i h => by rw [same i h]) ?_
      exact iff_of_eq (congrArg (_ + · ≤ 55) (List.countP_congr fun i h => by rw [same i (List.mem_range.1 h)]))
    rw [this, key]
    refine and_iff_left fun k hk => ?_
    obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hk
    have := c i (by simpa using h)
    have hk : L[i].val < v.length := by rw [hv.1]; exact L[i].isLt
    rw [each i h]
    rw [getElem!_pos (L.map (·.val)) i (by simpa using h), List.getElem_map, getElem!_pos v _ hk] at this
    have eq : (V L[i]).val = v[L[i].val] := by
      simp only [V, vector, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact ZMod.val_cast_of_lt (hv.2 _ (List.getElem_mem hk))
    exact eq ▸ this
  · simp only [if_neg c]
    refine iff_of_false (fun h => c fun i hi => (h.1 i hi).2) fun h => ?_
    push Not at c
    obtain ⟨i, hi, _⟩ := c
    have hi' : i < L.length := by simpa using hi
    have := (h.1 L[i] ((Finset.mem_sort _).1 (List.getElem_mem hi'))).2
    have e1 : ((-1 : Fq).val : ℤ) = 8380416 := by decide +kernel
    simp only [ExactSeeds.lift, e1] at this
    omega
end Count

/-- A word is zero exactly if all its bits are. -/
theorem word_zero (w : U64) : (∀ j, ((Refine.SeedEngine.bit [w] j).toNat : ZMod 2) = 0) ↔ w = 0#u64 := by
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    apply Nat.eq_of_testBit_eq
    intro j
    have := h j
    simp only [Refine.SeedEngine.bit, Refine.SeedEngine.wide, nats, List.map, Nat.ofDigits_singleton] at this
    cases hb : w.val.testBit j <;> simp_all
  · rintro rfl j; simp [Refine.SeedEngine.bit, Refine.SeedEngine.wide, nats]

end Refine.Yedoma.Sign.Model
