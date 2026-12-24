import Refine.SeedEngineFirm.Statement.HonestCheck
import Refine.SeedEngineFirm.Proof.Slots.Split
import Refine.SeedEngine.Proof.Honest.CheckBlinds
import Refine.SeedEngine.Proof.Honest.CheckBatch
import Refine.SeedEngine.Proof.Later.Base
import Refine.SeedEngineFirm.Proof.Plans.OnFirm
/-! # The laws of a check ring with its points, and lists under a factor -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Track
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Slots (Claims head TestOk LineOk)
open Finset hiding fold
variable {R T : Type} [CommRing R] {C : Field R T} {pt slot : ℕ → R} {P : Plan} {t : Test}

/-- What the proofs need of a check ring with its points. -/
structure Sited (C : Field R T) (pt slot : ℕ → R) (P : Plan) : Prop where
  pack : 0 < C.pack
  ne : C.small ≠ C.whole
  apart : ∀ r, C.narrow r → r ≠ C.whole
  whole : C.shift C.whole = 1 ∧ ∀ n, C.whole ≠ .Z n
  nodes : Nodes C.nodes
  draws : ∀ τ n i v j, C.draw τ n i = some (v, j) → v.length = n
  weight : ∀ U j s, C.weight P.terms U j s = weight pt (slot s) U j
  points : ∀ i < P.terms.n.val, ∀ j < P.terms.n.val, i ≠ j → IsUnit (pt i - pt j)
  first : ∀ j < P.terms.n.val, IsUnit (slot 0 - pt j)

theorem sitedK (h : Valid P.terms) : Sited fieldK (pointE (deg P)) (slotE P.terms) P where
  pack := by decide
  ne := by simp [fieldK, checkK]
  apart r e := by rw [show r = .Bit from e]; simp [fieldK, checkK]
  whole := ⟨rfl, by simp [fieldK, checkK]⟩
  nodes := nodes_K
  draws τ n i v j e := by rw [← (Prod.mk.inj (Option.some.inj e)).1]; simp
  weight _ _ _ := rfl
  points _ hi _ hj := apartE h hi hj
  first _ := slotE_apart h h.2.2.2.2.1
theorem sitedF (h : Valid P.terms) : Sited fieldF pointF slotF P where
  pack := by decide
  ne := by simp [fieldF, checkF]
  apart r e := by rw [show r = .Residue from e]; simp [fieldF, checkF]
  whole := ⟨rfl, by simp [fieldF, checkF]⟩
  nodes := nodes_F
  draws τ n i v j e := by
    obtain ⟨a, -, e⟩ := Option.map_eq_some_iff.1 e
    rw [← (Prod.mk.inj e).1]; simp
  weight := inF_weight
  points _ hi _ hj := apartF h hi hj
  first _ hj := by simpa only [map_sub, toF_eq, slotF, pointF] using (slotQ_apart h h.2.2.2.2.1 hj).map toF
theorem sitedP (h : Valid P.terms) : Sited fieldP (inP <| pointS ·) (inP <| - ·) P where
  pack := by decide
  ne := by simp [fieldP, checkP]
  apart r e := by rw [show r = .Short from e]; simp [fieldP, checkP]
  whole := ⟨rfl, by simp [fieldP, checkP]⟩
  nodes := Rabin.nodes_P
  draws τ n i v j e := by
    obtain ⟨a, -, e⟩ := Option.map_eq_some_iff.1 e
    rw [← (Prod.mk.inj e).1]; simp [pList]
  weight _ _ _ := Later.inP_weight ..
  points _ hi _ hj ne := Later.unit_T (Later.apartS h hi hj ne)
  first _ hj := Later.unit_T (Later.slotS_apart h h.2.2.2.2.1 hj)
theorem sitedL (h : Valid P.terms) {n : ℕ} (p : 1 ≤ n) : Sited (fieldL (deg P) n) (pointZ (deg P) n) (slotZ P.terms n) P where
  pack := by show 0 < 256; decide
  ne := by simp [fieldL, zRing]
  apart r e := by obtain ⟨k, rfl, -⟩ := e; simp [fieldL]
  whole := ⟨rfl, by simp [fieldL]⟩
  nodes := nodes_L p
  draws τ n i v j e := by rw [← (Prod.mk.inj (Option.some.inj e)).1]; simp [drawn]
  weight _ _ _ := rfl
  points _ hi _ hj := Wide.apartZ h p hi hj
  first _ := Wide.slotZ_apart h p h.2.2.2.2.1

/-- The rules of a test hold in its own ring. -/
theorem rules {c} (hP : FirmOk P) (h : TestIn P c t) : match t.ring with
    | .K => TestOk fieldK P t
    | .F => TestOk fieldF P t
    | .L n => n.val = firmBits P ∧ 1 ≤ n.val ∧ TestOk (fieldL (deg P) n.val) P t
    | _ => TestOk fieldP P t := by
  rcases h.rules with k | k | k | ⟨p, k⟩ <;> rw [k.ring]
  exacts [k, k, k, by
    have e : (Build.word (firmBits P)).val = firmBits P := Build.word_val (by have := hP.rings.1; omega)
    show (Build.word _).val = _ ∧ 1 ≤ (Build.word _).val ∧ TestOk (fieldL _ (Build.word _).val) P t
    rw [e]; exact ⟨rfl, p, k⟩]
/-- A claim holds in the ring of each test if it follows from the laws. -/
theorem inEach {X : ∀ {R T : Type} [CommRing R], Field R T → (ℕ → R) → (ℕ → R) → Plan → Test → Prop}
    (h : ∀ (R T : Type) [CommRing R] (C : Field R T) pt slot P c t, FirmOk P → Sited C pt slot P → TestOk C P t → TestIn P c t →
      X C pt slot P t) : InEach X := fun P hP c hc t ht => by
  have k := (hP.tallies.2 c hc).tests t ht
  have r := rules hP k
  generalize t.ring = ring at r ⊢
  cases ring <;> first
    | exact h _ _ _ _ _ _ c _ hP (sitedP hP.terms) r k | exact h _ _ _ _ _ _ c _ hP (sitedK hP.terms) r k
    | exact h _ _ _ _ _ _ c _ hP (sitedF hP.terms) r k | exact h _ _ _ _ _ _ c _ hP (sitedL hP.terms r.2.1) r.2.2 k

/-! ## Weights of senders -/
section Senders
variable (L : Sited C pt slot P) (ht : TestOk C P t)
include L ht
theorem interp {s d y v} (h : On pt slot P s d y v) (hd : d < (members (preparers P)).card) :
    ∑ j ∈ members (preparers P), C.weight P.terms (preparers P) j s * y j = v := by
  simp only [L.weight]
  exact h.interp (fun a ha b hb => L.points a (lt_of_member ht.plan.2.1 ha) b (lt_of_member ht.plan.2.1 hb)) hd
theorem unit_first {j} (hj : j ∈ members (preparers P)) : IsUnit (C.weight P.terms (preparers P) j 0) := by
  rw [L.weight, weight]
  refine IsUnit.prod_iff.2 fun l hl => ?_
  obtain ⟨ne, hl⟩ := mem_erase.1 hl
  have lt := lt_of_member ht.plan.2.1 hl
  exact (L.first l lt).mul (isUnit_ringInverse.2 (L.points j (lt_of_member ht.plan.2.1 hj) l lt ne.symm))
end Senders

/-! ## Lists -/
variable {c w : R} {s d : ℕ} {y y' : ℕ → List R} {v v' : List R}
theorem Under.length (h : Under pt slot P c s y v) {j} (hj : j ∈ members (preparers P)) : (y j).length = v.length := by
  obtain ⟨z, a, e⟩ := h
  simpa [a.1 j hj] using congrArg List.length (e j hj)
theorem Under.swap (h : Under pt slot P c s y v) : ∃ z, AllOn pt slot P s z v ∧
    ∀ j ∈ members (preparers P), ∀ i, c * (y j).getD i 0 = c * (z j).getD i 0 := by
  obtain ⟨z, a, e⟩ := h
  have k (l : List R) (i) : (l.map (c * ·)).getD i 0 = c * l.getD i 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> simp
  exact ⟨z, a, fun j hj i => by rw [← k, e j hj, k]⟩
theorem Under.mono (h : Under pt slot P c s y v) (hw : c ∣ w) : Under pt slot P w s y v := by
  obtain ⟨z, a, e⟩ := h
  obtain ⟨u, rfl⟩ := hw
  refine ⟨z, a, fun j hj => ?_⟩
  have := congrArg (List.map (u * ·)) (e j hj)
  simpa only [List.map_map, Function.comp_def, mul_comm c u, mul_assoc] using this
theorem Under.all (h : Under pt slot P 1 s y v) : AllOn pt slot P s y v := by
  obtain ⟨z, a, e⟩ := h
  exact on_congr a fun j hj => by simpa using (e j hj).symm
theorem Under.at (h : Under pt slot P c s y v) (hw : c ∣ w) (i : ℕ) :
    On pt slot P s P.terms.f.val (fun j => w * (y j).getD i 0) (w * v.getD i 0) := by
  obtain ⟨z, a, e⟩ := Under.swap (Under.mono h hw)
  exact ((a.2 i).mul_left w).congr (fun j hj => (e j hj i).symm) rfl
theorem Under.two (h : Under pt slot P c s y v) (h' : Under pt slot P c s y' v') (hw : c ∣ w) (i k : ℕ) :
    On pt slot P s (2 * P.terms.f.val) (fun j => w * ((y j).getD i 0 * (y' j).getD k 0)) (w * (v.getD i 0 * v'.getD k 0)) := by
  obtain ⟨z, a, e⟩ := Under.swap (Under.mono h hw)
  rw [two_mul]
  refine ((a.2 i).mul (Under.at h' hw k)).congr (fun j hj => ?_) (mul_left_comm ..)
  rw [mul_left_comm, ← mul_assoc, ← e j hj, mul_assoc]
theorem on_dot {S : ℕ} (h : ListOn pt slot S s d y v) (h' : ListOn pt slot S s d y' v') :
    Batch.OnCurve pt (slot s) S (2 * d) (fun j => dot (y j) (y' j)) (dot v v') := by
  rw [two_mul]
  exact (OnCurve.sum (range v.length) fun k _ => (h.2 k).mul (h'.2 k)).congr
    (fun j hj => (dot_getD _ _ (by rw [h.1 j hj]; omega)).symm) (dot_getD _ _ (by omega)).symm
theorem sum_mapIdx {α : Type} (l : List α) (g : ℕ → α → R) : (l.mapIdx g).sum = ∑ s ∈ range l.length, l[s]?.elim 0 (g s) := by
  rw [← sum_getD, List.length_mapIdx]
  exact sum_congr rfl fun s hs => by simp [List.getD_eq_getElem?_getD, mem_range.1 hs]
theorem sum_slots (σ : Claims R) (now : ℕ → Vec) (g : ℕ → Check.Parts R → R) :
    (σ.mapIdx fun s p => g s (p now)).sum = ∑ s ∈ range σ.length, g s (inSlot σ s now) := by
  rw [sum_mapIdx]
  exact sum_congr rfl fun s hs => by simp [inSlot, mem_range.1 hs]
theorem sum_claims (σ : Claims R) (now : ℕ → Vec) (g : Check.Parts R → R) :
    (σ.map fun p => g (p now)).sum = ∑ s ∈ range σ.length, g (inSlot σ s now) := by
  rw [← sum_slots σ now fun _ => g]
  exact congrArg _ (List.ext_getElem (by simp) (by simp))

end Refine.SeedEngineFirm.Honest.Track
