import Refine.SeedEngine.Proof.LargeTerms.Words
import Refine.SeedEngine.Proof.Terms.Bridge
/-! # From the words of the store to its vectors, modulo the large prime -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bridge
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Words (words HasWords polys formAt maskedAt wordAt)
open Words.Larges (HasL)
variable {P : Plan} {s : store.Store} {x : Mem} {c w : ℕ}

def AtL (c : ℕ) (v : Vec) (y : ℕ → Large.Fp) : Prop := v = .large ((List.range c).map y)
theorem readsL (c : ℕ) : Reads .Large c (AtL c) where
  zero := by simp [AtL, Vec.zero, List.map_const']
  add := by rintro _ _ y z rfl rfl; exact congrArg Vec.large (zip_range ..)
  mul := by rintro _ _ y z rfl rfl; exact congrArg Vec.large (zip_range ..)
  neg := by rintro _ y rfl; exact congrArg Vec.large (List.map_map ..)
theorem data_large {m planes : ℕ} {l : List store.Data} (lt : w < l.length) {v} (h : IsVec m planes .Large c l[w] v) (t : v.There) :
    HasL l w c ∧ AtL c v (wordAt Large.Fp l w) := by
  obtain ⟨a, e1, rfl, rfl, r⟩ := h.large t
  have ew : words l w = a.val := by rw [← Words.Rings.words_eq lt, e1]; rfl
  refine ⟨⟨⟨lt, ew ▸ rfl⟩, ew ▸ r⟩, congrArg Vec.large (List.ext_getElem (by simp) fun i h1 h2 => ?_)⟩
  rw [List.getElem_map, List.getElem_map, List.getElem_range, wordAt, ew, Residue.nats_get, getElem!_pos a.val i (by simpa using h1)]; rfl
theorem wire_large (hs : Stands P s x) (hw : IsWire P w .Large c) (t : (x.points w).There) :
    HasL s.points.val w c ∧ AtL c (x.points w) (wordAt Large.Fp s.points.val w) :=
  data_large (hs.points.1 ▸ hw.1) (hw.2.1 ▸ hw.2.2 ▸ hs.points.2 w _) t
theorem shown_large (hs : Stands P s x) (hw : IsShown P w .Large c) (t : (x.publics w).There) :
    HasL s.publics.val w c ∧ AtL c (x.publics w) (wordAt Large.Fp s.publics.val w) :=
  have lt : w < s.publics.val.length := hs.publics.1 ▸ hw.1
  data_large lt (getElem!_pos s.publics.val w lt ▸ hw.2.1 ▸ hw.2.2.1 ▸ hs.publics.at hw.1 hw.2.2.2) t
theorem star_large (hs : Stands P s x) {a : Wire × Wire} (ok : StarOk P .Large c a.1.val a.2.val) (t1 : (x.points a.1.val).There)
    (t2 : (x.points a.2.val).There) : (c ≤ 256 ∧ ∃ p, HasL s.points.val a.1.val (256 * p) ∧ HasL s.points.val a.2.val (256 * p)) ∧
    AtL c (starred .Large c (x.points a.1.val) (x.points a.2.val)) fun i => starAt (polys 1 s.points.val a)
      (wordAt Large.Fp s.points.val a.1.val) (wordAt Large.Fp s.points.val a.2.val) (i / 256) (i % 256) := by
  obtain ⟨p, w2, ⟨⟨_, e⟩, -⟩ | ⟨-, hc, hp, w1⟩⟩ := ok
  · cases e
  obtain ⟨a1, b1⟩ := wire_large hs w1 t1
  obtain ⟨a2, b2⟩ := wire_large hs w2 t2
  refine ⟨⟨hc, p, a1, a2⟩, ?_⟩
  rw [b1, b2, polys, a2.1.2, Nat.div_one, Nat.mul_div_cancel_left _ (by norm_num)]
  exact congrArg Vec.large (starOf_range _ _ fun i hi => by rw [Nat.div_eq_of_lt (by omega)]; omega)

end Refine.SeedEngine.Batch.Proof.Bridge
