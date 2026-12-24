import Refine.SeedEngine.Statement.HonestShort
import Refine.SeedEngine.Proof.Honest.WidePadsMath
import Refine.SeedEngine.Proof.Honest.VerdictMath
/-! # One element of each check ring of a run: sums, pads and bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Later
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Wide Codes
open Verdict (bytesOf zip_bytes zip_at)
variable {m : ℕ} {rings : List Ring}

/-- One public element of each ring. -/
def Each (m : ℕ) (rings : List Ring) (l : List Vec) : Prop := l.length = rings.length ∧ ∀ i < rings.length, Told m rings[i]! 1 l[i]!
theorem each_next (hw : ∀ r ∈ rings, RingOk r) {t i l} (h : nextVecs t i rings = some l) : Each m rings l := by
  induction rings generalizing i l with
  | nil => obtain rfl : [] = l := by simpa [nextVecs] using h
           exact ⟨rfl, by simp⟩
  | cons r rest ih =>
    obtain ⟨a, e1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l', e2, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := ih (fun r hr => hw r (by simp [hr])) e2
    refine ⟨by simp [h1], fun i hi => ?_⟩
    cases i with
    | zero => exact Told.of_nextVec (hw r (by simp)) (j := a.2) e1
    | succ i => simpa using h2 i (by simpa using hi)
theorem lanes_zero (hm : Degree m) {ring c} (hr : RingOk ring) (a : ℕ) : lanes ring (.zero ring c) a = 0 := by
  have z : Told m ring c (.zero ring c) := .zero hr
  have e : (Vec.zero ring c).add (.zero ring c) = .zero ring c := by
    cases ring <;> simp only [Vec.zero, Vec.add, map_readAt_self] <;> simp
  simpa [e] using z.lanes_add hm z a
theorem told_move (hm : Degree m) {ring c v w} (b : Bool) (h : Told m ring c v) (h' : Told m ring c w) : Told m ring c (v.move b w) ∧
    ∀ a, lanes ring (v.move b w) a = lanes ring v a + if b then lanes ring w a else -lanes ring w a := by
  cases b
  · exact ⟨h.add hm h'.neg, fun a => by simp [Vec.move, Vec.sub, h.lanes_add hm h'.neg, h'.lanes_neg hm]⟩
  · exact ⟨h.add hm h', fun a => by simp [Vec.move, h.lanes_add hm h']⟩

/-- Lane a of the pad in ring i of the pair with l. -/
def pad (k : keys.Keys) (rings : List Ring) (u : ℕ) (g : Bytes) (l i a : ℕ) :=
  lanes rings[i]! ((nextVecs (tape k l "seed-engine/verdict" (le 1 u ++ g)) 0 rings).getD [])[i]! a
theorem covered_ok (hm : Degree m) (hw : ∀ r ∈ rings, RingOk r) {k u g ends v w} (hv : Each m rings v)
    (h : covered k rings u g ends v = some w) : Each m rings w ∧ ∀ i < rings.length, ∀ a, lanes rings[i]! w[i]! a =
      lanes rings[i]! v[i]! a + (ends.map fun l => if k.me.val < l then pad k rings u g l i a else -pad k rings u g l i a).sum := by
  unfold covered at h
  induction ends generalizing v with
  | nil => obtain rfl : v = w := by simpa using h
           exact ⟨hv, by simp⟩
  | cons l ends ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨v', e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    have hp : Each m rings p := each_next hw e1
    have at' (i) (hi : i < rings.length) := zip_at (f := Vec.move (k.me.val < l)) (hv.1 ▸ hi) (hp.1 ▸ hi : i < p.length)
    obtain ⟨h1, h2⟩ := ih ⟨by simp [hv.1, hp.1], fun i hi => at' i hi ▸ (told_move hm _ (hv.2 i hi) (hp.2 i hi)).1⟩ h
    refine ⟨h1, fun i hi a => ?_⟩
    have ep : pad k rings u g l i a = lanes rings[i]! p[i]! a := by rw [pad, e1, Option.getD_some]
    rw [h2 i hi, at' i hi, (told_move hm _ (hv.2 i hi) (hp.2 i hi)).2, List.map_cons, List.sum_cons, add_assoc, ep]
    simp only [decide_eq_true_eq]
theorem pad_symm {P} {k : ℕ → keys.Keys} (A : Matched P k) {a b} (ha : a ∈ allTargets P) (hb : b ∈ allTargets P) (ne : a ≠ b)
    (rings u g i c) : pad (k a) rings u g b i c = pad (k b) rings u g a i c := by
  rw [pad, pad, A.tape ha hb ne.symm]

section Bytes
variable (hm : Degree m) {f : ℕ → Vec} (hf : ∀ i < rings.length, Told m rings[i]! 1 (f i))
include hm hf
theorem taken_length {i : ℕ} (hi : i ≤ rings.length) :
    (((List.range rings.length).take i).map fun p => (encode m rings[p]! (f p)).length).sum = eachBytes (rings.take i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append, List.sum_append, ih (by omega), eachBytes_take hi,
      List.getElem_range, ← getElem!_pos rings i hi]
    simp only [List.map_singleton, List.sum_singleton, ((hf i hi).has hm).encode_length (hf i hi).ok]
theorem bytesOf_length : (bytesOf m rings f).length = eachBytes rings := by
  have := taken_length hm hf le_rfl
  rw [List.take_of_length_le (by simp), List.take_length] at this
  rw [bytesOf, List.length_flatten, List.map_map, ← this]; rfl
theorem bytesOf_piece {i : ℕ} (hi : i < rings.length) :
    piece (bytesOf m rings f) (eachBytes (rings.take i)) (ringBytes rings[i]! 1) = encode m rings[i]! (f i) := by
  have := Pads.piece_flatMap (fun p => encode m rings[p]! (f p)) [] (List.range rings.length) i (by simpa using hi)
  rw [taken_length hm hf hi.le, getElem!_pos (List.range _) i (by simpa using hi), List.getElem_range,
    ((hf i hi).has hm).encode_length (hf i hi).ok, List.nil_append, List.length_nil, Nat.zero_add, List.flatMap_def] at this
  exact this
theorem negated_bytes (hw : ∀ r ∈ rings, r = .K ∨ r = .F ∨ r = .P26) :
    negated rings (bytesOf m rings f) = some (bytesOf m rings fun i => (f i).neg) := by
  unfold negated
  rw [Option.map_eq_some_iff]
  refine ⟨_, mapM_some.2 ?_, rfl⟩
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < rings.length := by simpa using h1
  have e := bytesOf_piece hm hf hi
  have d := (hf i hi).reads hm
  have c := hw _ (List.getElem_mem hi)
  rw [piece] at e
  rw [getElem!_pos rings i hi] at e d
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, e, d, List.getElem_range, Option.map_some, getElem!_pos rings i hi]
  rcases c with c | c | c <;> rw [c] <;> rfl
end Bytes

theorem sumOf_ok (hm : Degree m) {ring c} (hr : RingOk ring) {L : List ℕ} {f : ℕ → Vec} (hf : ∀ j ∈ L, Told m ring c (f j)) :
    ∃ v, sumOf ring c (L.map fun j => encode m ring (f j)) = some v ∧ Told m ring c v ∧
      ∀ a, lanes ring v a = (L.map fun j => lanes ring (f j) a).sum := by
  have e : (L.map fun j => encode m ring (f j)).mapM (decode ring c) = some (L.map f) := by
    rw [mapM_some, List.map_map, List.map_map]
    exact List.map_congr_left fun j hj => (hf j hj).reads hm
  obtain ⟨a, b⟩ := Wide.fold_add hm (L := L) (f := f) (.zero hr) hf
  exact ⟨_, by rw [sumOf, e, Option.map_some, List.foldl_map], a, fun i => by rw [b, lanes_zero hm hr, zero_add]⟩
/-- A blinded sum is a public element of its ring. -/
theorem blind_told {P : Plan} {x j f t v} (h : f.ring = .K ∨ f.ring = .F ∨ f.ring = .P26) : Told m f.ring 1 (blindSum P x j f t v) := by
  unfold blindSum
  rcases h with e | e | e <;> simp only [e, reduceCtorEq, if_true, if_false]
  · exact .inl ⟨.inr (.inr (.inl rfl)), rfl, .inl rfl⟩
  · exact .inl ⟨.inr (.inr (.inr rfl)), rfl, rfl⟩
  · generalize (∑ _ ∈ _, _ : P26) = y
    refine .inr (.inr ⟨.inr rfl, pCoeffs y, (pCoeffs_spec _).1, ?_⟩)
    simp only [ofShort, pList, List.range_one, List.map_singleton, Nat.mul_zero, List.drop_zero]
    rw [List.take_of_length_le (pCoeffs_spec _).1.le, (pCoeffs_spec _).2.2]
/-- The place of T[v] in T without T[a]. -/
theorem erase_at {T : List ℕ} (nd : T.Nodup) {a v : ℕ} (ha : a < T.length) (hv : v < T.length) (ne : a ≠ v) :
    ∃ h : (if a < v then v - 1 else v) < (T.erase T[a]!).length, (T.erase T[a]!)[if a < v then v - 1 else v] = T[v]! := by
  rw [getElem!_pos T a ha, getElem!_pos T v hv, nd.erase_getElem a ha]
  have len := List.length_eraseIdx_of_lt ha
  refine ⟨by split <;> omega, ?_⟩
  rw [List.getElem_eraseIdx]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

end Refine.SeedEngine.Batch.Proof.Later
