import Refine.SeedEngine.Proof.Honest.Sending
/-! # One element of each check ring: sums, pads and bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Verdict
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {m : ℕ} {rings : List Ring}

/-- The first lane of a vector, in K and in F. -/
def val (v : Vec) : K × F := (v.ks.getD 0 0, v.fs.getD 0 0)
/-- x or -x. -/
def sgn {A : Type} [AddCommGroup A] (b : Bool) (x : A) : A := if b then x else -x
/-- One element of each ring. -/
def Each (m : ℕ) (rings : List Ring) (l : List Vec) : Prop := l.length = rings.length ∧ ∀ i < rings.length, l[i]!.Fills m 1 rings[i]! 1
def Whole (rings : List Ring) : Prop := ∀ i < rings.length, rings[i]! = .K ∨ rings[i]! = .F

theorem plain_of {ring : Ring} (h : ring = .K ∨ ring = .F) : PlainRing ring := by
  rcases h with rfl | rfl <;> simp [PlainRing]
theorem val_add {ring c} {v w : Vec} (h : v.Fills m 1 ring c) (h' : w.Fills m 1 ring c) : val (v.add w) = val v + val w := by
  obtain ⟨a, b, -⟩ := h.add_at h' 0
  simp only [val, a, b, Prod.mk_add_mk]
theorem val_neg (v : Vec) : val v.neg = -val v := by
  obtain ⟨a, b, -⟩ := v.neg_at 0
  simp only [val, a, b, Prod.neg_mk]
theorem val_zero (ring c) : val (.zero ring c) = 0 := by
  obtain ⟨a, b, -⟩ := Vec.zero_at ring c 0
  simp only [val, a, b, Prod.mk_zero_zero]
theorem val_move {ring c} (b : Bool) {v w : Vec} (h : v.Fills m 1 ring c) (h' : w.Fills m 1 ring c) :
    val (v.move b w) = val v + sgn b (val w) := by
  cases b
  · simp only [Vec.move, Vec.sub, sgn, Bool.false_eq_true, if_false, val_add h h'.neg, val_neg]
  · simp only [Vec.move, sgn, if_true, val_add h h']
theorem val_inj {ring} (hr : ring = .K ∨ ring = .F) {v w : Vec} (h : v.Fills m 1 ring 1) (h' : w.Fills m 1 ring 1) (e : val v = val w) :
    v = w := by
  simp only [val, Prod.mk.injEq] at e
  refine h.ext h' (fun i hi => by obtain rfl : i = 0 := by omega
                                  exact e.1) (fun i hi => by obtain rfl : i = 0 := by omega
                                                             exact e.2) fun i _ => ?_
  rcases hr with rfl | rfl <;> cases v <;> cases w <;> simp_all [Vec.Fills, Vec.qs]

theorem each_next (hw : ∀ r ∈ rings, PlainRing r) {t i l} (h : nextVecs t i rings = some l) : Each m rings l := by
  induction rings generalizing i l with
  | nil => obtain rfl : [] = l := by simpa [nextVecs] using h
           exact ⟨rfl, by simp⟩
  | cons r rest ih =>
    obtain ⟨a, e1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l', e2, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := ih (fun r hr => hw r (by simp [hr])) e2
    refine ⟨by simp [h1], fun i hi => ?_⟩
    cases i with
    | zero => exact Vec.Fills.of_nextVec m (hw r (by simp)) (j := a.2) e1
    | succ i => simpa using h2 i (by simpa using hi)

theorem zip_at {f : Vec → Vec → Vec} {a b : List Vec} {i : ℕ} (ha : i < a.length) (hb : i < b.length) :
    (List.zipWith f a b)[i]! = f a[i]! b[i]! := by
  simp [ha, hb]

/-- The pad of the pair with l. -/
def pad (k : keys.Keys) (rings : List Ring) (u : ℕ) (g : Bytes) (l i : ℕ) : K × F :=
  val ((nextVecs (tape k l "seed-engine/verdict" (le 1 u ++ g)) 0 rings).getD [])[i]!

theorem covered_ok (hm : Degree m) (hw : ∀ r ∈ rings, PlainRing r) {k u g ends v w} (hv : Each m rings v)
    (h : covered k rings u g ends v = some w) :
    Each m rings w ∧ ∀ i < rings.length, val w[i]! = val v[i]! + (ends.map fun l => sgn (k.me.val < l) (pad k rings u g l i)).sum := by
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
    obtain ⟨h1, h2⟩ := ih ⟨by simp [hv.1, hp.1], fun i hi => at' i hi ▸ (hv.2 i hi).move hm (.inl rfl) _ (hp.2 i hi)⟩ h
    refine ⟨h1, fun i hi => ?_⟩
    rw [h2 i hi, at' i hi, val_move _ (hv.2 i hi) (hp.2 i hi), List.map_cons, List.sum_cons, add_assoc, pad, e1, Option.getD_some]

/-- The bytes of one element of each ring. -/
def bytesOf (m : ℕ) (rings : List Ring) (f : ℕ → Vec) : Bytes := ((List.range rings.length).map fun i => encode m rings[i]! (f i)).flatten
theorem zip_bytes {l : List Vec} (h : l.length = rings.length) : (List.zipWith (encode m) rings l).flatten = bytesOf m rings (l[·]!) := by
  unfold bytesOf
  congr 1
  exact List.ext_getElem (by simp [h]) fun i h1 h2 => by
    have : i < rings.length := by simpa using h2
    simp [this, h]
theorem Whole.bytes (hw : Whole rings) {i : ℕ} (hi : i < rings.length) : ringBytes rings[i]! 1 = 32 := by
  rcases hw i hi with c | c <;> rw [c] <;> rfl
theorem Whole.each (hw : Whole rings) {i : ℕ} (hi : i ≤ rings.length) : eachBytes (rings.take i) = 32 * i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [eachBytes_take hi, ih (by omega), ← getElem!_pos rings i hi, hw.bytes hi]; rfl
variable (hw : Whole rings) {f : ℕ → Vec} (hf : ∀ i < rings.length, (f i).Fills m 1 rings[i]! 1)
include hw hf
theorem chunks32 : ∀ x ∈ (List.range rings.length).map fun i => encode m rings[i]! (f i), x.length = 32 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have hi := List.mem_range.1 hi
  rw [(hf i hi).encode_length]
  rcases hw i hi with c | c <;> simp [c, ringBytes]
theorem bytesOf_length : (bytesOf m rings f).length = 32 * rings.length := by
  rw [bytesOf, flatten_length (chunks32 hw hf)]; simp
theorem bytesOf_piece {i : ℕ} (hi : i < rings.length) : piece (bytesOf m rings f) (32 * i) 32 = encode m rings[i]! (f i) := by
  rw [piece, bytesOf, chunk_flatten (chunks32 hw hf) (by simpa using hi)]; simp
theorem negated_bytes (hm : Degree m) : negated rings (bytesOf m rings f) = some (bytesOf m rings fun i => (f i).neg) := by
  unfold negated
  rw [Option.map_eq_some_iff]
  refine ⟨_, mapM_some.2 ?_, rfl⟩
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < rings.length := by simpa using h1
  have e := bytesOf_piece hw hf hi
  have d := (hf i hi).decode_encode hm
  have c := hw i hi
  rw [piece] at e
  have b := hw.bytes hi
  rw [getElem!_pos rings i hi] at e d c b
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hw.each hi.le, b, e, d, List.getElem_range, Option.map_some, getElem!_pos rings i hi]
  rcases c with c | c <;> rw [c] <;> rfl
omit hw hf

theorem sumOf_ok (hm : Degree m) {ring c} (hr : PlainRing ring) {L : List ℕ} {f : ℕ → Vec} (hf : ∀ j ∈ L, (f j).Fills m 1 ring c) :
    ∃ v, sumOf ring c (L.map fun j => encode m ring (f j)) = some v ∧ v.Fills m 1 ring c ∧ val v = (L.map fun j => val (f j)).sum := by
  have e : (L.map fun j => encode m ring (f j)).mapM (decode ring c) = some (L.map f) := by
    rw [mapM_some, List.map_map, List.map_map]
    exact List.map_congr_left fun j hj => (hf j hj).decode_encode hm
  refine ⟨_, by rw [sumOf, e]; rfl, ?_⟩
  suffices ∀ z : Vec, z.Fills m 1 ring c → ((L.map f).foldl Vec.add z).Fills m 1 ring c ∧
      val ((L.map f).foldl Vec.add z) = val z + (L.map fun j => val (f j)).sum by
    simpa [val_zero] using this _ (Vec.Fills.zero m 1 hr c)
  clear e
  induction L with
  | nil => simp
  | cons j L ih =>
    intro z hz
    have hj := hf j (by simp)
    obtain ⟨a, b⟩ := ih (fun l hl => hf l (by simp [hl])) _ (hz.add hm (.inl rfl) hj)
    exact ⟨a, by rw [List.map_cons, List.foldl_cons, b, val_add hz hj, List.map_cons, List.sum_cons, add_assoc]⟩

theorem piece_piece (b : Bytes) {a n c len : ℕ} (h : c + len ≤ n) : piece (piece b a n) c len = piece b (a + c) len := by
  simp only [piece, List.drop_take, List.take_take, List.drop_drop]
  congr 1; omega

/-- All ranks but a, by their places. -/
theorem filter_ne (t a : ℕ) : (List.range t).filter (· ≠ a) =
    (List.range (if a < t then t - 1 else t)).map fun i => if i < a then i else i + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.filter_append, ih]
    rcases lt_trichotomy a t with c | c | c
    · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have : a < t + 1 + 1 := by omega
      have h2 : ¬ t < a := by omega
      simp [c, this, c.ne', List.range_succ, h2]
    · subst c; simp
    · have : ¬ a < t + 1 := by omega
      simp [c, this, c.ne, c.not_gt, List.range_succ]

/-- Pads of pairs cancel. -/
theorem pairs_cancel {A : Type} [AddCommGroup A] (T : Finset ℕ) (p : ℕ → ℕ → A) (h : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → p a b = p b a) :
    ∑ a ∈ T, ∑ b ∈ T.erase a, sgn (a < b) (p a b) = 0 := by
  have e : ∀ a ∈ T, ∑ b ∈ T.erase a, sgn (a < b) (p a b) =
      ∑ b ∈ T, (if a < b then p a b else 0) - ∑ b ∈ T, if b < a then p b a else 0 := fun a ha => by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_erase T (a := a) (by simp)]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨ne, hb⟩ := Finset.mem_erase.1 hb
    rcases lt_or_gt_of_ne ne with c | c
    · simp [sgn, c, c.not_gt, h a ha b hb ne.symm]
    · simp [sgn, c, c.not_gt]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_comm (f := fun a b => if b < a then p b a else 0), sub_self]

end Refine.SeedEngine.Batch.Proof.Verdict
