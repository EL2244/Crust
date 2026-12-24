import Refine.SeedEngineFirm.Proof.Dispute.PadsMath
import Refine.SeedEngineFirm.Proof.Dispute.Marks
import Refine.SeedEngineFirm.Proof.Dispute.Taken
import Refine.SeedEngineFirm.Proof.Vectors.Factors
import Refine.SeedEngineFirm.Proof.Vectors.Bytes
/-! # The keys under a lane, as one answer gives them -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

/-- a holds the vector, the element, the places and the sets under lane i of place p. -/
structure Under (C : Dead R T) (b : Seen) (a : walk.pads.Under) (p i : ℕ) (c : Carrier) (e : ℕ) (sets : List ℕ) : Prop where
  place : a.place.val = p ∧ a.lane.val = i ∧ a.element.val = e
  carrier : carrier b.P p = some c ∧ IsCarrier a.carrier c
  lane : p < b.P.steps.val.length ∧ i < (step b.P p).count.val ∧ classOf (step b.P p).ring = C.cls
  all : a.all.val.map (nats ·.val) = (entries b.P c.load e).map (fun x => [x.1, x.2.1, x.2.2.1, x.2.2.2]) ∧ a.all.val.length < 2 ^ 36 ∧
    ∀ x ∈ entries b.P c.load e, x.1 < b.P.terms.slots.val ∧ x.2.2.1 < b.P.steps.val.length ∧ x.2.2.2 < (step b.P x.2.2.1).count.val ∧
      (step b.P x.2.2.1).ring = c.load.ring ∧ x.2.1 < if C.cls = 0 ∨ C.Wide then deg b.P else 1
  sets : nats a.sets.val = sets ∧ sets.Pairwise (· < ·)
  bundle : (c.load.Packed → c.load.slots.1 + c.load.slots.2 ≤ b.P.terms.slots.val ∧ ¬ IsWhole (step b.P p).ring ∧ e < c.load.count) ∧
    (¬ c.load.Packed → e = i ∧ entries b.P c.load e = [])
variable {a : walk.pads.Under} {p i e : ℕ} {c : Carrier} {sets : List ℕ} {base : field.Base}
theorem Under.load (h : Under C b a p i c e sets) : walk.pads.Under.load a ⦃ l => IsLoad l c.load ⦄ := h.carrier.2.load
theorem Under.length (h : Under C b a p i c e sets) : a.all.val.length = (entries b.P c.load e).length := by simpa using congrArg List.length h.all.1
theorem Under.keys (h : Under C b a p i c e sets) : a.sets.val.length = sets.length ∧ sets.length ≤ 2 ^ 32 :=
  ⟨by simp [← h.sets.1], sorted_length h.sets.2 fun B m => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 (h.sets.1 ▸ m); exact y.hBounds⟩
theorem near_zero {P} (L : Laws C P I) (hP : Valid P.terms) (hb : IsBase C P base) {z : Array U64 8#usize} (h : nats z.val = List.replicate 8 0) :
    C.IsPt z 0 := ⟨_, L.zero.1, by have := L.shape.2.1; rw [h, ← List.replicate_add]; congr 1; omega⟩
theorem class_wide {P} (L : Laws C P I) (hb : IsBase C P base) : firm.pads.Class.Insts.CoreCmpPartialEqClass.eq base.«class» .Wide ⦃ r => (r = true ↔ C.Wide) ⦄ := by
  have := L.shape.2.2.2.2.2.2.1
  unfold Dead.Wide Dead.cls at *
  rw [hb.1, classAt]
  interval_cases classOf C.whole <;> simp [firm.pads.Class.Insts.CoreCmpPartialEqClass.eq, read_discriminant, firm.pads.Class.read_discriminant]
theorem indicator_spec {P} (L : Laws C P I) (hP : Valid P.terms) (hb : IsBase C P base) (j s : Usize) (σ : Usize × Usize) (hj : j.val < P.terms.n.val)
    (hσ : σ.1.val + σ.2.val ≤ P.terms.slots.val) (hs : s.val < P.terms.slots.val) :
    walk.pads.indicator P.terms base j σ s ⦃ r => Near C r (C.pick (indicatorAt P.terms (σ.1.val, σ.2.val) j.val s.val)) ⦄ := by
  have S := L.smalls hP _ hb
  have F := (SeedEngineFirm.factors P.terms j σ.1 σ.2 0#u32 hP hj hσ (by simp)).2.2 s hs
  unfold walk.pads.indicator
  refine spec_bind (class_wide L hb) fun w hw => ?_
  split
  · next k => exact spec_mono F.2.1 fun r hr => S.wideFactor _ _ (hw.1 k) hr
  · next k =>
    refine spec_bind (F.1 _) fun y hy => ?_
    obtain ⟨y1, y2⟩ := S.factor _ _ (mt hw.2 k) (hb.1 ▸ hy)
    exact spec_mono (S.pt y (.inr y1)) fun r hr => y2 ▸ hr.1
theorem zeros_spec (W : Words64) {P} (L : Laws C P I) (hP : Valid P.terms) (hb : IsBase C P base) (j : Usize) (σ : Usize × Usize) (U : U32)
    (hj : j.val < P.terms.n.val) (hσ : σ.1.val + σ.2.val ≤ P.terms.slots.val) (hU : U.val < 2 ^ P.terms.n.val) :
    walk.pads.zeros P.terms base j σ U ⦃ r => Near C r (C.pick (zerosAt P.terms (σ.1.val, σ.2.val) none U.val (holderAt (deg P) j.val))) ⦄ := by
  have S := L.smalls hP _ hb
  have F := SeedEngineFirm.factors P.terms j σ.1 σ.2 U hP hj hσ hU
  have n31 := hP.2.2.1
  have e : ∀ y, zerosAt P.terms (σ.1.val, σ.2.val) (some core.num.Usize.MAX.val) U.val y = zerosAt P.terms (σ.1.val, σ.2.val) none U.val y := fun y => by
    unfold zerosAt
    congr 2
    refine filter_congr fun s hs => ?_
    have : P.terms.slots.val ≤ 31 := by obtain ⟨_, _, _, _, _, _, _⟩ := hP; omega
    have := (mem_Ico.1 hs).2
    have m := umax W
    have : core.num.Usize.MAX.val = Usize.max := by simp
    simp only [ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true, iff_true]; omega
  unfold walk.pads.zeros
  refine spec_bind (class_wide L hb) fun w hw => ?_
  split
  · next k =>
    simp only [lift, bind_tc_ok]
    have : (UScalar.cast .U8 j).val = j.val := by rw [UScalar.cast_val_eq]; simp; omega
    step as ⟨x, ex⟩
    exact spec_mono (F.2.1 x _ (by omega)) fun r hr => e _ ▸ S.wideFactor _ _ (hw.1 k) hr
  · next k =>
    refine spec_bind (F.1 _ _) fun y hy => ?_
    obtain ⟨y1, y2⟩ := S.factor _ _ (mt hw.2 k) (hb.1 ▸ hy)
    exact spec_mono (S.pt y (.inr y1)) fun r hr => e _ ▸ y2 ▸ hr.1
theorem one_shift (j : Usize) (hj : j.val < 32) : (1#u32 <<< j : Result U32) ⦃ r => r.val = 2 ^ j.val ⦄ := by
  have := Nat.pow_lt_pow_right (show 1 < 2 by omega) hj
  step as ⟨r, er⟩
  rw [er, Nat.shiftLeft_eq, U32.size_eq, Nat.mod_eq_of_lt (by simpa using this)]; simp
theorem key_weight_spec (h : On C I u v.toSeen) (hb : IsBase C v.P base) {l y} (hl : IsLoad l y)
    (hs : y.Packed → y.slots.1 + y.slots.2 ≤ v.P.terms.slots.val) (me : Usize) (hm : me.val < v.P.terms.n.val) (B : U32) :
    walk.pads.key_weight v.P base l me B ⦃ r => Near C r (keyWeight C v y me.val B.val) ⦄ := by
  have L := h.laws
  have hP := h.framed.terms
  have S := L.smalls hP _ hb
  have n31 := hP.2.2.1
  have one := S.pt 1#u32 (.inr (one_lt_top L hP))
  unfold walk.pads.key_weight keyWeight
  refine spec_bind (packed_spec hl) fun k hk => ?_
  split
  · next t =>
    simp only [lift, bind_tc_ok, if_pos (hk.1 t)]
    have e : (v.P.parties.preparers &&& ~~~B).val = (preparers v.P).ldiff B.val := by
      refine Nat.eq_of_testBit_eq fun j => ?_
      rw [Nat.testBit_ldiff, UScalar.val_and, Nat.testBit_and, show (~~~B).val = 2 ^ 32 - 1 - B.val from BitVec.toNat_not ..,
        Nat.sub_sub, Nat.add_comm, Nat.testBit_two_pow_sub_succ (n := 32) B.hBounds]
      by_cases c : j < 32
      · simp [c, preparers]
      · simp [preparers, Nat.testBit_lt_two_pow (v.P.parties.preparers.hBounds.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.1 c)))]
    rw [← hl.fields.2.2.2.2.1, ← e]
    refine zeros_spec h.words L hP hb me _ _ hm (by have := hs (hk.1 t); rwa [← hl.fields.2.2.2.2.1] at this) ?_
    exact (Nat.and_le_left ..).trans_lt h.facts.plan.2.2.1.2.2.2.1
  next t =>
  rw [if_neg (mt hk.2 t)]
  refine spec_bind (one_shift me (by omega)) fun i ei => ?_
  have := Nat.pow_pos (n := me.val) (show 0 < 2 by omega)
  step as ⟨m, em⟩
  have e : (B &&& m).val = B.val % 2 ^ me.val := by rw [UScalar.val_and, em, ei]; exact Nat.and_two_pow_sub_one_eq_mod ..
  simp only [lift, bind_tc_ok]
  split
  · next z =>
    rw [if_pos (by rw [← e]; scalar_tac)]
    refine spec_bind one fun y hy => spec_mono (S.sub _ _ _ _ (S.near _ _ (near_zero L hP hb (by simp [nats]))) hy.1) fun r hr => ?_
    simpa [L.zero.2.2.1] using S.near _ _ hr
  · next z => rw [if_neg (by rw [← e]; scalar_tac)]; exact spec_mono one fun r hr => by simpa [L.zero.2.2.1] using hr.1

/-! ## What has been heard -/
variable {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}
/-- s names bytes inside an answer. -/
def Inside' (y : List Bytes) (s : walk.pads.Said) : Prop := s.rank.val < y.length ∧ s.from.val ≤ s.to.val ∧ s.to.val ≤ y[s.rank.val]!.length
def padSaid (y : List Bytes) (s : walk.pads.Said) : ℕ × Bytes := (s.by.val, (y[s.rank.val]!.drop s.from.val).take (s.to.val - s.from.val))
theorem said_spec (h : Answered x y) {s} (hs : Inside' y s) : walk.pads.said x s ⦃ r => bytes r.val = (padSaid y s).2 ∧ r.val.length < 2 ^ 56 ⦄ := by
  unfold walk.pads.said
  refine spec_bind (h.at _ hs.1) fun o ho => spec_bind ho fun z ⟨ez, lz⟩ => ?_
  have : z.val.length = y[s.rank.val]!.length := by rw [← ez]; simp [bytes]
  have := hs.2.1; have := hs.2.2
  step as ⟨r, er, lr⟩
  exact ⟨by simp [er, padSaid, ← ez, bytes, List.slice, List.map_take, List.map_drop], by simp at lr; omega⟩
/-- Claims of members of U before holder j, or of j on keys before k. -/
def Safe (y : List Bytes) (U n j k : ℕ) (t : walk.pads.Heard) : Prop := t.first.val.length = n ∧
  (∀ m (h : m < t.first.val.length), ∀ s ∈ t.first.val[m], Inside' y s ∧ s.by.val ∈ listed U ∧ (s.by.val < j ∨ s.by.val = j ∧ m < k)) ∧
  ∀ o ∈ t.other, o.1.val < n ∧ Inside' y o.2.1 ∧ Inside' y o.2.2 ∧ o.2.1.by.val ∈ listed U ∧ o.2.2.by.val ∈ listed U ∧ o.2.1.by.val < o.2.2.by.val
/-- t holds the first claim on each key, and the last claim that differs. -/
def Hears (y : List Bytes) (sets : List ℕ) (t : walk.pads.Heard) (l : List (ℕ × ℕ × Bytes)) : Prop :=
  (∀ m (h : m < t.first.val.length), t.first.val[m].map (padSaid y) = firstClaim l sets[m]!) ∧
  t.other.map (fun o => (sets[o.1.val]!, padSaid y o.2.2)) = otherClaim l ∧ ∀ o ∈ t.other, firstClaim l sets[o.1.val]! = some (padSaid y o.2.1)
theorem Safe.mono {U n j k j' k' t} (h : Safe y U n j k t) (hj : j < j' ∨ j = j' ∧ k ≤ k') : Safe y U n j' k' t :=
  ⟨h.1, fun m hm s hs => let ⟨a, b, d⟩ := h.2.1 m hm s hs; ⟨a, b, by omega⟩, h.2.2⟩
theorem bytes_ne (s t : Slice U8) : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s t
    ⦃ r => (r = true ↔ bytes s.val ≠ bytes t.val) ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s t fun x y => by simp)
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, e, bind_tc_ok, spec_ok, decide_eq_true_eq, h, Slice.eq_iff, ne_eq,
    bytes_inj]
theorem note_spec (h : Answered x y) (hs : sets.Pairwise (· < ·)) {U t} (k : Usize) (hk : k.val < sets.length) {s : walk.pads.Said}
    (ht : Safe y U sets.length s.by.val k.val t) (si : Inside' y s) (m : s.by.val ∈ listed U) : walk.pads.Heard.note t x k s ⦃ t' =>
      Safe y U sets.length s.by.val (k.val + 1) t' ∧ ∀ l, Hears y sets t l → Hears y sets t' (l ++ [(sets[k.val]!, padSaid y s)]) ⦄ := by
  have lt := ht.1
  have ne : ∀ j < sets.length, j ≠ k.val → sets[k.val]! ≠ sets[j]! := fun j hj c e => by
    rw [getElem!_pos sets _ hk, getElem!_pos sets _ hj] at e
    exact c ((List.Nodup.getElem_inj_iff (hs.imp ne_of_lt)).1 e).symm
  have keep : ∀ l B f, firstClaim l B = some f → firstClaim (l ++ [(sets[k.val]!, padSaid y s)]) B = some f := fun l B f e => by
    rw [firstClaim_snoc, e]; rfl
  unfold walk.pads.Heard.note
  step as ⟨o, eo⟩
  cases o with
  | none =>
    step as ⟨_, back, _, eb⟩
    refine ⟨⟨by simp [eb, lt], fun j hj z hz => ?_, ht.2.2⟩, fun l ⟨h1, h2, h3⟩ => ⟨fun j hj => ?_, ?_, fun o m => keep _ _ _ (h3 o m)⟩⟩
    · simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set] at hz
      split at hz
      · obtain rfl := Option.some.inj hz; exact ⟨si, m, .inr ⟨rfl, by omega⟩⟩
      · exact (ht.mono (.inr ⟨rfl, Nat.le_succ _⟩)).2.1 j _ z hz
    · have hj' : j < t.first.val.length := by simpa [eb] using hj
      simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set, firstClaim_snoc, ← h1 j hj']
      split
      · next c => subst c; simp [← eo]
      · next c => rw [if_neg (ne j (by omega) (Ne.symm c)), Option.or_none]
    · rw [otherClaim_snoc, if_neg (by rw [← h1 k.val (by omega), ← eo]; simp), ← h2]
  | some one =>
    obtain ⟨o1, o2, o3⟩ := ht.2.1 k.val (by omega) one eo.symm
    have first : ∀ l, Hears y sets t l → firstClaim l sets[k.val]! = some (padSaid y one) ∧ ∀ j (hj : j < t.first.val.length),
        t.first.val[j].map (padSaid y) = firstClaim (l ++ [(sets[k.val]!, padSaid y s)]) sets[j]! := fun l ⟨h1, _, _⟩ => by
      have e : firstClaim l sets[k.val]! = some (padSaid y one) := by rw [← h1 k.val (by omega), ← eo]; rfl
      refine ⟨e, fun j hj => ?_⟩
      rw [firstClaim_snoc, h1 j hj]
      by_cases c : j = k.val
      · subst c; rw [e]; rfl
      · rw [if_neg (ne j (by omega) c), Option.or_none]
    have safe := ht.mono (.inr ⟨rfl, Nat.le_succ k.val⟩)
    refine spec_bind (said_spec h o1) fun p hp => spec_bind (said_spec h si) fun q hq => spec_bind (bytes_ne p q) fun d hd => ?_
    rw [hp.1, hq.1] at hd
    split
    · next c =>
      refine (spec_ok _).2 ⟨⟨safe.1, safe.2.1, fun o e => ?_⟩, fun l hl => ⟨(first l hl).2, ?_, fun o e => ?_⟩⟩
      · obtain rfl := Option.some.inj e; exact ⟨hk, o1, si, o2, m, by dsimp only; omega⟩
      · rw [otherClaim_snoc, if_pos ⟨_, (first l hl).1, hd.1 c⟩]; rfl
      · obtain rfl := Option.some.inj e; exact keep _ _ _ (first l hl).1
    · next c =>
      refine (spec_ok _).2 ⟨safe, fun l hl => ⟨(first l hl).2, ?_, fun o e => keep _ _ _ (hl.2.2 o e)⟩⟩
      rw [otherClaim_snoc, if_neg (by rintro ⟨f, e, n⟩; rw [(first l hl).1] at e; obtain rfl := Option.some.inj e; exact c (hd.2 n)), hl.2.1]

end Refine.SeedEngineFirm.Dispute
