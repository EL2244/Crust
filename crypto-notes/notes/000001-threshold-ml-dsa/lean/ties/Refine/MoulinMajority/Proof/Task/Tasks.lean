import Refine.MoulinCore.Proof.Encode.Decode
import Refine.MoulinCore.Proof.Fips.Expand
import Refine.MoulinMajority.Proof.Task.Committee
import Refine.MoulinMajority.Proof.Task.Reads
import Refine.MoulinMajority.Proof.Wire.Group
open Common MoulinMajority
/-! # Tasks -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)
open Result
open Moulin.Engine (nth)
attribute [-simp] List.ofFn_succ

/-! ## Sets of parties and their indices -/
theorem sorted_points (hG : G.Ok) {ρ : ℕ} {S : Finset (Party G)} (hS : S ⊆ G.members ρ) :
    (0 :: (S.sort (· ≤ ·)).map G.point).Pairwise (· < ·) := by
  refine List.pairwise_cons.2 ⟨fun x hx => ?_, List.pairwise_map.2 ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact (hG.1 j).1
  · refine ((S.sortedLT_sort).pairwise).imp_of_mem fun ha hb h => ?_
    exact (hG.2 ρ).1 (hS (mem_sort _ |>.1 ha)) (hS (mem_sort _ |>.1 hb)) h
theorem rises_eq {a b : List ℕ} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ x y => absurd x (lt_asymm y)) ha hb
    ((List.perm_ext_iff_of_nodup (ha.imp ne_of_lt) (hb.imp ne_of_lt)).2 h)
theorem same_set (hG : G.Ok) {ρ : ℕ} {S S' : Finset (Party G)} (h' : S' ⊆ G.members ρ) (h : S ⊆ G.members ρ)
    (e : (S'.sort (· ≤ ·)).map G.point = (S.sort (· ≤ ·)).map G.point) : S' = S := by
  have inj := (hG.2 ρ).1.injOn
  ext j
  constructor <;> intro hj
  · obtain ⟨i, hi, ei⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := G.point) ((mem_sort (· ≤ ·)).2 hj))
    have hi := (mem_sort _).1 hi
    exact inj (h hi) (h' hj) ei ▸ hi
  · obtain ⟨i, hi, ei⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := G.point) ((mem_sort (· ≤ ·)).2 hj) : G.point j ∈ (S'.sort (· ≤ ·)).map G.point)
    have hi := (mem_sort _).1 hi
    exact inj (h' hi) (h hj) ei ▸ hi
theorem Laid.exists_set (hG : Laid G) (ρ : ℕ) {L : List ℕ} (h : (0 :: L).Pairwise (· < ·)) (hn : ∀ x ∈ L, x ≤ #(G.members ρ)) :
    ∃ S ⊆ G.members ρ, L = (S.sort (· ≤ ·)).map G.point := by
  refine ⟨(G.members ρ).filter (G.point · ∈ L), filter_subset _ _, rises_eq h.of_cons (sorted_points hG.ok (filter_subset _ _)).of_cons fun x => ?_⟩
  simp only [List.mem_map, mem_sort, mem_filter]
  constructor
  · intro hx
    have : x ∈ (G.members ρ).image G.point := by rw [hG.dense]; exact mem_Icc.2 ⟨(List.pairwise_cons.1 h).1 x hx, hn x hx⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.1 this
    exact ⟨j, ⟨hj, hx⟩, rfl⟩
  · rintro ⟨j, ⟨-, hj⟩, rfl⟩; exact hj
theorem Laid.all_points (hG : Laid G) (ρ : ℕ) : ((G.members ρ).sort (· ≤ ·)).map G.point = List.range' 1 #(G.members ρ) := by
  refine rises_eq (sorted_points hG.ok subset_rfl).of_cons (List.pairwise_lt_range' ..) fun x => ?_
  rw [List.mem_range'_1, show 1 ≤ x ∧ x < 1 + #(G.members ρ) ↔ x ∈ Icc 1 #(G.members ρ) by rw [mem_Icc]; omega, ← hG.dense]
  simp
theorem Laid.points_le (hG : Laid G) {ρ : ℕ} {S : Finset (Party G)} (hS : S ⊆ G.members ρ) : ∀ x ∈ (S.sort (· ≤ ·)).map G.point, x ≤ #(G.members ρ) := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  exact (hG.point_le (hS (mem_sort _ |>.1 hj))).2

/-! ## Hashes and small parts -/
theorem push' {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < 2 ^ 31) : alloc.vec.Vec.push v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  have := usize_big
  exact alloc.vec.Vec.push_spec v x (by omega)
@[simp] theorem bytes_arr64 (f : Fin 64 → Fin 256) : bytes (arr 64#usize f).val = List.ofFn f := bytes_arr 64#usize f
@[simp] theorem empty_val (α : Type) : (Std.Array.empty α).val = [] := rfl
theorem below_holdsQ {n : ℕ} {l : List U32} {x : Fin n → Fq} : Rust.Below q l x ↔ HoldsQ l n (ofQ (nth x)) := by
  rw [Rust.Below, HoldsQ, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  refine iff_of_eq (congrArg _ (List.map_congr_left fun i _ => ?_))
  simp [ofQ, nth]
theorem key_hash_spec {k : fips.PublicKey} {key : KeyInfo} (h : PublicKeyIs k key.rho (X.ora (.a key.rho)) key.t) :
    committee.key_hash (X := X.ext) k ⦃ r => bytes r.val = keyHashAt X key ⦄ := by
  have := usize_big
  have hl : k.t.val.length = 1536 := h.2.1.length
  unfold committee.key_hash committee.key_parts
  simp only [fips.PublicKey.impl.matrix, fips.Matrix.impl.rho, fips.PublicKey.impl.t, Std.lift, bind_tc_ok, to_vec_eq, Steer.LEN_L_eq,
    secret_deref, LawfulMonad.bind_assoc]
  refine spec_bind (push' _ _ (by simp [*])) fun p1 h1 => ?_
  refine spec_bind (Bits.write_q (n := 6 * 256) (below_holdsQ.1 (by simpa using h.2.1)) (by omega)) fun v1 hv1 => ?_
  refine spec_bind (push' _ _ (by simp [*])) fun p2 h2 => ?_
  have hl' : k.t.deref.length = 1536 := by simpa using hl
  step as ⟨s3, h3⟩
  refine spec_bind (Fips.times_spec h.1 (x := fun i => (ofQ (nth key.t) i).2) ?_) fun s4 h4 => ?_
  · have e := h.2.1
    rw [Rust.Below] at e ⊢
    rw [h3, nats, List.slice, List.map_take]
    simp only [deref_val, List.drop_zero]
    rw [show k.t.val.map _ = _ from e]
    refine List.ext_getElem (by simp) fun i a b => ?_
    simp only [List.length_ofFn] at b
    simp [ofQ, nth, show i < 6 * 256 by omega]
  refine spec_bind (Bits.write_q (n := 6 * 256) (below_holdsQ.1 (by simpa using h4)) (by omega)) fun v3 hv3 => ?_
  refine spec_bind (X.hash_spec label_image _) fun a1 ha1 => ?_
  refine spec_bind (push' _ _ (by simp [*])) fun p3 h5 => ?_
  refine spec_mono (X.hash_owned_spec label_key_hash _) fun r e => ?_
  rw [e, bytes_arr64, keyHashAt]
  simp [owned, parts, h5, h2, h1, ha1, hv1, hv3, ← h.1.1, ofFn_fixed]
theorem le_cast (n : Usize) : [byte (UScalar.cast .U8 n)] = le 1 n.val := by rw [Fips.byte_cast]; simp [le]
theorem le_byte (x : U8) : le 1 x.val = [byte x] := Rust.le_one x
theorem flat_bytes (l : List U8) : (nats l).flatMap (le 1) = bytes l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [nats, List.map_cons, List.flatMap_cons, le_byte, bytes_cons] at ih ⊢; rw [ih]; rfl
theorem counted_spec (s : Slice U8) (h : s.val.length < Usize.max) :
    committee.counted s ⦃ r => bytes r.val = counted (nats s.val) ⦄ := by
  unfold committee.counted
  simp only [Std.lift, bind_tc_ok, to_vec_eq]
  refine spec_mono (extend_spec _ _ (by simp; omega)) fun r hr => ?_
  rw [hr, counted, flat_bytes, nats_length, show s.val.length = s.len.val by simp, ← le_cast]; simp
def kindByte : group.Kind → Fin 256 | .KeyGen => 1 | .Plain => 2 | .Reshare => 3 | .Packed => 4
theorem kind_byte (k : group.Kind) : byte (IScalar.hcast .U8 (read_discriminant k)) = kindByte k := by
  refine Fin.ext ?_
  cases k
  · show (IScalar.hcast .U8 1#isize).val = 1; rw [IScalar.hcast_val_eq]; simp
  · show (IScalar.hcast .U8 2#isize).val = 2; rw [IScalar.hcast_val_eq]; simp
  · show (IScalar.hcast .U8 3#isize).val = 3; rw [IScalar.hcast_val_eq]; simp
  · show (IScalar.hcast .U8 4#isize).val = 4; rw [IScalar.hcast_val_eq]; simp
theorem task_of_spec (g : group.Group) (attempts : Usize) {c : committee.Committee} {t n y} (hc : PartiesAre c t n y) (set : alloc.vec.Vec U8)
    (called : Slice U8) : committee.Task.of (X := X.ext) g attempts c set called ⦃ r => r.group = g ∧ r.attempts = attempts ∧
      nats r.extra.val = [0, 0] ∧ r.audits.val = 0 ∧ (params.FIPS_SMALL = .ok r.params ∧ r.sealed = false) ∧ ClassReads r.params .c32 ∧
      owned r.parts.val = [text "moulin-m-1", [kindByte g.kind], le 1 attempts.val, List.ofFn (X.hashOf "cohort" [y]), bytes set.val,
        bytes called.val] ⦄ := by
  have := usize_big
  obtain ⟨p, hp, hp'⟩ := spec_imp_exists fips_small_spec
  unfold committee.Task.of suite.PARAMS
  simp only [Std.lift, bind_tc_ok, to_vec_eq, vec_clone, hp]
  refine spec_bind (push' _ _ (by simp [*])) fun p0 h0 => ?_
  refine spec_bind (push' _ _ (by simp [*])) fun p1 h1 => ?_
  refine spec_bind (push' _ _ (by simp [*])) fun p2 h2 => ?_
  refine spec_bind (hc.hash_spec X) fun a ha => ?_
  refine spec_bind (push' _ _ (by simp [*])) fun p3 h3 => ?_
  refine spec_bind (push' _ _ (by simp [*])) fun p4 h4 => ?_
  refine spec_bind (push' _ _ (by simp [*])) fun p5 h5 => ?_
  refine (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, hp'.1, ?_⟩
  simp only [owned, h5, h4, h3, h2, h1, h0, ha, List.map_append, List.map_cons, List.map_nil, hc.form.2.2.2.1, ← le_cast]
  simp [kind_byte]

variable (hw : System.Platform.numBits = 64) (hG : Laid G)
include hw hG
theorem keygen_spec {c : committee.Committee} {ρ : ℕ} {y : Bytes} (hc : CommitteeIs (G := G) c ρ y) :
    committee.Task.keygen (X := X.ext) c ⦃ r => TaskIs r (.keygen ρ : MoulinMajority.Task G) (taskParts X y [] [] (.keygen ρ : MoulinMajority.Task G)) ⦄ := by
  have := usize_big
  have hs := hc.indexed hG
  have hn := hs.high
  have sound : Sound (.keygen ρ : MoulinMajority.Task G) := ⟨hG.ok, ⟨subset_rfl, hc.2.2.1, hs.mid, trivial⟩, hw⟩
  have hall : (Task.keygen ρ : MoulinMajority.Task G).partyList.map G.point = List.range' 1 #(G.members ρ) := hG.all_points ρ
  unfold committee.Task.keygen committee.Task.keygen_loop committee.Committee.f
  refine spec_bind hs.n_spec fun n hn' => ?_
  step as ⟨n1, h1⟩
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => nats o.val = List.range' 1 #(G.members ρ))
    (index_loop _ (fun k (o : alloc.vec.Vec U8) => 1 ≤ k ∧ nats o.val = List.range' 1 (k - 1)) _ _ _ _ (by scalar_tac) ⟨le_rfl, rfl⟩ ?_ ?_) fun old ho => ?_
  · rintro i it it' o hi e ⟨h0, ho⟩
    have hl : o.val.length = i.val - 1 := by simpa using congrArg List.length ho
    simp only [committee.Task.keygen_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [ho', nats_append, ho, show i.val + 1 - 1 = i.val - 1 + 1 by omega, List.range'_concat]
    simp only [nats, List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq, and_true]
    scalar_tac
  · rintro it it' o e ⟨-, ho⟩
    simp only [committee.Task.keygen_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho]; congr 1; omega⟩
  have hl : old.val.length = #(G.members ρ) := by simpa using congrArg List.length ho
  refine spec_bind (counted_spec _ (by simp; omega)) fun set hset => ?_
  step as ⟨holders, hh⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (task_of_spec X _ _ hs _ _) fun r ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ?_
  have hp : owned r.parts.val = taskParts X y [] [] (.keygen ρ : MoulinMajority.Task G) := by
    rw [a7, hset]; simp [taskParts, hall, ho, kindByte, Task.attempts]
  refine ⟨a1 ▸ ⟨sound, rfl, ho.trans hall.symm, rfl, hs.form.2.2.1, rfl, rfl, ?_, by simp [Task.receiverList, Task.receivers, nats]⟩, by rw [a2]; rfl, a3,
    a4, a5.1, (hG.committee hc.2.2.1).2.2 ▸ a6, hp, by simp [taskParts], ?_, a5.2⟩
  · show nats holders.val = placesOf _ (Task.keygen ρ : MoulinMajority.Task G).partyList
    rw [sound.places_olds, hh, List.range_eq_range']; simp [hl, Task.partyList, Task.parties]
  · simp [taskParts, hall, counted, le, text]; omega
omit hw hG in
theorem parts_short (old new view : Bytes) (t : MoulinMajority.Task G) (hv : view.length = 64) (hn : t.partyList.length ≤ 128) :
    (6 ≤ (taskParts X old new view t).length ∧ (taskParts X old new view t).length ≤ 8) ∧ ∀ p ∈ taskParts X old new view t, p.length ≤ 512 := by
  have h2 : ∀ l : List ℕ, (l.flatMap (le 2)).length = 2 * l.length := fun l => by induction l <;> simp_all [le]; omega
  have h1 : ∀ l : List ℕ, (l.flatMap (le 1)).length = l.length := fun l => by induction l <;> simp_all [le]
  cases t with
  | keygen ρ => simp only [taskParts, counted]; simp [-List.length_flatMap, h1, le, text]; omega
  | batch S key K => simp only [taskParts, counted]; split <;> simp [-List.length_flatMap, h1, hv, keyHashAt, le, text] <;> omega
  | reshare S key ρ => simp only [taskParts]; simp [-List.length_flatMap, h2, hv, keyHashAt, le, text]; omega
theorem sized_spec {on : committee.Shared} {view y : Bytes} {key : KeyInfo} (hs : SharedIs (G := G) X on view key y) (set : Slice U8)
    (attempts k w : Usize) (h4 : attempts.val % 4 = 0) (h32 : attempts.val ≤ 32) (hk : k.val < 2 ^ 31) :
    committee.Task.sized (X := X.ext) on set attempts k w ⦃ r =>
      let K : Size := ⟨attempts.val, k.val, if k.val = 0 then 0 else w.val⟩
      (∀ S, (Task.batch S key K : MoulinMajority.Task G).Ok → nats set.val = (Task.batch S key K : MoulinMajority.Task G).partyList.map G.point →
        ∃ c ∈ r, TaskIs c (.batch S key K : MoulinMajority.Task G) (taskParts X y [] view (.batch S key K : MoulinMajority.Task G))) ∧
      (r.isSome → ∃ S, (Task.batch S key K : MoulinMajority.Task G).Ok ∧ nats set.val = (Task.batch S key K : MoulinMajority.Task G).partyList.map G.point) ⦄ := by
  have := usize_big
  have hc := hs.2.1.indexed hG
  have hf : on.committee.form.f.val = G.f key.committee := hc.form.2.2.1
  have hlow := hc.low; have hmid := hc.mid; have hhigh := hc.high
  have hfv : G.f key.committee = (G.threshold key.committee - 1) / 2 := rfl
  have card {S : Finset (Party G)} {K} (e : nats set.val = (Task.batch S key K : MoulinMajority.Task G).partyList.map G.point) : set.val.length = #S := by
    simpa [Task.partyList, Task.parties] using congrArg List.length e
  unfold committee.Task.sized committee.Committee.f
  simp only [bind_tc_ok]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 2 ≤ k.val ∧ 2 * (G.f key.committee + k.val - 1) + 1 ≤ set.val.length ∧ G.threshold key.committee ≤ w.val ∧
    w.val ≤ set.val.length) ?_ fun packs hp => ?_
  · split
    · step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      split
      · refine spec_bind hc.least_spec fun l hl => ?_
        split <;> simp only [spec_ok, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> scalar_tac
      · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
    · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
  refine spec_bind (hc.admits_spec set) fun b hb => ?_
  have none_of (h : ∀ S, (Task.batch S key ⟨attempts.val, k.val, if k.val = 0 then 0 else w.val⟩ : MoulinMajority.Task G).Ok → set.val.length = #S → False) :
      ∀ r : Option committee.Task, r = none → let K : Size := ⟨attempts.val, k.val, if k.val = 0 then 0 else w.val⟩
      (∀ S, (Task.batch S key K : MoulinMajority.Task G).Ok → nats set.val = (Task.batch S key K : MoulinMajority.Task G).partyList.map G.point →
        ∃ c ∈ r, TaskIs c (.batch S key K : MoulinMajority.Task G) (taskParts X y [] view (.batch S key K : MoulinMajority.Task G))) ∧
      (r.isSome → ∃ S, (Task.batch S key K : MoulinMajority.Task G).Ok ∧ nats set.val = (Task.batch S key K : MoulinMajority.Task G).partyList.map G.point) := by
    rintro r rfl; exact ⟨fun S a e => (h S a (card e)).elim, by simp⟩
  split
  swap
  · refine (spec_ok _).2 ⟨fun S a e => absurd (hb.2 ⟨e ▸ sorted_points hG.ok a.1, card e ▸ a.2.2.1, e ▸ hG.points_le a.1⟩) ‹_›, by simp⟩
  obtain ⟨hrise, hlen, hle⟩ := hb.1 ‹_›
  obtain ⟨S, hS, eS⟩ := hG.exists_set key.committee hrise hle
  have hcard : set.val.length = #S := by simpa using congrArg List.length eS
  have h128 : #S ≤ 128 := (card_le_card hS).trans hhigh
  refine spec_bind hc.least_spec fun l hl => ?_
  split
  · exact (spec_ok _).2 (none_of (fun S a e => by scalar_tac) _ rfl)
  split
  · exact (spec_ok _).2 (none_of (fun S a e => by have := a.2.2.2.1; scalar_tac) _ rfl)
  split
  · exact (spec_ok _).2 (none_of (fun S a e => by scalar_tac) _ rfl)
  have hne : S.Nonempty := card_pos.1 (by omega)
  have same {S' : Finset (Party G)} {K} (a : (Task.batch S' key K : MoulinMajority.Task G).Ok) (e : nats set.val = (Task.batch S' key K : MoulinMajority.Task G).partyList.map G.point) :
      S' = S := same_set hG.ok a.1 hS (e.symm.trans eS)
  have hv : view.length = 64 := by rw [← hs.1]; simp
  have hcls := (hG.committee hs.2.1.2.2.1).2.2
  split
  · rename_i hk0
    subst hk0
    have ok' : (Task.batch S key ⟨attempts.val, 0, 0⟩ : MoulinMajority.Task G).Ok := ⟨hS, hne, hcard ▸ hlen, by scalar_tac, h32, by omega, .inl ⟨rfl, rfl⟩⟩
    have sound : Sound (.batch S key ⟨attempts.val, 0, 0⟩ : MoulinMajority.Task G) := ⟨hG.ok, ok', hw⟩
    simp only [LawfulMonad.bind_assoc, bind_tc_ok, uncurry_apply_pair, to_vec_eq, Std.lift, gt_iff_lt, lt_irrefl, if_false]
    step as ⟨holders, hh⟩
    refine spec_bind (counted_spec _ (by omega)) fun v1 h1 => ?_
    refine spec_bind (task_of_spec X _ _ hc _ _) fun r ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ?_
    refine spec_bind (key_hash_spec X hs.2.2) fun a ha => ?_
    refine spec_bind (push' _ _ (by have := congrArg List.length a7; simp [owned] at this; omega)) fun v4 h4' => (spec_ok _).2 ?_
    refine ⟨fun S' a e => ?_, fun _ => ⟨S, ok', eS⟩⟩
    obtain rfl := same a e
    have ps := parts_short X y [] view (.batch S' key ⟨attempts.val, 0, 0⟩ : MoulinMajority.Task G) hv (by simpa [Task.partyList, Task.parties] using h128)
    refine ⟨_, rfl, a1 ▸ ⟨sound, rfl, eS, rfl, hf, rfl, rfl, ?_, by simp [Task.receiverList, Task.receivers, nats]⟩, by rw [a2]; rfl, a3, rfl, a5.1,
      hcls ▸ a6, ?_, ps.1, ps.2, a5.2⟩
    · show nats holders.val = placesOf (Task.batch S' key ⟨attempts.val, 0, 0⟩ : MoulinMajority.Task G) (Task.batch S' key ⟨attempts.val, 0, 0⟩ : MoulinMajority.Task G).partyList
      rw [sound.places_olds, hh, List.range_eq_range']; simp [hcard, Task.partyList, Task.parties]
    · show owned v4.val = taskParts X y [] view (.batch S' key ⟨attempts.val, 0, 0⟩ : MoulinMajority.Task G)
      rw [h4', owned, List.map_append, show r.parts.val.map _ = _ from a7, h1, eS]
      simp [taskParts, kindByte, Task.attempts, Task.partyList, Task.parties, ha, hs.1]
  rename_i hk0
  have hk0' : k.val ≠ 0 := by scalar_tac
  split
  swap
  · refine (spec_ok _).2 ⟨fun S a e => absurd (hp.2 ?_) ‹_›, by simp⟩
    exact card e ▸ a.2.2.2.2.2.2.resolve_left fun u => hk0' u.1
  obtain ⟨p1, p2, p3, p4⟩ := hp.1 ‹_›
  have ok' : (Task.batch S key ⟨attempts.val, k.val, w.val⟩ : MoulinMajority.Task G).Ok :=
    ⟨hS, hne, hcard ▸ hlen, by scalar_tac, h32, by omega, .inr ⟨p1, hcard ▸ p2, p3, hcard ▸ p4⟩⟩
  have sound : Sound (.batch S key ⟨attempts.val, k.val, w.val⟩ : MoulinMajority.Task G) := ⟨hG.ok, ok', hw⟩
  simp only [LawfulMonad.bind_assoc, bind_tc_ok, uncurry_apply_pair, to_vec_eq, Std.lift, if_pos (show k > 0#usize by scalar_tac)]
  step as ⟨holders, hh⟩
  refine spec_bind (counted_spec _ (by omega)) fun v1 h1 => ?_
  refine spec_bind (task_of_spec X _ _ hc _ _) fun r ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ?_
  have hlen7 : r.parts.val.length = 6 := by simpa [owned] using congrArg List.length a7
  step as ⟨i2, hi2⟩
  step as ⟨au, hau⟩
  refine spec_bind (push' _ _ (by omega)) fun v2 h2 => ?_
  refine spec_bind (key_hash_spec X hs.2.2) fun a ha => ?_
  refine spec_bind (push' _ _ (by simp [*])) fun v4 h4' => (spec_ok _).2 ?_
  refine ⟨fun S' a e => ?_, fun _ => ⟨S, ok', eS⟩⟩
  obtain rfl := same a e
  have ps := parts_short X y [] view (.batch S' key ⟨attempts.val, k.val, w.val⟩ : MoulinMajority.Task G) hv (by simpa [Task.partyList, Task.parties] using h128)
  refine ⟨_, rfl, a1 ▸ ⟨sound, by simp [kindOf, hk0'], eS, rfl, hf, rfl, rfl, ?_, by simp [Task.receiverList, Task.receivers, nats]⟩, by rw [a2]; rfl, a3,
    ?_, a5.1, hcls ▸ a6, ?_, ps.1, ps.2, a5.2⟩
  · show nats holders.val = placesOf _ _
    have hk : #(Task.batch S' key ⟨attempts.val, k.val, w.val⟩ : MoulinMajority.Task G).signers = w.val := by
      obtain ⟨k', e⟩ := Nat.exists_eq_succ_of_ne_zero hk0'
      rw [e, Task.signers, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _))]; simp; omega
    rw [keepers_sort, hk, placesOf, List.map_take, show List.map _ _ = _ from sound.places_olds, hh, List.take_range, List.range_eq_range']
    simp [Task.partyList, Task.parties]; omega
  · show au.val = _
    show au.val = if k.val = 0 then attempts.val else max 4 (attempts.val / 4)
    rw [if_neg hk0']; scalar_tac
  · show owned v4.val = _
    rw [h4', h2, owned, List.map_append, List.map_append, show r.parts.val.map _ = _ from a7, h1, eS]
    simp [taskParts, kindByte, Task.attempts, Task.partyList, Task.parties, ha, hs.1, hk0', ← le_cast]
end Refine.Moulin
