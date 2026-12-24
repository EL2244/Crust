import Refine.SeedEngineFirm.Proof.Honest.Account.Core
import Refine.SeedEngine.Proof.Terms.Pieces
/-! # Vectors read back from their bytes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {R : Type} [CommRing R] {β γ : Type → Type}

theorem rows_back {α δ : Type} {f : α → List δ} {n : ℕ} (h : ∀ a, (f a).length = n) {g : List δ → α} (e : ∀ a, g (f a) = a) (l : List α) :
    ((List.range l.length).map fun i => g (((l.flatMap f).drop (n * i)).take n)) = l := List.ext_getElem (by simp) fun i _ hi => by
  rw [List.getElem_map, List.getElem_range, List.flatMap_def, Codes.chunk_flatten (n := n) (List.forall_mem_map.2 fun a _ => h a) (by simpa using hi),
    List.getElem_map, e]
theorem input_ok {ring} (h : ring ∈ inputRings) : RingOk ring := by
  simp only [inputRings, accountRings, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RingOk, PlainRing, WideRing, ShortRing]
theorem decode_two (n : Usize) (l : List (Lam n.val)) : decode (.L n) l.length (encode 2 (.L n) (.two n.val l)) = some (.two n.val l) := by
  have hl := length_flatMap (fun y : Lam n.val => (coordsL_spec y).1) l
  simp only [decode, encode, Vec.ls_two, ← hl, Codes.unpack_pack (List.forall_mem_flatMap.2 fun y _ => (coordsL_spec y).2.1), Option.map_some]
  refine congrArg (fun z => some (Vec.two _ z)) (Eq.trans ?_ (rows_back (g := fun u => along (genL n.val) 256 (u[·]!))
    (fun y => (coordsL_spec y).1) (fun y => (coordsL_spec y).2.2) l))
  exact List.map_congr_left fun i _ => Finset.sum_congr rfl fun a ha => by simp [List.getElem!_eq_getElem?_getD, Finset.mem_range.1 ha]
theorem decode_has {ring c v} (hr : ring ∈ inputRings) (h : v.Has ring c) : decode ring c (encode 2 ring v) = some v := by
  simp only [inputRings, accountRings, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> obtain ⟨e, rfl⟩ := h
  · generalize v.ss = l at e; subst e
    have := Codes.unpackS_pack (l := l.map ZMod.val) (List.forall_mem_map.2 fun y _ => ZMod.val_lt y)
    rw [List.length_map] at this
    simp [Codes.decode_Short, encode, Vec.ss, this, Function.comp_def]
  · generalize v.ks = l at e; subst e
    simp only [decode, encode, Vec.ks, length_flatMap Batch.kBytes_length, if_true, rows_back Batch.kBytes_length Terms.kOf_kBytes]
  · generalize v.fs = l at e; subst e
    have hl := length_flatMap (fun y => (fCoeffs_spec y).1) l
    have hq : ∀ x ∈ l.flatMap fCoeffs, x < SeedEngine.q := List.forall_mem_flatMap.2 fun y _ => (fCoeffs_spec y).2.1
    have e : Codes.ofWords true l.length (l.flatMap fCoeffs) = .f l := by
      rw [Codes.ofWords, if_pos rfl, rows_back (fun y => (fCoeffs_spec y).1) fun y => (fCoeffs_spec y).2.2]
    rw [← e, Codes.encode_F 2 hl hq, Codes.decode_F, Codes.unpackRing_packRing (by simpa using hl) hq, Option.map_some]
  · generalize v.ts = l at e; subst e
    simp only [decode, encode, Vec.ts, ← length_flatMap (fun y => (pCoeffs_spec y).1) l,
      Codes.unpackS_pack (List.forall_mem_flatMap.2 fun y _ => (pCoeffs_spec y).2.1), Option.map_some, pList,
      rows_back (fun y => (pCoeffs_spec y).1) fun y => (pCoeffs_spec y).2.2]
  · rw [e, Vec.ls_two]; exact decode_two ..
  · rw [e, Vec.ls_two]; exact decode_two ..
  · generalize v.large6s = l at e; subst e
    simp only [decode, encode, Vec.large6s, ← length_flatMap (fun y => (Large.sixCoeffs_spec y).1) l,
      Codes.unpackLarge_pack (List.forall_mem_flatMap.2 fun y _ => (Large.sixCoeffs_spec y).2.1), Option.map_some, wholeLarge]
    rw [List.map_congr_left fun i _ => (Codes.largeFrom_take _).symm, rows_back (fun y => (Large.sixCoeffs_spec y).1) fun y => (Large.sixCoeffs_spec y).2.2]

/-- Vectors of these rings and counts. -/
def HasAll (l : List (Ring × ℕ)) (v : List Vec) : Prop := List.Forall₂ (fun a v => a.1 ∈ inputRings ∧ v.Has a.1 a.2) l v
def codes (l : List (Ring × ℕ)) (v : List Vec) : Bytes := (List.zipWith (fun a v => encode 2 a.1 v) l v).flatten
theorem HasAll.back {l v} (h : HasAll l v) (rest : Bytes) :
    (codes l v).length = (l.map fun a => ringBytes a.1 a.2).sum ∧ vectorsIn l (codes l v ++ rest) = some v := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons h _ ih =>
    have e := h.2.encode_length (m := 2) (input_ok h.1)
    simp only [codes, List.zipWith_cons_cons, List.flatten_cons, List.append_assoc, vectorsIn, List.take_left' e, List.drop_left' e, decode_has h.1 h.2,
      List.length_append, e, List.map_cons, List.sum_cons] at ih ⊢
    simp [ih.1, ih.2]
theorem hasAll_of {l b v} (hl : ∀ a ∈ l, a.1 ∈ inputRings) (h : vectorsIn l b = some v) : HasAll l v := by
  induction l generalizing b v with
  | nil => cases h; exact .nil
  | cons a l ih =>
    simp only [vectorsIn, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, h1, u, h2, rfl⟩ := h
    exact .cons ⟨hl a (by simp), has_of_decode (input_ok (hl a (by simp))) h1⟩ (ih (fun c hc => hl c (by simp [hc])) h2)
theorem eachOf_eq (l : List Ring) (b : Bytes) : eachOf l b = vectorsIn (l.map (·, 1)) b := by
  induction l generalizing b <;> simp [eachOf, vectorsIn, *]

theorem zero_has (r : Ring) (c : ℕ) : (Vec.zero r c).Has r c := by
  cases r <;> first | exact ⟨rfl, List.length_replicate⟩ | exact two_has _ List.length_replicate
/-- How a check ring reads and writes the vectors of a ring of accounts. -/
structure Carry (C : Checks R) (ring : Ring) : Prop where
  whole : C.whole = ring
  mem : ring ∈ inputRings ∧ Served ring
  back : ∀ y, C.values (C.wrap y) = y
  has : ∀ y, (C.wrap y).Has ring y.length
  read : ∀ {v c}, Vec.Has ring c v → C.wrap (C.values v) = v ∧ (C.values v).length = c
  lanes : ∀ a n v, C.values (lanesOf a n v) = ((C.values v).drop a).take n
  add : ∀ y v, C.values v ≠ [] → (C.wrap y).add v = C.wrap (List.zipWith (· + ·) y (C.values v))
  zero : C.values .none = [] ∧ C.values (.zero ring 1) = [0] ∧ C.values (.zero (widened ring) 1) = [0]
  wide : ∀ {v c}, Vec.Has (widened ring) c v → (C.values v).length = c
  nodes : Nodes C.nodes ∧ 0 < C.pack
theorem carryTwo (n : Usize) (h : 1 ≤ n.val) (le : n.val ≤ (32#usize).val) (m : .L n ∈ inputRings) : Carry (overTwo n.val).toChecks (.L n) where
  whole := congrArg program.Ring.L (UScalar.eq_of_val_eq (usize_mk_val _ (by scalar_tac)))
  mem := ⟨m, nofun, nofun⟩
  back := Vec.ls_two
  has y := two_has y rfl
  read h := ⟨h.1.symm, h.2⟩
  lanes a k v := by cases v <;> simp [fieldL, lanesOf, Vec.ls, List.map_drop, List.map_take]
  add y v h := by cases v <;> first | rfl | exact absurd rfl h
  zero := ⟨rfl, Vec.ls_two _, by simp [fieldL, Vec.zero, widened, Vec.ls, ← down_eq le]⟩
  wide h := by rw [h.1]; exact (List.length_map _).trans h.2
  nodes := ⟨nodes_L h, by simp [fieldL]⟩
theorem carries (x : Six β) (y : Six γ) : Both (fun C i _ _ => Carry C accountRings[i]!) x y := by
  refine ⟨⟨rfl, ?_, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun h => ⟨h.1.symm, h.2⟩, ?_, ?_, ⟨rfl, rfl, rfl⟩, ?_, nodes_K, by decide⟩,
    ⟨rfl, ?_, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun h => ⟨h.1.symm, h.2⟩, ?_, ?_, ⟨rfl, rfl, rfl⟩, ?_, nodes_F, by decide⟩,
    ⟨rfl, ?_, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun h => ⟨h.1.symm, h.2⟩, ?_, ?_, ⟨rfl, rfl, rfl⟩, ?_, Rabin.nodes_P, by decide⟩,
    carryTwo 17#usize (by simp) (by simp) (by simp [inputRings, accountRings]), carryTwo 22#usize (by simp) (by simp) (by simp [inputRings, accountRings]),
    ⟨rfl, ?_, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun h => ⟨h.1.symm, h.2⟩, ?_, ?_, ⟨rfl, rfl, rfl⟩, ?_, Large.nodes_Six, by decide⟩⟩
  all_goals first
    | exact fun h => h.2
    | intro (y : List _) v h; cases v <;> first | rfl | exact absurd rfl h
    | intro a n v; cases v <;> simp [checkK, checkF, checkP, checkLarge, lanesOf, Vec.ks, Vec.fs, Vec.ts, Vec.large6s]
    | simp [inputRings, accountRings, Served]
/-- A claim in all rings follows from these laws. -/
theorem Both.imp {P Q : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → γ R → Prop} {x y} (h : Both P x y)
    (f : ∀ {R : Type} [CommRing R] (C : Checks R) i p q, i < 6 → Carry C accountRings[i]! → P C i p q → Q C i p q) : Both Q x y :=
  have c := carries x y
  ⟨f _ _ _ _ (by omega) c.1 h.1, f _ _ _ _ (by omega) c.2.1 h.2.1, f _ _ _ _ (by omega) c.2.2.1 h.2.2.1, f _ _ _ _ (by omega) c.2.2.2.1 h.2.2.2.1,
    f _ _ _ _ (by omega) c.2.2.2.2.1 h.2.2.2.2.1, f _ _ _ _ (by omega) c.2.2.2.2.2 h.2.2.2.2.2⟩
theorem Both.all {Q : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → γ R → Prop} (x y)
    (f : ∀ {R : Type} [CommRing R] (C : Checks R) i p q, i < 6 → Carry C accountRings[i]! → Q C i p q) : Both Q x y :=
  (carries x y).imp fun C i p q hi c _ => f C i p q hi c

end Refine.SeedEngineFirm.Honest.Account
