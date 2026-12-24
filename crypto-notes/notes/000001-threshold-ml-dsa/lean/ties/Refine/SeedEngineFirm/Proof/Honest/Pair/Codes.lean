import Refine.SeedEngineFirm.Statement.HonestDesk
import Refine.SeedEngineFirm.Proof.Vectors.Bytes
import Refine.SeedEngine.Proof.Honest.WidePadsMath
import Refine.SeedEngine.Proof.Run.Write
/-! # Byte forms of entries, parts and points -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Pair
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Codes Vectors
variable {m c : ℕ} {ring : Batch.Ring} {v w : Vec}

/-- The rings in which each vector of the right shape has a byte form, and all rings of places. -/
def Free (ring : Batch.Ring) : Prop := ring = .Residue ∨ ring = .K ∨ ring = .F ∨ ShortRing ring ∨ ∃ n, ring = .L n ∧ 1 ≤ n.val ∧ n.val ≤ 41
def Placed (ring : Batch.Ring) : Prop := Free ring ∨ ring = .Bit ∨ ∃ n, ring = .Z n ∧ 1 ≤ n.val ∧ n.val ≤ 41
theorem flat_at {α β : Type} {f : α → List β} {n : ℕ} (h : ∀ a, (f a).length = n) (l : List α) {i : ℕ} (hi : i < l.length) :
    ((l.flatMap f).drop (n * i)).take n = f l[i] := by
  rw [List.flatMap_def, chunk_flatten (fun y hy => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact h z) (by simpa using hi), List.getElem_map]
theorem told_of_has (hr : Free ring) (h : v.Has ring c) : Wide.Told m ring c v := by
  rcases hr with rfl | rfl | rfl | (rfl | rfl) | ⟨n, rfl, h1, h2⟩
  · exact .inl ⟨.inr (.inl rfl), .of_has (.inr (.inl rfl)) h nofun⟩
  · exact .inl ⟨.inr (.inr (.inl rfl)), .of_has (.inr (.inr (.inl rfl))) h nofun⟩
  · exact .inl ⟨.inr (.inr (.inr rfl)), .of_has (.inr (.inr (.inr rfl))) h nofun⟩
  · refine .inr (.inr ⟨.inl rfl, v.ss.map ZMod.val, (List.length_map _).trans h.2, h.1.trans ?_⟩)
    simp [ofShort, Function.comp_def]
  · refine .inr (.inr ⟨.inr rfl, v.ts.flatMap pCoeffs, by rw [length_flatMap fun y => (pCoeffs_spec y).1, h.2]; rfl, h.1.trans ?_⟩)
    refine congrArg Vec.p26 (List.ext_getElem (by simp [pList, h.2]) fun i a b => ?_)
    simp only [pList, List.getElem_map, List.getElem_range]
    rw [flat_at (fun y => (pCoeffs_spec y).1) _ a, (pCoeffs_spec _).2.2]
  · refine .inr (.inl ⟨.inl ⟨n, .inr rfl, h1, h2⟩, (v.ls n.val).flatMap (coordsL n.val),
      by rw [length_flatMap fun y => (coordsL_spec y).1, h.2]; rfl, h.1.trans ?_⟩)
    refine congrArg (Vec.two n.val) (List.ext_getElem (by simp [wholeL, h.2]) fun i a b => ?_)
    simp only [wholeL, List.getElem_map, List.getElem_range]
    refine (readAt_self _).symm.trans (along_congr _ fun d hd => congrArg _ ?_)
    rw [← flat_at (fun y => (coordsL_spec y).1) _ a]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, hd]
theorem told_numbers {n : Usize} (h1 : 1 ≤ n.val) (h2 : n.val ≤ 41) {l : List ℕ} (h : l.length = c) : Wide.Told m (.Z n) c (numbersOf n.val l) :=
  .inr (.inl ⟨.inl ⟨n, .inl rfl, h1, h2⟩, l, h, rfl⟩)
theorem told_bits (n : ℕ) : Wide.Told m .Bit c (bitsOf c n) := .inl ⟨.inl rfl, .bitsOf m c n⟩
theorem told_of_part (hr : Placed ring) {u} (h : IsPart ring c u v) : Wide.Told m ring c v := by
  rcases hr with hr | rfl | ⟨n, rfl, h1, h2⟩
  · exact told_of_has hr (Write.has_of_part h)
  · cases u <;> first | exact h.elim | exact h.2 ▸ told_bits _
  · cases u <;> first | exact h.elim | exact h.2.2 ▸ told_numbers h1 h2 (by simpa using h.1)
theorem told_of_vec (hm : Degree m) {d} (h : IsVec m 1 ring c d v) (t : v.There) : Wide.Told m ring c v :=
  .of_decode (h.has t (.inl rfl)).1 (decode_encode hm h t)
theorem told_move (hm : Degree m) (b : Bool) (h : Wide.Told m ring c v) (h' : Wide.Told m ring c w) : Wide.Told m ring c (v.move b w) := by
  cases b
  exacts [h.add hm h'.neg, h.add hm h']

/-! ## Entries -/
/-- One element of each ring of a tally. -/
def Each (rings : List Batch.Ring) (v : List Vec) : Prop := List.Forall₂ (fun r y => (Free r ∧ r ≠ .Residue ∧ r ≠ .Short) ∧ y.Has r 1) rings v
theorem whole_eq (hr : Free ring ∧ ring ≠ .Residue ∧ ring ≠ .Short) (h : v.Has ring 1) : wholeBytes ring v = encode 2 ring v := by
  obtain ⟨rfl | rfl | rfl | (rfl | rfl) | ⟨n, rfl, -⟩, a, b⟩ := hr <;> first | exact (a rfl).elim | exact (b rfl).elim | skip
  all_goals obtain ⟨y, e⟩ := List.length_eq_one_iff.1 h.2; rw [h.1, e]; simp [wholeBytes, encode, Vec.ks, Vec.fs, Vec.ts]
theorem each_opens {rings v} (h : Each rings v) (rest : Bytes) : ((List.zipWith wholeBytes rings v).flatten).length = eachBytes rings ∧
    eachOf rings ((List.zipWith wholeBytes rings v).flatten ++ rest) = some v := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @cons r y _ _ a _ ih =>
    have t := told_of_has (m := 2) a.1.1 a.2
    have l : (encode 2 r y).length = ringBytes r 1 := a.2.encode_length t.ok
    rw [List.zipWith_cons_cons, List.flatten_cons, whole_eq a.1 a.2, List.length_append, ih.1, l, List.append_assoc, eachOf, List.take_left' l,
      List.drop_left' l, t.reads (.inl rfl), ih.2]
    exact ⟨by simp [eachBytes], rfl⟩
theorem entry_opens {rings v} (h : Each rings v) {salt : Bytes} (hs : salt.length = 32) :
    entryOf rings ((List.zipWith wholeBytes rings v).flatten ++ salt) = some v := by
  rw [entryOf, if_pos (by rw [List.length_append, (each_opens h []).1, hs]), (each_opens h salt).2]
theorem tally_free {rings} (h : TallyRings rings) {r} (hr : r ∈ rings) : Free r ∧ r ≠ .Residue ∧ r ≠ .Short := by
  obtain ⟨n, h1, h2, -, h⟩ := h
  have := h r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl <;> simp [Free, ShortRing, h1, h2]
theorem entriesOpen : EntriesOpen := fun rings d v salt T A t hs => by
  refine entry_opens (List.forall₂_iff_get.2 ⟨A.2.1.symm, fun i a b => ⟨tally_free T (List.get_mem ..), ?_⟩⟩) hs
  have := A.2.2 i (A.1 ▸ a)
  rw [getElem!_pos rings i a, getElem!_pos v i b] at this
  exact (this.has (t _ (List.getElem_mem b)) (.inl rfl)).2
theorem entry_length {rings b} (h : entryOf rings b ≠ none) : b.length = eachBytes rings + 32 := by
  by_contra c
  exact h (if_neg c)

/-! ## Points -/
/-- c points of a ring. Those modulo 2^n lie in the Galois ring. -/
def Pts (m : ℕ) (ring : Batch.Ring) (c : ℕ) (v : Vec) : Prop := v.Has ring c ∧ ∀ n, ring = .Z n → v.Points m n.val
theorem grid_length {α β : Type} (f : ℕ → α → β) (l : List α) : ((List.range m).flatMap fun d => l.map (f d)).length = m * l.length := by
  rw [length_flatMap (n := l.length) fun _ => List.length_map _, List.length_range, Nat.mul_comm]
theorem points_read (hm : Degree m) {l : Load} (hp : Pointed m l) (h : Pts m l.ring l.count v) :
    (putPoints m l.ring v).length = l.bytes ∧ (takeBundle m l (putPoints m l.ring v)).isSome := by
  have lane (f : Free l.ring) (e : putPoints m l.ring v = encode m l.ring v) (e' : ∀ b, takeBundle m l b = decode l.ring l.count b)
      (n : ¬ (l.ring = .Bit ∨ ∃ n, l.ring = .Z n)) : (putPoints m l.ring v).length = l.bytes ∧ (takeBundle m l (putPoints m l.ring v)).isSome := by
    have t := told_of_has (m := m) f h.1
    rw [e, e', t.reads hm, hp.bytes, if_neg n]
    exact ⟨h.1.encode_length t.ok, rfl⟩
  rcases hp.ring with (e | e | e) | ⟨n, e, h1, -⟩
  · rw [e] at h
    have len := (grid_length (m := m) (fun c y => ((coords m y).testBit c).toNat) v.ks).trans (congrArg _ h.1.2)
    have := unpack_pack (w := 1) (l := (List.range m).flatMap fun c => v.ks.map fun y => ((coords m y).testBit c).toNat) fun x hx => by
      simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨_, -, _, -, rfl⟩ := hx
      exact (Bool.toNat_lt _)
    rw [len, unpack] at this
    split at this
    swap
    · cases this
    rename_i g
    rw [hp.bytes, takeBundle, e, if_pos (.inl rfl)]
    exact ⟨by simpa [ringBytes, putPoints] using g.1, by
      rw [Option.isSome_map, unpackBits, if_pos (by rwa [Nat.mul_one, Nat.one_mul] at g)]; rfl⟩
  · exact lane (.inl e) (by rw [e]; rfl) (fun b => by rw [takeBundle, e]) (by simp [e])
  · exact lane (.inr (.inr (.inr (.inl (.inl e))))) (by rw [e]; rfl) (fun b => by rw [takeBundle, e]) (by simp [e])
  · rw [e] at h
    have len := (grid_length (m := m) (fun d y => (coordsZ m n.val y)[d]!) (v.ls n.val)).trans (congrArg _ h.1.2)
    have := unpack_pack (w := n.val) (l := (List.range m).flatMap fun d => (v.ls n.val).map fun y => (coordsZ m n.val y)[d]!) fun x hx => by
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
      obtain ⟨d, hd, y, hy, rfl⟩ := hx
      obtain ⟨f, rfl⟩ := h.2 n rfl y hy
      rw [coordsZ_along hm h1 f hd]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [len] at this
    rw [hp.bytes, takeBundle, e, if_pos (.inr ⟨n, rfl⟩)]
    exact ⟨(unpack_some this).1, by simp only [putPoints, ringPlanes, this]; rfl⟩

end Refine.SeedEngineFirm.Honest.Pair
