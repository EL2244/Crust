import Refine.LargeEngine.Statement.Honest
import Refine.LargeEngine.Proof.List.Open
import Refine.LargeEngine.Proof.Honest.Codes
import Refine.SeedEngine.Proof.Setup.Family
/-! # An honest list passes -/
noncomputable section
namespace Refine.LargeEngine.Proof.Lists
open Classical Rust Refine.SeedEngine Pairs
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.keys (Keys)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Proof.Setup (part_flatMap)
variable {t : Terms} {ρ : Ring} {planes count : ℕ} {b : Bytes}

/-! ## Points that are read give their bytes again -/
theorem chunks {β : Type} (k c : ℕ) (b : List β) : ((List.range c).flatMap fun i => (b.drop (i * k)).take k) = b.take (c * k) := by
  induction c with
  | zero => simp
  | succ c ih => rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.take_add]; simp
theorem low_small {x : ℕ} (h : x < 2 ^ bitsOf ρ) (hq : ρ = .Q → x < q) : low ρ (bitsOf ρ) x = x := by
  have : x < size ρ := by
    cases ρ
    case Q => exact hq rfl
    all_goals exact h.trans_le (by simp [size, bitsOf])
  rw [low, Int.emod_eq_of_lt (by omega) (by exact_mod_cast this), Int.toNat_natCast, Nat.mod_eq_of_lt h]
theorem plane_again {v : List ℕ} (h : planeOf ρ (bitsOf ρ) count b = some v) :
    pack (bitsOf ρ) ((List.range count).map fun i => low ρ (bitsOf ρ) (v.getD i 0 : ℕ)) = b := by
  obtain ⟨len, lt, hq, e⟩ : v.length = count ∧ (∀ x ∈ v, x < 2 ^ bitsOf ρ) ∧ (ρ = .Q → ∀ x ∈ v, x < q) ∧ pack (bitsOf ρ) v = b := by
    cases ρ
    case Q =>
      obtain ⟨-, h1, h2, h3⟩ := unpackQ_some h
      exact ⟨h1, fun x hx => (h2 x hx).trans (by norm_num [bitsOf]), fun _ => h2, h3⟩
    all_goals
      obtain ⟨-, h1, h2, h3⟩ := unpack_some h
      exact ⟨h1, h2, nofun, h3⟩
  rw [← e]
  congr 1
  refine List.ext_getElem (by simp [len]) fun i _ hi => ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
  exact low_small (lt _ (List.getElem_mem hi)) fun e => hq e _ (List.getElem_mem hi)
theorem rows_again {g : Grid} (h : gridOf ρ (bitsOf ρ) planes count b = some g) {a w : ℕ} (ha : a + w ≤ planes) :
    (g.rows a w).bytes ρ (bitsOf ρ) = (b.drop (a * ((count * bitsOf ρ + 7) / 8))).take (w * ((count * bitsOf ρ + 7) / 8)) := by
  simp only [gridOf] at h
  split at h
  swap
  · cases h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  have F := mapM_some hl
  have len : l.length = planes := by simpa using F.length_eq.symm
  rw [← chunks]
  refine List.flatMap_congr fun c hc => ?_
  have hc : a + c < planes := by have : c < w := List.mem_range.1 hc; omega
  have e := List.Forall₂.get F (i := a + c) (by simpa using hc) (by omega)
  simp only [List.get_eq_getElem, List.getElem_range] at e
  rw [List.drop_drop, ← Nat.add_mul, ← plane_again e, ← List.getD_eq_getElem _ []]
  rfl

/-! ## Parts -/
theorem openPart_pieces {p : Part} {x} (h : openPart t p b = .ok x) :
    p.degree.val + 1 ≤ t.n.val ∧ ∀ j < p.degree.val + 1, x.2 j = (b.drop (j * partBytes p)).take (partBytes p) := by
  simp only [openPart] at h
  split at h
  · cases h
  rcases e : gridOf p.ring (bitsOf p.ring) ((p.degree.val + 1) * coords p.ring) p.count.val b with _ | K <;> rw [e] at h <;> cases h
  refine ⟨by omega, fun j hj => ?_⟩
  dsimp only
  rw [if_pos hj, rows_again e (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj), partBytes, Nat.mul_assoc]
theorem openParts_cons {p : Part} {l : List Part} {x} (h : openParts t (p :: l) b = .ok x) :
    ∃ y z, openPart t p (b.take ((p.degree.val + 1) * partBytes p)) = .ok y ∧
      openParts t l (b.drop ((p.degree.val + 1) * partBytes p)) = .ok z ∧ x = (y.1 :: z.1, fun j => y.2 j ++ z.2 j) := by
  simp only [openParts] at h
  rcases e : openPart t p (b.take ((p.degree.val + 1) * partBytes p)) with _ | y <;> rw [e] at h
  · cases h
  rcases e' : openParts t l (b.drop ((p.degree.val + 1) * partBytes p)) with _ | z <;> rw [e'] at h <;> cases h
  exact ⟨y, z, rfl, rfl, rfl⟩
theorem openParts_length : ∀ {l : List Part} {b x}, openParts t l b = .ok x → ∀ j, (x.2 j).length = ownBytes l
  | [], _, _, h, _ => by cases h; rfl
  | p :: l, _, _, h, j => by
    obtain ⟨y, z, h1, h2, rfl⟩ := openParts_cons h
    simp only [List.length_append, openPart_length h1, openParts_length h2, ownBytes, List.map_cons, List.sum_cons]
theorem handed_cons (n : ℕ) (p : Part) (l : List Part) (m : List Bytes) : handed n (p :: l) m =
    ((List.range (min n (p.degree.val + 1))).flatMap fun j => (m.getD j []).take (partBytes p)) ++ handed n l (m.map (·.drop (partBytes p))) := by
  rw [handed, List.zipIdx_cons, List.flatMap_cons, List.zipIdx_succ, List.flatMap_map, handed]
  congr 1
  refine List.flatMap_congr fun y _ => List.flatMap_congr fun j _ => ?_
  have : (m.map (·.drop (partBytes p))).getD j [] = (m.getD j []).drop (partBytes p) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases m[j]? <;> simp
  rw [this, List.drop_drop]
  rfl
theorem handed_eq : ∀ {l : List Part} {b x} {m : List Bytes}, b.length = handedBytes l → openParts t l b = .ok x →
    (∀ j < t.n.val, ∃ r, m.getD j [] = x.2 j ++ r) → handed t.n.val l m = b
  | [], _, _, _, len, _, _ => (List.eq_nil_of_length_eq_zero len).symm
  | p :: l, b, _, m, len, h, hm => by
    obtain ⟨y, z, h1, h2, rfl⟩ := openParts_cons h
    obtain ⟨le, piece⟩ := openPart_pieces h1
    have one : ∀ j < t.n.val, (m.getD j []).take (partBytes p) = y.2 j ∧ ∃ r, (m.getD j []).drop (partBytes p) = z.2 j ++ r := fun j hj => by
      obtain ⟨r, e⟩ := hm j hj
      rw [e, List.append_assoc, ← openPart_length h1 j]
      exact ⟨List.take_left, r, List.drop_left⟩
    rw [handed_cons, min_eq_right le, handed_eq (b := b.drop ((p.degree.val + 1) * partBytes p)) _ h2,
      List.flatMap_congr fun j hj => ((one j (by have := List.mem_range.1 hj; omega)).1.trans (piece j (List.mem_range.1 hj))), chunks,
      List.take_take, min_self, List.take_append_drop]
    · intro j hj
      obtain ⟨r, e⟩ := (one j hj).2
      refine ⟨r, e ▸ ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases m[j]? <;> simp
    · rw [List.length_drop, len]; simp [handedBytes]

/-! ## MACs -/
theorem listMac_length (k : Keys) (ν : Bytes) (a c : ℕ) (x : Bytes) : (listMac k ν a c x).length = 32 := by
  simp [listMac, short, Refine.Mldsa.read]
theorem xorAll_length {l : List Bytes} (h : ∀ x ∈ l, x.length = 32) : (xorAll l).length = 32 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l y ih =>
    rw [xorAll, List.foldl_concat, ← xorAll, xorBytes, List.length_zipWith, ih fun x hx => h x (by simp [hx]), h y (by simp)]; rfl

theorem listPasses : ListPasses := by
  intro t K ν l b x own V A len h ho
  have sent : ∀ j < t.n.val, ((List.range t.n.val).map fun j => listSent (K j) ν (own j)).getD j [] =
      x.2 j ++ (others t.n.val j).flatMap fun v => listMac (K j) ν j v (x.2 j) := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range, listSent, ho j hj, (A j hj).1, (A j hj).2.1]
  have e := handed_eq len h fun j hj => ⟨_, sent j hj⟩
  rw [listRelayed, if_pos, e, h]
  · refine ⟨_, rfl, fun v hv => ?_⟩
    have sum : sumToward ((List.range t.n.val).map fun j => listSent (K j) ν (own j)) (ownBytes l) v =
        xorAll ((others t.n.val v).map fun j => listMac (K v) ν j v (x.2 j)) := by
      rw [sumToward, List.length_map, List.length_range]
      refine congrArg _ (List.map_congr_left fun j hj => ?_)
      obtain ⟨hj, ne⟩ := mem_others.1 hj
      rw [sent j hj, ← openParts_length h j, List.drop_left, part_flatMap (fun _ _ => listMac_length ..) hv ne.symm]
      simp only [listMac, (A j hj).1, (A j hj).2.1, (A v hv).1, (A v hv).2.1]
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel, (A j hj).2.2 v hv]
    rw [getElem!_pos _ _ (by simpa using hv), List.getElem_map, List.getElem_range, sum]
    refine ⟨List.take_left, ?_⟩
    rw [listTaken, if_neg, ← len, List.take_left, List.drop_left, (A v hv).1, (A v hv).2.1, h]
    · exact if_pos ⟨ho v hv, rfl⟩
    · rw [List.length_append, len, xorAll_length (by simp [listMac_length])]; simp
  · refine ⟨by simp, fun y hy => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    have hj := List.mem_range.1 hj
    rw [listSent, List.length_append, ho j hj, openParts_length h, (A j hj).1, (A j hj).2.1,
      flat_length (n := 32) fun _ _ => listMac_length .., others_length, if_pos hj]

end Refine.LargeEngine.Proof.Lists
