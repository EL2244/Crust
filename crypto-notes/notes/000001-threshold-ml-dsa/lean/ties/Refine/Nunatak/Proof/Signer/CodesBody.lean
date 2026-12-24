import Refine.Nunatak.Proof.Signer.CodesBase
import Refine.Nunatak.Proof.Signer.Reader
import Nunatak.Engine.Proof.Facts.Sizes
/-! # Bodies and transcripts as bytes -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st : St}

namespace Form
/-! ## One body -/

theorem first_ok (y : Bytes) (x : GF × GF × GF) (rest : Bytes) :
    (do pure (← element, ← element, ← element) : Reader (GF × GF × GF)) y = .ok (x, rest) ↔
      True ∧ y = fieldBytes x.1 ++ fieldBytes x.2.1 ++ fieldBytes x.2.2 ++ rest := by
  simp only [Form.bind_ok, element_ok, Form.pure_ok, true_and, List.append_assoc]
  exact ⟨by rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl, rfl⟩; rfl, by rintro rfl; exact ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl, rfl⟩⟩
theorem coin_ok (y : Bytes) (x : GF × GF) (rest : Bytes) :
    (do pure (← element, ← element) : Reader (GF × GF)) y = .ok (x, rest) ↔ True ∧ y = fieldBytes x.1 ++ fieldBytes x.2 ++ rest := by
  simp only [Form.bind_ok, element_ok, Form.pure_ok, true_and, List.append_assoc]
  exact ⟨by rintro ⟨_, _, rfl, _, _, rfl, rfl, rfl⟩; rfl, by rintro rfl; exact ⟨_, _, rfl, _, _, rfl, rfl, rfl⟩⟩
/-- The bytes of a body, part after part. -/
theorem bodyBytes_eq (p : Plan) (a : At) (x : Option (GF × GF × GF)) (hs) (c : Option (GF × GF)) (v t) (rest : Bytes) :
    bodyBytes gfEnc p a ⟨x, hs, c, v, t⟩ ++ rest = flag x.isSome ++
      ((x.elim [] fun x => fieldBytes x.1 ++ fieldBytes x.2.1 ++ fieldBytes x.2.2) ++ ([.ofNat 256 hs.length] ++
      ((hs.zipIdx.flatMap fun h => halfBytes p (a.halves + h.2) h.1) ++ (flag c.isSome ++
      ((c.elim [] fun x => fieldBytes x.1 ++ fieldBytes x.2) ++ (flag v.isSome ++ (v.elim [] (levelEnc (a.count a.levels)) ++
      (flag t.isSome ++ (t.elim [] b32Bytes ++ rest))))))))) := by
  repeat rw [← List.append_assoc]
  rfl
theorem count_byte {z : Bytes} (h : z.length = 1) : number z < 256 ∧ z = [.ofNat 256 (number z)] := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h
  have : number [a] = a.val := by simp [number]
  rw [this]; exact ⟨a.isLt, by simp⟩
theorem bodyReader_iff {p : Plan} {a : At} (f : p.fresh ≤ cap) (t : p.attempts.length ≤ cap) (c : a.count a.levels ≤ 128)
    {y b rest} : bodyReader p a y = .ok (b, rest) ↔ Normal p a b ∧ y = bodyBytes gfEnc p a b ++ rest := by
  refine ⟨fun h => ?_, fun ⟨⟨x, h, v⟩, w⟩ => ?_⟩
  · obtain ⟨x, _, e₁, h⟩ := Form.bind_ok.1 h
    obtain ⟨z, _, e₂, h⟩ := Form.bind_ok.1 h
    obtain ⟨hs, _, e₃, h⟩ := Form.bind_ok.1 h
    obtain ⟨o, _, e₄, h⟩ := Form.bind_ok.1 h
    obtain ⟨v, _, e₅, h⟩ := Form.bind_ok.1 h
    obtain ⟨u, _, e₆, h⟩ := Form.bind_ok.1 h
    obtain ⟨rfl, rfl⟩ := Form.pure_ok.1 h
    obtain ⟨-, rfl⟩ := (optional_iff end_ok).1 e₆
    obtain ⟨n₅, rfl⟩ := (optional_iff (level_ok c)).1 e₅
    obtain ⟨-, rfl⟩ := (optional_iff coin_ok).1 e₄
    obtain ⟨n, n₃, rfl⟩ := (mapM_ok fun i => half_ok f t (a.halves + i)).1 e₃
    obtain ⟨l, rfl⟩ := cut_ok.1 e₂
    obtain ⟨-, rfl⟩ := (optional_iff first_ok).1 e₁
    obtain ⟨x, w⟩ := count_byte l
    exact ⟨⟨n ▸ x, n₃, n₅⟩, Eq.trans (by rw [n, ← w]) (bodyBytes_eq p a _ hs o v u _).symm⟩
  · obtain ⟨first, hs, coin, level, fin⟩ := b
    have n : hs.length = number [Fin.ofNat 256 hs.length] := by simp [number, Nat.mod_eq_of_lt x]
    rw [w.trans (bodyBytes_eq p a first hs coin level fin rest)]
    exact Form.bind_ok.2 ⟨_, _, (optional_iff first_ok).2 ⟨fun _ _ => trivial, rfl⟩, Form.bind_ok.2 ⟨_, _, cut_ok.2 ⟨rfl, rfl⟩,
      Form.bind_ok.2 ⟨_, _, (mapM_ok fun i => half_ok f t (a.halves + i)).2 ⟨n, h, rfl⟩,
      Form.bind_ok.2 ⟨_, _, (optional_iff coin_ok).2 ⟨fun _ _ => trivial, rfl⟩, Form.bind_ok.2 ⟨_, _, (optional_iff (level_ok c)).2 ⟨v, rfl⟩,
      Form.bind_ok.2 ⟨_, _, (optional_iff end_ok).2 ⟨fun _ _ => trivial, rfl⟩, Form.pure_ok.2 ⟨rfl, rfl⟩⟩⟩⟩⟩⟩⟩
theorem bodyAt_normal {p : Plan} {a : At} (f : p.fresh ≤ cap) (t : p.attempts.length ≤ cap) (c : a.count a.levels ≤ 128)
    {y b} : bodyAt p a y = some b ↔ Normal p a b ∧ y = bodyBytes gfEnc p a b :=
  Exchange.bodyAt_iff.trans ((bodyReader_iff f t c).trans (by rw [List.append_nil]))
theorem halves_length (p : Plan) (o : ℕ) (hs : List (Opening .commit)) (k : ℕ) :
    ((hs.zipIdx k).flatMap fun h => halfBytes p (o + h.2) h.1).length =
      ((List.range' k hs.length).map fun i => 8 * halfWords p (o + i)).sum := by
  induction hs generalizing k with
  | nil => rfl
  | cons h hs ih => simp [List.zipIdx_cons, List.range'_succ, halfBytes_length, ← ih]
theorem bodyBytes_length (p : Plan) (a : At) (b : Body gfField) : (bodyBytes gfEnc p a b).length =
    5 + (if b.first.isSome then 96 else 0) + ((List.range' 0 b.halves.length).map fun i => 8 * halfWords p (a.halves + i)).sum +
      (if b.coin.isSome then 64 else 0) + (if b.level.isSome then 32 * a.count a.levels else 0) +
      (if b.fin.isSome then 32 else 0) := by
  obtain ⟨x, hs, c, v, t⟩ := b
  refine (congrArg List.length ((List.append_nil _).symm.trans (bodyBytes_eq p a x hs c v t []))).trans ?_
  simp only [List.length_append, halves_length]
  cases x <;> cases c <;> cases v <;> cases t <;> simp only [flag, Option.elim, List.length_append, fieldBytes_length,
    levelEnc_length, b32Bytes_length, List.length_singleton, List.length_nil, Option.isSome, if_true, Bool.false_eq_true,
    if_false] <;> omega
end Form
open Form
theorem codes : Codes := fun p a f t c => ⟨fun _ n => (bodyAt_normal f t c).2 ⟨n, rfl⟩,
  fun _ _ h => ((bodyAt_normal f t c).1 h).imp_right .symm, fun b b' h₁ h₂ h₃ h₄ h₅ => by
    rw [bodyBytes_length, bodyBytes_length, h₁, h₂, h₃, h₄, h₅]⟩
theorem Form.levelCount_le {p : Plan} (ok : p.Ok) (k : ℕ) (h : k < 5) : levelCount p k ≤ 60 :=
  (Facts.sizes_counts _ (by have := ok.1; have := ok.2.2.1; unfold signerSlots cap Facts.maxSlots at *; omega)).2.2.1 k h
theorem levelCount_all {p : Plan} (ok : p.Ok) (k : ℕ) : levelCount p k ≤ 128 := by
  by_cases h : k < 5
  · exact (levelCount_le ok k h).trans (by norm_num)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨a, b⟩ := Check.least_spec 0 (Check.before (signerSlots p) j)
  have : Check.before (signerSlots p) (j + 1) ≤ 1 := by
    rw [Check.before, if_neg (by omega), show 4 - j = 0 by omega]
    exact Facts.ceil_div_le _ _ 1 a (by simpa using b)
  have : Check.width (signerSlots p) (j + 1) ≤ 1 := by
    rw [Check.width, show 4 - (j + 1) = 0 by omega]; exact Facts.least_le_of _ _ 1 le_rfl (by simpa using this)
  rw [levelCount, Check.count, if_neg (by omega), if_neg (by omega)]; omega
/-- A normal body is read from the front of any bytes. -/
theorem read_front {p : Plan} {a : At} (f : p.fresh ≤ cap) (t : p.attempts.length ≤ cap) (c : a.count a.levels ≤ 128) {b}
    (n : Normal p a b) (rest : Bytes) : bodyReader p a (bodyBytes gfEnc p a b ++ rest) = .ok (b, rest) :=
  (bodyReader_iff f t c).2 ⟨n, rfl⟩
theorem Form.bodyBytes_short {p : Plan} {a : At} {b : Body gfField} (ok : p.Ok) (h : b.halves.length ≤ 31)
    (v : b.level.isSome → a.count a.levels ≤ 60) : (bodyBytes gfEnc p a b).length + 32 ≤ 2 ^ 19 := by
  have w (o : ℕ) : 8 * halfWords p o ≤ 12288 := by
    have : p.items (sideAt p o) ≤ 64 := by cases sideAt p o; exacts [ok.1, ok.2.2.1]
    have := Nat.mul_le_mul this (side_words (sideAt p o)).2.2
    unfold halfWords; omega
  have s := List.sum_le_card_nsmul ((List.range' 0 b.halves.length).map fun i => 8 * halfWords p (a.halves + i)) 12288
    fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact w _
  simp only [List.length_map, List.length_range', smul_eq_mul] at s
  rw [bodyBytes_length]
  by_cases u : b.level.isSome = true
  · have := v u; split_ifs <;> omega
  · rw [if_neg u]; split_ifs <;> omega
theorem Form.total_le : I.total ≤ 31 := by unfold Inputs.total Inputs.nonceOpenings; split <;> omega

/-- A body that passes the checks has the bytes that were read, at most 2^19 - 32 of them. -/
theorem readBody_bytes {y b} (ok : I.rq.plan.Ok) (h : (readBody S I P st).run' y = .ok b) :
    Normal I.rq.plan (atTheirs I st) b ∧ bodyBytes gfEnc I.rq.plan (atTheirs I st) b = y ∧ y.length + 32 ≤ 2 ^ 19 := by
  obtain ⟨r, c⟩ := readBody_iff.1 h
  obtain ⟨n, rfl⟩ := (bodyAt_normal ok.1 ok.2.2.1 (levelCount_all ok _)).1 r
  refine ⟨n, rfl, bodyBytes_short ok ?_ fun u => ?_⟩
  · by_contra u
    have := c.halves 31 (not_le.1 u)
    have := total_le (I := I); omega
  · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 u
    exact levelCount_le ok _ (c.level v e).1.1

end Refine.Nunatak.Engine.Exchange
