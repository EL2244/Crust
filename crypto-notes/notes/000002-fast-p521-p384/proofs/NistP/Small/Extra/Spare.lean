import NistP.Small.Extra.GroupText
import NistP.Small.Check.ExtraSpare
import NistP.Spec.ExecJac
/-! # One group of claims, with the spare claims of fastp_extend and the tables of fastp_init (statement) -/
namespace NistP.Small.Extra
open NistP.Edge Expect.Batch SmallBase
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- The inputs are strings of the right lengths, the keys are those of the case, G's tables are right, and the spare claims are those of the dump.
With spareOk the driver then lays into the extra the words that the dump has there; this is read off `grouping` and not proved. -/
structure Claims (C : Curve) (D : Dump) (ι : ℕ → List ℕ) (c : Case) (z : ℕ → Bytes) : Prop where
  keys : (∀ i < c.count, 0 < c.keyOf i) ∧ ∀ j < c.keys, j ≠ 0 → j ∈ c.key
  claims : ∀ i < c.count, ∀ q < 6, ∃ b : Bytes, ι (c.source i q) = values b ∧ b.length = C.bytes
  random : ∀ i < c.count, ι (3000 + i) = values (z i) ∧ (z i).length = 16
  apart : ∀ i < c.count, ∀ j < c.keyOf i, j ≠ 0 → ¬ ∀ q < 2, bigEndian (ι (c.source (c.key.idxOf j) q)) = bigEndian (ι (c.source i q))
  tables : HasPublic C D.consts ι 300 C.G
  spare : ∀ k < 48, ι (4000 + k) = values (spareBytes D k)

/-- fastp_group returns an outcome that is true of the claims. -/
def BatchChecked (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (c : Case) : Prop :=
  ∀ ι z, Claims C D ι c z → Answers C D R X P (group D c) (claimsGiven D c) ι fun out => ∃ o, out = [[o]] ∧ Batch.Outcome C D.consts c (fun h => bigEndian (ι h)) z o

/-- All words are there, zeros lie behind the numbers, every h is 0, R of claim 0 is G, and R is [s]G in the others. -/
def spareOk (C : Curve) (D : Dump) : Bool :=
  let x (k : ℕ) := beNat (spareBytes D k)
  (spareWords D).length == 400 && D.form.size == C.bytes && (C.bits == 384 && C.bytes == 48 || C.bits == 521 && C.bytes == 66) &&
    (List.range 8).all (fun v => (List.range' (400 * v + 6 * C.bytes) (400 - 6 * C.bytes)).all (spareByte (spareWords D) · == 0)) &&
    (x 2 == C.gx && x 3 == C.gy && C.gx < C.p && C.gy < C.p && x 5 == 0) && (List.range' 1 7).all fun v =>
      x (6 * v + 4) < C.n && x (6 * v + 5) == 0 && x (6 * v + 2) < C.p && x (6 * v + 3) < C.p && isMul C.p (C.p - 3) (x (6 * v + 4)) C.gx C.gy (x (6 * v + 2)) (x (6 * v + 3))

omit rt in
theorem start_holds {ι w} {q : C.F × C.F} {h} (hh : h < 2) (e : ι (300 + (2 * (D.comb 0).shape.count + h)) = [(if h = 0 then q.1 else q.2).val])
    (G : ∀ g ∈ Seam.publicGiven D (fun _ => 72) 1, g.Holds (Seam.flat X D.form.limbs) ι w) :
    X.rep 0 (words w (List.range' (72 + (D.comb 0).at'.getD (D.comb 0).shape.count 0 + h * D.form.limbs) D.form.limbs)) ((if h = 0 then q.1 else q.2).val : ℕ) := by
  have := G _ (List.mem_flatMap.2 ⟨0, .head _, List.mem_map_of_mem (a := 2 * (D.comb 0).shape.count + h) (List.mem_range.2 (by omega))⟩)
  simp only [show (2 * (D.comb 0).shape.count + h) / 2 = (D.comb 0).shape.count by omega, show (2 * (D.comb 0).shape.count + h) % 2 = h by omega, Seam.read, if_true, Given.Holds, Format.has,
    Seam.flat, show Nat.log2 1 = 0 from rfl, Nat.mul_zero, Nat.add_zero, e, show 1000 + 1 ≠ 0 by decide, if_false, Nat.le_add_right] at this
  have := this.2 0 one_pos
  rw [Nat.mul_zero, ← List.range_eq_range', show ∀ l n, words l (List.range n) = (List.range n).map (l.getD · 0) from fun _ _ => rfl, Cert.Inv.range_map_getD (by simp [words, Seam.halfAt])] at this
  simpa [Seam.halfAt, List.map_add_range'] using this

theorem Claims.given {ι c z} (I : Claims C D ι c z) (ok : spareOk C D = true) : ∃ ι', Batch.Given C ι' c (fun h => bigEndian (ι h)) z ∧
    ∀ w, (∀ g ∈ claimsGiven D c, g.Holds (Seam.flat X D.form.limbs) ι w) → ∀ g ∈ groupGiven D c, g.Holds (Seam.flat X D.form.limbs) ι' w := by
  simp only [spareOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1] at ok
  obtain ⟨⟨⟨⟨⟨-, sz⟩, cv⟩, -⟩, ⟨⟨⟨gx, gy⟩, lx⟩, ly⟩, bl⟩, sp⟩ := ok
  obtain ⟨t, ⟨-, len, st⟩, d⟩ := I.tables
  obtain ⟨q, eq⟩ := List.length_eq_one_iff.1 len
  have d := d _ (Nat.lt_succ_self _)
  simp only [eq, List.map] at d st
  let ι' (h : ℕ) := if h = 30 then [q.1.val] else if h = 31 then [q.2.val] else ι h
  have same {h} (l : 32 ≤ h) : ι' h = ι h := by simp only [ι']; rw [if_neg (by omega), if_neg (by omega)]
  have src (i q) : 32 ≤ c.source i q := by unfold Case.source; split <;> omega
  have x (k) (l : k < 48) {h} (e : h = 4000 + k) : bigEndian (ι h) = beNat (spareBytes D k) := by rw [e, I.spare k l, bigEndian_values]
  refine ⟨ι', ⟨cv, I.keys, fun i hi q hq => ?_, fun i hi => by rw [same (by omega)]; exact I.random i hi, I.apart, fun v hv q hq _ => ?_, ?_, ⟨_, (same (by decide)).trans (I.spare 5 (by decide)), by rcases cv with h | h <;> simp [spareBytes, sz, h.2], by
    rw [← List.take_append_drop 16 (spareBytes D 5), beNat_append] at bl; simpa using (Nat.add_eq_zero_iff.1 bl).1⟩, fun v hv v0 => ?_,
    q, ⟨rfl, rfl⟩, st 0 one_pos⟩, fun w G g hg => ?_⟩
  · obtain ⟨b, e, l⟩ := I.claims i hi q hq
    exact ⟨b, (same (src ..)).trans e, l, by rw [e, bigEndian_values]⟩
  · exact ⟨_, (same (by omega)).trans (Nat.add_assoc .. ▸ I.spare _ (by omega)), by simp [spareBytes, sz], (x _ (by omega) (Nat.add_assoc ..)).symm⟩
  · simp only [Batch.At, x 2 (by decide) rfl, x 3 (by decide) (show 4002 + 1 = _ from rfl), gx, gy]; exact ⟨lx, ly, C.G_isAff⟩
  · obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := sp v (by omega)
    simp only [Batch.At, x (6 * v + 4) (by omega) (h := 4004 + 6 * v) (by omega), x (6 * v + 5) (by omega) (h := 4005 + 6 * v) (by omega), x (6 * v + 2) (by omega) (h := 4002 + 6 * v) (by omega),
      x (6 * v + 3) (by omega) (h := 4002 + 6 * v + 1) (by omega), Nat.cast_smul_eq_nsmul]
    exact ⟨a, b, c, d, isMul_sound (ZMod.natCast_self _) (by rw [Nat.cast_sub (by have := C.three_lt_n; have := C.n_lt_p; omega)]; simp) C.G_isAff e⟩
  by_cases k : g.input = 30 ∨ g.input = 31
  · have p := fun g hg => G g (List.mem_append_right _ hg)
    simp only [groupGiven, Dump.bytesGiven, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | rfl | rfl
    iterate 3 (simp only [Given.input] at k; omega)
    · simpa [Given.Holds, Seam.flat, ι'] using start_holds (h := 0) (q := q) (by decide) (by rw [if_pos rfl, ← d.1]; congr 1; show _ = 100 + 2 * (D.comb 0).shape.count + 200; omega) p
    · simpa [Given.Holds, Seam.flat, ι'] using start_holds (h := 1) (q := q) (by decide) (by rw [if_neg one_ne_zero, ← d.2]; congr 1; show _ = 101 + 2 * (D.comb 0).shape.count + 200; omega) p
  · have := G g (List.mem_append_left _ (List.mem_filter.2 ⟨hg, by simpa [not_or] using k⟩))
    have e : ι' g.input = ι g.input := by simp only [ι']; rw [if_neg fun e => k (.inl e), if_neg fun e => k (.inr e)]
    cases g <;> simp only [Given.input] at e <;> simpa only [Given.Holds, e] using this

/-- STATUS: the premises on spare claims and on the start follow from the check on the dump and from G's tables. -/
theorem Grouped.checked {R : C.S} {P c} (h : Grouped C D R X P c) (ok : spareOk C D = true) : BatchChecked C D R X P c := fun _ z I Y f J control O m args w ld ins pw G =>
  let ⟨ι', a, b⟩ := I.given (X := X) ok; h ι' _ z a Y f J control O m args w ld ins pw (b w G)

end NistP.Small.Extra
