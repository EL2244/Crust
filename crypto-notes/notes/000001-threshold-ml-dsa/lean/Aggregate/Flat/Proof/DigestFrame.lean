import Aggregate.Flat.Proof.Bool
import Aggregate.Flat.Proof.Digest.Field
import Aggregate.Flat.Proof.Digest.Form
import Aggregate.Flat.Proof.DigestLink
import Aggregate.Flat.Proof.Frame
import Aggregate.Flat.Proof.Slot
import Aggregate.Flat.Statement.Digest
open Aggregate.Flat.Link

/-! # Flat Moraine with a digest in the game -/

set_option exponentiation.threshold 300

noncomputable section
namespace Aggregate.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Reader Digest.Family
open Aggregate.Iop.Fields (K E2)
open Common (Bytes)

theorem digest_numbers₀ : (withDigest 0).Numbers 378 2045 := by decide +kernel
/-- Two suites that differ only in the front and in the relation. -/
def Suite.Twin (Z Z' : Suite) : Prop := Z.systems = Z'.systems ∧ Z.steps = Z'.steps ∧ Z.grinds = Z'.grinds ∧ Z.slots = Z'.slots
theorem twin_mk (a b c d e f e' f') : Suite.Twin ⟨a, b, c, d, e, f⟩ ⟨a, b, c, d, e', f'⟩ := ⟨rfl, rfl, rfl, rfl⟩
theorem digest_twin (T T' : Table) : (withDigest T).Twin (withDigest T') := twin_mk ..
theorem Suite.Twin.numbers {Z Z' : Suite} (h : Z.Twin Z') {R c} (n : Z'.Numbers R c) : Z.Numbers R c := by
  rwa [Suite.Numbers, h.1, h.2.1, h.2.2.1]
theorem digest_numbers (T : Table) : (withDigest T).Numbers 378 2045 := (digest_twin T 0).numbers digest_numbers₀

/-- What the first rounds owe at this level. -/
def RingOwes : Prop := ∀ S : Digested, S.Ok → Follows (S.ringTwo six four 8 8 (some 6))
    (tested [.draw (Decode.pi S.n (Decode.pi 6 Decode.word)), .draw ((Decode.pi 8 (Decode.pi 6 Decode.word)).pair quad)] ++
      S.roundSteps six four (some 6)) ∧
  ∀ z, (∃ j < S.s, ¬ S.Ring j (z j)) ∨ ¬ S.Opens z →
    Doomed κ (fun o => (∀ y t, o.V y t < 2 ^ 64) → S.Summed six four o z) (S.ringTwo six four 8 8 (some 6))

theorem digestFront_sound (hR : RingOwes) : DigestFrontSound := by
  intro S T hS hn
  have hP := digest_pub hS
  by_cases h : (∃ j < S.s, ¬ S.Ring j (slotOf S.n T j)) ∨ ¬ S.Opens (slotOf S.n T)
  · exact Doomed.bind (fun o ho => Doomed.bind (fun l hl => booleanSound S.toPub l T hP fun a => hl a.1)
      (digestLink_sound S o _ hS (by_contra fun a => ho fun b => (a b).elim) fun a => ho fun _ => a))
      ((hR S hS).2 _ h)
  · exact Doomed.bind (fun o _ => Doomed.bind (fun l _ => booleanSound S.toPub l T hP fun a => hn ⟨fun j hj =>
      ⟨(a.2 j hj).1, (a.2 j hj).2, by_contra fun b => h (.inl ⟨j, hj, b⟩)⟩, by_contra fun b => h (.inr b)⟩)
      (doomed_of_false _ _)) (doomed_of_false _ _)

theorem digest_follows (hR : RingOwes) {S : Digested} (h : S.Ok) : Follows S.front S.steps := by
  rw [Digested.steps, List.append_assoc, List.append_assoc]
  exact follows_bind (fun o => follows_bind (fun l => follows_bind (follows_switch S.toPub) (follows_boolean S.toPub l))
    (follows_digestLink h o)) (hR S h).1

theorem digest_sound (hR : RingOwes) (T : Table) : (withDigest T).Sound := fun y _ l m => by
  refine ⟨?_, fun W (hw : ¬ (digestOf T y.1 y.2 l m).Holds W) => ?_⟩
  · show Follows (check (digestOf T y.1 y.2 l m).Ok (digestOf T y.1 y.2 l m).front) (digestOf T y.1 y.2 l m).steps
    by_cases h : (digestOf T y.1 y.2 l m).Ok
    · rw [check, if_pos h]; exact digest_follows hR h
    · rw [check, if_neg h]; trivial
  · rw [show (kind y.2).mu = (digestOf T y.1 y.2 l m).n + 13 from rfl]
    exact doomed_check.2 fun ok => digestFront_sound hR (digestOf T y.1 y.2 l m) W ok hw

variable {T : Table} {x : Shown}
theorem digest_ok (hx : x.Sized) {y} (hy : (withDigest T).systems.lookup x.byte.val = some y) :
    (x.data T y).Ok ∧ y.1 ∈ [6, 8, 10] ∧ decide (x.byte.val < 208) = x.rounded := by
  have h1 := (count_le hx).trans hx.1
  have : ∀ z ∈ (withDigest 0).systems, ((z.2.1, z.2.2.1) ∈ [(6, 5), (8, 6), (10, 7)] ∧ z.2.1 ∈ [6, 8, 10]) ∧
    ∀ r ∈ [0, 16], ∀ n ∈ [6, 8, 10], ∀ c ∈ [0, 1], z.1 = (192 + r + n + c) % 256 → z.2.1 = n ∧ (z.1 < 208 ↔ r = 0) := by
    decide
  obtain ⟨a, e⟩ := this _ (mem_of_lookup (l := (withDigest 0).systems) hy)
  replace e := e (if x.rounded then 0 else 16) (by split_ifs <;> simp)
    (if x.slots ≤ 64 then 6 else if x.slots ≤ 256 then 8 else 10)
    (by split_ifs <;> simp) x.small.toNat (by cases x.small <;> simp) rfl
  refine ⟨⟨a.1, card_pos.2 hx.2.1, ?_⟩, a.2, ?_⟩
  swap
  · have h2 : x.byte.val < 208 ↔ (if x.rounded then 0 else 16) = 0 := e.2
    generalize x.byte.val = v at h2
    cases hr : x.rounded <;> rw [hr] at h2 <;> simpa using h2
  show x.slots ≤ 2 ^ y.1
  have : x.slots ≤ 1024 := by
    unfold Shown.slots Shown.rounded
    split_ifs with h <;> simp at h <;> omega
  rw [show y.1 = _ from e.1]
  split_ifs <;> omega

theorem digestOf_known (hx : x.Sized) (hc : x.ct.length = digestWords x.rounded) {b : ℕ} (hb : decide (b < 208) = x.rounded)
    (y id) (tail : List Word) :
    let m := cut (List.ofFn (cv id) ++ (x.rest ++ x.ct) ++ tail)
    digestOf T b y x.words m = x.data T y ∧ countOf m = #x.signers := by
  intro m
  have h1 := hx.1
  have h2 := count_le hx
  have hm : m = cut (List.ofFn (cv id) ++ x.rest ++ (x.ct ++ tail)) := by simp only [m, List.append_assoc]
  obtain ⟨a, c, k, d⟩ := read_known hx id (x.ct ++ tail)
  rw [← hm] at a c k d
  refine ⟨?_, c⟩
  have w : digestWords x.rounded ≤ 5248 := by unfold digestWords; split_ifs <;> omega
  have ct : (m.1.drop (10 + (x.keys.length + 63) / 64 + 8 * #x.signers)).take (digestWords x.rounded) = x.ct := by
    have len : (List.ofFn (cv id) ++ x.rest).length = 10 + (x.keys.length + 63) / 64 + 8 * #x.signers := by
      rw [List.length_append, List.length_ofFn, rest_length]; omega
    rw [hm, cut, List.drop_take, ← len, List.drop_left, List.take_take, min_eq_left (by rw [len]; unfold Nw; omega), ← hc,
      List.take_left]
  rw [digestOf, a, c, d, hb, ct, Shown.data, digestedOf, digestedOf, Digested.mk.injEq]
  exact ⟨rfl, rfl, funext fun h => funext fun j => funext fun t => ite_congr rfl (fun hj => by rw [k j hj]) fun _ => rfl, rfl⟩

/-- The slots of a witness give digits that open the digest and unpack to valid signatures. -/
theorem holds_of (hM : DigestMeaning) (hx : x.Sized) {y W} (hw : (x.data T y).Holds W) :
    x.Holds T fun i => digitsOf (Decode.blk (slotOf y.1 W (x.rank i))) := by
  refine ⟨?_, fun i hi => by simpa only [unpack, hM.1] using valid_of Proof.meaning hx hw.1 hi⟩
  obtain ⟨h1, h2⟩ := hM.2 (x.data T y) _ (fun j => T (addr (x.key (x.index j)))) x.value
    (fun h j hj t => (if_pos hj).trans (congrArg _ (Fin.ofNat_val_eq_self t)))
    (fun h v => by fin_cases h <;> rfl) hw.2
  have e : ∑ j ∈ range #x.signers, T (addr (x.key (x.index j))) * red flatRing (digitsOf (Decode.blk (slotOf y.1 W j))) =
      ∑ i ∈ x.signers, T (addr (x.key i)) * red flatRing (digitsOf (Decode.blk (slotOf y.1 W (x.rank i)))) :=
    (sum_nbij x.rank (fun i hi => mem_range.2 (index_rank hi).1)
      (fun i hi i' hi' e => by rw [← (index_rank hi).2, e, (index_rank hi').2])
      (fun j hj => ⟨x.index j, (index_nth (mem_range.1 hj)).2, rank_index (mem_range.1 hj)⟩)
      fun i hi => by rw [(index_rank hi).2]).symm
  refine ⟨fun i hi => h1 _ (mem_range.2 (index_rank hi).1), fun t g u a ha => ?_⟩
  obtain ⟨τ, b1, b2⟩ := h2 t g u a ha
  exact ⟨τ, b1, b2.trans (congrFun (congrFun (congrFun e t) g) u)⟩

theorem data_under {T' : Table} (h : Under T (T', x)) (y) : x.data T' y = x.data T y := by
  rw [Shown.data, Shown.data, digestedOf, digestedOf, Digested.mk.injEq]
  exact ⟨rfl, rfl, funext fun _ => funext fun j => funext fun _ => ite_congr rfl
    (fun hj => by rw [show T' _ = T _ from h _ (index_nth hj).2]) fun _ => rfl, rfl⟩

theorem suite_congr {Z Z' : Suite} (h1 : Z.systems = Z'.systems) (h2 : Z.steps = Z'.steps) (h3 : Z.grinds = Z'.grinds)
    (h4 : Z.slots = Z'.slots) : Z.game.flat = Z'.game.flat ∧ Z.run = Z'.run := by
  obtain ⟨a, b, c, d, e, f⟩ := Z
  obtain ⟨_, _, _, _, e', f'⟩ := Z'
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  refine ⟨flat_congr rfl rfl rfl rfl fun c => ?_, rfl⟩
  dsimp only [Suite.game]
  cases a.lookup c.val <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem flat_digest (T T' : Table) : (withDigest T).game.flat = (withDigest T').game.flat ∧
    (withDigest T).run = (withDigest T').run :=
  have h := digest_twin T T'
  suite_congr h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The check, where only the statements on the table need a witness. -/
abbrev coreAt (T : Table) : Outer.Check Srt (Table × Shown) :=
  { digestCore with rel := fun y w => Under T y → digestCore.rel y w }

theorem digest_fails (hR : RingOwes) (hM : DigestMeaning) (T : Table) : (coreAt T).plain.Fails 2046 fun R D =>
    (withDigest T).game.Err R D ∨ (withDigest T).game.system.sys.ST D := by
  refine ⟨fun y π => ⟨by simp, fun id => Aggregate.calls_bind (b := 0) (f := fun a => .ret (a ≠ none))
    (Outer.calls_prog (P := fun _ => True) (k := 2045) (by
      unfold Shown.verify; split_ifs; exacts [run_costs (digest_numbers _) _ _ _ _ _, trivial])) fun _ => trivial⟩,
    fun y π R D ⟨id, hid, hacc⟩ _ hno => .inl (by_contra fun hE => hno ?_)⟩
  obtain ⟨T', x⟩ := y
  intro hT
  have dT : ∀ y, x.data T' y = x.data T y := data_under hT
  have vT : x.verify T' π = x.verify T π := funext fun id => by simp only [Shown.verify, dT, (flat_digest T' T).2]
  replace hacc : Outer.Ends R ((· ≠ none) <$> Outer.prog (x.verify T' π id)) True := hacc
  rw [vT] at hacc
  obtain ⟨a, ha, hb⟩ := Outer.ends_bind (p := Outer.prog (x.verify T π id)) (f := fun a => .ret (a ≠ none)) hacc
  obtain ⟨t, rfl⟩ := Option.ne_none_iff_exists'.1 (of_eq_true hb)
  replace ha := Outer.ends_prog ha
  obtain ⟨hx, hi, hc⟩ : x.Sized ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧ x.ct.length = digestWords x.rounded :=
    by_contra fun hx => by rw [Shown.verify, if_neg hx] at ha; cases ha
  have h1 := hx.1
  have h2 := count_le hx
  have w : digestWords x.rounded ≤ 5248 := by unfold digestWords; split_ifs <;> omega
  obtain ⟨y, W, -, hw, e⟩ := found_holds (digest_numbers T) (digest_sound hR T) (Z' := withDigest T') (digest_twin T' T).1 (flat_digest T' T).1
    (show ∀ x ∈ (withDigest T).systems, ∃ x' ∈ systems, x'.2.1 = x.2.1 ∧ x'.2.2.2 = x.2.2.2 from fun x h => by
      rcases List.mem_append.1 h with h | h <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      exacts [⟨a, ha, rfl, rfl⟩, ⟨a, List.mem_of_mem_drop ha, rfl, rfl⟩]) hid (chk := x.verify T π) (b := x.byte)
    (fr := fun y => (x.data T y).front) (s := x.slots) (rest := x.rest ++ x.ct) (π := π)
    (by rw [Shown.verify, if_pos ⟨hx, hi, hc⟩, Shown.known, known_eq, List.append_assoc]) ha
    (by rw [List.length_append, rest_length]; unfold Nw; omega) (H := fun y => (x.data T y).Holds)
    (fun y hy => ⟨cols_le (digest_ok hx hy).2.1 (digest_ok hx hy).1.2.2, fun tail => by
      obtain ⟨ok, -, r⟩ := digest_ok hx hy
      obtain ⟨d, c⟩ := digestOf_known (T := T) hx hc r y id tail
      exact ⟨⟨by simp only [withDigest, d, check, if_pos ok], by simp only [withDigest, c, Shown.slots, ← r]; simp⟩,
        by simp only [withDigest, d, (digestOf_known (T := T') hx hc r y id tail).1, dT, and_self]⟩⟩) hE
  show x.Holds T' fun i => digitsOf (Decode.blk ((withDigest T').found R D x.words (x.verify T' π) (x.rank i)))
  rw [vT, e]
  exact holds_under hT (holds_of hM hx hw)

theorem digest_extracts (hR : RingOwes) (hM : DigestMeaning) : DigestExtracts := fun T => by
  have h : ((coreAt T).named (·.2.hashes) cv).Bounds (nums 378) 2048 := Outer.Proof.compileNamed Srt _ (withDigest T).game _ _
    (coreAt T) _ cv 2046
    (rules (digest_numbers T) (digest_sound hR T)) (nums_ok 378) (digest_fails hR hM T)
  refine ⟨fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [error, nums]; ring)), ?_⟩
  intro i g a e ha he
  obtain rfl : i = inferInstanceAs (Fintype (Option (Fin 8 → Word) × Cell (Outer.Named Srt (Fin 8 → Word)))) := Subsingleton.elim _ _
  intro W _ K P ψ q d n hP hψ
  refine (@h.2 g a e ha he W _ K P ψ q d n hP hψ).trans (le_of_eq ?_)
  simp [digestQuantumError, nums, div_eq_mul_inv]

theorem digest_bound (h : DigestExtracts) : DigestBound := fun _ =>
  ⟨digestBounds (fun _ _ h => h) fun T => (h T).1, digestOnDemand (read := id) (fun _ _ h => h) fun T => (h T).1,
    fun a e ha he => digestQuantumBounds (fun _ _ h => h) fun T => (h T).2 a e ha he⟩

end Aggregate.Flat
