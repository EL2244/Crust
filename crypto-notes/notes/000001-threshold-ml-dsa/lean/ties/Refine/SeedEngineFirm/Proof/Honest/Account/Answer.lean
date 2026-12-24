import Refine.SeedEngineFirm.Proof.Honest.Account.Fits
import Refine.SeedEngineFirm.Proof.Honest.Fit.Keeps
/-! # Answers on one tail fit -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
open Refine.SeedEngine.Proof Refine.SeedEngineFirm.Proof.Account
variable {t : keys.Terms} {A : ℕ} {s : Shape} {y : Book}

theorem Shaped.sub (h : Shaped s y) : s.rings.Sublist (List.range 6) := let ⟨_, e⟩ := h.2.2; e ▸ List.filter_sublist
theorem Shaped.lt (h : Shaped s y) {i} (hi : i ∈ s.rings) : i < 6 := List.mem_range.1 (h.sub.subset hi)
theorem Shaped.mark (h : Shaped s y) {tail : Bytes} (e : (tail.drop 1).take 2 = (s.head 0).drop 1) : ringsIn tail = s.rings.map (accountRings[·]!) := by
  have : ∀ l ∈ (List.range 6).sublists, (List.range 6).filter ((l.map (2 ^ ·)).sum % 256).testBit = l := by decide +kernel
  have c := congrArg (·.getD 1 0) e
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop] at c
  rw [ringsIn, markedBy, List.getD_eq_getElem?_getD, show tail[2]?.getD 0 = _ from c]
  conv_rhs => rw [← this _ (List.mem_sublists.2 h.sub)]
  simp [Shape.head, le]
theorem pair_at {α β : Type} [Inhabited β] {S : α → β → Prop} {f g : ℕ → α} : ∀ {l : List ℕ} {v}, List.Forall₂ S (l.flatMap fun i => [f i, g i]) v →
    ∀ i ∈ l, S (f i) v[2 * l.idxOf i]! ∧ S (g i) v[2 * l.idxOf i + 1]!
  | a :: l, _, .cons h (.cons h' e), i, hi => by
    by_cases c : a = i
    · simpa [c] using c ▸ And.intro h h'
    · simpa [List.idxOf_cons_ne _ c, Nat.mul_succ] using pair_at e i ((List.mem_cons.1 hi).resolve_left (Ne.symm c))
theorem account_in {i} (hi : i < 6) : accountRings[i]! ∈ inputRings ∧ Served accountRings[i]! := by
  interval_cases i <;> simp [inputRings, accountRings, Served]
theorem Shaped.listed (h : Shaped s y) {b v} (e : vectorsIn (listing s) b = some v) {i} (hi : i ∈ s.rings) :
    v[2 * s.rings.idxOf i + 1]!.Has accountRings[i]! 1 :=
  (pair_at (hasAll_of (List.forall_mem_flatMap.2 fun i hi => by simpa using (account_in (h.lt hi)).1) e) i hi).2.2
theorem veil_ask (l : List ℕ) {i} (hi : i ∈ l) : ((l.map (accountRings[·]!)).map (·, 1))[l.idxOf i]! = (accountRings[i]!, 1) := by
  simp [List.idxOf_lt_length_of_mem hi]
theorem Shaped.veil (h : Shaped s y) (aes k j sm) {i} (hi : i ∈ s.rings) :
    (veilOf aes k j sm (s.rings.map (accountRings[·]!)) (s.rings.idxOf i)).Has (widened accountRings[i]!) 1 :=
  (fresh_has _ _ _ _ _ (veil_ask _ hi) (account_in (h.lt hi)).2).resolve_left (by simp)
theorem Shaped.each (h : Shaped s y) {v : ℕ → Vec} (e : ∀ i ∈ s.rings, (v i).Has accountRings[i]! 1) :
    let a := s.rings.flatMap fun i => encode 2 accountRings[i]! (v i); let rings := s.rings.map (accountRings[·]!)
    a.length = eachBytes rings ∧ eachOf rings a = some (s.rings.map v) := by
  have := HasAll.back (l := (s.rings.map (accountRings[·]!)).map (·, 1)) (v := s.rings.map v) (by
    simp only [HasAll, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun i hi => ⟨(account_in (h.lt hi)).1, e i hi⟩) []
  simpa [codes, List.zipWith_map, List.flatMap_def, eachOf_eq, eachBytes, Function.comp_def] using this
theorem Shaped.at (h : Shaped s y) {Q : Ring → (ℕ → Vec) → Prop} {v : ℕ → ℕ → Vec} (e : ∀ i ∈ s.rings, Q accountRings[i]! (v · i)) :
    ∀ n < (s.rings.map (accountRings[·]!)).length, Q (s.rings.map (accountRings[·]!))[n]! fun l => (s.rings.map (v l))[n]! := fun n hn => by
  have : n < s.rings.length := by simpa using hn
  simpa [this] using e _ (List.getElem_mem this)

/-- The value of a holder in ring number i: its term of Δ, the listed public term and its point of a veil. -/
def reply (κ : Luck) (s : Shape) (aes : Cipher) (k : keys.Keys) (j : ℕ) (st : Bytes) (y : Book) (listed : List Vec) (veil : ℕ → Vec) (i : ℕ) : Vec :=
  ((vecAt (terms κ s aes k j st y fun i => listed[2 * s.rings.idxOf i]!) i).add listed[2 * s.rings.idxOf i + 1]!).add (veil (s.rings.idxOf i))
theorem Shaped.entered (h : Shaped s y) (o : y.Ok) (aes k j st e) : Same y (y.enter (maskOf aes k j st s.asks 0).ss e) :=
  same_enter o ((short_length ..).trans h.inputs.1) e
theorem answer_ok {aes b k kid case tail} {p : Page} {a} (o : p.book.Ok) (c : p.book.Closed) : (answered aes b k kid case tail p).run = some (.ok a) ↔
    ∃ s, shapeOf p.book = some s ∧ p.owner = ownerOf (some k) ∧ tail.length = s.tail + 4627 ∧ (tail.drop 1).take 2 = (s.head 0).drop 1 ∧
    ∃ sm, signedBy b kid case tail = .ok (p.j, sm) ∧ p.j ≠ k.me.val ∧ (tail.drop 3).take 64 = rowsName p ∧
    ∃ listed, vectorsIn (listing s) (tail.drop (67 + 64 * (s.levels + 3))) = some listed ∧
    ∃ κ : Luck, κ.Of s (dims p.book) (digestAt tail 1) (fun l => digestAt tail (2 + l)) (digestAt tail (s.levels + 2)) ∧
      a = s.rings.flatMap fun i => encode 2 accountRings[i]! (reply κ s aes k p.j (digestAt tail 0) p.book listed
        (veilOf aes k p.j sm (s.rings.map (accountRings[·]!))) i) := by
  rw [answered_ok]
  refine exists_congr fun s => and_congr_right fun hs => ?_
  have e := (shaped hs).entered o aes k p.j (digestAt tail 0) (sixOf fun i => maskOf aes k p.j (digestAt tail 0) s.asks (1 + i))
  simp only [core_ok ((shaped hs).same e) (e.ok o) (e.closed c), same_dims e]
  rfl
theorem replies_fit (h : Valid t) {setup seed k} (O : OneSetup t setup seed A k) {p} (H : Hands t A p) {a} (ha : a ∈ members A) (hs : Shaped s (p a).book)
    (κ aes j st sm) {b listed} (e : vectorsIn (listing s) b = some listed) {veil : ℕ → ℕ → Vec} (hv : ∀ l ∈ members A, ∀ i ∈ s.rings, let n := s.rings.idxOf i
      veil l n = veilOf aes (k l) j sm (s.rings.map (accountRings[·]!)) n ∨ l = j ∧ veil l n = .zero (widened accountRings[i]!) 1) {i} (hi : i ∈ s.rings) :
    Lie t accountRings[i]! 1 A fun l => reply κ s aes (k l) j st (p l).book listed (veil l) i := by
  refine sums_lie h (terms_fit h O H ha hs κ aes j st _) (hs.lt hi) (hs.listed e hi) ?_ fun l hl => ?_
  · have := Fit.fresh_fit aes h O "seed-engine/firm-veil" (digest "seed-engine/firm-veil-name" (le 1 j ++ sm)) (·.testBit j) _ _
      (by rw [veil_ask _ hi]; exact (account_in (hs.lt hi)).2) A (veil · (s.rings.idxOf i)) fun l hl =>
        (hv l hl i hi).elim (fun c => .inl ⟨hl, c⟩) fun c => .inr ⟨fun _ b => c.1 ▸ b, by rw [veil_ask _ hi, c.2]⟩
    rwa [veil_ask _ hi] at this
  · obtain c | c := hv l hl i hi
    · exact c ▸ hs.veil aes _ j sm hi
    · exact c.2 ▸ zero_has ..

theorem answersFit : AnswersFit := fun aes t setup seed A k b kid case tail p a h O H e => by
  obtain c | ⟨l₀, h₀⟩ := (members A).eq_empty_or_nonempty
  · refine ⟨fun _ => [], by simp [c], fun i _ => ?_⟩
    generalize (ringsIn tail)[i]! = r
    cases r <;> exact fun _ _ => ⟨0, by simp, by simp [c]⟩
  have ok (l hl a) := answer_ok (aes := aes) (b := b) (k := k l) (kid := kid) (case := case) (tail := tail) (a := a) (H.books l hl).1 (H.books l hl).2.1
  obtain ⟨s, a1, -, -, a2, sm, a3, -, -, listed, a4, κ, a5, -⟩ := (ok l₀ h₀ _).1 (e l₀ h₀)
  have hs := shaped a1
  let v (l i : ℕ) := reply κ s aes (k l) (p l₀).j (digestAt tail 0) (p l).book listed (veilOf aes (k l) (p l₀).j sm (s.rings.map (accountRings[·]!))) i
  rw [hs.mark a2]
  refine ⟨fun l => s.rings.map (v l), fun l hl => ?_, hs.at (Q := fun r y => Lie t r 1 A y) fun i hi =>
    replies_fit h O H h₀ hs κ aes _ _ sm a4 (fun _ _ _ _ => .inl rfl) hi⟩
  obtain ⟨s', b1, b2, b3, b4, sm', b5, b6, b7, listed', b8, -⟩ := (ok l hl _).1 (e l hl)
  have same := hands_same H h₀ hl
  obtain rfl : s' = s := Option.some.inj (b1.symm.trans ((same_shape same).trans a1))
  obtain ⟨j, rfl⟩ := Prod.mk.inj (Except.ok.inj (b5.symm.trans a3))
  obtain rfl := Option.some.inj (b8.symm.trans a4)
  have := (e l hl).symm.trans ((ok l hl _).2 ⟨_, b1, b2, b3, b4, _, b5, b6, b7, _, b8, κ, same_dims same ▸ a5, rfl⟩)
  rw [Except.ok.inj (Option.some.inj this), j]
  exact hs.each fun i hi => sum_has _ (hs.lt hi) (hs.listed a4 hi) (hs.veil _ _ _ _ hi)

end Refine.SeedEngineFirm.Honest.Account
