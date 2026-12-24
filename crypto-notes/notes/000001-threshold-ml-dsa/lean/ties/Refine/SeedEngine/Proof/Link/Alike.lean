import Refine.SeedEngine.Proof.Link.Base
/-! # Vectors of numbers that share their factors, and weights that are powers of two -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {d : Dealer} {y : Linked} {χ : ℕ → Expo} {a b c : ℕ}

/-- The weights of vector n. -/
def weightsN (P : Plan) (n : ℕ) : List U32 := (numbersAt P n).bits.val.map (·.2)
def Alike (P : Plan) (a b : ℕ) : Prop := (numbersAt P a).factors = (numbersAt P b).factors ∧ weightsN P a = weightsN P b
theorem Alike.refl (a : ℕ) : Alike P a a := ⟨rfl, rfl⟩
theorem Alike.symm (h : Alike P a b) : Alike P b a := ⟨h.1.symm, h.2.symm⟩
theorem Alike.trans (h : Alike P a b) (h' : Alike P b c) : Alike P a c := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem weightsN_length : (weightsN P a).length = bitsN P a := by simp [weightsN]
theorem weightsN_get {i : ℕ} : ((weightsN P a)[i]!).val = weightN P a i := by
  by_cases h : i < bitsN P a
  · rw [weightN, getElem!_pos (numbersAt P a).bits.val i h, getElem!_pos _ i (by rwa [weightsN_length])]; simp [weightsN]
  · rw [weightN, getElem!_neg (numbersAt P a).bits.val i h, getElem!_neg _ i (by rwa [weightsN_length])]; rfl
theorem Alike.bits (h : Alike P a b) : bitsN P a = bitsN P b := by rw [← weightsN_length, h.2, weightsN_length]
theorem Alike.weight (h : Alike P a b) (i : ℕ) : weightN P a i = weightN P b i := by rw [← weightsN_get, h.2, weightsN_get]
theorem Alike.same (hP : LinkOk P) (ha : a < P.numbers.val.length) (hb : b < P.numbers.val.length) (h : Alike P a b) :
    (numbersAt P a).count.val = (numbersAt P b).count.val ∧ (numbersAt P a).modulus.val = (numbersAt P b).modulus.val := by
  have h1 := (numbersOk hP ha).2.2.2.2.2
  have h2 := (numbersOk hP hb).2.2.2.2.2
  rw [h.1] at h1
  revert h1 h2
  cases (numbersAt P b).factors <;> intro h1 h2
  · exact ⟨h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.trans h2.2.2.2.symm⟩
  · exact ⟨by rw [h1.2.1, h2.2.1], h1.2.2.trans h2.2.2.symm⟩
theorem Alike.count (hP : LinkOk P) (ha : a < P.numbers.val.length) (hb : b < P.numbers.val.length) (h : Alike P a b) :
    (numbersAt P a).count.val = (numbersAt P b).count.val := (h.same hP ha hb).1
theorem Alike.eta (hP : LinkOk P) (ha : a < P.numbers.val.length) (hb : b < P.numbers.val.length) (h : Alike P a b) :
    etaBase P y χ a = etaBase P y χ b := by
  funext i; simp only [etaBase, factor, h.1, (h.same hP ha hb).2]
theorem Alike.words (hP : LinkOk P) (ha : a < P.numbers.val.length) (hb : b < P.numbers.val.length) (h : Alike P a b) :
    wordsN P a = wordsN P b := by rw [wordsN, h.count hP ha hb, wordsN]

theorem factorsEq_spec (f g : Factors) : Factors.Insts.CoreCmpPartialEqFactors.eq f g ⦃ r => (r = true ↔ f = g) ⦄ := by
  cases f <;> cases g <;>
    simp [Factors.Insts.CoreCmpPartialEqFactors.eq, read_discriminant, Factors.read_discriminant, Std.lift,
      Tie.Insts.CoreCmpPartialEqTie.eq, core.cmp.impls.PartialEqU32.eq, core.cmp.impls.PartialEqUsize.eq]
  split <;> simp_all
theorem vec_eq (a b : alloc.vec.Vec U32) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 a b = .ok (decide (a.val = b.val)) := by
  have key : ∀ u v : List U32, u.length = v.length → (u.zip v).allM (m := Result)
      (fun x => match x with | (x0, x1) => core.cmp.PartialEqU32.eq x0 x1) = .ok (decide (u = v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v h
      cases v with
      | nil => simp at h
      | cons y v =>
        have := ih v (by simpa using h)
        by_cases e : x = y
        · simpa [e] using this
        · have e' : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
          simp [e, e', pure]
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · exact key _ _ ‹_›
  · have : a.val ≠ b.val := fun h => ‹¬ _› (congrArg List.length h)
    simp [this]
theorem alike_spec (a b : ℕ) : link.alike (numbersAt P a) (numbersAt P b) ⦃ r => (r = true ↔ Alike P a b) ⦄ := by
  unfold link.alike
  step with factorsEq_spec as ⟨c, hc⟩
  split
  · rename_i e
    step with weights_of_spec as ⟨v, hv⟩
    step with weights_of_spec as ⟨v', hv'⟩
    rw [vec_eq, spec_ok, hv, hv', decide_eq_true_eq]
    exact ⟨fun c => ⟨hc.1 e, c⟩, fun c => c.2⟩
  · rename_i e
    simp only [spec_ok, Alike, ← hc, e]; simp

/-- The union of the bits of some weights. -/
def orAll (l : List U32) : ℕ := (nats l).foldl (· ||| ·) 0
/-- The greatest k of the weights 2^k, if all weights are powers of two. -/
def plainOf (l : List U32) : Option ℕ := if (∀ w ∈ l, w.val = 2 ^ w.val.log2) ∧ 0 < orAll l then some (orAll l).log2 else none
theorem orAll_snoc (l : List U32) (w : U32) : orAll (l ++ [w]) = orAll l ||| w.val := by simp [orAll, nats]
theorem le_orAll {l : List U32} {w : U32} (h : w ∈ l) : w.val ≤ orAll l := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l x ih =>
    rw [orAll_snoc]
    rcases List.mem_append.1 h with h | h
    · exact (ih h).trans Nat.left_le_or
    · rw [List.mem_singleton.1 h]; exact Nat.right_le_or
theorem plainOf_some {l : List U32} {k : ℕ} (h : plainOf l = some k) {w : U32} (hw : w ∈ l) :
    w.val = 2 ^ w.val.log2 ∧ w.val.log2 ≤ k := by
  unfold plainOf at h
  split at h
  · rename_i c
    obtain rfl := Option.some.inj h
    exact ⟨c.1 w hw, by rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (le_orAll hw)⟩
  · exact absurd h (by simp)
theorem log2_lt (x : U32) : x.val.log2 < 32 := by
  by_cases h : x.val = 0
  · simp [h]
  · exact (Nat.log2_lt h).2 (by scalar_tac)
theorem ilog2_spec (x : U32) (h : x.val ≠ 0) : core.num.U32.ilog2 x ⦃ r => r.val = x.val.log2 ⦄ := by
  rw [core.num.U32.ilog2, if_neg h, spec_ok]
  exact u32_mk_val _ ((log2_lt x).trans (by norm_num))
theorem plain_spec (n : Numbers) : link.plain n ⦃ r => r.map (·.val) = plainOf (n.bits.val.map (·.2)) ∧ ∀ k ∈ r, k.val < 32 ⦄ := by
  unfold link.plain link.plain_loop
  refine spec_bind (index_loop _ (fun k (s : U32 × Bool) => s.1.val = orAll ((n.bits.val.map (·.2)).take k) ∧
      (s.2 = true ↔ ∀ w ∈ (n.bits.val.map (·.2)).take k, w.val = 2 ^ w.val.log2))
    (fun s => s.1.val = orAll (n.bits.val.map (·.2)) ∧ (s.2 = true ↔ ∀ w ∈ n.bits.val.map (·.2), w.val = 2 ^ w.val.log2))
    _ _ _ (by simp) ⟨by simp [orAll, nats], by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨all, good⟩ hi e ⟨h1, h2⟩
    have hi : i.val < n.bits.val.length := by simpa using hi
    have tk : (n.bits.val.map (·.2)).take (i.val + 1) = (n.bits.val.map (·.2)).take i.val ++ [n.bits.val[i.val].2] := by
      rw [List.take_add_one]; simp [hi]
    simp only [link.plain_loop.body, e, bind_tc_ok]
    step as ⟨w, x, hx⟩
    simp only [core.num.U32.is_power_of_two, bind_tc_ok]
    step as ⟨w', x', hx'⟩
    simp only [Std.lift, bind_tc_ok, spec_ok]
    obtain rfl : x' = x := by rw [← hx] at hx'; exact (Prod.mk.inj hx').2
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [tk, orAll_snoc, ← hx, ← h1]; exact UScalar.val_or _ _
    · rw [tk, ← hx]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.forall_mem_append, List.forall_mem_singleton]
      exact and_congr_left' h2
  · rintro it it' ⟨all, good⟩ e ⟨h1, h2⟩
    simp only [link.plain_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  · rintro ⟨all, good⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [uncurry_apply_pair]
    split
    · rename_i g
      split
      · rename_i z
        have z : 0 < all.val := by simpa using z
        step with ilog2_spec all (by omega) as ⟨r, hr⟩
        have := log2_lt all
        have e : (UScalar.cast .Usize r).val = r.val := by scalar_tac
        simp only [Std.lift, bind_tc_ok, spec_ok]
        refine ⟨?_, fun k hk => ?_⟩
        · rw [plainOf, if_pos ⟨h2.1 g, h1 ▸ z⟩, ← h1, ← hr, Option.map_some, e]
        · obtain rfl := Option.some.inj hk
          omega
      · rename_i z
        have z : ¬ 0 < all.val := by simpa using z
        simp only [spec_ok]
        exact ⟨by rw [plainOf, if_neg fun c => z (h1 ▸ c.2)]; rfl, by simp⟩
    · rename_i g
      simp only [spec_ok]
      exact ⟨by rw [plainOf, if_neg fun c => g (h2.2 c.1)]; rfl, by simp⟩

/-- In a deep tree, most is no less than the k of each vector with plain weights. -/
def Covers (P : Plan) (d : Dealer) (most : ℕ) : Prop :=
  16 ≤ d.depth.val → ∀ l < d.numbers.val.length, ∀ k ∈ plainOf (weightsN P (numAt d l)), k ≤ most
theorem deep_val : link.DEEP.val = 16 := by simp [link.DEEP]
theorem most_spec (hd : DealerOk P d) : link.most P d ⦃ r => r.val < 32 ∧ Covers P d r.val ⦄ := by
  have main (n : Usize) (hn : n.val ≤ d.numbers.val.length) : link.most_loop ⟨0#usize, n⟩ P d.numbers 0#usize
      ⦃ r => r.val < 32 ∧ ∀ l < n.val, ∀ k ∈ plainOf (weightsN P (numAt d l)), k ≤ r.val ⦄ := by
    unfold link.most_loop
    refine index_loop _ (fun j (r : Usize) => r.val < 32 ∧ ∀ l < j, ∀ k ∈ plainOf (weightsN P (numAt d l)), k ≤ r.val) _ _ _ _
      (by simp) ⟨by simp, by simp⟩ ?_ ?_
    · rintro i it it' r hi e ⟨h1, h2⟩
      simp only [link.most_loop.body, e, bind_tc_ok]
      step with numAt_at (d := d) i (by omega) as ⟨a, ha⟩
      step with numbers_at a (ha ▸ numAt_lt hd (by omega)) as ⟨x, hx⟩
      step with plain_spec as ⟨o, ho, ho'⟩
      have ho : o.map (·.val) = plainOf (weightsN P (numAt d i.val)) := by rw [ho, hx, ha]; rfl
      have fin (r' : Usize) (h : r'.val < 32) (h' : r.val ≤ r'.val) (h'' : ∀ k ∈ o, k.val ≤ r'.val) :
          r'.val < 32 ∧ ∀ l < i.val + 1, ∀ k ∈ plainOf (weightsN P (numAt d l)), k ≤ r'.val := by
        refine ⟨h, fun l hl k hk => ?_⟩
        by_cases c : l = i.val
        · rw [c, ← ho] at hk
          obtain ⟨j, hj, rfl⟩ := Option.mem_map.1 hk
          exact h'' j hj
        · exact (h2 l (by omega) k hk).trans h'
      cases o with
      | none => exact (spec_ok _).2 ⟨_, rfl, fin r h1 le_rfl (by simp)⟩
      | some j =>
        dsimp only
        split
        · rename_i c
          exact (spec_ok _).2 ⟨_, rfl, fin j (ho' j rfl) (by scalar_tac) (by simp)⟩
        · rename_i c
          exact (spec_ok _).2 ⟨_, rfl, fin r h1 le_rfl (by simp; scalar_tac)⟩
    · rintro it it' r e h
      simp only [link.most_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  unfold link.most
  split
  · simp only [bind_tc_ok]
    exact spec_mono (main _ (by simp)) fun r h => ⟨h.1, fun _ l hl => h.2 l (by simpa using hl)⟩
  · rename_i c
    simp only [bind_tc_ok]
    exact spec_mono (main _ (by simp)) fun r h => ⟨h.1, fun c' => absurd (by have := deep_val; scalar_tac) c⟩

end Refine.SeedEngine.Batch.Proof.Link
