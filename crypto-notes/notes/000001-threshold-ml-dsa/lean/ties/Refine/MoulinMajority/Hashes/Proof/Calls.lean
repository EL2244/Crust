import Common.Hops.ExpandA
import Common.Ladder.Proof.Each
import Refine.MoulinMajority.Hashes.Statement.Calls
/-! # A scheme that makes given calls of ML-KEM, and the witnesses on the premises -/
noncomputable section
namespace Refine.MoulinMajority.Calls
open Common Common.ExpandA Classical Aeneas Aeneas.Std

theorem arr_fixed {N : Usize} (a : Std.Array U8 N) : Rust.arr N (Rust.fixed N.val a.val) = a :=
  (Std.Array.eq_iff _ _).2 (Rust.bytes_injective (by rw [Rust.bytes_arr, Rust.ofFn_fixed _ _ a.property]))
theorem vec_bytes (v : alloc.vec.Vec U8) : Rust.vec (Rust.bytes v.val) = .ok v := by
  rw [Rust.vec, dif_pos (by rw [Rust.bytes_length]; exact v.property)]
  exact congrArg _ ((alloc.vec.Vec.eq_iff _ _).2 (by simp))

/-! ## Calls from a scheme, and a scheme from calls -/
section
variable (Y : moulin_core.Ext) (gen : Dig → Bytes × Bytes) (enc : Bytes → (Fin 32 → Fin 256) → Bytes × (Fin 32 → Fin 256))
  (dec : Bytes → Bytes → Fin 32 → Fin 256) (key : Bytes → Prop)
/-- The calls that a table with this scheme gives the code. -/
@[reducible] def callsOf : moulin_majority.Ext where
  toExt := Y
  ext_kem_key seed := Rust.vec (gen (Rust.fixed 64 seed.val)).1
  ext_encapsulate k coins := .ok (if key (Rust.bytes k.val) then
    let y := enc (Rust.bytes k.val) (Rust.fixed 32 coins.val); some (Rust.arr _ (Rust.fix _ y.1), Rust.arr _ y.2) else none)
  ext_decapsulate seed ct := .ok (Rust.arr _ (dec (gen (Rust.fixed 64 seed.val)).2 (Rust.bytes ct.val)))
theorem callsOf_laws (sized : ∀ d, (gen d).1.length = 1568) : KemLaws (callsOf Y gen enc dec key) where
  key seed := by
    have l := sized (Rust.fixed 64 seed.val)
    have fits : (gen (Rust.fixed 64 seed.val)).1.length ≤ Usize.max := by rw [l]; scalar_tac
    exact ⟨_, dif_pos fits, by simpa using l⟩
  enc k := by
    by_cases c : key (Rust.bytes k.val)
    · exact .inr fun coins => ⟨_, congrArg Result.ok (if_pos c)⟩
    · exact .inl fun coins => congrArg Result.ok (if_neg c)
  dec _ _ := ⟨_, rfl⟩
end
variable (E : moulin_majority.Ext) (L : KemLaws E)
def genOf (d : Dig) : Bytes × Bytes := (Rust.bytes (L.key (Rust.arr 64#usize d)).choose.val, List.ofFn d)
def encOf (ek : Bytes) (r : Fin 32 → Fin 256) : Bytes × (Fin 32 → Fin 256) :=
  if h : ∃ y, ∃ s : Slice U8, Rust.bytes s.val = ek ∧ E.ext_encapsulate s (Rust.arr 32#usize r) = .ok (some y) then
    (Rust.bytes h.choose.1.val, Rust.fixed 32 h.choose.2.val) else (List.replicate 1568 0, 0)
def decOf (sk ct : Bytes) : Fin 32 → Fin 256 :=
  Rust.fixed 32 (L.dec (Rust.arr 64#usize (Rust.fix 64 sk)) (Rust.arr 1568#usize (Rust.fix 1568 ct))).choose.val
def keyOf (ek : Bytes) : Prop := ∃ s : Slice U8, Rust.bytes s.val = ek ∧ ∀ coins, ∃ y, E.ext_encapsulate s coins = .ok (some y)
theorem genOf_length (d : Dig) : (genOf E L d).1.length = 1568 := (Rust.bytes_length _).trans (L.key _).choose_spec.2
theorem encOf_length (ek : Bytes) (r : Fin 32 → Fin 256) : (encOf E ek r).1.length = 1568 := by
  unfold encOf
  split
  · rename_i h
    rw [Rust.bytes_length]; exact h.choose.1.property
  · exact List.length_replicate
theorem ext_ext (A B : moulin_majority.Ext) (a : A.toExt = B.toExt) (b : A.ext_decapsulate = B.ext_decapsulate) (c : A.ext_kem_key = B.ext_kem_key)
    (d : A.ext_encapsulate = B.ext_encapsulate) : A = B := by
  cases A; cases B; cases a; cases b; cases c; cases d; rfl
theorem calls_are : callsOf E.toExt (genOf E L) (encOf E) (decOf E L) (keyOf E) = E := by
  have a64 (s : Std.Array U8 64#usize) : Rust.arr 64#usize (Rust.fixed 64 s.val) = s := arr_fixed s
  have a32 (s : Std.Array U8 32#usize) : Rust.arr 32#usize (Rust.fixed 32 s.val) = s := arr_fixed s
  have a1568 (s : Std.Array U8 1568#usize) : Rust.arr 1568#usize (Rust.fix 1568 (Rust.bytes s.val)) = s := arr_fixed s
  refine ext_ext _ _ rfl ?_ ?_ ?_
  · funext seed ct
    have e (s : Std.Array U8 64#usize) (t : Std.Array U8 1568#usize) (hs : s = seed) (ht : t = ct) :
        Result.ok (Rust.arr 32#usize (Rust.fixed 32 (L.dec s t).choose.val)) = E.ext_decapsulate seed ct := by
      subst hs ht; rw [a32]; exact (L.dec s t).choose_spec.symm
    exact e _ _ ((congrArg (Rust.arr 64#usize) (Rust.fix_ofFn (Rust.fixed 64 seed.val))).trans (a64 seed)) (a1568 ct)
  · funext seed
    have e (s : Std.Array U8 64#usize) (hs : s = seed) : Rust.vec (Rust.bytes (L.key s).choose.val) = E.ext_kem_key seed := by
      subst hs; rw [vec_bytes]; exact (L.key s).choose_spec.1.symm
    exact e _ (a64 seed)
  · funext key coins
    show Result.ok (if keyOf E (Rust.bytes key.val) then
      some (Rust.arr 1568#usize (Rust.fix 1568 (encOf E (Rust.bytes key.val) (Rust.fixed 32 coins.val)).1),
        Rust.arr 32#usize (encOf E (Rust.bytes key.val) (Rust.fixed 32 coins.val)).2) else none) = _
    have same {s : Slice U8} (h : Rust.bytes s.val = Rust.bytes key.val) : s = key := (Slice.eq_iff _ _).2 (Rust.bytes_injective h)
    rcases L.enc key with no | yes
    · rw [if_neg, no]
      rintro ⟨s, hs, hy⟩
      obtain ⟨y, hy⟩ := hy coins
      rw [same hs, no] at hy
      cases Result.ok_injective hy
    · have h : ∃ y, ∃ s : Slice U8, Rust.bytes s.val = Rust.bytes key.val ∧
          E.ext_encapsulate s (Rust.arr 32#usize (Rust.fixed 32 coins.val)) = .ok (some y) := by
        obtain ⟨y, hy⟩ := yes coins
        exact ⟨y, key, rfl, by rw [a32]; exact hy⟩
      have e : encOf E (Rust.bytes key.val) (Rust.fixed 32 coins.val) = (Rust.bytes h.choose.1.val, Rust.fixed 32 h.choose.2.val) := dif_pos h
      obtain ⟨s, hs, hy⟩ := h.choose_spec
      generalize h.choose = y at e hy
      rw [same hs, a32] at hy
      rw [if_pos (show keyOf E _ from ⟨key, rfl, yes⟩), e, hy, a1568, a32]

/-! ## Witness and controls -/
/-- Functions that give the byte b alone, beside a KEM that refuses each key, and whose keys have n bytes. -/
@[reducible] def flatExt (b : Fin 256) (n : ℕ) : moulin_majority.Ext where
  toExt := ⟨0, 0, 0, 0, fun _ _ => b⟩
  ext_kem_key _ := Rust.vec (List.replicate n 0)
  ext_encapsulate _ _ := .ok none
  ext_decapsulate _ _ := .ok (Rust.arr _ 0)
theorem flat_key (n : ℕ) (h : n ≤ Usize.max) : ∃ v, Rust.vec (List.replicate n 0) = .ok v ∧ v.val.length = n :=
  ⟨_, dif_pos (by rw [List.length_replicate]; exact h), by simp⟩
theorem flat_laws (b : Fin 256) : KemLaws (flatExt b 1568) where
  key _ := flat_key 1568 (by scalar_tac)
  enc _ := .inl fun _ => rfl
  dec _ _ := ⟨_, rfl⟩
theorem flat_full (n : ℕ) : FullStreams (flatExt 0 n).toExt := fun _ =>
  show 256 ≤ (taken fun _ => 0).length by decide +kernel
theorem unif_at {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (p : ι) : (unif (ι → α)).map (· p) = unif α := by
  have e : (fun f : ι → α => f p) = Prod.fst ∘ Equiv.funSplitAt p α := rfl
  rw [e, ← PMF.map_comp, unif_map_equiv, Ladder.unif_fst]
set_option exponentiation.threshold 1400 in
theorem short_rare : (unif (Spot → ExpandA.Stream)).toOuterMeasure {f | ∃ p, (taken (f p)).length < 256} ≤ .ofReal (1 / 2 ^ 1139) := by
  have one (p : Spot) : (unif (Spot → ExpandA.Stream)).toOuterMeasure {f | (taken (f p)).length < 256} ≤ .ofReal (1 / 2 ^ 1400) := by
    have := ExpandA.facts.2.2
    rwa [← unif_at p, PMF.toOuterMeasure_map_apply] at this
  have card : Fintype.card Spot = 30 * 2 ^ 256 := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]; norm_num
  rw [Set.ofPred_exists]
  refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ => one p).trans ?_)
  rw [Finset.card_univ, card, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num
theorem premises : Premises := by
  refine ⟨⟨_, flat_full 1568, flat_laws 0⟩, ⟨flatExt 0 0, flat_full 0, fun L => ?_⟩, ⟨flatExt 255 1568, fun h => ?_, flat_laws 255⟩, short_rare⟩
  · obtain ⟨v, hv, l⟩ := L.key (Rust.arr _ 0)
    obtain ⟨v', hv', l'⟩ := flat_key 0 (Nat.zero_le _)
    cases Result.ok_injective (hv'.symm.trans hv)
    omega
  · exact absurd (show 256 ≤ (taken fun _ => 255).length from h (0, 0, 0)) (by decide +kernel)
end Refine.MoulinMajority.Calls
