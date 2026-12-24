import Refine.RimeEarned.Proof.Pieces.Describe.Parts
/-! # The tests on a description -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Rec
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : describe.Description} {N : ℕ} {e : ℕ → Bytes}

def rowOf (φ : Fns) (b : Bytes) : Except Why Row := do
  let ρ ← must .malformed (Row.find (num b 3 1))
  need (num b 0 1 = 5 ∧ ρ.kind = .pieces ∧ num b 1 1 = ρ.T ∧ num b 2 1 = ρ.N) .malformed
  need (part b 4 64 = ρ.digest φ) .refused
  pure ρ
theorem slice_ne_array {N : Usize} (s : Slice U8) (b : Array U8 N) :
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s b = ok (decide (s.val ≠ b.val)) := by
  have e : core.cmp.sameList core.cmp.PartialEqU8 s.val b.val = ok (decide (s.val = b.val)) := by
    unfold core.cmp.sameList
    split_ifs with c
    · exact core.cmp.listEq_lawful _ (fun x y => by simp) _ _
    · rw [decide_eq_false fun q => c (by rw [q])]
  unfold Slice.Insts.CoreCmpPartialEqArray.ne; rw [e, map_eq_pure_bind, bind_tc_ok]; simp [pure]
theorem read_row_spec (C : Computes φ) (b : Slice U8) (h : 68 ≤ b.val.length) :
    describe.read_row b ⦃ (Gives IsRow · (rowOf φ (bytes b.val))) ⦄ := by
  have e (i : ℕ) (hi : i < 68) := num_one (l := b.val) (i := i) (by omega)
  have s : describe.FORM.val = 5 := by simp [describe.FORM]
  unfold describe.read_row rowOf
  step as ⟨i, hi⟩
  have hi : num (bytes b.val) 3 1 = i.val := by rw [e 3 (by omega), hi]
  refine spec_bind (find_spec i) fun o ho => ?_
  rw [← hi] at ho
  generalize Row.find _ = o' at ho
  cases ho with
  | none => exact (spec_ok _).2 rfl
  | @some x ρ hx =>
    rw [must_some, ok_bind]
    dsimp only
    step as ⟨i1, h1⟩
    have h1 : num (bytes b.val) 0 1 = i1.val := by rw [e 0 (by omega), h1]
    split
    · next c =>
      have c : i1.val ≠ 5 := by simpa [UScalar.eq_equiv, s] using c
      rw [need_neg (by omega)]; exact (spec_ok _).2 rfl
    next c1 =>
    have c1 : i1.val = 5 := by simpa [UScalar.eq_equiv, s] using c1
    rw [ne_of_eq params.Kind.Insts.CoreCmpPartialEqKind (kind_eq x.kind .Pieces), bind_tc_ok, hx.kind]
    by_cases k : ρ.kind = .pieces
    swap
    · rw [decide_eq_false (p := ρ.kind = kind .Pieces) k, if_pos (by decide), need_neg fun q => k q.2.1]; exact (spec_ok _).2 rfl
    rw [decide_eq_true (p := ρ.kind = kind .Pieces) k, if_neg (by decide)]
    step as ⟨u, eu, _⟩
    simp only [lift, bind_tc_ok, slice_ne_array]
    have := hx.t; have := hx.n; have := hx.sizes.T; have := hx.sizes.N
    have t8 : (UScalar.cast .U8 x.t).val = ρ.T := by
      rw [UScalar.cast_val_eq, hx.t]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    have n8 : (UScalar.cast .U8 x.n).val = ρ.N := by
      rw [UScalar.cast_val_eq, hx.n]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    have e2 : u.val = [b.val[1], b.val[2]] := by
      rw [eu]
      refine List.ext_getElem (by simp [List.slice]; omega) fun j h1 h2 => ?_
      have : j < 2 := by simpa using h2
      interval_cases j <;> simp [List.slice]
    have q : u.val = (Array.make 2#usize [UScalar.cast .U8 x.t, UScalar.cast .U8 x.n]).val ↔
        num (bytes b.val) 1 1 = ρ.T ∧ num (bytes b.val) 2 1 = ρ.N := by
      rw [e2, e 1 (by omega), e 2 (by omega), ← t8, ← n8]
      show [_, _] = [_, _] ↔ _
      simp only [List.cons.injEq, and_true, UScalar.eq_equiv]
    by_cases c2 : num (bytes b.val) 1 1 = ρ.T ∧ num (bytes b.val) 2 1 = ρ.N
    swap
    · rw [if_pos (decide_eq_true (mt q.1 c2)), need_neg fun z => c2 z.2.2]; exact (spec_ok _).2 rfl
    rw [if_neg (by simpa using q.2 c2), need_pos ⟨by omega, k, c2⟩]
    step as ⟨i6, h6⟩
    step as ⟨u, eu, _⟩
    refine spec_bind (digest_spec C hx) fun a ha => ?_
    step as ⟨b1, hb⟩
    rw [eu, slice_eq_part _ _ _ 64 (by omega), to_slice_val, ← bytes_inj, bytes_part, ha] at hb
    cases b1
    · rw [need_neg (by simpa using hb)]; exact (spec_ok _).2 rfl
    · rw [need_pos (hb.1 rfl)]; exact (spec_ok _).2 (.of hx k)
theorem invalid_spec (C : Computes φ) (h : Laid y N e) : describe.Description.invalid y
    ⦃ r => r.val = ((List.range' 1 N).find? fun j => ¬ φ.valid ((e j).drop 2592)).getD 0 ⦄ := by
  have := h.n
  unfold describe.Description.invalid describe.Description.invalid_loop
  refine spec_bind (n_spec h) fun n hn => ?_
  step as ⟨i1, h1⟩
  refine span_loop steps16 _ (fun k (r : U16) => 1 ≤ k ∧
    r.val = ((List.range' 1 (k - 1)).find? fun j => ¬ φ.valid ((e j).drop 2592)).getD 0) _ _ _ _ ⟨by simp, by simp⟩ ?_ ?_
  · rintro j it it' r - hj q ⟨k1, hr⟩
    have t : List.range' 1 (j.val + 1 - 1) = List.range' 1 (j.val - 1) ++ [j.val] := by
      rw [show j.val + 1 - 1 = j.val - 1 + 1 by omega, List.range'_concat]; congr 2; omega
    unfold describe.Description.invalid_loop.body
    simp only [q, bind_tc_ok]
    show (if r = 0#u16 then _ else _) ⦃ _ ⦄
    cases f : (List.range' 1 (j.val - 1)).find? fun j => ¬ φ.valid ((e j).drop 2592) with
    | some z =>
      have z1 : 1 ≤ z := (List.mem_range'_1.1 (List.mem_of_find?_eq_some f)).1
      rw [f] at hr
      rw [if_neg fun c => by rw [c] at hr; simp at hr; omega]
      exact (spec_ok _).2 (.inl ⟨_, rfl, by omega, by rw [t, List.find?_append, f, hr]; rfl⟩)
    | none =>
      rw [f] at hr
      rw [if_pos (UScalar.eq_of_val_eq hr)]
      refine spec_bind (kem_spec h j ⟨k1, by omega⟩) fun s ⟨hs, ls⟩ => spec_bind (C.valid s ls) fun v hv => ?_
      rw [hs] at hv
      cases v
      · exact (spec_ok _).2 (.inl ⟨_, rfl, by omega, by rw [t, List.find?_append, f]; simp [← hv]⟩)
      · exact (spec_ok _).2 (.inl ⟨_, rfl, by omega, by rw [t, List.find?_append, f, hr]; simp [← hv]⟩)
  · rintro it it' r q ⟨-, hr⟩
    unfold describe.Description.invalid_loop.body
    simp only [q, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show max (1#u16 : U16).val i1.val - 1 = N by simp; omega] at hr
/-- The keys of j and l differ. -/
def Apart (e : ℕ → Bytes) (j l : ℕ) : Prop := (e j).take 2592 ≠ (e l).take 2592 ∧ (e j).drop 2592 ≠ (e l).drop 2592
theorem fresh_spec (h : Laid y N e) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ N) :
    describe.Description.fresh_keys y j ⦃ r => r = true ↔ ∀ l, 1 ≤ l → l < j.val → Apart e j.val l ⦄ := by
  unfold describe.Description.fresh_keys describe.Description.fresh_keys_loop
  refine span_loop steps16 _ (fun k (r : Bool) => r = true ↔ ∀ l, 1 ≤ l → l < k → Apart e j.val l) _ _ _ _
    (by simp; omega) ?_ ?_
  · rintro l it it' r l1 hl q hr
    have l1 : 1 ≤ l.val := l1
    unfold describe.Description.fresh_keys_loop.body
    simp only [q, bind_tc_ok]
    refine spec_bind (identity_spec h j hj) fun s hs => spec_bind (identity_spec h l ⟨l1, by omega⟩) fun s1 hs1 => ?_
    step as ⟨b, hb⟩
    rw [← bytes_inj, hs, hs1] at hb
    refine spec_bind (Pₘ := fun b1 : Bool => b1 = true ↔ Apart e j.val l.val) ?_ fun b1 h1 => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    · cases b
      · simp only [Bool.false_eq_true, if_false]
        refine spec_bind (kem_spec h j hj) fun s2 ⟨hs2, _⟩ => spec_bind (kem_spec h l ⟨l1, by omega⟩) fun s3 ⟨hs3, _⟩ => ?_
        step as ⟨b2, hb2⟩
        rw [← bytes_inj, hs2, hs3] at hb2
        simp only [decide_eq_true_eq, hb2, Apart]
        exact ⟨fun c => ⟨by simpa using hb, c⟩, And.right⟩
      · exact (spec_ok _).2 ⟨fun c => (by cases c), fun c => absurd (hb.1 rfl) c.1⟩
    · rw [Bool.and_eq_true, hr, h1]
      refine ⟨fun c m m1 m2 => ?_, fun c => ⟨fun m m1 m2 => c m m1 (by omega), c _ l1 (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 m2 with m3 | rfl
      exacts [c.1 m m1 m3, c.2]
  · rintro it it' r q hr
    unfold describe.Description.fresh_keys_loop.body
    simp only [q, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show max (1#u16 : U16).val j.val = j.val by simp; omega] at hr
omit [rime_earned.Ext] in
theorem nodup_iff (f : ℕ → Bytes) (N : ℕ) : ((List.range' 1 N).map f).Nodup ↔ ∀ j, 1 ≤ j → j ≤ N → ∀ l, 1 ≤ l → l < j → f j ≠ f l := by
  rw [List.nodup_map_iff_inj_on List.nodup_range']
  simp only [List.mem_range'_1]
  refine ⟨fun c j _ _ l _ _ q => absurd (c j (by omega) l (by omega) q) (by omega), fun c j hj l hl q => ?_⟩
  rcases lt_trichotomy j l with o | o | o
  exacts [absurd q.symm (c l hl.1 (by omega) j hj.1 o), o, absurd q (c j hj.1 (by omega) l hl.1 o)]
theorem distinct_spec (h : Laid y N e) : describe.Description.distinct y ⦃ r => r = true ↔
    (((List.range' 1 N).map e).map (·.take 2592)).Nodup ∧ (((List.range' 1 N).map e).map (·.drop 2592)).Nodup ⦄ := by
  have := h.n
  unfold describe.Description.distinct describe.Description.distinct_loop
  refine spec_bind (n_spec h) fun n hn => ?_
  step as ⟨i1, h1⟩
  refine span_loop steps16 _ (fun k (r : Bool) => r = true ↔ ∀ j, 1 ≤ j → j < k → ∀ l, 1 ≤ l → l < j → Apart e j l) _ _ _ _
    (by simp; omega) ?_ ?_
  · rintro j it it' r j1 hj q hr
    have j1 : 1 ≤ j.val := j1
    unfold describe.Description.distinct_loop.body
    simp only [q, bind_tc_ok]
    refine spec_bind (fresh_spec h j ⟨j1, by omega⟩) fun b hb => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    rw [Bool.and_eq_true, hr, hb]
    refine ⟨fun c m m1 m2 => ?_, fun c => ⟨fun m m1 m2 => c m m1 (by omega), c _ j1 (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 m2 with m3 | rfl
    exacts [c.1 m m1 m3, c.2]
  · rintro it it' r q hr
    unfold describe.Description.distinct_loop.body
    simp only [q, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, show max (1#u16 : U16).val i1.val = N + 1 by simp; omega, List.map_map, List.map_map, nodup_iff, nodup_iff]
    exact ⟨fun c => ⟨fun j a b l d f => (c j a (by omega) l d f).1, fun j a b l d f => (c j a (by omega) l d f).2⟩,
      fun c j a b l d f => ⟨c.1 j a (by omega) l d f, c.2 j a (by omega) l d f⟩⟩
theorem place_of_spec (h : Laid y N e) (own : Slice U8) : describe.Description.place_of y own ⦃ r =>
    (r.val = 0 → ∀ j, 1 ≤ j → j ≤ N → e j ≠ bytes own.val) ∧ (r.val ≠ 0 → r.val ≤ N ∧ e r.val = bytes own.val) ⦄ := by
  have := h.n
  unfold describe.Description.place_of describe.Description.place_of_loop
  refine spec_bind (n_spec h) fun n hn => ?_
  step as ⟨i1, h1⟩
  refine span_loop steps16 _ (fun k (r : U16) => (r.val = 0 → ∀ j, 1 ≤ j → j < k → e j ≠ bytes own.val) ∧
    (r.val ≠ 0 → r.val ≤ N ∧ e r.val = bytes own.val)) _ _ _ _ ⟨by simp; omega, by simp⟩ ?_ ?_
  · rintro j it it' r j1 hj q ⟨a1, a2⟩
    have j1 : 1 ≤ j.val := j1
    unfold describe.Description.place_of_loop.body
    simp only [q, bind_tc_ok]
    refine spec_bind (enrolment_spec h j ⟨j1, by omega⟩) fun s ⟨hs, _⟩ => ?_
    step as ⟨b, hb⟩
    rw [← bytes_inj, hs] at hb
    cases b
    · refine (spec_ok _).2 (.inl ⟨_, rfl, fun z m m1 m2 => ?_, a2⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 m2 with m3 | rfl
      exacts [a1 z m m1 m3, by simpa using hb]
    · exact (spec_ok _).2 (.inl ⟨_, rfl, fun z => by omega, fun _ => ⟨by omega, hb.1 rfl⟩⟩)
  · rintro it it' r q ⟨a1, a2⟩
    unfold describe.Description.place_of_loop.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun z j j1 j2 => a1 z j j1 (by simp; omega), a2⟩
end Refine.RimeEarned.Pieces.Rec
