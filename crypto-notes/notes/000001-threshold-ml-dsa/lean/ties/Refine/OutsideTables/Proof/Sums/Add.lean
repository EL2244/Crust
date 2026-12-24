import Refine.OutsideTables.Proof.Sums.Summed
/-! # The sums of a hand-off -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open outside_tables.order (Order)
open seed_engine (Abort)

variable (W : Words64) {p : Profile} (h : Row p) {o : Order} (f : Fits p o)
include W h f
omit W f in
theorem digits_lt (part : ℕ → ℕ → Bytes) (y i : ℕ) : (∑ a ∈ Finset.range p.m.val, (stepA p o a (part a) y).getD 0).1 i < q := by
  have z := sizes h
  have two : 2 ^ p.digits.val ≤ 2 ^ 13 := Nat.pow_le_pow_right two_pos (by omega)
  rw [Prod.fst_sum, Finset.sum_apply]
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ 13) fun a _ => ?_).trans_lt (by simp only [Finset.card_range, smul_eq_mul]; unfold q; omega)
  cases e : stepA p o a (part a) y with
  | none => exact Nat.zero_le _
  | some s =>
    obtain ⟨u, eu, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    unfold opt at eu
    split at eu
    · obtain ⟨l, el, rfl⟩ := Option.map_eq_some_iff.1 eu
      have := (Batch.Proof.Codes.unpack_some el).2.2.1
      show l[i]! ≤ _
      by_cases c : i < l.length
      · rw [getElem!_pos l i c]; exact (this _ (List.getElem_mem c)).le.trans two
      · rw [getElem!_neg l i c]; exact Nat.zero_le _
    · cases eu; exact Nat.zero_le _
omit W f in
theorem handSums_bad {m : List Bytes} (hm : m.length = p.m.val) {a} (ha : a < p.m.val) (bad : ¬ Sound p o a m[a]!) :
    handSums p o m = .error .Malformed := by
  simp only [handSums, hm, ne_eq, not_true, if_false]
  by_cases len : ∀ a < p.m.val, m[a]!.length = (handLens p o a).sum
  · simp only [guard, if_pos len, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [Sound, not_and_or, not_and_or] at bad
    rcases bad with c | c | c
    · exact absurd (len a ha) c
    · push Not at c
      obtain ⟨y, hy, c⟩ := c
      rw [Take.mapM_none _ _ (List.mem_range.2 hy) (by rw [keptOf_eq h, total_none.2 ⟨a, List.mem_range.2 ha, by simpa using c⟩]; rfl)]; rfl
    · push Not at c
      obtain ⟨y, hy, c⟩ := c
      rw [Take.mapM_none (kitOf _ _ _) _ (List.mem_range.2 hy) (by rw [kitOf_eq h, total_none.2 ⟨a, List.mem_range.2 ha, by simpa using c⟩])]
      cases List.mapM (m := Option) _ _ <;> rfl
  · simp only [guard, if_neg len]; rfl
theorem add_at [Ext] (m : Messages) : hand.add p o m ⦃ r => Matches (IsHanded p) r (handSums p o (owned m.val)) ⦄ := by
  have z := sizes h; have c := counts_le f
  have lo : (owned m.val).length = m.val.length := by simp [owned]
  unfold hand.add hand.add_loop0 hand.add_loop1
  dsimp only
  split <;> rename_i c
  · rw [spec_ok, handSums, if_pos (by scalar_tac)]; rfl
  have lm : m.val.length = p.m.val := by scalar_tac
  let part (a : ℕ) := partOf (handLens p o a) (owned m.val)[a]!
  refine spec_bind (blank_spec W h f part) fun x hx => ?_
  refine spec_bind narrow_place fun n en => spec_bind (alloc.vec.from_elem_spec _ 0#u32 n rfl) fun v ⟨ev, _⟩ => ?_
  refine spec_bind (counts_at o _ 0 rfl (by omega)) fun c0 e0 => spec_bind (alloc.vec.from_elem_spec _ v c0 (clone_words v)) fun D ⟨eD, _⟩ => ?_
  have hD : Each EachDigits (count o 0) D.val fun _ => 0 := by
    rw [eD, e0]
    refine .replicate _ fun _ => ?_
    rw [EachDigits, ev, en]; exact Holds.congr (zeros_holds (m := q) 0#u32 rfl 1536) fun _ _ => Nat.cast_zero.symm
  refine spec_bind (index_loop _ (fun k (s : hand.Handed × alloc.vec.Vec (alloc.vec.Vec U32) × core.result.Result Unit Abort) =>
      (s.2.2 = .Ok () ∧ (∀ a < k, Sound p o a (owned m.val)[a]!) ∧ Summed p o part k s.1 s.2.1.val) ∨ (s.2.2 = .Err .Malformed ∧ ∃ a < k, ¬ Sound p o a (owned m.val)[a]!))
    (fun s : hand.Handed × alloc.vec.Vec (alloc.vec.Vec U32) × core.result.Result Unit Abort =>
      (s.2.2 = .Ok () ∧ (∀ a < p.m.val, Sound p o a (owned m.val)[a]!) ∧ Summed p o part p.m.val s.1 s.2.1.val) ∨
        (s.2.2 = .Err .Malformed ∧ ∃ a < p.m.val, ¬ Sound p o a (owned m.val)[a]!)) _ _ _ (by simp)
    (.inl ⟨rfl, by simp, hx D.val hD⟩) ?_ ?_) ?_
  · rintro a it it' ⟨x, D, r⟩ ha e hI
    simp only [hand.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨b, eb⟩
    refine spec_bind (lend _) ?_
    rintro ⟨t, back⟩ ⟨et, ebk⟩
    have eo : (owned m.val)[a.val]! = bytes b.deref.val := by rw [owned_get m (lm ▸ ha), eb, deref_val]
    rcases hI with ⟨rfl, g, hx⟩ | ⟨rfl, a', ha', g⟩
    · refine spec_bind (add_helper_spec W h f a b.deref ha (part := part) (by simp only [part, eo]) x t (et ▸ hx)) ?_
      rintro ⟨r, x', t'⟩ (⟨rfl, s, hx'⟩ | ⟨rfl, s⟩)
      · refine (spec_ok _).2 ⟨_, rfl, .inl ⟨rfl, fun j hj => ?_, by dsimp only; rw [ebk]; exact hx'⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
        exacts [g j c, eo ▸ s]
      · exact (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, a.val, by omega, eo ▸ s⟩⟩
    · simp only [hand.add_helper, branch_err, bind_tc_ok, Take.passed_on, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, a', by omega, g⟩⟩
  · rintro it it' ⟨x, D, r⟩ e hI
    simp only [hand.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  rintro ⟨x, D, r⟩ (⟨rfl, g, hx⟩ | ⟨rfl, a, ha, g⟩) <;> simp only [uncurry_apply_pair, branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  swap
  · rw [spec_ok, handSums_bad h (lo.trans lm) ha g]; rfl
  let s (y : ℕ) := ∑ a ∈ Finset.range p.m.val, (stepA p o a (part a) y).getD 0
  let k (y : ℕ) : Kept := ⟨(s y).2.1, _root_.Moulin.phase fun i => ((q * (2 * ((s y).1 i.val % 2 ^ p.digits.val) + makers p 1) + 2 ^ p.digits.val) /
    2 ^ (p.digits.val + 1) : ℕ), (s y).2.2.1, (s y).2.2.2.1, (s y).2.2.2.2, (keepersOf p o.turn.val y).flatMap fun a => part a (shownAt p o + y)⟩
  have len := lens_length p o
  have full {y i : ℕ} (hi : i < macsAt p o) (e : ∀ a, (handLens p o a)[i]! = ifIn a (keepersOf p o.turn.val y) 64) :
      (keepersOf p o.turn.val y).flatMap (shownTo part i p.m.val) = (keepersOf p o.turn.val y).flatMap (part · i) ∧
      ((keepersOf p o.turn.val y).flatMap (part · i)).length = 64 * keepers p := by
    have e' : (keepersOf p o.turn.val y).flatMap (shownTo part i p.m.val) = (keepersOf p o.turn.val y).flatMap (part · i) :=
      List.flatMap_congr fun a ha => have lt := (among_keepers h _ _).2 a ha
        if_pos ⟨lt, by rw [part_length (g a lt).1 (by rw [len]; omega), e, ifIn, if_pos ha]⟩
    exact ⟨e', by rw [← e']; simp [List.length_flatMap, shownTo_length, keepersOf, mul_comm]⟩
  refine spec_bind (write_loop (ρ := fun t (v : ℕ × Bool) => if v.2 then IsKept p t (k v.1) else HoldsKept p t (s v.1, (k v.1).shown)) (n := count o 0)
    (fun z : alloc.vec.Vec hand.Kept × alloc.vec.Vec (alloc.vec.Vec U32) => z.1.val)
    (fun j z => z.2.val.length = count o 0 ∧ ∀ i (hi : i < z.2.val.length), j ≤ i → EachDigits z.2.val[i] (s i).1) 0 (·, false) (·, true) _
    (fun K : alloc.vec.Vec hand.Kept => Each (IsKept p) (count o 0) K.val k) _ _ (by simp [hx.kept.1])
    (hx.kept.mono fun y hy t ht => by
      rwa [(full (by unfold macsAt shownAt; omega) fun a => lens_shown p a hy).1] at ht) ⟨hx.digits.1, fun i hi _ => hx.digits.2 i hi⟩ ?_ ?_) fun K hK => ?_
  · rintro y it it' ⟨K, D⟩ hi - e ⟨lD, hD⟩ lK ⟨k1, k2, k3, k4⟩
    simp only [Nat.zero_add] at hi k1 k2 k3 k4 ⊢
    have hy : y.val < count o 0 := lK ▸ hi
    simp only [hand.add_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (index_mut_at D y (lD ▸ hy)) ?_
    rintro ⟨d, back⟩ ⟨rfl, rfl⟩
    refine spec_bind (lend _) ?_
    rintro ⟨t, back⟩ ⟨et, eb⟩
    refine spec_bind (commitment_spec W h t (J := (s y.val).1) (by rw [HoldsDigits, et]; exact hD _ _ le_rfl) (digits_lt h part y.val)) ?_
    rintro ⟨w, t'⟩ hw
    refine spec_bind (index_mut_at K y hi) ?_
    rintro ⟨_, back⟩ ⟨rfl, rfl⟩
    refine (spec_ok _).2 ⟨_, _, rfl, alloc.vec.Vec.set_val_eq .., ⟨k1, hw, k2, k3, k4, (full (by unfold macsAt shownAt; omega) fun a => lens_shown p a hy).2⟩,
      by simpa using lD, fun i hi hj => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_ne (show y.val ≠ i by omega)]
    exact hD i _ (by omega)
  · rintro it it' ⟨K, D⟩ e - hI
    simp only [hand.add_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [show x.attempts.len.val = count o 0 by simp [hx.kept.1]] at hI
    exact (spec_ok _).2 ⟨_, rfl, (patch_all hI).mono fun _ _ _ h => h⟩
  refine spec_bind (sums_spec W _ p.m p.t (by omega)) fun r hr => ?_
  rw [deref_val, hx.macs, macSums, if_neg (by simp), if_neg (by
    rintro ⟨_, hy, c⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact c (by rw [part_length (g a (List.mem_range.1 ha)).1 (by rw [len]; omega), lens_macs]))] at hr
  cases r with
  | Err _ => exact hr.elim
  | Ok r =>
  simp only [branch_ok, bind_tc_ok, spec_ok, handSums, lo.trans lm, ne_eq, not_true, if_false, guard, if_pos fun a ha => (g a ha).1, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]
  rw [mapM_range (g := k) fun y hy => by rw [keptOf_eq h, total_range fun a ha => (g a ha).2.1 y hy]; rfl,
    mapM_range fun y hy => by rw [kitOf_eq h, total_range fun a ha => (g a ha).2.2 y hy]]
  refine ⟨hK.forall₂, hx.kits.forall₂, ⟨?_, fun c hc => ?_⟩, ?_⟩
  · refine List.ext_getElem (by simp [owned, hx.coins.1]) fun i h1 h2 => ?_
    have hi : i < count o 2 := by simpa using h2
    simp only [owned, List.getElem_map, List.getElem_range]
    exact (hx.coins.2 i _).trans (full (by unfold macsAt; omega) fun a => lens_coin p a hi).1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    exact (full (by have := List.mem_range.1 hi; unfold macsAt; omega) fun a => lens_coin p a (List.mem_range.1 hi)).2
  · rw [show owned r.val = _ from hr]; simp only [List.map_map]; rfl
omit W h f in
theorem adds_all : Adds := fun _ _ hX _ m h => ⟨enrolled_at hX.words h m, fun _ f => ⟨add_at hX.words h f m, fun a _ => sent_bytes_spec hX.words h f a⟩⟩

end Refine.OutsideTables.Proof
