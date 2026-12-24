import Refine.RimeWider.Proof.Keygen.Fifth.Masks
/-! # The masked contributions, and the test of the coins -/
noncomputable section
namespace Refine.RimeWider.Late
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (word_set word_at get_set slice_index vec_index allRed_of word_lt unpackAt_lt)

theorem branch_ok {T : Type} (a : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : Res T) = ok (.Continue a) := rfl
theorem branch_err {T : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res T) = ok (.Break (.Err e)) := rfl
theorem err_out (T : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
theorem under_of {m n : ℕ} {v : List Poly} (hl : n ≤ v.length) (h : ∀ p < 256 * n, word v p < m) : AllUnder m v n :=
  ⟨hl, fun l hl j hj => word_at v l j hj ▸ h _ (by omega)⟩
theorem packed_len (w n : ℕ) (f : ℕ → ℕ) : (packed w n f).length = 32 * w * n := AllLive.Tie.packed_length w n f
theorem packed_same {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n * 256, f i = g i) : packed w n f = packed w n g := AllLive.Tie.packed_congr h
/-- The entry of a list of parties' values for party j. -/
theorem parties_get {α β : Type} [Inhabited α] {v : List α} {f : α → β} {ρ : Row} {g : ℕ → β} (h : v.map f = ρ.parties.map g) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ ρ.N) : j - 1 < v.length ∧ f v[j - 1]! = g j := by
  have hl : v.length = ρ.N := by simpa [Row.parties] using congrArg List.length h
  have k := congrArg (·[j - 1]?) h
  simp only [Row.parties, List.getElem?_map, List.getElem?_eq_getElem (show j - 1 < v.length by omega),
    List.getElem?_range' (show j - 1 < ρ.N by omega), Option.map_some, Option.some.injEq] at k
  exact ⟨by omega, by rw [getElem!_pos v _ (by omega), k]; congr 1; omega⟩

/-- The first party of a list that fails a test, or 0. -/
def firstBad (l : List ℕ) (P : ℕ → Prop) : ℕ := (l.find? (¬ P ·)).getD 0
theorem blame_bad (ρ : Row) (P : ℕ → Prop) :
    blame ρ.parties P = if firstBad ρ.parties P = 0 then .ok () else .error (.party (firstBad ρ.parties P)) :=
  blame_first (zero_not_party ρ) P
/-- The masked fraction and image of the sum σ. -/
def masked (φ : Fns) (w : Run) (salt rho : Bytes) (σ : Pair) : Bytes :=
  let sign (j : ℕ) : ℤ := if w.i < j then 1 else -1
  packed w.d.ρ.grid 11 (fun p => ((coef σ p + (w.others.map fun j => sign j * num (maskOf φ w salt j) (2 * p) 2).sum) %
    2 ^ w.d.ρ.grid).toNat) ++
  packed 23 6 (entry ((2 ^ w.d.ρ.grid : Fq)⁻¹ • image (φ.mat rho) σ + (w.others.map fun j => sign j • tens 6 (maskOf φ w salt j) 5632).sum))

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : keygen.KeyGen} {w : Run}
include hX
theorem contribution_spec {n : ℕ} (h : Core φ x w n) (hn : 2 ≤ n) (salt : Array U8 64#usize) (rho : Array U8 32#usize) :
    let l := (w.held φ).filter (w.d.ρ.Deals φ w.i); let f m := piece φ w.d.ρ (w.seeds m) (bytes salt.val) m
    keygen.KeyGen.contribution { x with salt := salt, rho := rho } ⦃ r => ((∀ m ∈ l, (f m).isSome) ∧ ∃ v, r = .Ok v ∧
      bytes v.val = masked φ w (bytes salt.val) (bytes rho.val) (l.map fun m => (f m).getD 0).sum) ∨
      (¬ ∀ m ∈ l, (f m).isSome) ∧ r = .Err .Nobody ⦄ := by
  intro l f
  have big := usize_big
  have T := tame h.setup.row.listed
  have ⟨_, _, _, _, _, eg⟩ := h.setup.row.sizes
  have hg : x.s.row.grid.val ≤ 10 := by have := T.grid; omega
  unfold keygen.KeyGen.contribution
  refine spec_bind (dealt_spec hX h salt rho) ?_
  rintro ⟨dealt, good⟩ ⟨y, hy, sy, g1, g2⟩
  show WP.spec (if good = true then _ else _) _
  split
  case isFalse c => exact (spec_ok _).2 (.inr ⟨fun k => c (g1.2 k), rfl⟩)
  rename_i c
  rw [← g2 c]
  dsimp only
  refine spec_bind (parted_spec _ hg dealt hy fun p => (sy p).trans (by norm_num)) ?_
  rintro ⟨fr, li⟩ ⟨l1, l2, val⟩
  dsimp only at l1 l2 val
  refine spec_bind (hX.matrix rho) ?_
  rintro ⟨m, ok'⟩ ⟨hm, -⟩
  refine spec_bind (image_spec hm _ (by rw [deref_val, l2]) (by rw [deref_val]; exact allRed_of l2.ge fun p hp => (val p hp).2.1))
    fun img ⟨i1, i2, i3⟩ => ?_
  rw [deref_val, image_of (y := y) fun p hp => (val p hp).2.2] at i3
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (mask_spec hX h hn salt rho _ _ (coef y) l1 (fun p hp => by rw [← eg]; exact (val p hp).1) ⟨i1, i2⟩) ?_
  rintro ⟨f', z'⟩ ⟨a1, a2, a3, a4, a5⟩
  refine spec_bind (fraction_len_spec h.setup.row) fun a ea => spec_bind IMAGE_spec fun i ei => ?_
  step as ⟨len, el⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ len rfl) fun v ⟨ev, _⟩ => spec_bind (wiped_new_spec _ _) fun out eo => ?_
  have lo : out.val.length = 352 * w.d.ρ.grid + 4416 := by rw [eo, ev, List.length_replicate]; omega
  have p0 : (0 : ℤ) < 2 ^ w.d.ρ.grid := by positivity
  have e1 : packed w.d.ρ.grid 11 (word f'.val) = packed w.d.ρ.grid 11 fun p => ((coef y p + (w.others.map fun j =>
      (if w.i < j then 1 else -1 : ℤ) * num (maskOf φ w (bytes salt.val) j) (2 * p) 2).sum) % 2 ^ w.d.ρ.grid).toNat :=
    packed_same fun p hp => by rw [← a2 p hp]; rfl
  have first : (if (x.s.row.grid != 0#u32) = true then do
        let s7 ← pack.put (alloc.vec.Vec.deref (⟨f'⟩ : alloc.vec.Vec Poly)) x.s.row.grid out.slice 0#usize
        ok ((⟨z'⟩ : alloc.vec.Vec Poly), (⟨s7⟩ : alloc.vec.Vec U8))
      else ok (⟨z'⟩, out)) ⦃ u o => u.val = z'.val ∧ o.val.length = out.val.length ∧
        (bytes o.val).take (352 * w.d.ρ.grid) = packed w.d.ρ.grid 11 (word f'.val) ⦄ := by
    split
    · rename_i k
      have k : 1 ≤ x.s.row.grid.val := by have := bne_iff_ne.1 k; scalar_tac
      have lf : (alloc.vec.Vec.deref (⟨f'⟩ : alloc.vec.Vec Poly)).val = f'.val := deref_val _
      refine spec_bind (put_spec _ _ _ _ k (by omega) ?_ (by rw [lf, a1]; show _ ≤ out.val.length; simp; omega)) fun s ⟨s1, s2⟩ => ?_
      · rw [lf, a1, eg]
        refine under_of a1.ge fun p hp => ?_
        have := Int.emod_lt_of_pos (coef y p + (w.others.map fun j =>
          (if w.i < j then 1 else -1 : ℤ) * num (maskOf φ w (bytes salt.val) j) (2 * p) 2).sum) p0
        rw [← a2 p hp] at this; exact_mod_cast this
      · rw [lf, a1, eg] at s1 s2
        have pl := packed_len w.d.ρ.grid 11 (word f'.val)
        refine (spec_ok _).2 ⟨rfl, ?_, ?_⟩
        · have := congrArg List.length s1
          simp only [bytes_length, List.length_append, List.length_take, List.length_drop] at this
          show s.val.length = out.slice.val.length
          omega
        · show (bytes s.val).take _ = _
          rw [s1]; simp only [show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append]
          exact List.take_left' (by omega)
    · rename_i k
      have k : w.d.ρ.grid = 0 := by rw [← eg]; simp at k; scalar_tac
      refine (spec_ok _).2 ⟨rfl, rfl, ?_⟩
      rw [k]; exact (List.eq_nil_of_length_eq_zero (by rw [packed_len])).symm
  refine spec_bind first ?_
  rintro ⟨u, o⟩ ⟨u1, o1, o2⟩
  have lu : (alloc.vec.Vec.deref u).val = z'.val := by rw [deref_val, u1]
  refine spec_bind (put_spec _ 23#u32 o.slice a (by simp) (by simp) ?_ (by rw [lu, a3]; show _ ≤ o.val.length; simp; omega)) fun s ⟨s1, s2⟩ => ?_
  · rw [lu, a3]; exact ⟨a4.1, fun k hk j hj => (a4.2 k hk j hj).trans (by decide)⟩
  rw [lu, a3] at s1
  refine (spec_ok _).2 (.inl ⟨g1.1 c, _, rfl, ?_⟩)
  show bytes s.val = _
  have pl := packed_len 23 6 (word z'.val)
  have e2 : packed 23 6 (word z'.val) = packed 23 6 (entry (fqs 6 z'.val)) := packed_same fun p hp => (entry_fqs a4 hp).symm
  rw [s1, ea, List.drop_eq_nil_of_le (by rw [bytes_length]; show o.val.length ≤ _; simp only [show (23#u32).val = 23 from rfl]; omega),
    List.append_nil]
  show (bytes o.val).take _ ++ packed 23 6 _ = _
  rw [o2, e1, e2, a5]
  show _ ++ packed 23 6 (entry (fqs 6 img.val + _)) = _
  rw [i3, eg]; rfl

theorem false_coin_spec (v : Values) (h : Ready φ x w 4 v.val) : keygen.KeyGen.false_coin x v ⦃ j => j.val = firstBad w.d.ρ.parties fun j =>
    φ.H "coin-commitment" [w.d.did φ, le 2 j, (w.body φ 1 j).drop 64, w.body φ 4 j] = (w.body φ 1 j).take 64 ⦄ := by
  have ⟨_, _, eN, _⟩ := h.core.setup.row.sizes
  have hN := (tame h.core.setup.row.listed).sizes.2.2.1
  have ⟨c1, c2⟩ := h.core.coins (by omega)
  unfold keygen.KeyGen.false_coin keygen.KeyGen.false_coin_loop
  step as ⟨b, hb⟩
  refine first_loop _ _ w.d.ρ.N b (by omega) ?_ ?_
  · intro j it it' f h1 h2 e
    simp only [keygen.KeyGen.false_coin_loop.body, e, bind_tc_ok, Std.lift, whole_array, slice_ne]
    show WP.spec (if f = 0#u16 then _ else _) _
    split
    case isFalse c => exact (spec_ok _).2 (by rw [if_neg (fun k => c (by have := k.1; scalar_tac))])
    rename_i c
    have w16 := wide16 j
    step as ⟨a, ha⟩
    have ea : a.val = j.val - 1 := by omega
    have ⟨k1, k2⟩ := parties_get c1 h1 h2
    have ⟨k3, k4⟩ := parties_get c2 h1 h2
    have ⟨k5, _⟩ := h.closed.get (mem_parties.2 ⟨h1, h2⟩)
    refine spec_bind (vec_index x.cts_of a (by omega)) fun ct ec => ?_
    refine spec_bind (slice_index v a (by rw [h.closed.length]; omega)) fun cn en => ?_
    refine spec_bind (hX.coin _ j _ _) fun again eg => spec_bind (vec_index x.coins a (by omega)) fun cm em => ?_
    rw [deref_val, deref_val, ec, en, ea, k4, k5, h.core.setup.did] at eg
    rw [ea] at em
    have iff : again.val = cm.val ↔ φ.H "coin-commitment" [w.d.did φ, le 2 j.val, (w.body φ 1 j.val).drop 64, w.body φ 4 j.val] =
        (w.body φ 1 j.val).take 64 := by rw [← bytes_inj, eg, em, k2]; rfl
    simp only [Array.val_to_slice, iff, c]
    split <;> rename_i k <;> simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at k <;> simp [k]
  · intro it it' f e
    simp only [keygen.KeyGen.false_coin_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
end Refine.RimeWider.Late
