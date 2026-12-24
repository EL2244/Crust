import Refine.Freshet.Statement.Prepare.SoundRun
import Refine.Freshet.Proof.Prepare.Lives
import Refine.Freshet.Witness.Calls.Bodies
import Refine.Freshet.Witness.Control
import Refine.RangeKeys.Proof.SoundSteps
/-! # Three honest parties of four, zero tables and marked digests -/
noncomputable section
namespace Refine.Freshet.Whole.Trio
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label first drawnVec used padBytes)
open Refine.Nilas.Code (value value_ok)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen numbers Expands)
open Refine.RangeKeys.Witness (zeros_len cut_zeros take_zeros drop_zeros zeros_add cut_past keyOfParty Nil nil_nil nil_zeros nil_ofFn nil_flatten
  Reach reach_pure reach_sample slice_of)
open Refine.Freshet.Prepare.Witness (one)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)

theorem seed_exists : ∃ ρ : Rho, Expands (.ofFn ρ ++ zeros 1920) := by
  obtain ⟨l, e⟩ := Refine.Nilas.Signs.seed_expands
  generalize Refine.Nilas.Signs.seed = ρ at l e
  have (r : Bytes) : (Fips204.pkDecode Fips204.ml65 (ρ ++ r)).1 = ρ := by
    rw [Fips204.pkDecode_form]; exact List.take_left' l
  exact ⟨fix 32 ρ, by rwa [ofFn_fix 32 ρ l, Expands, this]⟩
/-- A seed on which ExpandA ends. -/
def ρ0 : Rho := seed_exists.choose
def full : Bytes := .ofFn fun _ : Fin 270336 => 255
/-- The bytes of G. The first byte of a digest names its label, and the second names the dealer of a header. -/
def said (l x : Bytes) : Bytes :=
  if l = label "freshet/rho" then .ofFn ρ0 else if l = label "freshet/draw" then full
  else if l = label "freshet/header" then [1, x[64]!] else if l = label "freshet/digests" then [2]
  else if l = label "freshet/deal" then [3] else if l = label "freshet/plan" then [4] else []
def loud : Oracles := ⟨{ Refine.RangeKeys.Witness.quiet with
  g := fun l x i => (said l x)[i]!, gq := fun l x => (fix 64 (said l x), 0) }, fun _ _ => 0⟩
theorem loud_lengths : Refine.RangeKeys.Code.Lengths loud.toRange :=
  let L := Refine.RangeKeys.Witness.quiet_lengths
  ⟨L.kemKey, L.encaps, L.decaps, L.keys, L.once, L.made, L.full, L.taken⟩
/-- The label gives zeros. -/
abbrev Mute (s : String) : Prop := label s ≠ label "freshet/rho" ∧ label s ≠ label "freshet/draw" ∧
  label s ≠ label "freshet/header" ∧ label s ≠ label "freshet/digests" ∧ label s ≠ label "freshet/deal" ∧ label s ≠ label "freshet/plan"
theorem said_mute {s : String} (h : Mute s) (x : Bytes) : said (label s) x = [] := by
  rw [said, if_neg h.1, if_neg h.2.1, if_neg h.2.2.1, if_neg h.2.2.2.1, if_neg h.2.2.2.2.1, if_neg h.2.2.2.2.2]
theorem bytes_mute (s : String) (h : Mute s := by decide) : ∀ x n, bytesG loud s x n = zeros n := fun x n => by
  rw [bytesG, show loud.g (label s) x = fun i => (said (label s) x)[i]! from rfl, said_mute h]
  exact Refine.RangeKeys.Witness.first_zero n
theorem vals_loud (s : String) (x : Bytes) (h n : ℕ) : valsG loud s x h n = .replicate n 0 := Prepare.Witness.vals_quiet s x h n
theorem first_get (y : Bytes) (n : ℕ) : first (y[·]!) (y.length + n) = y ++ zeros n :=
  List.ext_getElem (by simp [first]) fun i h _ => by
    by_cases c : i < y.length
    · simp [first, c]
    · simp [first, c, List.getElem_append, zeros]
/-- The digest of the header of dealer i, of digests of key lots, of the deal and of the plan. -/
def hd (i : ℕ) : Bytes := [1, Fin.ofNat 256 i] ++ zeros 62
def c0 : Bytes := [2] ++ zeros 63
def d0 : Bytes := [3] ++ zeros 63
def p0 : Bytes := [4] ++ zeros 63
theorem header_loud (x : Bytes) : bytesG loud "freshet/header" x 64 = ([1, x[64]!] : Bytes) ++ zeros 62 := by
  rw [bytesG, show loud.g _ x = fun i => (said (label "freshet/header") x)[i]! from rfl, said, if_neg (by decide), if_neg (by decide), if_pos rfl]
  exact first_get [1, x[64]!] 62
theorem at64 (i : ℕ) (x : Bytes) : (zeros 64 ++ le 1 i ++ x)[64]! = Fin.ofNat 256 i := by
  rw [List.append_assoc, Refine.RangeKeys.append_get!, zeros_len, if_neg (by omega), show le 1 i = [Fin.ofNat 256 i] by simp [le]]; rfl
theorem headerDig_loud (i : ℕ) (x : Bytes) : headerDig loud (zeros 64) i x = hd i := by rw [headerDig, header_loud, at64, hd]
theorem digests_loud (x : Bytes) : bytesG loud "freshet/digests" x 64 = c0 := by
  rw [bytesG, show loud.g _ x = fun i => (said (label "freshet/digests") x)[i]! from rfl, said, if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rfl]
  exact first_get [2] 63
theorem deal_loud (x : Bytes) : bytesG loud "freshet/deal" x 64 = d0 := by
  rw [bytesG, show loud.g _ x = fun i => (said (label "freshet/deal") x)[i]! from rfl, said, if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_pos rfl]
  exact first_get [3] 63
theorem plan_loud (x : Bytes) : bytesG loud "freshet/plan" x 64 = p0 := by
  rw [bytesG, show loud.g _ x = fun i => (said (label "freshet/plan") x)[i]! from rfl, said, if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  exact first_get [4] 63
theorem rho_loud (x : Bytes) : fix 32 (bytesG loud "freshet/rho" x 32) = ρ0 := by
  rw [bytesG, show loud.g _ x = fun i => (said (label "freshet/rho") x)[i]! from rfl, said, if_pos rfl]
  have := first_get (.ofFn ρ0) 0
  rw [List.length_ofFn] at this
  rw [this, zeros, List.replicate_zero, List.append_nil, fix_ofFn]
theorem verify_loud {n : ℕ} {k m σ : Bytes} (h : σ.length ≤ 4627) : loud.verify n k m σ = true := decide_eq_true h

variable [Lock]
theorem coords_exist : ∃ c : F →ₗ[Fq] (Fin 9 → Fq), (∀ y, ofVals (.ofFn (c y)) 0 = y) ∧ Surjective c := by
  let φ : (Fin 9 → Fq) →ₗ[Fq] F := Fintype.linearCombination Fq fun k : Fin 9 => U ^ k.val
  have e (v : Fin 9 → Fq) : ofVals (.ofFn v) 0 = φ v := by
    rw [ofVals, Fintype.linearCombination_apply, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.zero_add, Refine.RangeKeys.Bridge.ofFn_get, Algebra.smul_def]
    exact congrArg (· * _) ((map_natCast (algebraMap Fq F) (v k).val).symm.trans (congrArg _ (ZMod.natCast_zmod_val (v k))))
  have onto : Surjective φ := fun y => by
    obtain ⟨a, ha, rfl⟩ := Lock.onto y
    refine ⟨fun k => a.val[k.val]!.val, (e _).symm.trans (Finset.sum_congr rfl fun k hk => ?_)⟩
    have hk := Finset.mem_range.1 hk
    rw [Nat.zero_add, show k = (⟨k, hk⟩ : Fin 9).val from rfl, Refine.RangeKeys.Bridge.ofFn_get, ZMod.val_natCast, Nat.mod_eq_of_lt (ha k hk)]
  have b : Bijective φ := onto.bijective_of_nat_card_le (by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_eq_fintype_card (α := F)]; exact fieldExists.2.ge)
  exact ⟨(LinearEquiv.ofBijective φ b).symm, fun y => (e _).trans ((LinearEquiv.ofBijective φ b).apply_symm_apply y),
    (LinearEquiv.ofBijective φ b).symm.surjective⟩
def sh0 : prepare.shape.Shape := ⟨Refine.Nilas.Witness.vecOf [1], 0#u64, 1#usize, 1#usize, 0#usize, 0#usize, 0#u8⟩
omit [Lock] in
theorem shape0 : shapeOf sh0 = one := by
  have := usize_big
  rw [shapeOf, sh0, Refine.Nilas.Witness.vecOf_bytes (by simp; omega)]; rfl
/-- Four parties, of which the last is corrupt and silent, and one session with one view. The identity keys sign with a fixed string. -/
@[reducible] def trio : Setting where
  s := ⟨4⟩
  C := {3}
  row := ⟨1, [1, 7], [1, 3], [1, 7, 49, 346, 519], [1, 7, 49, 160], 13, 78713⟩
  K := 1
  U := 1
  sh _ := sh0
  spareNonces := 0
  spareKeys := 0
  coords := coords_exist.choose
  frame := 0
  domain := arr 32#usize 0
  lasting _ := arr 32#usize 0
  SK := Unit
  keygen := (unif (Fin 4)).map fun i => (keyOfParty i, ())
  sign _ _ := .pure (zeros 3309)
  O := loud
  X := calls
theorem trio_ok (h : Wide) : trio.Ok :=
  ⟨h, ⟨le_rfl, show 4 ≤ 128 by decide⟩, show ({3} : Finset (Fin 4)).card = Spec.Setting.f ⟨4⟩ by decide, ⟨le_rfl, le_rfl⟩,
    ⟨show 13 = Spec.Setting.bits ⟨4⟩ by decide, rfl, rfl, rfl, show [1, 7, 49, 160] = [1, 7, 49, Spec.Setting.last ⟨4⟩] by decide⟩, fun _ => by
    dsimp only; rw [shape0]; exact ⟨Prepare.Witness.one_fits (ρ := 0), rfl, fun _ _ => rfl⟩, coords_exist.choose_spec.1,
    coords_exist.choose_spec.2, loud_lengths, fun _ _ => Nat.two_pow_pos 32, calls_run⟩
/-- All coins and answers are zero, and the draws give zero vectors. -/
def T0 : trio.Table
  | .h _ => 0 | .g (.table ..) => 0 | .g (.digest _) => 0 | .g (.mult _) => 0 | .g (.tag ..) => fun _ => 0 | .g (.check ..) => 0 | .g (.key ..) => 0
  | .g (.salt ..) => 0 | .g (.pad ..) => 0 | .commit .. => 0 | .draw .. => (fun _ => 255, 0) | .list .. => 0 | .salt .. => 0 | .root .. => 0
  | .header .. => 0 | .weights .. => ⟨0, 0⟩ | .tab .. => 0 | .coins .. => ⟨0, 0, 0, 0, 0, 0, 0⟩
def a0 : Rho × Mat := (ρ0, 0)
def k0 (i : Fin 4) : Bytes × Unit := (keyOfParty i, ())
def R0 : Fresh trio := ⟨0, 0, 0, 0, 0, 0, 0⟩
def κ0 : Fin trio.U := ⟨0, Nat.one_pos⟩
theorem k0_drawn (i : Fin 4) : k0 i ∈ trio.keygen.support :=
  (PMF.mem_support_map_iff ..).2 ⟨i, PMF.mem_support_uniformOfFintype i, rfl⟩
theorem R0_drawn : R0 ∈ (Fresh.law trio).support := by
  simp only [Fresh.law, Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype, true_and]
  exact ⟨_, _, _, _, _, _, _, rfl⟩

end Refine.Freshet.Whole.Trio
