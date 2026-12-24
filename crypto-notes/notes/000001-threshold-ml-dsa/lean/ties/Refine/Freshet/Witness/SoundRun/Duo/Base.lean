import Refine.Freshet.Witness.SoundRun.Base
/-! # Two sessions of three honest parties, with digests that read the name of the session -/
noncomputable section
namespace Refine.Freshet.Whole.Duo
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
open Trio (ρ0 full first_get hd c0 coords_exist sh0 shape0 a0 k0)

/-- The name of session κ, which is also the life that the corrupt party shows in it. -/
def tag (κ : Fin 2) : Fin 256 := κ.castLE (by decide)
def sid (κ : Fin 2) : Bytes := .replicate 64 (tag κ)
def lives (κ : Fin 2) : Bytes := zeros 192 ++ sid κ
theorem sid_len (κ : Fin 2) : (sid κ).length = 64 := List.length_replicate
theorem sid_inj {κ κ' : Fin 2} (h : sid κ = sid κ') : κ = κ' :=
  Fin.castLE_injective _ ((List.replicate_inj.1 h).2.resolve_left (by decide))
/-- The bytes of G. The first byte of a digest names its label, and the second names the dealer of a header or the session of a decision. -/
def said (l x : Bytes) : Bytes :=
  if l = label "freshet/rho" then .ofFn ρ0 else if l = label "freshet/draw" then full
  else if l = label "freshet/header" then [1, x[64]!] else if l = label "freshet/digests" then [2]
  else if l = label "freshet/deal" then [3, x[0]!] else if l = label "freshet/plan" then [4, x[1]!]
  else if l = label "freshet/session" then x.drop 288 else if l = label "freshet/join" then x else []
def loud : Oracles := ⟨{ Refine.RangeKeys.Witness.quiet with
  g := fun l x i => (said l x)[i]!, gq := fun l x => (fix 64 (said l x), 0) }, fun _ _ => 0⟩
theorem loud_lengths : Refine.RangeKeys.Code.Lengths loud.toRange :=
  let L := Refine.RangeKeys.Witness.quiet_lengths
  ⟨L.kemKey, L.encaps, L.decaps, L.keys, L.once, L.made, L.full, L.taken⟩
/-- The label gives zeros. -/
abbrev Mute (s : String) : Prop := label s ≠ label "freshet/rho" ∧ label s ≠ label "freshet/draw" ∧
  label s ≠ label "freshet/header" ∧ label s ≠ label "freshet/digests" ∧ label s ≠ label "freshet/deal" ∧ label s ≠ label "freshet/plan" ∧
  label s ≠ label "freshet/session" ∧ label s ≠ label "freshet/join"
theorem said_mute {s : String} (h : Mute s) (x : Bytes) : said (label s) x = [] := by
  rw [said, if_neg h.1, if_neg h.2.1, if_neg h.2.2.1, if_neg h.2.2.2.1, if_neg h.2.2.2.2.1, if_neg h.2.2.2.2.2.1, if_neg h.2.2.2.2.2.2.1,
    if_neg h.2.2.2.2.2.2.2]
theorem bytes_said (s : String) (x : Bytes) (n : ℕ) : bytesG loud s x n = first ((said (label s) x)[·]!) n := rfl
theorem bytes_mute (s : String) (h : Mute s := by decide) : ∀ x n, bytesG loud s x n = zeros n := fun x n => by
  rw [bytes_said, said_mute h]
  exact Refine.RangeKeys.Witness.first_zero n
theorem first_take (y z : Bytes) : first ((y ++ z)[·]!) y.length = y :=
  List.ext_getElem (by simp [first]) fun i h c => by simp [first, List.getElem?_append_left c, c]
/-- The digests of the deal and of the plan in session κ. -/
def d0 (κ : Fin 2) : Bytes := [3, tag κ] ++ zeros 62
def p0 (κ : Fin 2) : Bytes := [4, tag κ] ++ zeros 62
theorem p0_inj {κ κ' : Fin 2} (h : p0 κ = p0 κ') : κ = κ' := Fin.castLE_injective _ (List.cons.inj (List.cons.inj h).2).1
theorem header_loud (x : Bytes) : bytesG loud "freshet/header" x 64 = ([1, x[64]!] : Bytes) ++ zeros 62 := by
  rw [bytes_said, said, if_neg (by decide), if_neg (by decide), if_pos rfl]
  exact first_get [1, x[64]!] 62
theorem at64 (κ : Fin 2) (i : ℕ) (x : Bytes) : (sid κ ++ le 1 i ++ x)[64]! = Fin.ofNat 256 i := by
  rw [List.append_assoc, Refine.RangeKeys.append_get!, sid_len, if_neg (by omega), show le 1 i = [Fin.ofNat 256 i] by simp [le]]; rfl
theorem headerDig_loud (κ : Fin 2) (i : ℕ) (x : Bytes) : headerDig loud (sid κ) i x = hd i := by rw [headerDig, header_loud, at64, hd]
theorem digests_loud (x : Bytes) : bytesG loud "freshet/digests" x 64 = c0 := by
  rw [bytes_said, said, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  exact first_get [2] 63
theorem deal_loud (κ : Fin 2) (x y : Bytes) : bytesG loud "freshet/deal" (sid κ ++ x ++ y) 64 = d0 κ := by
  rw [bytes_said, said, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  exact first_get [3, tag κ] 62
theorem plan_loud (κ : Fin 2) (x : Bytes) : bytesG loud "freshet/plan" (d0 κ ++ x) 64 = p0 κ := by
  rw [bytes_said, said, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  exact first_get [4, tag κ] 62
theorem session_loud (κ : Fin 2) {x : Bytes} (h : x.length = 96) (y : Bytes) : bytesG loud "freshet/session" (x ++ lives κ ++ y) 64 = sid κ := by
  rw [bytes_said, said, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_pos rfl, lives, ← List.append_assoc, List.append_assoc _ (sid κ), List.drop_left' (by rw [List.length_append, h, zeros_len]), ← sid_len κ]
  exact first_take ..
theorem join_loud (κ : Fin 2) (x y : Bytes) : bytesG loud "freshet/join" (sid κ ++ x ++ y) 64 = sid κ := by
  rw [bytes_said, said, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rfl, List.append_assoc, ← sid_len κ]
  exact first_take ..
theorem rho_loud (x : Bytes) : fix 32 (bytesG loud "freshet/rho" x 32) = ρ0 := by
  rw [bytes_said, said, if_pos rfl]
  have := first_get (.ofFn ρ0) 0
  rw [List.length_ofFn] at this
  rw [this, zeros, List.replicate_zero, List.append_nil, fix_ofFn]
theorem verify_loud {n : ℕ} {k m σ : Bytes} (h : σ.length ≤ 4627) : loud.verify n k m σ = true := decide_eq_true h

variable [Lock]
/-- Four parties, of which the last is corrupt and silent, and two sessions of one shape with one view. The identity keys sign with a fixed string. -/
@[reducible] def duo : Setting where
  s := ⟨4⟩
  C := {3}
  row := ⟨1, [1, 7], [1, 3], [1, 7, 49, 346, 519], [1, 7, 49, 160], 13, 78713⟩
  K := 1
  U := 2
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
theorem duo_ok (h : Wide) : duo.Ok := let t := Trio.trio_ok h
  ⟨h, t.size, t.corrupt, t.keys, t.row, fun _ => by
    dsimp only; rw [shape0]; exact ⟨Prepare.Witness.one_fits (ρ := 0), rfl, fun _ _ => rfl⟩, t.coords, t.onto, loud_lengths,
    fun _ _ => Nat.two_pow_pos 32, calls_run⟩
/-- All coins and answers are zero, and the draws give zero vectors. -/
def T0 : duo.Table
  | .h _ => 0 | .g (.table ..) => 0 | .g (.digest _) => 0 | .g (.mult _) => 0 | .g (.tag ..) => fun _ => 0 | .g (.check ..) => 0 | .g (.key ..) => 0
  | .g (.salt ..) => 0 | .g (.pad ..) => 0 | .commit .. => 0 | .draw .. => (fun _ => 255, 0) | .list .. => 0 | .salt .. => 0 | .root .. => 0
  | .header .. => 0 | .weights .. => ⟨0, 0⟩ | .tab .. => 0 | .coins .. => ⟨0, 0, 0, 0, 0, 0, 0⟩
def R0 : Fresh duo := ⟨0, 0, 0, 0, 0, 0, 0⟩
theorem R0_drawn : R0 ∈ (Fresh.law duo).support := by
  simp only [Fresh.law, Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype, true_and]
  exact ⟨_, _, _, _, _, _, _, rfl⟩

end Refine.Freshet.Whole.Duo
