import Rime.Counted.Proof.Bytes.Keep
import Rime.Counted.Proof.Bytes.Pack
import Rime.Counted.Proof.Bytes.Ways
open Cost
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Prog)
open Rime.Shake (moveString)
open Cost.Data (code)
open Rime.Counted.Strings
open Rime.Counted.Library.Programs (Routes)
open scoped ENNReal
variable (x : Caps)

theorem reading_made : Made (2 ^ 15) fun c => ∀ E, x.ρ ∈ Rime.rows → ∀ (z : Ora x.T) (o : B x.L), (∀ rho, z ≠ .a rho) →
    Ev E (pair (code z) (code o)) (x.C.reading (Whole.stream o) z) exact c (readWork z) :=
  Made.imp (Made.when (H := x.ρ ∈ Rime.rows) fun h => reading_at h) fun _ H E h z o n => H h E z _ (pack o.bytes) n (shows_pack o) (by
    have := Witness.reach_le x h; rw [size_pack, Encoding.bytes_length]; omega)
theorem pack_made : Made (2 ^ 14) fun c => ∀ E, x.ρ ∈ Rime.rows → ∀ g i d (r : Dig × Masked.Wraps x.ρ),
    Ev E (code r) (Whole.packMasked (W := x.W) (.commit g i d) r) (sized (cmBits x)) c 752000000 :=
  Made.imp (Made.when (H := x.ρ ∈ Rime.rows) fun h => pack_at h) fun _ H E h => H h E
theorem image_made : Made (2 ^ 14) fun c => ∀ E, x.ρ ∈ Rime.rows → ∀ V i si (r : Dig × (Fin (dealtBy i).length → Wide)),
    Ev E (code r) (Whole.packPt (G := x.G) (.image V i si) r) (sized (2 ^ 18)) c 35000000 :=
  Made.imp (Made.when (H := x.ρ ∈ Rime.rows) fun h => image_at h) fun _ H E h => H h E
theorem move_one (h : x.ρ ∈ Rime.rows) (y : Bytes) : moveString x.C 1 y = y := move_none y

def WayCert {Z : Type} {V : Z → Type} (s : ℕ) (W : Ghost x → Fees → Port Z V) (route : (z : Z) → Own x (V z)) : Prop :=
  Made s fun c => ∀ E φ [Lends E x φ] θ t, Pays φ t → Ways E (W θ φ) (piecePort θ (most x φ) t) route c
theorem most_ge (φ : Fees) : φ.β + 2 ^ 24 ≤ most x φ ∧ 2 ^ 24 ≤ most x φ := by unfold most; omega
theorem box_way (spare : Bool) : WayCert x (2 ^ 22) lowPort (boxWay x spare) :=
  Made.imp (Made.when (H := x.ρ ∈ Rime.rows) fun h => box_at h spare) fun _ H E φ L θ t P => H L.row E φ t θ _ P (most_ge x φ).1
theorem side_way : WayCert x (2 ^ 22) sidePort (sideWay x) :=
  Made.imp (Made.when (H := x.ρ ∈ Rime.rows) side_at) fun _ H E φ L θ t P => H L.row E φ t θ _ P (most_ge x φ).1
theorem key_way : WayCert x (2 ^ 14) (fun _ => keyPort x) (keyWay x) :=
  Made.imp (Made.when (H := x.ρ ∈ Rime.rows) key_at) fun _ H E φ L θ t P => H L.row E φ t θ _ P (most_ge x φ).2
theorem pair_way : WayCert x (2 ^ 10) (fun _ => seedPort x) (pairWay x) :=
  Made.imp pair_at fun _ H E φ L θ t P => H E φ t θ _ P (most_ge x φ).2 (by have := L.caps; omega)
theorem fips_way : WayCert x (2 ^ 22) (fun _ => fipsPort) fun y => oraWay x false (.f y) :=
  Made.imp (Made.when (H := x.ρ ∈ Rime.rows) fips_at) fun _ H E φ L θ t P => H L.row E φ t θ _ P (most_ge x φ).1

theorem WayCert.way {Z : Type} {V : Z → Type} {s : ℕ} {W : Ghost x → Fees → Port Z V} {route : (z : Z) → Own x (V z)}
    (h : WayCert x s W route) : Way x W route (s + 2 ^ 8) wayRates wayCell := keep_way h
theorem boxWay_at (spare : Bool) : BoxWay x spare (2 ^ 22 + 2 ^ 8) wayRates wayCell := (box_way x spare).way
theorem sideWay_at : SideWay x (2 ^ 22 + 2 ^ 8) wayRates wayCell := (side_way x).way
theorem keyWay_at : KeyWay x (2 ^ 14 + 2 ^ 8) wayRates wayCell := (key_way x).way
theorem pairWay_at : PairWay x (2 ^ 10 + 2 ^ 8) wayRates wayCell := (pair_way x).way
theorem fipsWay_at : FipsWay x (2 ^ 22 + 2 ^ 8) wayRates wayCell := (fips_way x).way
end Rime.Counted
