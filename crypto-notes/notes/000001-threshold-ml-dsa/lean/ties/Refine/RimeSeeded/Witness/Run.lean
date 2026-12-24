import Refine.RimeSeeded.Witness.Toy
import Refine.Rime.Witness.Run
import Refine.RimeSeeded.Proof.LoadModel
import Refine.RimeSeeded.Proof.CheckModel
import Refine.RimeSeeded.Proof.KeygenForms
import Refine.RimeSeeded.Proof.SessionModel
import Refine.RimeSeeded.Proof.Combine
/-! # An honest run of the model at toy functions, from key generation and a repair to a signature

SHAKE128 gives zeros, so A = 0. SHAKE256 gives one stream, but on inputs of 104 bytes, which name identity keys. F makes
each piece and the noise of each estimate zero, gives 0 for coins, 1 for masks, and 255 else. Any signer set signs. -/
noncomputable section
namespace Rime.Tie.Seeded.Witness
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Classical Common Finset Rime.Tie.Seeded.Signing
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Values)
open Rime.Tie.Witness (challenge ball_stream choose_some)
open Rime.Tie.Witness.Whole (pieceByte hide_twice spread_sum cells_zero combines)
export Rime.Tie.Witness.Whole (spread)
export Rime.Tie.Seeded.Signing (valuesAt acceptsAt responseAt paddedAt pickAt muAt fipsAt masksAt sessionAt signAt opensAt picksAt value_hf labelAt)
attribute [local irreducible] keyCheck gaussianSample cells choose Wide.intt

def fns (ρ : Estimates.Row) : Fns := { Tie.Witness.Whole.fns ρ.toRow with
  F := fun k purpose c l i => if purpose = 10 then pieceByte (.gauss 0 0) c i else (Tie.Witness.Whole.fns ρ.toRow).F k purpose c l i }
variable {ρ : Estimates.Row} {a b : ℤ} {w v : ℕ} (toy : Toy ρ a b w v)
def caps : Tie.Caps ρ.n := ⟨∅, ⟨0, toy.pos⟩, 0, 0, 0, 0, 0⟩
def oracles : Oracles (ρ := ρ.toRow) (fns ρ) (caps toy) :=
  ⟨fun y => if y.length = 104 then fun _ => y.getD 72 0 else Tie.Witness.stream, fun _ _ => 0⟩
/-- The seed of party j, and the description with the keys of these seeds. -/
def seedOf (j : Fin ρ.n) : Key := fun _ => .ofNat 256 j.val
def description : Description (G (fns ρ) (caps toy)) := ⟨[], fun j _ => .ofNat 256 j.val⟩
theorem names : Names (description toy) := ⟨by show 0 < 256; omega, fun i j h => by
  have := congrArg Fin.val (congrFun h 0)
  have := i.isLt; have := j.isLt; have := toy.small
  simp only [description, Fin.val_ofNat] at *
  exact Fin.ext (by omega)⟩
theorem lists (j : Fin ρ.n) : Lists (oracles toy) (description toy) j (seedOf j) := ⟨rfl, funext fun _ => by
  have e : Estimates.Repair.Encoding.input (wire (fns ρ) (caps toy)) (.identity (seedOf j)) =
      (ascii "rime/keygen/identity" ++ List.replicate 44 0 ++ le64 32) ++ (seedOf j).bytes := by
    simp only [Estimates.Repair.Encoding.input, frame, List.flatMap_cons, List.flatMap_nil, length_B, List.append_nil, List.append_assoc]; rfl
  have l : (ascii "rime/keygen/identity" ++ List.replicate 44 0 ++ le64 32).length = 72 := by decide
  show _ = Stream.cut ((oracles toy).shake256 (Estimates.Repair.Encoding.input (wire (fns ρ) (caps toy)) (.identity (seedOf j)))) 0 32 0
  rw [e, oracles]; dsimp only
  rw [if_pos (by rw [List.length_append, l, length_B]), List.getD_append_right _ _ _ _ l.le, l]; rfl⟩

/-! ## Key generation -/
theorem piece_at (s sid C) : pieceAt (oracles toy) s sid C = some (0, 0) := by
  have t (k r) : tryAt (oracles toy) k sid C r = some 0 := toy.draw
  rw [pieceAt, t]; rfl
/-- All seeds have one identifier. -/
def oneId : Dig := Tie.Witness.stream.cut 32 64
theorem seed_id (s sid C) : (hk (oracles toy) (.pieceKey s sid C)).2 = oneId := by
  show Stream.cut ((oracles toy).shake256 (Estimates.Repair.Encoding.input (wire (fns ρ) (caps toy)) (.pieceKey s sid C))) 32 64 = _
  rw [oracles]; dsimp only
  rw [if_neg (by simp [Estimates.Repair.Encoding.input, Encoding.frame, Encoding.padded, le16, le64]; decide)]; rfl
theorem listed (hρ : ρ ∈ Estimates.rows) {P : Public (G (fns ρ) (caps toy))} (ids : ∀ j, P.ids j = (dealtBy j).map fun _ => oneId) (C) : P.id C = some oneId := by
  obtain ⟨t1, t2, -⟩ := sizes ρ hρ
  obtain ⟨j, hj⟩ := dealer_some (G := G (fns ρ) (caps toy)) (by show 1 ≤ ρ.t; omega) t2.le C
  have k := List.idxOf_lt_length_of_mem ((mem_dealtBy j C).2 hj)
  simp [Estimates.Repair.Public.id, hj, ids, List.getElem?_replicate, k]
/-- A party whose pieces and noise are zero. -/
def Quiet (x : Held (G (fns ρ) (caps toy))) : Prop := x.E = 0
theorem share_zero {x : Held (G (fns ρ) (caps toy))} (h : Quiet toy x) (S) : shareOf x.E x.i S = 0 := sum_eq_zero fun C _ => by
  have : scaled (0 : Pair) = 0 := by ext <;> simp [scaled]
  rw [show x.E = 0 from h, Pi.zero_apply, this, smul_zero]
theorem estimate_zero {x : Held (G (fns ρ) (caps toy))} (h : Quiet toy x) (sid j) :
    Estimates.Masked.estimate x.i x.E (noiseAt (oracles toy) sid x) j = some 0 := by
  have : scaled (0 : Pair) = 0 := by ext <;> simp [scaled]
  unfold Estimates.Masked.estimate
  cases e : ρ.noise x.i j with
  | none => rfl
  | some u =>
    rw [Option.elim_some, show noiseAt (oracles toy) sid x j = quiet from rfl, toy.noise _ _ u e, show x.E = 0 from h]
    simp [this]
theorem rest_zero {x : Held (G (fns ρ) (caps toy))} (h : Quiet toy x) (sid S) : Estimates.Masked.rest x.i x.E (noiseAt (oracles toy) sid x) S = 0 := by
  simp only [Estimates.Masked.rest, share_zero toy h, estimate_zero toy h, Option.getD_some, Estimates.Row.guess, smul_zero, sum_const_zero]
  ext <;> simp
/-- Load passes on each secret where all seeds are listed and all images are zero. -/
theorem loads (hρ : ρ ∈ Estimates.rows) {P : Public (G (fns ρ) (caps toy))} (ids : ∀ j, P.ids j = (dealtBy j).map fun _ => oneId) (img : P.img = 0)
    (i secret) : ∃ x, run (oracles toy) () (load P i secret) = some x ∧ x.i = i ∧ Quiet toy x := by
  have z (C) : pieceOr (oracles toy) P i secret C = 0 := by rw [pieceOr, drawnAt, piece_at]; rfl
  have s : Quiet toy (heldAt (oracles toy) P i secret) := funext fun C => by simp only [heldAt, z, ite_self]; rfl
  refine ⟨_, (run_load _ _ _ _ _ (sizes ρ hρ).2.1).trans (if_pos ⟨fun C _ => by rw [SeedListed, seed_id, listed toy hρ ids],
    fun C _ => by rw [drawnAt, piece_at]; rfl, fun C _ => by rw [z, img, Tie.Witness.Whole.image_zero]; rfl, decide_eq_true ⟨fun j => ?_, fun S _ => ?_⟩⟩), rfl, s⟩
  · erw [estimate_zero toy s]; rfl
  · erw [rest_zero toy s]; exact toy.check
variable (fresh : Key)
def drawOf (j : Fin ρ.n) : Dig := hk (oracles toy) (.run (seedOf j) (pid (oracles toy) (description toy)) fresh)
def roleOf (j : Fin ρ.n) : Dig := hk (oracles toy) (.draw (drawOf toy fresh j) (pid (oracles toy) (description toy)) .role)
def e₁ (j : Fin ρ.n) : FirstEntry := firstAt (oracles toy) (description toy) j (drawOf toy fresh j) (roleOf toy fresh j)
def vw₁ : Dig := viewOf (oracles toy) (pid (oracles toy) (description toy)) 1 fun j => .one (e₁ toy fresh j)
def e₂ (j : Fin ρ.n) : SecondEntry (G (fns ρ) (caps toy)) := secondAt (oracles toy) (drawOf toy fresh j) (roleOf toy fresh j) (vw₁ toy fresh)
def vw₂ : Dig := viewOf (oracles toy) (vw₁ toy fresh) 2 fun j => .two (e₂ toy fresh j)
def coins : Key × Dig := hk (oracles toy) (.rho (vw₁ toy fresh) fun j => (e₂ toy fresh j).coin)
def e₃ (j : Fin ρ.n) : ThirdEntry (G (fns ρ) (caps toy)) := thirdAt (oracles toy) j (drawOf toy fresh j) (roleOf toy fresh j) (vw₂ toy fresh)
  (coins toy fresh).1 (coins toy fresh).2 (e₂ toy fresh) ((dealtBy (G := G (fns ρ) (caps toy)) j).map fun _ => (0, 0))
def parcel (j l : Fin ρ.n) : Parcel (G (fns ρ) (caps toy)) :=
  parcelAt (oracles toy) j (drawOf toy fresh j) (roleOf toy fresh j) (vw₂ toy fresh) (e₂ toy fresh) l
def vw₃ : Dig := viewOf (oracles toy) (vw₂ toy fresh) 3 fun j => .three (e₃ toy fresh j)
def e₄ (j : Fin ρ.n) : Option Seed := openingAt (oracles toy) j (roleOf toy fresh j) (vw₂ toy fresh)
def vw₄ : Dig := viewOf (oracles toy) (vw₃ toy fresh) 4 fun j => .four (e₄ toy fresh j)
def publics : Public (G (fns ρ) (caps toy)) :=
  published (oracles toy) (vw₂ toy fresh) (e₃ toy fresh) (e₄ toy fresh) (coins toy fresh).1 (coins toy fresh).2
theorem parcel_length (j l : Fin ρ.n) : (parcel toy fresh j l).2.length = (Rime.sent (G := G (fns ρ) (caps toy)) j l).length := by
  have := sent_le (G := G (fns ρ) (caps toy)) j l; have := dealtBy_le (G := G (fns ρ) (caps toy)) j; have := Tie.held_le (G := G (fns ρ) (caps toy)) j
  simp only [parcel, parcelAt, hide, seedsAt, List.length_zipWith, List.length_map]
  erw [List.length_ofFn]; unfold Setting.width; omega
theorem shaped₃ (j : Fin ρ.n) : Shaped j (.third (e₃ toy fresh j)) := by
  have := dealtBy_le (G := G (fns ρ) (caps toy)) j; have := Tie.held_le (G := G (fns ρ) (caps toy)) j
  refine ⟨List.length_map _, List.length_map _, ?_⟩
  simp only [e₃, thirdAt, imagesAt, openingAt]; split
  · rfl
  · simp only [Option.map_some, List.length_zipWith, List.length_map, List.length_ofFn, Option.some.injEq]; omega
theorem shaped₄ (j : Fin ρ.n) : Shaped (φ := fns ρ) (κ := caps toy) j (.four (e₄ toy fresh j)) := by
  simp only [Shaped, e₄, openingAt]; split <;> simp [*]
theorem shaped₁ (j : Fin ρ.n) : Shaped (φ := fns ρ) (κ := caps toy) j (.one (e₁ toy fresh j)) := List.length_map _
theorem blame₁ : firstBlame (oracles toy) (description toy) (e₁ toy fresh) = none := unnamed_none.2 fun j _ ⟨k, hk, e, ne⟩ => ne (by
  rw [Estimates.FirstEntry.deal, e₁, firstAt, above_map, if_pos (by simpa [above] using hk), seedsAt, e]; rfl)
theorem blame₂ : secondBlame (oracles toy) (description toy) (vw₁ toy fresh) (e₁ toy fresh) (fun j => (e₂ toy fresh j, 0)) = none :=
  orElse_none.2 ⟨unnamed_none.2 fun _ _ h => h rfl, orElse_none.2 ⟨naming_none.2 fun _ _ h => h rfl, naming_none.2 fun _ _ h => h rfl⟩⟩
theorem image_of (hρ : ρ ∈ Estimates.rows) (C) : imageOf (oracles toy) (vw₂ toy fresh) (e₃ toy fresh) (e₄ toy fresh) C = some 0 := by
  obtain ⟨t1, t2, -⟩ := sizes ρ hρ
  obtain ⟨j, hj⟩ := dealer_some (G := G (fns ρ) (caps toy)) (by show 1 ≤ ρ.t; omega) t2.le C
  have m := (mem_dealtBy j C).2 hj
  have k := List.idxOf_lt_length_of_mem m
  have := dealtBy_le j; have := Tie.held_le j
  have twice (x y : Wide) : Wide.xor (Wide.xor x y) y = x := funext fun i => Fin.ext (by simp [Wide.xor])
  simp only [imageOf, hj, e₃, e₄, thirdAt, imagesAt, openingAt, if_neg (List.ne_nil_of_mem m), Option.map_some, Option.bind_eq_bind,
    Option.bind_some, List.getElem?_zipWith, List.getElem?_map, List.getElem?_eq_getElem k]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega)]
  simp only [Option.bind_some, twice, Tie.Witness.Whole.image_zero, read_of]
theorem blame₄ (hρ : ρ ∈ Estimates.rows) : fourthBlame (oracles toy) (vw₂ toy fresh) (e₃ toy fresh) (e₄ toy fresh) = none :=
  (fourthBlame_none ..).2 ⟨fun j _ ⟨op, e, ne⟩ => ne (by
      simp only [e₃, thirdAt, imagesAt]; rw [show openingAt _ j _ _ = some op from e]; rfl),
    fun _ _ ⟨C, _, e⟩ => by rw [image_of toy fresh hρ] at e; cases e⟩
theorem publics_ids (j) : (publics toy fresh).ids j = (dealtBy j).map fun _ => oneId := List.map_congr_left fun _ _ => seed_id ..
theorem publics_img (hρ : ρ ∈ Estimates.rows) : (publics toy fresh).img = 0 := funext fun C => by
  simp only [publics, published, image_of toy fresh hρ]; rfl
/-- The states of party i after each round, and its certification. -/
def r₁ (i : Fin ρ.n) : Run (G (fns ρ) (caps toy)) := .one (drawOf toy fresh i) (roleOf toy fresh i) (e₁ toy fresh i)
def r₂ (i : Fin ρ.n) : Run (G (fns ρ) (caps toy)) :=
  .two (drawOf toy fresh i) (roleOf toy fresh i) (vw₁ toy fresh) (e₁ toy fresh) (e₂ toy fresh i, 0)
def upper (i j : Fin ρ.n) : Dig := if i < j then giveAt (oracles toy) i (drawOf toy fresh i) (vw₂ toy fresh) (e₂ toy fresh) j else 0
def r₃ (i : Fin ρ.n) : Run (G (fns ρ) (caps toy)) := .three (drawOf toy fresh i) (roleOf toy fresh i) (vw₁ toy fresh) (vw₂ toy fresh)
  (e₁ toy fresh) (coins toy fresh).1 (coins toy fresh).2 (upper toy fresh i) (e₃ toy fresh i)
def links (i j : Fin ρ.n) : Dig := if j < i then hk (oracles toy)
  (.give (downAt (oracles toy) i (drawOf toy fresh i) (vw₁ toy fresh) (vw₂ toy fresh) (parcel toy fresh · i) j)) else upper toy fresh i j
def got (i j : Fin ρ.n) : List Key :=
  if j < i then gotAt (oracles toy) i (drawOf toy fresh i) (vw₁ toy fresh) (vw₂ toy fresh) (parcel toy fresh · i) j else []
def r₄ (i : Fin ρ.n) : Run (G (fns ρ) (caps toy)) := .four (drawOf toy fresh i) (roleOf toy fresh i) (vw₂ toy fresh) (vw₃ toy fresh)
  (coins toy fresh).1 (coins toy fresh).2 (e₃ toy fresh) (links toy fresh i) (got toy fresh i) (e₄ toy fresh i)
def secret (i : Fin ρ.n) : List Key := secretAt (oracles toy) i (roleOf toy fresh i) (got toy fresh i)
def record : RecoveryData (G (fns ρ) (caps toy)) := ⟨vw₄ toy fresh, publics toy fresh, fun i => (boxAt (oracles toy) (seedOf i) i
  (keyNameAt (oracles toy) (description toy) (vw₄ toy fresh) (publics toy fresh)) (flat (secret toy fresh i)), 0)⟩
theorem step₁ (i) : run (oracles toy) () (Estimates.Repair.Plain.step (description toy) (seedOf i) i (r₁ toy fresh i) (.one (e₁ toy fresh))) =
    some (.two (e₂ toy fresh i, 0), some (r₂ toy fresh i)) := by
  rw [r₁, run_one _ _ _ _ _ _ _ _ (shaped₁ toy fresh), if_pos ⟨rfl, blame₁ toy fresh⟩]; rfl
theorem step₂ (hρ : ρ ∈ Estimates.rows) (i) : run (oracles toy) () (Estimates.Repair.Plain.step (description toy) (seedOf i) i (r₂ toy fresh i) (.two fun j => (e₂ toy fresh j, 0))) =
    some (.three (e₃ toy fresh i) ((above (G := G (fns ρ) (caps toy)) i).map (parcel toy fresh i))
      ((dealtBy (G := G (fns ρ) (caps toy)) i).map fun _ => 0), some (r₃ toy fresh i)) := by
  rw [r₂, run_two _ _ _ _ _ _ _ _ _ _ rfl, if_pos ⟨rfl, blame₂ toy fresh⟩, piecesAt]
  simp only [run_piece _ _ (sizes ρ hρ).2.1, piece_at]
  rw [show ∀ l : List (PieceSet (G (fns ρ) (caps toy))), l.mapM (fun _ => some ((0 : Fin 64), (0 : Pair))) = some (l.map fun _ => (0, 0)) from
    fun l => by induction l <;> simp [*], Option.map_some, List.map_map]; rfl
theorem fits₃ (i) : Fits i 3 (.three (e₃ toy fresh) (parcel toy fresh · i)) := ⟨rfl, shaped₃ toy fresh, fun j _ => parcel_length toy fresh j i⟩
theorem step₃ (i) : run (oracles toy) () (Estimates.Repair.Plain.step (description toy) (seedOf i) i (r₃ toy fresh i)
    (.three (e₃ toy fresh) (parcel toy fresh · i))) = some (.four (e₄ toy fresh i), some (r₄ toy fresh i)) := by
  have lt (j) (h : j ∈ below (G := G (fns ρ) (caps toy)) i) : j < i := by simpa [below] using h
  rw [r₃, run_three _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fits₃ toy fresh i), if_pos]
  · rfl
  refine ⟨rfl, fun j hj => ?_, fun j hj => ?_⟩
  · unfold Tagged e₃ thirdAt; dsimp only; rw [above_map, if_pos (lt j hj)]; rfl
  · have := sent_le j i; have := dealtBy_le j; have := Tie.held_le j
    unfold Dealt Estimates.FirstEntry.deal e₁ firstAt gotAt; dsimp only; rw [above_map, if_pos (lt j hj)]
    exact congrArg (fun l => some (hk (oracles toy) (.dealDigest _ j i l)))
      (hide_twice _ _ (by simp only [seedsAt, List.length_map, Setting.width]; omega)).symm
theorem step₄ (hρ : ρ ∈ Estimates.rows) (i) : run (oracles toy) () (Estimates.Repair.Plain.step (description toy) (seedOf i) i (r₄ toy fresh i) (.four (e₄ toy fresh))) =
    some (.certification (vw₄ toy fresh) (publics toy fresh) ((record toy fresh).certifications i), none) := by
  rw [r₄, run_four _ _ _ _ _ _ _ _ _ _ _ _ _ hρ _ _ (shaped₄ toy fresh), if_pos ⟨rfl, blame₄ toy fresh hρ⟩]
  obtain ⟨x, e, -⟩ := loads toy hρ (publics_ids toy fresh) (publics_img toy fresh hρ) i (secret toy fresh i)
  erw [e]; rfl
theorem box_length (i) : ((record toy fresh).certifications i).1.1.length = 32 * secretLength (G := G (fns ρ) (caps toy)) i := by
  have := secretLength_le (φ := fns ρ) (κ := caps toy) i
  simp only [record, boxAt, xorBytes_length, flat_length, secret, secretAt_length, length_B]; omega
theorem isRecord : IsRecord (description toy) (recordBytes (description toy) (record toy fresh)) (record toy fresh) :=
  ⟨fun j => ⟨(shaped₃ toy fresh j).2.1, box_length toy fresh j⟩, rfl⟩
/-- The group of the run. -/
def group : Group (G (fns ρ) (caps toy)) :=
  groupOf (oracles toy) (gidAt (oracles toy) (description toy) (record toy fresh)) (publics toy fresh)
theorem checks : run (oracles toy) () (check (description toy) (record toy fresh)) = some (group toy fresh) := by
  rw [run_check _ () _ _ (isRecord toy fresh), if_pos fun j => show Certified (oracles toy) (description toy) (record toy fresh) j from rfl]; rfl
theorem recovers (hρ : ρ ∈ Estimates.rows) (i) : ∃ x, run (oracles toy) () (recover (description toy) (seedOf i) i (record toy fresh)) =
    some (group toy fresh, x) ∧ x.i = i ∧ Quiet toy x := by
  obtain ⟨x, e, l⟩ := loads toy hρ (publics_ids toy fresh) (publics_img toy fresh hρ) i (keys (flat (secret toy fresh i)))
  have := secretLength_le (φ := fns ρ) (κ := caps toy) i
  unfold Estimates.Repair.recover
  rw [run_bind, checks, Option.bind_some, run_bind]
  erw [unbox_boxAt _ _ _ _ _ (by rw [flat_length, secret, secretAt_length]; omega)]
  rw [Option.bind_some, run_bind]
  erw [e]
  exact ⟨x, rfl, l⟩

/-! ## A repair -/
theorem mapM_some {ι α : Type} (f : ι → Option α) : ∀ l : List ι, (∀ i ∈ l, (f i).isSome) → ∃ x, l.mapM f = some x ∧ x.length = l.length
  | [], _ => ⟨[], rfl, rfl⟩
  | i :: l, h => by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h i (.head _))
    obtain ⟨x, e', n⟩ := mapM_some f l fun j hj => h j (.tail _ hj)
    exact ⟨y :: x, by simp [List.mapM_cons, e, e'], by simp [n]⟩
theorem common_le (i j : Party (G (fns ρ) (caps toy))) : (common i j).length ≤ (G (fns ρ) (caps toy)).width :=
  (List.length_filter_le ..).trans ((Tie.held_le i).trans (Nat.le_add_left ..))
/-- With a parcel of the right length from each other party, each piece of q has a seed that passes. -/
theorem restores (hρ : ρ ∈ Estimates.rows) (s : Key) (q : Fin ρ.n) (l : List Bytes)
    (h : ∀ j ≠ q, ∃ y ∈ l, y.take 2 = le16 (number (G := G (fns ρ) (caps toy)) j) ∧ y.length = 1570 + 32 * (common (G := G (fns ρ) (caps toy)) j q).length) :
    ∃ x, restored (oracles toy) s (group toy fresh) (publics toy fresh) q l = some x ∧ x.length = secretLength (G := G (fns ρ) (caps toy)) q := by
  obtain ⟨t1, t2, n10, -⟩ := sizes ρ hρ
  have all (x : List (PieceSet (G (fns ρ) (caps toy)) × Key)) : run (oracles toy) () (tested (publics toy fresh) x) = some (x.map fun _ => true) :=
    run_mapM_some _ _ _ _ _ fun y _ => by
      rw [run_bind, run_seedId, Option.bind_some, seed_id, listed toy hρ (publics_ids toy fresh), run_pure, decide_eq_true rfl]
  have keep (x : List (PieceSet (G (fns ρ) (caps toy)) × Key)) : passed x (x.map fun _ => true) = x := by
    unfold Estimates.Repair.passed; induction x <;> simp_all
  simp only [restored, Estimates.Repair.offered, Estimates.Repair.repairKem, Estimates.Repair.stream, run_bind, run_map, run_H, run_pure,
    Option.map_some, Option.bind_some, all, keep]
  rw [run_mapM_some _ _ _ _ (fun y => (common y.1 q).zip (hide y.2.2 (hk (oracles toy) (.pad (hk (oracles toy)
    (.wrap 0 (group toy fresh).gid (number y.1) (number (G := G (fns ρ) (caps toy)) q) y.2.1)))))) fun _ _ => rfl, Option.map_some, Option.bind_some,
    Option.bind_some]
  refine mapM_some _ _ fun C hC => ?_
  obtain ⟨j, hj, jq⟩ : ∃ j, j ∉ C.1 ∧ j ≠ q := by
    obtain ⟨j, -, n⟩ := exists_mem_notMem_of_card_lt_card (s := insert q C.1) (t := univ)
      ((card_insert_le ..).trans_lt (by rw [C.2, card_univ, Fintype.card_fin]; show ρ.t - 1 + 1 < ρ.n; omega))
    exact ⟨j, fun c => n (mem_insert_of_mem c), fun c => n (c ▸ mem_insert_self ..)⟩
  obtain ⟨y, hy, y1, y2⟩ := h j jq
  have got : parcelOf q y = some (j, Rust.fix 1568 (y.drop 2), keys (y.drop 1570)) := by
    obtain ⟨j', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, mem_parties j, decide_eq_true (by exact ⟨jq, y1, y2⟩)⟩ :
      ((parties (G (fns ρ) (caps toy))).find? fun j => decide (j ≠ q ∧ y.take 2 = le16 (number (G := G (fns ρ) (caps toy)) j) ∧
        y.length = 1570 + 32 * (common (G := G (fns ρ) (caps toy)) j q).length)).isSome)
    have c := List.find?_some e
    rw [decide_eq_true_eq] at c
    have := congrArg Rust.number (y1.symm.trans c.2.1)
    rw [le16_eq, le16_eq, Rust.number_le, Rust.number_le, Nat.mod_eq_of_lt (by have : j.val < ρ.n := j.isLt; unfold number; omega),
      Nat.mod_eq_of_lt (by have : j'.val < ρ.n := j'.isLt; unfold number; omega)] at this
    rw [parcelOf, e, show j' = j from Fin.ext (Nat.succ.inj this).symm]; rfl
  have len : (keys (y.drop 1570)).length = (common (G := G (fns ρ) (caps toy)) j q).length := by simp [keys, y2]
  have mem : C ∈ common (G := G (fns ρ) (caps toy)) j q := List.mem_filter.2 ⟨(mem_held ..).2 hj, decide_eq_true ((mem_held ..).1 hC)⟩
  obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem mem
  have := common_le toy j q
  rw [Option.isSome_map, List.find?_isSome]
  refine ⟨_, List.mem_reverse.2 (List.mem_flatten.2 ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨y, hy, got⟩,
    decide_eq_true len⟩), List.getElem_mem (n := k) (by simp [hide, len]; omega)⟩), by simp⟩
/-- The new device boxes these seeds, and loads them from the box. -/
theorem reboxes (hρ : ρ ∈ Estimates.rows) (s : Key) (q : Fin ρ.n) (x : List Key) (hx : x.length = secretLength (G := G (fns ρ) (caps toy)) q) :
    ∃ z, run (oracles toy) () (Estimates.Repair.Plain.rebox s (group toy fresh).gid q (publics toy fresh) x) = some z ∧
      z.1.length = 32 * secretLength (G := G (fns ρ) (caps toy)) q ∧
      run (oracles toy) () (reopen (description toy) s q (record toy fresh) z) = some (group toy fresh, flat x) := by
  have := secretLength_le (φ := fns ρ) (κ := caps toy) q
  have u := unbox_boxAt (oracles toy) s q (group toy fresh).gid (flat x) (by rw [flat_length]; omega)
  have l : (boxAt (oracles toy) s q (group toy fresh).gid (flat x)).1.length = 32 * secretLength (G := G (fns ρ) (caps toy)) q := by
    simp only [boxAt, xorBytes_length, flat_length, length_B]; omega
  obtain ⟨y, e, -⟩ := loads toy hρ (publics_ids toy fresh) (publics_img toy fresh hρ) q (keys (flat x))
  refine ⟨boxAt (oracles toy) s q (group toy fresh).gid (flat x), ?_, l, ?_⟩
  · simp only [Estimates.Repair.Plain.rebox, run_bind, run_H, Option.bind_some]
    erw [u]; rw [Option.bind_some, run_discard, e]; rfl
  · simp only [Estimates.Repair.reopen, run_bind, checks, Option.bind_some, run_test, if_pos l, u, run_pure]

/-! ## A session -/
variable {fresh} {g : Group (G (fns ρ) (caps toy))}
theorem matrix_zero (rho) : (oracles toy).matrix rho = 0 := by
  funext r s k
  have : Wide.rej (Stream.cut (fun _ => 0) 0 1344) = 0 := funext fun k => by
    simp only [Wide.rej_form]
    cases (Wide.taken _)[k.val]? <;> simp [Wide.triple, Wide.byte, Stream.cut]
  show Wide.intt (Wide.rej (Stream.cut (fun _ => 0) 0 1344)) k = 0
  rw [this]; simp [Wide.intt_form]
theorem picked (g mu W) : (pickAt (oracles toy) g mu W).isSome := by
  simp only [pickAt, steer, value_bind, value_each, value_map, value_pure, value_hf, Option.isSome_map]
  have (y : Out) : sampleInBall (fipsAt (oracles toy) (take 48 y)) = challenge := by
    show sampleInBall (Stream.cut (if (take 48 y).length = 104 then fun _ => (take 48 y).getD 72 0 else Tie.Witness.stream) 0 256) = _
    rw [if_neg (by rw [length_take48]; decide)]; exact ball_stream
  simp only [this, choose_some]
theorem values_nonce (x hd salt k) : (valuesAt (oracles toy) g x hd salt).nonce k = some (fun _ => a, fun _ => b) := toy.nonce
/-- Each attempt passes the accept test, and its response is the nonce under the masks. -/
theorem accepted {x : Held (G (fns ρ) (caps toy))} (hx : Quiet toy x) (S tk lb k c y) : acceptsAt (oracles toy) x (restAt (oracles toy) g x S) tk lb k c y = true := by
  have z {n : ℕ} : scale c (0 : Vec n ℤ) = 0 := by funext i; simp [scale, ringMul]
  have := toy.coins
  simp only [acceptsAt, accept, restAt, rest_zero toy hx, cross, energy, Prod.fst_zero, Prod.snd_zero, z, dot, Pi.zero_apply, mul_zero,
    sum_const_zero, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Int.toNat_natCast, Bool.or_eq_true,
    decide_eq_true_eq]
  generalize powers ρ.Z 64 192 = T at this ⊢
  refine .inr fun j hj => lt_of_eq_of_lt ?_ (this j hj)
  show ((le (Block.cut (fun _ => 0) 0 8) : ℕ) : ℤ) = 0
  decide +kernel
theorem response {x : Held (G (fns ρ) (caps toy))} (hx : Quiet toy x) (S lb k c y) : responseAt (oracles toy) x S lb k c y = modq y.1 + spread S.1 x.i := by
  have z' {n : ℕ} : scale c (0 : Vec n Fq) = 0 := by funext i; simp [scale, ringMul]
  have m (lab) : masksAt x S.1 lab = spread S.1 x.i := rfl
  rw [responseAt, share_zero toy hx, m]
  simp only [add_zero, Prod.fst_zero, show modq (0 : Vec 5 ℤ) = 0 from funext fun _ => Int.cast_zero, smul_zero, z']
/-- The sum of the padded cells, less the pads, opens to w. -/
theorem opens (hA : g.A = 0) (S : SignerSet (G (fns ρ) (caps toy))) (y : Fin ρ.n → Values ρ) (hy : ∀ j k, (y j).nonce k = some (fun _ => a, fun _ => b)) (k) :
    Estimates.dec ρ.t ((∑ j ∈ S.1, paddedAt g (y j)) k - (∑ j ∈ S.1, (y j).pad) k) = fun _ => (w : Fq) := by
  have : Common.image g.A (fun _ => a, fun _ => b) = fun _ => (b : Fq) := by funext p; simp [Common.image, hA, Mat.app, ringMul, modq]
  simp only [Finset.sum_apply, paddedAt, hy, Option.getD_some, this, sum_add_distrib, add_sub_cancel_right, sum_const,
    show S.1.card = ρ.t from S.2]
  exact toy.opened
/-- A desk on which all signers answered attempt k with the masked nonce gives a signature. -/
theorem signs (hρ : ρ ∈ Estimates.rows) (d : Desk (fns ρ) (caps toy)) (hc : d.ctx = []) (k : Fin ρ.K) (ho : d.opened k = fun _ => (w : Fq))
    (z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq)) (hz : ∀ j, z j k = some ((modq fun _ => a) + spread d.S.1 j)) :
    (d.first (oracles toy) (group toy fresh) z).isSome := by
  have ex : (Fips204.expandA Fips204.ml65 (xof (oracles toy)) Refine.Mldsa.used (group toy fresh).rho.bytes).isSome := by
    have : ∀ y, Fips204.rejNTTPoly (xof (oracles toy)) Refine.Mldsa.used y = some (.replicate _ 0) := fun y => by
      show Fips204.first256 ((List.range 336).filterMap fun _ => Fips204.coeffFromThreeBytes 0 0 0) = _
      decide +kernel
    simp [Fips204.expandA, Fips204.every, this]
  have key : (group toy fresh).key = 0 := sum_eq_zero fun C _ => congrFun (publics_img toy fresh hρ) C
  refine List.findSome?_isSome_iff.2 ⟨k, List.mem_finRange k, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, d.pick (oracles toy) (group toy fresh) k = some x := Option.isSome_iff_exists.1 (picked toy _ (d.mu (oracles toy) (group toy fresh)) (d.opened k))
  obtain ⟨j, -, e⟩ := Seeded.Combine.pick_facts _ _ d k hx
  rw [if_pos (show d.Every z k from fun j _ => by rw [hz]; rfl), hx, Option.bind_some,
    (Seeded.Combine.assembles _ _ _ _ d k x _ rfl (by rw [hc]; decide) hx).2 ex, Option.isSome_map,
    Seeded.Combine.combined_eq _ _ d k (congrArg Pick.point e), ho, key, show (group toy fresh).A = 0 from matrix_zero toy _]
  simp only [hz, Option.getD_some, sum_add_distrib, spread_sum, add_zero, sum_const, show d.S.1.card = ρ.t from d.S.2]
  exact combines toy.toToy ..
end Rime.Tie.Seeded.Witness
