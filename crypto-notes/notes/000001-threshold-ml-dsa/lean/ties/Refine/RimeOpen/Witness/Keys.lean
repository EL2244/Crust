import Refine.Rime.Witness.Run
import Refine.RimeOpen.Witness.Toy
import Refine.RimeOpen.Proof.LoadModel
import Refine.RimeOpen.Proof.KeygenForms
/-! # Key generation of the open form in the model, at toy functions

SHAKE128 gives zeros, so A = 0. SHAKE256 gives one stream, but on inputs of 104 bytes, which name identity keys and root keys. F makes each
piece zero, each nonce short, the blur large, and the coin zero at one nonce alone. -/
noncomputable section
namespace Rime.Tie.OpenTie.Witness
attribute [local instance] plainForm
open Classical Common Finset Rime.Encoding Rime.Open
open Rime.Tie.Witness (stream)
open Rime.Tie.Witness.Whole (pieceByte hide_twice)
attribute [local irreducible] keyCheck gaussianSample cells choose Wide.intt

def fns (ℓ : Line) : Fns where
  F _ purpose c _ i := if purpose = 7 then pieceByte ℓ.dist c i else if purpose = 2 then nonceByte (136 * (c % 5) + i) else
    if purpose = 9 then blurByte (136 * (c % 5) + i) else if purpose = 5 ∧ c = 4 then 0 else 255
  made _ := true
  pub x _ := x 0
  sign _ _ _ _ := some 0
  verify _ _ _ _ := true
  ek _ := 0
  valid _ := true
  enc _ _ := (0, 0)
  dec _ _ := 0
variable {ℓ : Line} {a b : Place → ℤ} {r x : ℤ} {h w v : ℕ} (toy : Toy ℓ a b r x h w v)
include toy in
theorem Toy.small : 2 ≤ ℓ.n ∧ ℓ.n ≤ 5 := have := line_bounds_keys ℓ toy.mem; ⟨this.1.trans this.2.1, this.2.2⟩
def caps : Caps (rowOf ℓ).n := ⟨∅, ⟨0, two_pos.trans_le toy.small.1⟩, 0, 0, 0, 0, 0⟩
def oracles : Oracles (fns ℓ) (caps toy) := ⟨fun y => if y.length = 104 then fun _ => y.getD 72 0 else stream, fun _ _ => 0⟩
/-- The seed of party j, and the description with the keys of these seeds. -/
def seedOf (j : Fin ℓ.n) : Key := fun _ => .ofNat 256 j.val
def description : Description (G (fns ℓ) (caps toy)) := ⟨[], fun j _ => .ofNat 256 j.val⟩
theorem names : Names (description toy) := ⟨by show 0 < 256; omega, fun i j h => by
  have := congrArg Fin.val (congrFun h 0)
  have := i.isLt; have := j.isLt; have := toy.small
  simp only [description, Fin.val_ofNat] at *
  exact Fin.ext (by omega)⟩
theorem lists (j : Fin ℓ.n) : Lists (oracles toy) (description toy) j (seedOf j) := ⟨rfl, funext fun _ => by
  have e : input (wire (fns ℓ) (caps toy)) (.identity (seedOf j)) =
      (ascii "rime/keygen/identity" ++ List.replicate 44 0 ++ le64 32) ++ (seedOf j).bytes := by
    simp only [input, frame, List.flatMap_cons, List.flatMap_nil, length_B, List.append_nil, List.append_assoc]; rfl
  have l : (ascii "rime/keygen/identity" ++ List.replicate 44 0 ++ le64 32).length = 72 := by decide
  show _ = Stream.cut ((oracles toy).shake256 (input (wire (fns ℓ) (caps toy)) (.identity (seedOf j)))) 0 32 0
  rw [e, oracles]; dsimp only
  rw [if_pos (by rw [List.length_append, l, length_B]), List.getD_append_right _ _ _ _ l.le, l]; rfl⟩

/-! ## Key generation -/
theorem piece_at (s sid C) : pieceAt (oracles toy) s sid C = some (0, 0) := by
  have t (k r) : tryAt (oracles toy) k sid C r = some 0 := toy.draw
  have : scaled (0 : Pair) = 0 := by ext <;> simp [scaled]
  rw [pieceAt, show List.finRange 64 = 0 :: (List.finRange 64).tail from rfl, triesAt, List.foldr_cons, t, Option.bind_some, this,
    if_pos (.inr (show checkAt ℓ (ℓ.place 0) 0 = true from (toy.spot 0).check))]
/-- Load passes where the identifiers are 255, the session key is listed and all images are zero, and gives the share zero. -/
theorem loads {y : Public (G (fns ℓ) (caps toy))} {i secret} (ids : (y.ids i).1 = fun _ => 255) (ses : SessionListed (oracles toy) y i secret)
    (img : y.img = 0) : Loads (oracles toy) y i secret ∧ ∀ S, shareOf (heldAt (oracles toy) y i secret).E i S = 0 := by
  have z (C) : pieceOr (oracles toy) y i secret C = 0 := by rw [pieceOr, drawnAt, piece_at]; rfl
  have s (S) : shareOf (heldAt (oracles toy) y i secret).E i S = 0 := sum_eq_zero fun C _ => by
    have : scaled (0 : Pair) = 0 := by ext <;> simp [scaled]
    simp only [heldAt, z, ite_self, this, smul_zero]
  refine ⟨⟨by rw [OwnListed, ids]; rfl, ses, fun C _ => by rw [drawnAt, piece_at]; rfl, fun C _ => by rw [z, img, image_zero]; rfl,
    fun S _ => ?_⟩, s⟩
  rw [s]; exact (toy.spot _).check
variable (fresh : Key)
def drawOf (j : Fin ℓ.n) : Dig := hk (oracles toy) (.run (seedOf j) (pid (oracles toy) (description toy)) fresh)
def roleOf (j : Fin ℓ.n) : Dig := hk (oracles toy) (.draw (drawOf toy fresh j) (pid (oracles toy) (description toy)) .role)
def e₁ (j : Fin ℓ.n) : FirstEntry := firstAt (oracles toy) (description toy) j (drawOf toy fresh j) (roleOf toy fresh j)
def vw₁ : Dig := viewOf (oracles toy) (pid (oracles toy) (description toy)) 1 fun j => .one (e₁ toy fresh j)
def e₂ (j : Fin ℓ.n) : SecondEntry (G (fns ℓ) (caps toy)) := secondAt (oracles toy) (drawOf toy fresh j) (roleOf toy fresh j) (vw₁ toy fresh)
def vw₂ : Dig := viewOf (oracles toy) (vw₁ toy fresh) 2 fun j => .two (e₂ toy fresh j)
def coins : Key × Dig := hk (oracles toy) (.rho (vw₁ toy fresh) fun j => (e₂ toy fresh j).coin)
def e₃ (j : Fin ℓ.n) : ThirdEntry (G (fns ℓ) (caps toy)) := thirdAt (oracles toy) j (drawOf toy fresh j) (roleOf toy fresh j) (vw₂ toy fresh)
  (coins toy fresh).1 (coins toy fresh).2 (e₂ toy fresh) ((dealtBy (G := G (fns ℓ) (caps toy)) j).map fun _ => (0, 0))
def parcel (j l : Fin ℓ.n) : Parcel (G (fns ℓ) (caps toy)) :=
  parcelAt (oracles toy) j (drawOf toy fresh j) (roleOf toy fresh j) (vw₂ toy fresh) (e₂ toy fresh) l
def vw₃ : Dig := viewOf (oracles toy) (vw₂ toy fresh) 3 fun j => .three (e₃ toy fresh j)
def e₄ (j : Fin ℓ.n) : Option Seed := openingAt (oracles toy) j (roleOf toy fresh j) (vw₂ toy fresh)
def vw₄ : Dig := viewOf (oracles toy) (vw₃ toy fresh) 4 fun j => .four (e₄ toy fresh j)
def publics : Public (G (fns ℓ) (caps toy)) :=
  published (oracles toy) (vw₂ toy fresh) (e₃ toy fresh) (e₄ toy fresh) (coins toy fresh).1 (coins toy fresh).2
theorem parcel_length (j l : Fin ℓ.n) : (parcel toy fresh j l).2.length = (sent (G := G (fns ℓ) (caps toy)) j l).length := by
  have := sent_le (G := G (fns ℓ) (caps toy)) j l; have := dealtBy_le (G := G (fns ℓ) (caps toy)) j; have := held_le (G := G (fns ℓ) (caps toy)) j
  simp only [parcel, parcelAt, hide, seedsAt, List.length_zipWith, List.length_map]
  erw [List.length_ofFn]; unfold Setting.width; omega
theorem shaped₃ (j : Fin ℓ.n) : Shaped j (.three (e₃ toy fresh j)) := by
  have := dealtBy_le (G := G (fns ℓ) (caps toy)) j; have := held_le (G := G (fns ℓ) (caps toy)) j
  refine ⟨List.length_map _, by simp [Listed, e₃, thirdAt], ?_⟩
  simp only [e₃, thirdAt, imagesAt, openingAt]; split
  · rfl
  · simp only [Option.map_some, List.length_zipWith, List.length_map, List.length_ofFn, Option.some.injEq]; omega
theorem shaped₄ (j : Fin ℓ.n) : Shaped (φ := fns ℓ) (κ := caps toy) j (.four (e₄ toy fresh j)) := by
  simp only [Shaped, e₄, openingAt]; split <;> simp [*]
theorem shaped₁ (j : Fin ℓ.n) : Shaped (φ := fns ℓ) (κ := caps toy) j (.one (e₁ toy fresh j)) := List.length_map _
theorem blame₁ : firstBlame (oracles toy) (description toy) (e₁ toy fresh) = none := unnamed_none.2 fun j _ ⟨k, hk, e, ne⟩ => ne (by
  rw [FirstEntry.deal, e₁, firstAt, above_map, if_pos (by simpa [above] using hk), seedsAt, e]; rfl)
theorem blame₂ : secondBlame (oracles toy) (description toy) (vw₁ toy fresh) (e₁ toy fresh) (fun j => (e₂ toy fresh j, 0)) = none :=
  orElse_none.2 ⟨unnamed_none.2 fun _ _ h => h rfl, orElse_none.2 ⟨naming_none.2 fun _ _ h => h rfl, naming_none.2 fun _ _ h => h rfl⟩⟩
theorem image_of (C) : imageOf (oracles toy) (vw₂ toy fresh) (e₃ toy fresh) (e₄ toy fresh) C = some 0 := by
  obtain ⟨t1, t2, -⟩ := line_bounds_keys ℓ toy.mem
  obtain ⟨j, hj⟩ := dealer_some (G := G (fns ℓ) (caps toy)) (by show 1 ≤ ℓ.t; omega) t2 C
  have m := (mem_dealtBy j C).2 hj
  have k := List.idxOf_lt_length_of_mem m
  have := dealtBy_le j; have := held_le j
  have twice (x y : Wide) : Wide.xor (Wide.xor x y) y = x := funext fun i => Fin.ext (by simp [Wide.xor])
  simp only [imageOf, hj, e₃, e₄, thirdAt, imagesAt, openingAt, if_neg (List.ne_nil_of_mem m), Option.map_some, Option.bind_eq_bind,
    Option.bind_some, List.getElem?_zipWith, List.getElem?_map, List.getElem?_eq_getElem k]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega)]
  simp only [Option.bind_some, twice, image_zero, read_of]
theorem blame₄ : fourthBlame (oracles toy) (vw₂ toy fresh) (e₃ toy fresh) (e₄ toy fresh) = none :=
  (fourthBlame_none ..).2 ⟨fun j _ ⟨op, e, ne⟩ => ne (by
      simp only [e₃, thirdAt, imagesAt]; rw [show openingAt _ j _ _ = some op from e]; rfl),
    fun _ _ ⟨C, _, e⟩ => by rw [image_of toy fresh] at e; cases e⟩
theorem publics_img : (publics toy fresh).img = 0 := funext fun C => by
  simp only [publics, published, image_of toy fresh]; rfl
/-- The states of party i after each round, and its certification. -/
def r₁ (i : Fin ℓ.n) : Run (G (fns ℓ) (caps toy)) := .one (drawOf toy fresh i) (roleOf toy fresh i) (e₁ toy fresh i)
def r₂ (i : Fin ℓ.n) : Run (G (fns ℓ) (caps toy)) :=
  .two (drawOf toy fresh i) (roleOf toy fresh i) (vw₁ toy fresh) (e₁ toy fresh) (e₂ toy fresh i, 0)
def upper (i j : Fin ℓ.n) : Dig := if i < j then giveAt (oracles toy) i (drawOf toy fresh i) (vw₂ toy fresh) (e₂ toy fresh) j else 0
def r₃ (i : Fin ℓ.n) : Run (G (fns ℓ) (caps toy)) := .three (drawOf toy fresh i) (roleOf toy fresh i) (vw₁ toy fresh) (vw₂ toy fresh)
  (e₁ toy fresh) (coins toy fresh).1 (coins toy fresh).2 (upper toy fresh i) (e₃ toy fresh i)
def links (i j : Fin ℓ.n) : Dig := if j < i then hk (oracles toy)
  (.give (downAt (oracles toy) i (drawOf toy fresh i) (vw₁ toy fresh) (vw₂ toy fresh) (parcel toy fresh · i) j)) else upper toy fresh i j
def got (i j : Fin ℓ.n) : List Key :=
  if j < i then gotAt (oracles toy) i (drawOf toy fresh i) (vw₁ toy fresh) (vw₂ toy fresh) (parcel toy fresh · i) j else []
def r₄ (i : Fin ℓ.n) : Run (G (fns ℓ) (caps toy)) := .four (drawOf toy fresh i) (roleOf toy fresh i) (vw₂ toy fresh) (vw₃ toy fresh)
  (coins toy fresh).1 (coins toy fresh).2 (e₃ toy fresh) (links toy fresh i) (got toy fresh i) (e₄ toy fresh i)
def secret (i : Fin ℓ.n) : List Key := secretAt (oracles toy) i (roleOf toy fresh i) (got toy fresh i)
def record : RecoveryData (G (fns ℓ) (caps toy)) := ⟨vw₄ toy fresh, publics toy fresh, fun i => (boxAt (oracles toy) (seedOf i) i
  (keyNameAt (oracles toy) (description toy) (vw₄ toy fresh) (publics toy fresh)) (flat (secret toy fresh i)), 0)⟩
theorem listed (i) : SessionListed (oracles toy) (publics toy fresh) i (secret toy fresh i) := by
  rw [SessionListed, rootAt, secret, secretAt, publics, published]
  erw [List.getD_cons_zero]
  dsimp only
  rw [e₃, thirdAt, sessionAt]
theorem step₁ (i) : run (oracles toy) () (roundZ (T := T (fns ℓ) (caps toy)) (description toy) (seedOf i) i false (r₁ toy fresh i) (.one (e₁ toy fresh))) =
    some (.two (e₂ toy fresh i, 0), some (r₂ toy fresh i)) := by
  rw [r₁, run_one _ _ _ _ _ _ _ _ (shaped₁ toy fresh), if_pos ⟨rfl, blame₁ toy fresh⟩]; rfl
theorem step₂ (i) : run (oracles toy) () (roundZ (T := T (fns ℓ) (caps toy)) (description toy) (seedOf i) i false (r₂ toy fresh i) (.two fun j => (e₂ toy fresh j, 0))) =
    some (.three (e₃ toy fresh i) ((above (G := G (fns ℓ) (caps toy)) i).map (parcel toy fresh i)) ((dealtBy (G := G (fns ℓ) (caps toy)) i).map fun _ => 0),
      some (r₃ toy fresh i)) := by
  rw [r₂, run_two, if_pos ⟨rfl, blame₂ toy fresh⟩, piecesAt]
  simp only [run_piece, piece_at]
  rw [show ∀ l : List (PieceSet (G (fns ℓ) (caps toy))), l.mapM (fun _ => some ((0 : Fin 64), (0 : Pair))) = some (l.map fun _ => (0, 0)) from
    fun l => by induction l <;> simp [*]]
  simp only [Option.map_some, List.map_map]; rfl
theorem fits₃ (i) : Fits i 3 (.three (e₃ toy fresh) (parcel toy fresh · i)) := ⟨rfl, shaped₃ toy fresh, fun j _ => parcel_length toy fresh j i⟩
theorem step₃ (i) : run (oracles toy) () (roundZ (T := T (fns ℓ) (caps toy)) (description toy) (seedOf i) i false (r₃ toy fresh i)
    (.three (e₃ toy fresh) (parcel toy fresh · i))) = some (.four (e₄ toy fresh i), some (r₄ toy fresh i)) := by
  have lt (j) (h : j ∈ below (G := G (fns ℓ) (caps toy)) i) : j < i := by simpa [below] using h
  rw [r₃, run_three _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fits₃ toy fresh i), if_pos]
  · rfl
  refine ⟨rfl, fun j hj => ?_, fun j hj => ?_⟩
  · unfold Tagged e₃ thirdAt; dsimp only; rw [above_map, if_pos (lt j hj)]; rfl
  · have := sent_le j i; have := dealtBy_le j; have := held_le j
    unfold Dealt FirstEntry.deal e₁ firstAt gotAt; dsimp only; rw [above_map, if_pos (lt j hj)]
    exact congrArg (fun l => some (hk (oracles toy) (.dealDigest _ j i l)))
      (hide_twice _ _ (by simp only [seedsAt, List.length_map, Setting.width]; omega)).symm
theorem step₄ (i) : run (oracles toy) () (roundZ (T := T (fns ℓ) (caps toy)) (description toy) (seedOf i) i false (r₄ toy fresh i) (.four (e₄ toy fresh))) =
    some (.certification (vw₄ toy fresh) (publics toy fresh) ((record toy fresh).certifications i), none) := by
  rw [r₄, run_four _ _ _ _ _ _ _ _ _ _ _ _ _ toy.mem _ _ (shaped₄ toy fresh), if_pos ⟨rfl, blame₄ toy fresh⟩, run_load]
  erw [if_pos (loads toy (i := i) rfl (listed toy fresh i) (publics_img toy fresh)).1]; rfl
theorem box_length (i) : ((record toy fresh).certifications i).1.1.length = 32 * secretLength (G := G (fns ℓ) (caps toy)) i := by
  have := secretLength_le (G := G (fns ℓ) (caps toy)) i
  simp only [record, boxAt, xorBytes_length, flat_length, secret, secretAt_length, length_B]; omega
theorem isRecord : IsRecord (description toy) (recordBytes (description toy) (record toy fresh)) (record toy fresh) :=
  ⟨fun j => ⟨(shaped₃ toy fresh j).2.1, box_length toy fresh j⟩, rfl⟩
/-- The group of the run. -/
def group : Group (G (fns ℓ) (caps toy)) :=
  groupOf (oracles toy) (gidAt (oracles toy) (description toy) (record toy fresh)) (publics toy fresh)
theorem checks : run (oracles toy) () (check (T := T (fns ℓ) (caps toy)) (description toy) (record toy fresh)) = some (group toy fresh) := by
  rw [run_check _ () _ _ (isRecord toy fresh), if_pos fun j => show Certified (oracles toy) (description toy) (record toy fresh) j from rfl]; rfl
theorem recovers (i) : ∃ x, run (oracles toy) () (recover (T := T (fns ℓ) (caps toy)) (description toy) (seedOf i) i (record toy fresh)) =
    some (group toy fresh, x) ∧ x.i = i ∧ ∀ S, shareOf x.E x.i S = 0 := by
  have l := loads toy (y := publics toy fresh) (i := i) (secret := keys (flat (secret toy fresh i))) rfl
    (by rw [keys_flat]; exact listed toy fresh i) (publics_img toy fresh)
  have := secretLength_le (G := G (fns ℓ) (caps toy)) i
  unfold recover
  rw [run_bind, checks, Option.bind_some, run_bind]
  erw [unbox_boxAt _ _ _ _ _ (by rw [flat_length, secret, secretAt_length]; omega)]
  rw [Option.bind_some, run_bind, run_load]
  erw [if_pos l.1]
  exact ⟨_, rfl, rfl, l.2⟩
end Rime.Tie.OpenTie.Witness
