import Refine.RimeStamped.Witness.Toy
import Refine.RimeStamped.Proof.LoadModel
import Refine.RimeStamped.Proof.KeygenForms
import Refine.RimeStamped.Proof.Model
import Refine.RimeStamped.Statement.Game
import Refine.Rime87.Witness.Run
/-! # An honest run of the model at toy functions, from key generation to a signature

SHAKE128 gives zeros, so A = 0. SHAKE256 gives one stream, but on inputs of 104 bytes, which name identity keys and root keys, and of 211
bytes, which give the content: there the digits are zero. F makes each piece zero, gives 0 for coins, 1 for masks, and 255
else. Any signer set signs. -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Witness
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Common Finset Rime.Mldsa87.Encoding Stamped
open MaskedForm.Tie (value_bind value_map value_pure)
open MaskedForm.Tie.Witness.Whole (spread_sum)
attribute [local irreducible] keyCheckOne gaussianSample cells Wide.intt narrow

def fns (ρ : Row) : Fns where
  F _ purpose c _ i := if purpose = 7 then pieceByte ρ.dist c i else if purpose = 5 then 0 else if purpose = 3 then 1 else 255
  made _ := true
  pub x _ := x 0
  sign _ _ _ _ := some 0
  verify _ _ _ _ := true
  ek _ := 0
  valid _ := true
  enc _ _ := (0, 0)
  dec _ _ := 0
variable {ρ : Row} {a b a' b' : ℤ} (toy : Toy ρ a b a' b')
include toy in
theorem small : ρ.n ≤ 5 := (sizes ρ toy.mem).2.2.1
def caps : Caps ρ.n := ⟨∅, ⟨0, by have := sizes ρ toy.mem; omega⟩, 0, 0, 0, 0, 0⟩
/-- The middle digit of each column. -/
def middle (ρ : Row) : Stream := fun i => .ofNat 256 (ρ.bases.getD (i / 256) 0 / 2)
def oracles : Oracles (fns ρ) (caps toy) := ⟨fun y => if y.length = 104 then fun _ => y.getD 72 0 else
  if y.length = 211 then (if y.getD 208 0 = 1 then middle ρ else 0) else stream, fun _ _ => 0⟩
/-- The seed of party j, and the description with the keys of these seeds. -/
def seedOf (j : Fin ρ.n) : Key := fun _ => .ofNat 256 j.val
def description : Description (G (fns ρ) (caps toy)) := ⟨[], fun j _ => .ofNat 256 j.val⟩
theorem names : Names (description toy) := ⟨by show 0 < 256; omega, fun i j h => by
  have := congrArg Fin.val (congrFun h 0)
  have := i.isLt; have := j.isLt; have := (small toy)
  simp only [description, Fin.val_ofNat] at *
  exact Fin.ext (by omega)⟩
theorem lists (j : Fin ρ.n) : Lists (oracles toy) (description toy) j (seedOf j) := ⟨rfl, funext fun _ => by
  have e : input (wire (fns ρ) (caps toy)) (.identity (seedOf j)) =
      (ascii "rime/keygen/identity" ++ List.replicate 44 0 ++ le64 32) ++ (seedOf j).bytes := by
    simp only [input, frame, List.flatMap_cons, List.flatMap_nil, length_B, List.append_nil, List.append_assoc]; rfl
  have l : (ascii "rime/keygen/identity" ++ List.replicate 44 0 ++ le64 32).length = 72 := by decide
  show _ = Stream.cut ((oracles toy).shake256 (input (wire (fns ρ) (caps toy)) (.identity (seedOf j)))) 0 32 0
  rw [e, oracles]; dsimp only
  rw [if_pos (by rw [List.length_append, l, length_B]), List.getD_append_right _ _ _ _ l.le, l]; rfl⟩

/-! ## Key generation -/
theorem piece_at (s sid C) : pieceAt (oracles toy) s sid C = some (0, 0) := by
  have t (k r) : tryAt (oracles toy) k sid C r = some 0 := toy.draw
  have : scaled (0 : Pair) = 0 := by ext <;> simp [scaled]
  rw [pieceAt, show List.finRange 64 = 0 :: (List.finRange 64).tail from rfl, triesAt, t, Option.bind_some, this,
    if_pos (.inr (by rw [Row.keeps, toy.check, Bool.or_true]))]
theorem image_zero (A : Mat) : image A 0 = 0 := by funext p; simp [image, Mat.app, modq, ringMul]
/-- Load passes where all identifiers are 255 and all images are zero, and gives the share zero. -/
theorem loads {P : Public (G (fns ρ) (caps toy))} (ids : ∀ j, P.ids j = (fun _ => 255, (above j).map fun _ _ => 255, none))
    (img : P.img = 0) (i secret) : Loads (oracles toy) P i secret ∧ ∀ S, shareOf (heldAt (oracles toy) P i secret).E i S = 0 := by
  have z (C) : pieceOr (oracles toy) P i secret C = 0 := by rw [pieceOr, drawnAt, piece_at]; rfl
  have s (S) : shareOf (heldAt (oracles toy) P i secret).E i S = 0 := sum_eq_zero fun C _ => by
    have : scaled (0 : Pair) = 0 := by ext <;> simp [scaled]
    simp only [heldAt, z, ite_self, this, smul_zero]
  refine ⟨⟨by rw [OwnListed, ids]; rfl, fun j hj => ?_, fun C _ => by rw [drawnAt, piece_at]; rfl,
    fun C _ => by rw [z, img, image_zero]; rfl, fun S _ => by rw [s]; exact toy.check⟩, s⟩
  rw [PairListed, ids, above_map, if_pos (min_lt_max.2 ((mem_others _ _).1 hj).symm)]; rfl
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
theorem hide_twice {G : Setting} (l : List Key) (pad : Fin G.width → Key) (h : l.length ≤ G.width) : hide (hide l pad) pad = l :=
  List.ext_getElem (by simp [hide]; omega) fun k _ _ => by
    simp only [hide, List.getElem_zipWith]; funext i; exact Fin.ext (by simp [Rime.xor])
theorem parcel_length (j l : Fin ρ.n) : (parcel toy fresh j l).2.length = (sent (G := G (fns ρ) (caps toy)) j l).length := by
  have := sent_le (G := G (fns ρ) (caps toy)) j l; have := dealtBy_le (G := G (fns ρ) (caps toy)) j; have := held_le (G := G (fns ρ) (caps toy)) j
  simp only [parcel, parcelAt, hide, seedsAt, List.length_zipWith, List.length_map]
  erw [List.length_ofFn]; unfold Setting.width; omega
theorem shaped₃ (j : Fin ρ.n) : Shaped j (.three (e₃ toy fresh j)) := by
  have := dealtBy_le (G := G (fns ρ) (caps toy)) j; have := held_le (G := G (fns ρ) (caps toy)) j
  refine ⟨List.length_map _, ⟨List.length_map _, by simp [e₃, thirdAt]⟩, ?_⟩
  simp only [e₃, thirdAt, imagesAt, openingAt]; split
  · rfl
  · simp only [Option.map_some, List.length_zipWith, List.length_map, List.length_ofFn, Option.some.injEq]; omega
theorem shaped₄ (j : Fin ρ.n) : Shaped (φ := fns ρ) (κ := caps toy) j (.four (e₄ toy fresh j)) := by
  simp only [Shaped, e₄, openingAt]; split <;> simp [*]
theorem shaped₁ (j : Fin ρ.n) : Shaped (φ := fns ρ) (κ := caps toy) j (.one (e₁ toy fresh j)) := List.length_map _
theorem blame₁ : firstBlame (oracles toy) (description toy) (e₁ toy fresh) = none := unnamed_none.2 fun j _ ⟨k, hk, e, ne⟩ => ne (by
  rw [FirstEntry.deal, e₁, firstAt, above_map, if_pos (by simpa [above] using hk), seedsAt, e]; rfl)
theorem blame₂ : secondBlame (oracles toy) (description toy) (vw₁ toy fresh) (e₁ toy fresh) (fun j => (e₂ toy fresh j, 0)) = none :=
  orElse_none.2 ⟨unnamed_none.2 fun _ _ h => h rfl, orElse_none.2 ⟨naming_none.2 fun _ _ h => h rfl, naming_none.2 fun _ _ h => h rfl⟩⟩
theorem image_of (hρ : ρ ∈ served) (C) : imageOf (oracles toy) (vw₂ toy fresh) (e₃ toy fresh) (e₄ toy fresh) C = some 0 := by
  obtain ⟨t1, t2, -⟩ := sizes ρ hρ
  obtain ⟨j, hj⟩ := dealer_some (G := G (fns ρ) (caps toy)) (by show 1 ≤ ρ.t; omega) t2 C
  have m := (mem_dealtBy j C).2 hj
  have k := List.idxOf_lt_length_of_mem m
  have := dealtBy_le j; have := held_le j
  have twice (x y : Wide) : Wide.xor (Wide.xor x y) y = x := funext fun i => Fin.ext (by simp [Wide.xor])
  simp only [imageOf, hj, e₃, e₄, thirdAt, imagesAt, openingAt, if_neg (List.ne_nil_of_mem m), Option.map_some, Option.bind_eq_bind,
    Option.bind_some, List.getElem?_zipWith, List.getElem?_map, List.getElem?_eq_getElem k]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega)]
  simp only [Option.bind_some, twice, image_zero, read_of]
theorem blame₄ (hρ : ρ ∈ served) : fourthBlame (oracles toy) (vw₂ toy fresh) (e₃ toy fresh) (e₄ toy fresh) = none :=
  (fourthBlame_none ..).2 ⟨fun j _ ⟨op, e, ne⟩ => ne (by
      simp only [e₃, thirdAt, imagesAt]; rw [show openingAt _ j _ _ = some op from e]; rfl),
    fun _ _ ⟨C, _, e⟩ => by rw [image_of toy fresh hρ] at e; cases e⟩
theorem publics_ids (j) : (publics toy fresh).ids j = (fun _ => 255, (above j).map fun _ _ => 255, none) := rfl
theorem publics_img (hρ : ρ ∈ served) : (publics toy fresh).img = 0 := funext fun C => by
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
def secret (i : Fin ρ.n) : List Key := secretAt (oracles toy) i (roleOf toy fresh i) (links toy fresh i) (got toy fresh i)
def record : RecoveryData (G (fns ρ) (caps toy)) := ⟨vw₄ toy fresh, publics toy fresh, fun i => (boxAt (oracles toy) (seedOf i) i
  (keyNameAt (oracles toy) (description toy) (vw₄ toy fresh) (publics toy fresh)) (flat (secret toy fresh i)), 0)⟩
theorem step₁ (i) : run (oracles toy) () (Model.round tests (description toy) (seedOf i) i (r₁ toy fresh i) (.one (e₁ toy fresh))) =
    some (.two (e₂ toy fresh i, 0), some (r₂ toy fresh i)) := by
  rw [r₁, run_one _ _ _ _ _ _ _ _ (shaped₁ toy fresh), if_pos ⟨rfl, blame₁ toy fresh⟩]; rfl
theorem step₂ (i) : run (oracles toy) () (Model.round tests (description toy) (seedOf i) i (r₂ toy fresh i) (.two fun j => (e₂ toy fresh j, 0))) =
    some (.three (e₃ toy fresh i) ((above (G := G (fns ρ) (caps toy)) i).map (parcel toy fresh i)), some (r₃ toy fresh i)) := by
  rw [r₂, run_two, if_pos ⟨rfl, blame₂ toy fresh⟩, piecesAt]
  simp only [run_piece, piece_at]
  rw [show ∀ l : List (PieceSet (G (fns ρ) (caps toy))), l.mapM (fun _ => some ((0 : Fin 64), (0 : Pair))) = some (l.map fun _ => (0, 0)) from
    fun l => by induction l <;> simp [*]]; rfl
theorem fits₃ (i) : Fits i 3 (.three (e₃ toy fresh) (parcel toy fresh · i)) := ⟨rfl, shaped₃ toy fresh, fun j _ => parcel_length toy fresh j i⟩
theorem step₃ (i) : run (oracles toy) () (Model.round tests (description toy) (seedOf i) i (r₃ toy fresh i)
    (.three (e₃ toy fresh) (parcel toy fresh · i))) = some (.four (e₄ toy fresh i), some (r₄ toy fresh i)) := by
  have lt (j) (h : j ∈ below (G := G (fns ρ) (caps toy)) i) : j < i := by simpa [below] using h
  rw [r₃, run_three _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fits₃ toy fresh i), if_pos]
  · rfl
  refine ⟨rfl, fun j hj => ?_, fun j hj => ?_⟩
  · unfold Tagged e₃ thirdAt; dsimp only; rw [above_map, if_pos (lt j hj)]; rfl
  · have := sent_le j i; have := dealtBy_le j; have := held_le j
    unfold Dealt FirstEntry.deal e₁ firstAt gotAt; dsimp only; rw [above_map, if_pos (lt j hj)]
    exact congrArg (fun l => some (hk (oracles toy) (.dealDigest _ j i l)))
      (hide_twice _ _ (by simp only [seedsAt, List.length_map, Setting.width]; omega)).symm
theorem step₄ (hρ : ρ ∈ served) (i) : run (oracles toy) () (Model.round tests (description toy) (seedOf i) i (r₄ toy fresh i) (.four (e₄ toy fresh))) =
    some (.certification (vw₄ toy fresh) (publics toy fresh) ((record toy fresh).certifications i), none) := by
  rw [r₄, run_four _ _ _ _ _ _ _ _ _ _ _ _ _ hρ _ _ (shaped₄ toy fresh), if_pos ⟨rfl, blame₄ toy fresh hρ⟩, run_load]
  erw [if_pos (loads toy (publics_ids toy fresh) (publics_img toy fresh hρ) _ _).1]; rfl
theorem box_length (i) : ((record toy fresh).certifications i).1.1.length = 32 * secretLength (G := G (fns ρ) (caps toy)) i := by
  have := secretLength_le (G := G (fns ρ) (caps toy)) i
  simp only [record, boxAt, xorBytes_length, flat_length, secret, secretAt_length, length_B]; omega
theorem isRecord : IsRecord (description toy) (recordBytes (description toy) (record toy fresh)) (record toy fresh) :=
  ⟨fun j => ⟨(shaped₃ toy fresh j).2.1, box_length toy fresh j⟩, rfl⟩
/-- The group of the run. -/
def group : Group (G (fns ρ) (caps toy)) :=
  groupOf (oracles toy) (gidAt (oracles toy) (description toy) (record toy fresh)) (publics toy fresh)
theorem checks : run (oracles toy) () (check (description toy) (record toy fresh)) = some (group toy fresh) := by
  rw [run_check _ () _ _ (isRecord toy fresh), if_pos fun j => show Certified (oracles toy) (description toy) (record toy fresh) j from rfl]; rfl
theorem recovers (hρ : ρ ∈ served) (i) : ∃ x, run (oracles toy) () (recover (description toy) (seedOf i) i (record toy fresh)) =
    some (group toy fresh, x) ∧ x.i = i ∧ ∀ S, shareOf x.E x.i S = 0 := by
  have l := loads toy (publics_ids toy fresh) (publics_img toy fresh hρ) i (keys (flat (secret toy fresh i)))
  have := secretLength_le (G := G (fns ρ) (caps toy)) i
  unfold recover
  rw [run_bind, checks, Option.bind_some, run_bind]
  erw [unbox_boxAt _ _ _ _ _ (by rw [flat_length, secret, secretAt_length]; omega)]
  rw [Option.bind_some, run_bind, run_load]
  erw [if_pos l.1]
  exact ⟨_, rfl, rfl, l.2⟩

/-! ## A session -/
variable {fresh} {g : Group (G (fns ρ) (caps toy))} {S : SignerSet (G (fns ρ) (caps toy))} {c : Batch ρ} {y : Asked ρ}
theorem matrix_zero (rho) : (oracles toy).matrix rho = 0 := by
  funext r s k
  have : Wide.rej (Stream.cut (fun _ => 0) 0 1344) = 0 := funext fun k => by
    simp only [Wide.rej_form]
    cases (Wide.taken _)[k.val]? <;> simp [Wide.triple, Wide.byte, Stream.cut]
  show Wide.intt (Wide.rej (Stream.cut (fun _ => 0) 0 1344)) k = 0
  rw [this]; simp [Wide.intt_form]
include toy in
theorem stays : Stays (fns ρ) ρ := fun _ _ => by
  rw [(sizes ρ toy.mem).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  show Mldsa87.low (n := 48) 12 (Block.cut (fun _ => 255) 0 48) = false
  decide +kernel
theorem content_at (D mu : Dig) (x : Fin 256) (k : ℕ) : (oracles toy).shake256 (frame "rime/stamped-87/content" [D.bytes, mu.bytes ++ x :: le16 k]) =
    if x = 1 then middle ρ else 0 := by
  have e : frame "rime/stamped-87/content" [D.bytes, mu.bytes ++ x :: le16 k] =
      (padded "rime/stamped-87/content" ++ le64 64 ++ D.bytes ++ le64 67 ++ mu.bytes) ++ x :: le16 k := by
    simp only [frame, List.flatMap_cons, List.flatMap_nil, length_B, List.append_nil, List.append_assoc, List.length_append, List.length_cons]; rfl
  have l : (padded "rime/stamped-87/content" ++ le64 64 ++ D.bytes ++ le64 67 ++ mu.bytes).length = 208 := by
    simp only [List.length_append, length_B]; rfl
  rw [e, oracles]; dsimp only
  rw [if_neg (by rw [List.length_append, l]; simp [le16]), if_pos (by rw [List.length_append, l]; rfl),
    List.getD_append_right _ _ _ _ l.le, l]; rfl
theorem digits_calm (k) : digitsAt (oracles toy) g S c y k = Live.Sign.calm ρ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := sizes ρ toy.mem
  have lt (i : ℕ) : ρ.bases.getD i 0 / 2 < 5 := by
    rw [List.getD_eq_getElem?_getD]; cases e : ρ.bases[i]? with
    | none => decide
    | some x => have := hb x (List.mem_of_getElem? e); simp only [List.mem_cons, List.not_mem_nil, or_false] at this; show x / 2 < 5; omega
  have top : 5 ≤ Streamed.top ρ := (by decide +kernel : ∀ ρ ∈ served, 5 ≤ Streamed.top ρ) ρ toy.mem
  have e : hs (oracles toy) (.digits (digestOf (oracles toy) g S c y) (muAt (oracles toy) g S c y) k) = (middle ρ).cut 0 (280 * ρ.m) :=
    congrArg (Stream.cut · 0 _) ((content_at toy (digestOf (oracles toy) g S c y) (muAt (oracles toy) g S c y) 1 k).trans (if_pos rfl))
  have kept : Streamed.kept ((middle ρ).cut 0 (280 * ρ.m)) = ((middle ρ).cut 0 (280 * ρ.m)).bytes := List.filter_eq_self.2 fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    have := lt ((0 + i.val) / 256)
    exact decide_eq_true (lt_of_le_of_lt (Nat.mod_le _ _) (by omega))
  funext j p
  have := j.isLt; have := p.isLt; have := lt j; have := hb _ (List.getElem_mem j.isLt)
  have d : (0 + (256 * j.val + p.val)) / 256 = j := by omega
  rw [digitsAt, e, Streamed.digitsOf, kept, B.bytes, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
  refine Fin.ext ?_
  show ρ.bases.getD ((0 + (256 * j.val + p.val)) / 256) 0 / 2 % 256 % ρ.bases[j.val] % (2 * (ρ.bases[j.val] / 2) + 1) = ρ.bases[j.val] / 2
  rw [d, List.getD_eq_getElem _ _ j.isLt]
  generalize ρ.bases[j.val] = x at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  obtain rfl | rfl | rfl | rfl := this <;> rfl
theorem passes : Passes (oracles toy) g S c y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, wb, -⟩ := sizes ρ toy.mem
  refine ⟨?_, by rw [funext (digits_calm toy)]; exact Live.Sign.narrow_calm ((by decide +kernel : ∀ ρ ∈ served, 0 < ρ.lam) ρ toy.mem)⟩
  have e : sessionOf (oracles toy) g S c y = (0 : Stream).cut 0 64 :=
    congrArg (Stream.cut · 0 _) ((content_at toy (digestOf (oracles toy) g S c y) (muAt (oracles toy) g S c y) 0 0).trans (if_neg (by decide)))
  rw [e, wb]; decide +kernel
theorem picked (k) : ∃ x, pickAt (oracles toy) g S c y k = some x := by
  have (o : Out) : sampleInBall (fipsAt (oracles toy) (take 64 o)) = Witness.challenge := by
    show sampleInBall (Stream.cut (if (take 64 o).length = 104 then fun _ => (take 64 o).getD 72 0 else
      if (take 64 o).length = 211 then (if (take 64 o).getD 208 0 = 1 then middle ρ else 0) else stream) 0 256) = _
    rw [if_neg (by rw [length_take64]; decide), if_neg (by rw [length_take64]; decide)]; exact ball_stream
  simp only [pickAt, pick, value_bind, value_map, value_pure, value_hf, Mldsa87.challenge, this, (sizes ρ toy.mem).2.2.2.2.2.2.2.2.2.2.1,
    challenge_passes, if_true, Option.map_some]
  exact ⟨_, rfl⟩
/-- The draws of a commitment: all nonces are (a, b), with the free part (a', b'). -/
def Drawn (a b a' b' : ℤ) (w : Body ρ) : Prop := (∀ k, w.x k = (fun _ => a, fun _ => b)) ∧ ∀ k, w.g k = (fun _ => a', fun _ => b')
theorem drawn (x tau) : ∃ w, Body.of (drawAt (oracles toy) x tau) = some w ∧ Drawn a b a' b' w := by
  have e (j : Fin ρ.slots) : drawAt (oracles toy) x tau j = gaussianSample ((ρ.width j).1, 1) ((ρ.width j).2, 1) fun _ _ => 255 := rfl
  rw [Body.of, if_pos fun j => by
    rw [e, Row.width]; split
    · rw [toy.core]; rfl
    · split
      · rw [toy.free]; rfl
      · exact toy.column]
  refine ⟨_, rfl, fun k => ?_, fun k => ?_⟩ <;> dsimp only <;> have := k.isLt
  · rw [e, Row.width, if_pos (by simp), toy.core]; rfl
  · rw [e, Row.width, if_neg (by simp), if_pos (by simp), toy.free]; rfl
abbrev masked {n : ℕ} := @MaskedForm.Tie.Witness.Whole.spread n
/-- The response of party j. -/
abbrev resp (S : SignerSet (G (fns ρ) (caps toy))) (j : Fin ρ.n) : Vec 7 Fq := (modq fun _ => a + a') + masked S.1 j
/-- Each attempt passes the accept test, and its response is the nonce with its free part under the masks. -/
theorem answered {x : Held (G (fns ρ) (caps toy))} (hx : ∀ S, shareOf x.E x.i S = 0) {t : Token ρ ((fns ρ).world87 (caps toy))}
    (ht : Drawn a b a' b' t.body) (k) : answersAt (oracles toy) g x t c y k = some (resp toy t.S x.i) := by
  obtain ⟨p, hp⟩ := picked toy (g := g) (S := t.S) (c := c) (y := y) k
  have z {n : ℕ} (u : Challenge) : scale u (0 : Vec n ℤ) = 0 := by funext i; simp [scale, ringMul]
  have z' {n : ℕ} (u : Challenge) : scale u (0 : Vec n Fq) = 0 := by funext i; simp [scale, ringMul]
  have z'' {n : ℕ} (u : Vec n ℤ) : scale 0 u = 0 := by funext i; simp [scale, ringMul]
  have m (lab) : masksAt x t.S.1 lab = masked t.S.1 x.i := rfl
  have yes (lb u) : acceptsAt (oracles toy) x t.S t.tau lb k p.c u = true := by
    have := toy.coins
    simp only [acceptsAt, accept, hx, cross, energy, Prod.fst_zero, Prod.snd_zero, z, dot, Pi.zero_apply, mul_zero, sum_const_zero,
      add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Int.toNat_natCast, Bool.or_eq_true, decide_eq_true_eq]
    generalize powers ρ.Z 64 192 = T at this ⊢
    refine .inr fun j hj => lt_of_eq_of_lt ?_ (this j hj)
    show ((le (Block.cut (fun _ => 0) 0 8) : ℕ) : ℤ) = 0
    decide +kernel
  rw [answersAt, hp, Option.bind_some, shareAt, if_pos (yes ..), m, bare, hx, digits_calm, ht.1, ht.2]
  simp only [mix, Live.Sign.calm_poly, z'', sum_const_zero, add_zero, Prod.fst_zero, show modq (0 : Vec 7 ℤ) = 0 from funext fun _ => Int.cast_zero,
    smul_zero, z']
  rfl
/-- The value that attempt k steers, on the total of such commitments. -/
theorem aims (hA : g.A = 0) (w : Fin ρ.n → Body ρ) (hw : ∀ j ∈ S.1, Drawn a b a' b' (w j)) (hc : c.total = totalOf S fun j => shown g.A (w j)) (k) :
    aimAt (oracles toy) g S c y k = fun _ => opened ρ.t (b + b') := by
  have z {n : ℕ} (u : Vec n Fq) : scale 0 u = 0 := by funext i; simp [scale, ringMul]
  have im (j) (hj : j ∈ S.1) (i) : ((shown g.A (w j)).1 k i).val = ((b + b' : ℤ) : Fq).val / 2 ^ 13 % 2 ^ 10 := by
    simp [shown, encode, (hw j hj).1, (hw j hj).2, image, hA, Mat.app, ringMul, modq]
  funext i
  simp only [aimAt, aim, digits_calm, mix, Live.Sign.calm_poly, z, sum_const_zero, add_zero, hA, hc, partsOf, decodeSum, totalOf, Pi.add_apply,
    Fin.val_ofNat]
  rw [← hA, sum_congr rfl fun j hj => im j hj i, sum_const, show S.1.card = ρ.t from S.2, hA]
  simp [Mat.app, ringMul, opened]
include toy in
theorem cells_zero : (cells 0 ρ.hidden fun _ => opened ρ.t (b + b')).w1 = 0 := by
  have t (e p) : turn (fun _ => 0) e p = 0 := by simp [turn]
  have p0 : phase (fun _ => 0) = fun _ => 0 := funext fun _ => by simp [phase]; decide +kernel
  have := toy.cell
  unfold cells; funext p
  simp only [Phases.a, Phases.b, phases, Fin.getElem_fin, Vector.getElem_ofFn, Pi.zero_apply, p0, t, add_zero]
  erw [Nat.div_eq_of_lt this]; rfl
include toy in
theorem combines (ct u s) (o : Offsets) : (combine 0 0 0 ct u (modq o.vec + ρ.t • modq (fun _ => a + a') + shiftOf s)).isSome := by
  have r : (Mat.app 0 (modq o.vec + ρ.t • modq (fun _ => a + a') + shiftOf s) - scale u fun i => ((high (0 : Vec 8 Fq) i).val * 2 ^ 13 : Fq)) = 0 := by
    have : (fun i => ((high (0 : Vec 8 Fq) i).val * 2 ^ 13 : Fq)) = 0 := funext fun i => by
      show (((Fin.ofNat 1024 ((((0 : Fq).val : ℤ) - modpm (0 : Fq).val 8192) / 8192).toNat).val : ℕ) * 2 ^ 13 : Fq) = 0
      decide +kernel
    rw [this]; funext i; simp [Mat.app, scale, ringMul]
  have u0 : useHint false 0 = 0 := by decide +kernel
  simp only [combine, r, Fin.getElem_fin, Vector.getElem_ofFn, Pi.zero_apply, u0]
  rw [if_pos]; · rfl
  refine ⟨lt_of_le_of_lt (Finset.sup_le (a := 520000) fun p _ => ?_) (by decide), fun p => by simpa using u0, by simp⟩
  obtain ⟨x, hx, e⟩ : ∃ x ∈ ([-1, 0, 1] : List ℤ), shiftOf s p = (x : Fq) := by
    simp only [shiftOf]; split_ifs
    all_goals first | exact ⟨0, by decide, Int.cast_zero.symm⟩ | exact ⟨1, by decide, Int.cast_one.symm⟩ | exact ⟨-1, by decide, (Int.cast_neg_natCast 1).symm.trans (by simp)⟩
  have ho : o.vec p ∈ ([-1, 0, 1] : List ℤ) := by unfold Offsets.vec; cases o.1 p <;> simp
  have := toy.short (o.vec p + x) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at *; omega)
  refine le_of_eq_of_le (congrArg (fun v : Fq => v.valMinAbs.natAbs) ?_) this
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, e, nsmul_eq_mul]; simp only [modq]; push_cast; ring
/-- A batch in which all signers answered with the masked nonces gives a signature. -/
theorem signs (hA : Assembles) (w : Fin ρ.n → Body ρ) (hw : ∀ j ∈ S.1, Drawn a b a' b' (w j))
    (hc : c.total = totalOf S fun j => shown (group toy fresh).A (w j)) (hy : y.ctx = []) (k) :
    ∃ x s, pickAt (oracles toy) (group toy fresh) S c y k = some x ∧
      combined (oracles toy) (group toy fresh) S c y k x (∑ j ∈ S.1, resp toy S j) = some s ∧
      signature (oracles toy) (group toy fresh) S c y k x (∑ j ∈ S.1, resp toy S j) = some (sigBytes s) := by
  have ex : (Fips204.expandA Fips204.ml87 (xof (oracles toy)) Refine.Mldsa.used (group toy fresh).rho.bytes).isSome := by
    have : ∀ y, Fips204.rejNTTPoly (xof (oracles toy)) Refine.Mldsa.used y = some (.replicate _ 0) := fun y => by
      show Fips204.first256 ((List.range 336).filterMap fun _ => Fips204.coeffFromThreeBytes 0 0 0) = _
      decide +kernel
    simp [Fips204.expandA, Fips204.every, this]
  have key : (group toy fresh).key = 0 := sum_eq_zero fun C _ => congrFun (publics_img toy fresh toy.mem) C
  have A0 : (group toy fresh).A = 0 := matrix_zero toy _
  obtain ⟨x, hx⟩ := picked toy (g := group toy fresh) (S := S) (c := c) (y := y) k
  obtain ⟨s, hs⟩ : ∃ s, combined (oracles toy) (group toy fresh) S c y k x (∑ j ∈ S.1, resp toy S j) = some s := by
    rw [combined, aims toy A0 w hw hc, key, A0, cells_zero toy, sum_add_distrib, spread_sum, add_zero, sum_const, show S.1.card = ρ.t from S.2]
    exact Option.isSome_iff_exists.1 (combines toy ..)
  exact ⟨x, s, hx, hs, by rw [(hA _ _ _ _ S c y k x _ rfl (by rw [hy]; decide)
    (by rw [(sizes ρ toy.mem).2.2.2.2.2.2.2.2.2.2.1]; decide) hx).2 ex, hs]; rfl⟩
end Rime.Mldsa87.StampedTie.Witness
