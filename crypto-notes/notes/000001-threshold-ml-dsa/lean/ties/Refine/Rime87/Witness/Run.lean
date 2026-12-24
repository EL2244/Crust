import Refine.Rime87.Witness.Toy
import Refine.Rime87.Proof.LoadModel
import Refine.Rime87.Proof.KeygenForms
import Refine.Rime87.Proof.SessionModel
import Refine.Rime87.Proof.CombineModel
/-! # An honest run of the model at toy functions, from key generation to a signature

SHAKE128 gives zeros, so A = 0. SHAKE256 gives one stream, but on inputs of 104 bytes, which name identity keys and root keys. F makes
each piece zero, gives 0 for coins, 1 for masks, and 255 else. Any signer set signs. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Witness.Whole
variable [Form]
set_option linter.unusedSectionVars false
open Classical Common Finset Rime.Mldsa87.Encoding Rime.Mldsa87.MaskedForm.Masked
attribute [local irreducible] keyCheck gaussianSample cells choose Wide.intt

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
variable {ρ : Row} {a b : ℤ} {w v : ℕ} (toy : Toy ρ a b w v)
def caps : Caps ρ.n := ⟨∅, ⟨0, toy.pos⟩, 0, 0, 0, 0, 0⟩
def oracles : Oracles (fns ρ) (caps toy) := ⟨fun y => if y.length = 104 then fun _ => y.getD 72 0 else stream, fun _ _ => 0⟩
/-- The seed of party j, and the description with the keys of these seeds. -/
def seedOf (j : Fin ρ.n) : Key := fun _ => .ofNat 256 j.val
def description : Description (G (fns ρ) (caps toy)) := ⟨[], fun j _ => .ofNat 256 j.val⟩
theorem names : Names (description toy) := ⟨by show 0 < 256; omega, fun i j h => by
  have := congrArg Fin.val (congrFun h 0)
  have := i.isLt; have := j.isLt; have := toy.small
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
  obtain ⟨t1, t2, -⟩ := masked_sizes hρ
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
  have (y : Out) : sampleInBall (fipsAt (oracles toy) (take 64 y)) = challenge := by
    show sampleInBall (Stream.cut (if (take 64 y).length = 104 then fun _ => (take 64 y).getD 72 0 else stream) 0 256) = _
    rw [if_neg (by rw [take, List.length_take, List.length_ofFn]; decide)]; exact ball_stream
  simp only [this, choose_some]
theorem values_nonce (x hd salt k) : (valuesAt (oracles toy) g x hd salt).nonce k = some (fun _ => a, fun _ => b) := toy.nonce
/-- The masks of party i among the signers S, which cancel in the sum. -/
def spread {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : Vec 7 Fq :=
  ∑ j, if i < j then (if j ∈ S.erase i then maskOf fun _ _ => 1 else 0) else -if j ∈ S.erase i then maskOf fun _ _ => 1 else 0
omit [Form] in
theorem spread_sum {n : ℕ} (S : Finset (Fin n)) : ∑ i ∈ S, spread S i = 0 := by
  unfold spread
  generalize (maskOf fun _ _ => 1) = μ
  have (i) (hi : i ∈ S) : (∑ j, if i < j then (if j ∈ S.erase i then μ else 0) else -if j ∈ S.erase i then μ else 0) =
      ∑ j ∈ S, if i < j then μ else if j < i then -μ else 0 := by
    rw [← Finset.sum_subset (subset_univ S) fun j _ hj => by simp [hj]]
    refine sum_congr rfl fun j hj => ?_
    obtain h | h | h := lt_trichotomy i j
    exacts [by simp [h, hj, h.ne'], by simp [h], by simp [h, hj, h.ne, not_lt.2 h.le]]
  rw [sum_congr rfl this, ← sum_product']
  refine sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ h e => h ?_) (fun p h => by simpa [and_comm] using h) fun _ _ => rfl
  · rcases lt_trichotomy p.1 p.2 with h | h | h <;> simp [h, not_lt.2 h.le]
  · simp [show p.1 = p.2 from (congrArg Prod.fst e).symm]
/-- Each attempt passes the accept test, and its response is the nonce under the masks. -/
theorem answered {x : Held (G (fns ρ) (caps toy))} (hx : ∀ S, shareOf x.E x.i S = 0) (S tk lb k c y) :
    shareAt (oracles toy) x S tk lb k c y = some (modq y.1 + spread S.1 x.i) := by
  have z {n : ℕ} : scale c (0 : Vec n ℤ) = 0 := by funext i; simp [scale, ringMul]
  have z' {n : ℕ} : scale c (0 : Vec n Fq) = 0 := by funext i; simp [scale, ringMul]
  have m (lab) : masksAt x S.1 lab = spread S.1 x.i := rfl
  have yes : acceptsAt (oracles toy) x S tk lb k c y = true := by
    have := toy.coins
    simp only [acceptsAt, accept, hx, cross, energy, Prod.fst_zero, Prod.snd_zero, z, dot, Pi.zero_apply, mul_zero, sum_const_zero,
      add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Int.toNat_natCast, Bool.or_eq_true, decide_eq_true_eq]
    generalize powers ρ.Z 64 192 = T at this ⊢
    refine .inr fun j hj => lt_of_eq_of_lt ?_ (this j hj)
    show ((le (Block.cut (fun _ => 0) 0 8) : ℕ) : ℤ) = 0
    decide +kernel
  rw [shareAt, if_pos yes, responseAt, hx, m]
  simp only [add_zero, Prod.fst_zero, show modq (0 : Vec 7 ℤ) = 0 from funext fun _ => Int.cast_zero,
    smul_zero, z']
/-- The sum of the padded cells, less the pads, opens to w. -/
theorem opens (hA : g.A = 0) (S : SignerSet (G (fns ρ) (caps toy))) (y : Fin ρ.n → Values ρ) (hy : ∀ j k, (y j).nonce k = some (fun _ => a, fun _ => b)) (k) :
    openSum ρ.t ((∑ j ∈ S.1, paddedAt g (y j)) k - (∑ j ∈ S.1, (y j).pad) k) = fun _ => (w : Fq) := by
  have : image g.A (fun _ => a, fun _ => b) = fun _ => (b : Fq) := by funext p; simp [image, hA, Mat.app, ringMul, modq]
  simp only [Finset.sum_apply, paddedAt, hy, Option.getD_some, this, sum_add_distrib, add_sub_cancel_right, sum_const,
    show S.1.card = ρ.t from S.2]
  exact toy.opened
include toy in
theorem cells_zero (j : Fin 8) : ∃ near : List (Fin (8 * 256)), near.length ≤ 3 ∧ ∀ p,
    (cells 0 ρ.hidden fun _ => (w : Fq)).w1 j p = 0 ∨ p ∈ near ∧ (cells 0 ρ.hidden fun _ => (w : Fq)).w1 j p = 15 := by
  have e (κ p) : Steer.cellV (phases 0 fun _ => (w : Fq)) κ p = v := by
    have t (e p) : turn (fun _ => 0) e p = 0 := by simp [turn]
    have p0 : phase (fun _ => 0) = fun _ => 0 := funext fun _ => by simp [phase]; decide +kernel
    simp only [Steer.cellV, Phases.a, Phases.b, phases, Fin.getElem_fin, Vector.getElem_ofFn, Pi.zero_apply, p0, t, add_zero]
    exact toy.cell
  have := toy.low
  rw [Steer.cells_eq 0 _ _ (fun _ => 0) (fun _ => 8 * ((v : ℤ) - 2048)) (fun p => by rw [e]; omega) fun p => by rw [e]; omega]
  refine ⟨nearest fun _ => 8 * ((v : ℤ) - 2048), List.length_take_le .., fun p => ?_⟩
  simp only [flip]
  split
  · rename_i h
    obtain ⟨e, -, he⟩ := h
    exact .inr ⟨List.mem_of_getElem? he, by rw [if_neg (by omega)]; decide⟩
  · exact .inl (by simp)
include toy in
theorem combines (j : Fin 8) (ct c s) : (combine 0 0 ((cells 0 ρ.hidden fun _ => (w : Fq)).w1 j) ct c
    (ρ.t • modq (fun _ => a) + shiftOf s)).isSome := by
  obtain ⟨near, l, h⟩ := cells_zero toy j
  generalize (cells 0 ρ.hidden fun _ => (w : Fq)).w1 j = u at h
  have r : (Mat.app 0 (ρ.t • modq (fun _ => a) + shiftOf s) - scale c fun i => ((high (0 : Vec 8 Fq) i).val * 2 ^ 13 : Fq)) = 0 := by
    have : (fun i => ((high (0 : Vec 8 Fq) i).val * 2 ^ 13 : Fq)) = 0 := funext fun i => by
      show (((Fin.ofNat 1024 ((((0 : Fq).val : ℤ) - modpm (0 : Fq).val 8192) / 8192).toNat).val : ℕ) * 2 ^ 13 : Fq) = 0
      decide +kernel
    rw [this]; funext i; simp [Mat.app, scale, ringMul]
  have u0 : useHint false 0 = 0 := by decide +kernel
  have u1 : useHint true 0 = 15 := by decide +kernel
  simp only [combine, r, Fin.getElem_fin, Vector.getElem_ofFn, Pi.zero_apply, u0]
  rw [if_pos]; · rfl
  refine ⟨lt_of_le_of_lt (Finset.sup_le (a := 500000) fun p _ => toy.short _ ?_) (by decide), fun p => ?_, ?_⟩
  · simp only [shiftOf]; split_ifs <;> simp
  · obtain e | ⟨-, e⟩ := h p <;> rw [e]
    · simpa using u0
    · rw [decide_eq_true (by decide)]; exact u1
  · refine (card_le_card (t := near.toFinset) fun p hp => ?_).trans ((List.toFinset_card_le _).trans (by omega))
    obtain e | ⟨e, -⟩ := h p
    · simp [e] at hp
    · exact List.mem_toFinset.2 e
/-- A desk on which all signers answered attempt k with the masked nonce gives a signature. -/
theorem signs (hρ : ρ ∈ served) (d : Desk (fns ρ) (caps toy)) (hc : d.ctx = []) (k : Fin ρ.K) (ho : d.opened k = fun _ => (w : Fq))
    (z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq)) (hz : ∀ j, z j k = some ((modq fun _ => a) + spread d.S.1 j)) :
    (d.first (oracles toy) (group toy fresh) z).isSome := by
  have ex : (Fips204.expandA Fips204.ml87 (xof (oracles toy)) Refine.Mldsa.used (group toy fresh).rho.bytes).isSome := by
    have : ∀ y, Fips204.rejNTTPoly (xof (oracles toy)) Refine.Mldsa.used y = some (.replicate _ 0) := fun y => by
      show Fips204.first256 ((List.range 336).filterMap fun _ => Fips204.coeffFromThreeBytes 0 0 0) = _
      decide +kernel
    simp [Fips204.expandA, Fips204.every, this]
  have key : (group toy fresh).key = 0 := sum_eq_zero fun C _ => congrFun (publics_img toy fresh hρ) C
  refine List.findSome?_isSome_iff.2 ⟨k, List.mem_finRange k, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, d.pick (oracles toy) (group toy fresh) k = some x := Option.isSome_iff_exists.1 (picked toy _ (d.mu (oracles toy) (group toy fresh)) (d.opened k))
  obtain ⟨j, -, e⟩ := Combine.pick_facts _ _ d k hx
  rw [if_pos (show d.Every z k from fun j _ => by rw [hz]; rfl), hx, Option.bind_some,
    (Combine.assembles _ _ _ _ d k x _ rfl (by rw [hc]; decide) hx).2 ex, Option.isSome_map,
    Combine.combined_eq _ _ d k (congrArg Pick.point e), ho, key, show (group toy fresh).A = 0 from matrix_zero toy _]
  simp only [hz, Option.getD_some, sum_add_distrib, spread_sum, add_zero, sum_const, show d.S.1.card = ρ.t from d.S.2]
  exact combines toy ..
end Rime.Mldsa87.MaskedForm.Tie.Witness.Whole
