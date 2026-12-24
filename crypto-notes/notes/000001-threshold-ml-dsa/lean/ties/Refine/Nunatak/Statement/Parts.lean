import Refine.Nunatak.Statement.Values
/-!
# The pieces, the commitment and the tags

Each claim says that a call returns, on values in the ranges that its callers keep, and gives the model's value.
-/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol

/-- The number of arcs k and the precision b of a side. -/
def arcs : nunatak.adder.Side → ℕ | .Nonce | .BandNonce => 8 | .Commit | .BandCommit => 16
def precision : nunatak.adder.Side → ℕ | .Nonce | .BandCommit => 16 | .Commit => 14 | .BandNonce => 17

/-- **The index of a piece** (Statement.Round), and the values that a holder forms from its pieces: ξ, the indices of a
nonce piece, W, X', ξ' and the indices of X', with η in the top four bits for pieces A and B. Piece C alone takes the
rounding g. -/
structure Pieces : Prop where
  index : ∀ side (x : U64), x.val < arcs side * q →
    nunatak.adder.index side x ⦃ r => r.val = index (arcs side) (precision side) (x.val : ZMod (arcs side * q)) ⦄
  xi : ∀ p x, IsNonce p x → nunatak.pieces.NoncePiece.xi p ⦃ v => Below q v.val (xi x) ⦄
  indices : ∀ p x, IsNonce p x →
    nunatak.pieces.NoncePiece.indices p ⦃ v => nats v.val = List.ofFn fun i => Nunatak.index 8 16 (x i) ⦄
  commitment : ∀ m A p x d a (K : Piece) g (rounding : Option (Slice U8)), IsMat m A → IsNonce p x → IsAttempt d a →
    (match rounding with | some s => K = 2 ∧ Below 8 s.val g | none => K ≠ 2) →
    nunatak.pieces.commitment m p d rounding ⦃ w => Below q w.val (wOf A K g x (maskImage A a)) ⦄
  commitX : ∀ (w : Slice U32) (u : Slice U8) (common : Bool) (K : Piece) W U, Below q w.val W → Fins u.val U →
    (common = true ↔ K = 2) → nunatak.pieces.commit_x w u common ⦃ v => Below (16 * q) v.val (x'Of K W U) ⦄
  commitXi : ∀ (x : Slice U64) (X' : Vec 6 (ZMod (16 * q))), Below (16 * q) x.val X' →
    nunatak.pieces.commit_xi x ⦃ v => Below q v.val fun k => ((X' k).val : Fq) ⦄
  commitIndices : ∀ (x : Slice U64) (X' : Vec 6 (ZMod (16 * q))) (eta : Option (Slice U8)) (η : Eta),
    Below (16 * q) x.val X' → (match eta with | some s => Below 16 s.val η | none => η = 0) →
    nunatak.pieces.commit_indices x eta ⦃ v =>
      nats v.val = List.ofFn fun k => (Nunatak.index 16 14 (X' k) + 2 ^ 14 * (η k).val) % 2 ^ 18 ⦄

/-- **The tags** (Statement.Protocol): χ v, the key tags, Σ c_k U_k, sums, the test of equality, the encodings, and the
polynomial tag on η in the field of 2^256 elements. -/
structure Tags : Prop where
  apply : ∀ c χ (x x2 : Slice U32) v, IsChi c χ → IsPair x.val x2.val v →
    nunatak.tags.Chi.apply c x x2 ⦃ t => IsTag t (applyChi χ v) ⦄
  keyTags : ∀ c (masks : Slice RustTag) (s1 s2 : Slice U32) (κ : BatchKey) s, IsChi c κ.1 → IsTags masks.val κ.2 →
    IsPair s1.val s2.val s → nunatak.tags.key_tags c masks s1 s2 ⦃ u => IsTags u.val (keyTags κ s) ⦄
  combine : ∀ p c (u : Slice RustTag) U, IsChallenge p c → IsTags u.val U →
    nunatak.tags.combine p u ⦃ t => IsTag t (combine c U) ⦄
  plus : ∀ a b x y, IsTag a x → IsTag b y → nunatak.tags.plus a b ⦃ t => IsTag t (x + y) ⦄
  same : ∀ a b : RustTag, nunatak.tags.same a b ⦃ r => r = true ↔ a = b ⦄
  encode : ∀ a x (out : alloc.vec.Vec U8), IsTag a x → out.val.length < 2 ^ 30 →
    nunatak.tags.encode a out ⦃ r => bytes r.val = bytes out.val ++ tagBytes x ⦄
  decode : ∀ (b : Slice U8) (a : Usize), a.val + 27 ≤ b.val.length → nunatak.tags.decode b a ⦃ r =>
    match r, residuesAt 24 9 (bytes b.val) a.val with
    | some t, some x => IsTag t x
    | none, none => True
    | _, _ => False ⦄
  fieldBytes : ∀ x, nunatak.tags.field_bytes x ⦃ b => bytes b.val = fieldBytes (gf x) ⦄
  fieldFrom : ∀ (b : Slice U8) (a : Usize), a.val + 32 ≤ b.val.length →
    nunatak.tags.field_from b a ⦃ x => gf x = fieldAt (bytes b.val) a.val ⦄
  fieldMac : ∀ d b x, nunatak.tags.field_mac d b x ⦃ y => gf y = gf d * gf x + gf b ⦄
  etaTag : ∀ d b (e : Slice U8) (η : Eta), Below 16 e.val η →
    nunatak.tags.eta_tag d b e ⦃ y => gf y = etaMac.tag (gf d, gf b) η ⦄
  etaMatches : ∀ d b (e : Slice U8) y (η : Eta), Below 16 e.val η →
    nunatak.tags.eta_matches d b e y ⦃ r => r = true ↔ gf y = etaMac.tag (gf d, gf b) η ⦄

end Refine.Nunatak
