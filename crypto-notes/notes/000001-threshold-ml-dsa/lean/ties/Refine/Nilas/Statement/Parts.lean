import Refine.Nilas.Values
import ShortLived.Commit
import Nilas.Statement.Game
/-!
# Claims on the parts that the steps share

Each claim says that a public function of the crate returns, with no panic and no overflow, the value that the model
defines, under premises that its callers meet. In `f x ⦃ r => P r ⦄` the call `f x` returns some `r` for which `P r`
holds. The parts here call no oracle; those that do are in `Refine.Nilas.Statement`.
-/
namespace Refine.Nilas
open Aeneas Aeneas.Std Result Common Rust nilas

/-- The matrix `m` holds `A`: its rows hold the transforms of `A`'s entries, as FIPS 204's ExpandA gives them. -/
def IsMat (m : mldsa.ring.Matrix) (A : Mat) : Prop :=
  ∃ Â : Vector (Vector Fips204.Rq 5) 6, Refine.Mldsa.IsMatrix m Â ∧ ∀ r c k, A r c k = (Fips204.intt Â[r][c])[k]

/-- Rotations, sums, rounding to `b` bits, packing, and the image `A x₁ + x₂`. -/
def Vectors : Prop :=
  (∀ g : U16, g.val < 512 → vector.negated g ⦃ r => r.val = (g.val + 256) % 512 ⦄) ∧
  (∀ (p : Words) (g : U16), Within q 1 [p] → g.val < 512 →
    vector.rotate p g ⦃ r => Within q 1 [r] ∧ modQ 1 [r] = rot (g.val : ZMod 512) (modQ 1 [p]) ⦄) ∧
  (∀ (p : Words) (g : U16) (b : U32), 1 ≤ b.val → b.val ≤ 23 → Within (2 ^ b.val) 1 [p] → g.val < 512 →
    vector.rotate_bits p g b ⦃ r => Within (2 ^ b.val) 1 [r] ∧
      modB b.val 1 [r] = rot (g.val : ZMod 512) (modB b.val 1 [p]) ⦄) ∧
  (∀ (p : Ints) (g : U16), Small (2 ^ 31) 1 [p] → g.val < 512 →
    vector.rotate_short p g ⦃ r => Small (2 ^ 31) 1 [r] ∧ intVec 1 [r] = rot (g.val : ZMod 512) (intVec 1 [p]) ⦄) ∧
  (∀ (s v : WordsK) (g : U16), Within q 6 s.val → Within q 6 v.val → g.val < 512 →
    vector.add_rotated s v g ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = modQ 6 s.val + rot (g.val : ZMod 512) (modQ 6 v.val) ⦄) ∧
  (∀ (s p : Words) (b : U32), 1 ≤ b.val → b.val ≤ 23 →
    vector.add_bits s p b ⦃ r => Within (2 ^ b.val) 1 [r] ∧ modB b.val 1 [r] = modB b.val 1 [s] + modB b.val 1 [p] ⦄) ∧
  (∀ (s v : WordsK) (g : U16) (b : U32), 1 ≤ b.val → b.val ≤ 23 → Within (2 ^ b.val) 6 v.val → g.val < 512 →
    vector.add_rotated_bits s v g b ⦃ r => Within (2 ^ b.val) 6 r.val ∧
      modB b.val 6 r.val = modB b.val 6 s.val + rot (g.val : ZMod 512) (modB b.val 6 v.val) ⦄) ∧
  (∀ (n : Usize) (b : U32), 1 ≤ b.val → 32 * n.val * b.val ≤ Usize.max →
    vector.packed_len n b ⦃ r => r.val = 32 * n.val * b.val ⦄) ∧
  (∀ (out : alloc.vec.Vec U8) (v : Slice Words) (n : Usize) (b : U32), n.val ≤ v.val.length → 1 ≤ b.val →
    b.val ≤ 23 → Within (2 ^ b.val) n.val v.val → out.val.length + 32 * n.val * b.val ≤ Usize.max →
    vector.put_polys out v n b ⦃ r => bytes r.val = bytes out.val ++ packed b.val n.val v.val ⦄) ∧
  (∀ (x : Slice U8) (a : Usize) (b : U32) (v : Slice Words) (n : Usize), n.val ≤ v.val.length → 1 ≤ b.val →
    b.val ≤ 23 → a.val + 32 * n.val * b.val ≤ x.val.length →
    vector.get_polys x a b v n ⦃ r => r.val.length = v.val.length ∧ Within (2 ^ b.val) n.val r.val ∧
      (∀ i < 256 * n.val, nat r.val i = field b.val ((bytes x.val).drop a.val) i) ∧ r.val.drop n.val = v.val.drop n.val ⦄) ∧
  (∀ (x : Slice U8) (a : Usize) (b : U32), 1 ≤ b.val → b.val ≤ 23 → a.val + 192 * b.val ≤ x.val.length →
    vector.get_vector x a b ⦃ r => Within (2 ^ b.val) 6 r.val ∧
      ∀ i < 1536, nat r.val i = field b.val ((bytes x.val).drop a.val) i ⦄) ∧
  (∀ p : Words, vector.poly_below_q p ⦃ r => r = true ↔ Within q 1 [p] ⦄) ∧
  (∀ (v : Slice Words) (n : Usize), n.val ≤ v.val.length → vector.below_q v n ⦃ r => r = true ↔ Within q n.val v.val ⦄) ∧
  (∀ x b : U32, x.val < q → 1 ≤ b.val → b.val ≤ 23 → vector.enc x b ⦃ r => r.val = enc b.val x.val ⦄) ∧
  (∀ x b : U32, 1 ≤ b.val → b.val ≤ 23 → x.val < 2 ^ b.val → vector.dec x b ⦃ r => r.val = dec b.val x.val ∧ r.val < q ⦄) ∧
  (∀ (w : WordsK) (b : U32), 1 ≤ b.val → b.val ≤ 23 → Within q 6 w.val →
    vector.enc_vector w b ⦃ r => Within (2 ^ b.val) 6 r.val ∧ modB b.val 6 r.val = ShortLived.enc b.val (modQ 6 w.val) ⦄) ∧
  (∀ (x : WordsK) (b : U32), 1 ≤ b.val → b.val ≤ 23 → Within (2 ^ b.val) 6 x.val →
    vector.dec_vector x b ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = ShortLived.dec (modB b.val 6 x.val) ⦄) ∧
  (∀ (out : alloc.vec.Vec U8) (z : IntsL) (b : U32), 1 ≤ b.val → b.val ≤ 23 → out.val.length + 160 * b.val ≤ Usize.max →
    vector.put_response out z b ⦃ r => bytes r.val = bytes out.val ++ packedZ b.val z.val ⦄) ∧
  (∀ (x : Slice U8) (b : U32), 1 ≤ b.val → b.val ≤ 23 → 160 * b.val ≤ x.val.length →
    vector.get_response x b ⦃ z => Small (2 ^ (b.val - 1) + 1) 5 z.val ∧
      ∀ i < 1280, int z.val i = centre b.val (field b.val (bytes x.val) i) ⦄) ∧
  ∀ (m : mldsa.ring.Matrix) (A : Mat) (x₁ : IntsL) (x₂ : IntsK), IsMat m A → Small q 5 x₁.val → Small q 6 x₂.val →
    vector.image m x₁ x₂ ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = image A (intVec 5 x₁.val, intVec 6 x₂.val) ⦄

/-- The ledger: the table of cosines, the charge of a challenge, and a spend that keeps the sums within the budget. -/
def Ledgers : Prop :=
  (∀ k : Usize, ledger.cosine k ⦃ r => r.val = cosTab k.val ⦄) ∧
  (∀ c : Words, ledger.charge c ⦃ r => ∀ j : Fin 128, (r.val[j.val]!).val = charge (signs c) j ⦄) ∧
  ledger.Ledger.empty ⦃ l => sums l = 0 ⦄ ∧
  (∀ (l : ledger.Ledger) (c : Words) (o B : U32), B.val < 2 ^ 20 → o.val < 2 ^ 20 → (∀ j, sums l j ≤ B.val * 2 ^ 32) →
    ledger.Ledger.spend l c o B ⦃ x => (x.1 = true ↔ Fits (sums l) (signs c) o.val B.val) ∧
      sums x.2 = if x.1 then sums l + charge (signs c) else sums l ⦄) ∧
  ∀ (l : ledger.Ledger) (B : U32), (∀ j, sums l j ≤ B.val * 2 ^ 32) →
    ledger.Ledger.headroom l B ⦃ r => r.val = (B.val * 2 ^ 32 - Finset.univ.sup (sums l)) / 2 ^ 32 ⦄

/-- The table sampler: a base draw from 16 bytes, and polynomials that weigh `used` layers of draws. -/
def Draws : Prop :=
  (∀ (x : Slice U8) (a : Usize), a.val + 16 ≤ x.val.length → draw.load x a ⦃ r => r.val = word128 (bytes x.val) a.val ⦄) ∧
  (∀ (x : Slice U8) (a : Usize), a.val + 1024 ≤ x.val.length →
    draw.batch x a ⦃ r => ∀ i < 64, (r.val[i]!).val = base (word128 (bytes x.val) (a.val + 16 * i)) ⦄) ∧
  (∀ w : Std.Array I32 6#usize, draw.count w ⦃ r => r.val = used (weights w) ⦄) ∧
  (∀ (w : Std.Array I32 6#usize) (n : Usize), 4096 * 6 * n.val ≤ Usize.max →
    draw.length w n ⦃ r => r.val = 4096 * used (weights w) * n.val ⦄) ∧
  (∀ (x : Slice U8) (a : Usize) (w : Std.Array I32 6#usize), (∀ m, (weights w m).natAbs ≤ 2 ^ 16) →
    a.val + 4096 * used (weights w) ≤ x.val.length →
    draw.poly x a w ⦃ p => ∀ k < 256, (p.val[k]!).val = drawn (weights w) (bytes x.val) a.val k ⦄) ∧
  ∀ (x : Slice U8) (a : Usize) (w : Std.Array I32 6#usize) (v : Slice Ints) (n : Usize), n.val ≤ v.val.length →
    (∀ m, (weights w m).natAbs ≤ 2 ^ 16) → a.val + 4096 * used (weights w) * n.val ≤ x.val.length →
    draw.vector x a w v n ⦃ r => r.val.length = v.val.length ∧
      (∀ i : Fin (n.val * 256), int r.val i = drawnVec n.val (weights w) (bytes x.val) a.val i) ∧
      r.val.drop n.val = v.val.drop n.val ⦄

/-- The numbers of a list of signers rise and lie in `1..n`. -/
def Rising (n : ℕ) (S : List ℕ) : Prop := S.Pairwise (· < ·) ∧ ∀ p ∈ S, 1 ≤ p ∧ p ≤ n
/-- The bytes of a public key of a parameter set. -/
def pkLen : mldsa.params.Set → ℕ | .MlDsa44 => 1312 | .MlDsa65 => 1952 | .MlDsa87 => 2592
/-- The number of a parameter set, as the first byte of a list. -/
def setNum : mldsa.params.Set → ℕ | .MlDsa44 => 44 | .MlDsa65 => 65 | .MlDsa87 => 87
/-- The Rust terms as the model's. -/
def terms (τ : certificate.Terms) : Nilas.Terms := ⟨τ.not_before.val, τ.not_after.val, bytes τ.note.val⟩

/-- Numbers, signer sets and terms on bytes. -/
def Strings : Prop :=
  (∀ (x : Slice U8) (a : Usize), a.val + 8 ≤ x.val.length →
    list.number_at x a ⦃ r => r.val = number (((bytes x.val).drop a.val).take 8) ⦄) ∧
  (∀ (out : alloc.vec.Vec U8) (x : U64), out.val.length + 8 ≤ Usize.max →
    list.put_number out x ⦃ r => bytes r.val = bytes out.val ++ Nilas.le 8 x.val ⦄) ∧
  (∀ (l : list.List) (S : Slice U8), list.List.rising l S ⦃ r => r = true ↔ Rising l.n.val (nats S.val) ⦄) ∧
  (∀ (S : Slice U8) (p : U8), list.place_of S p ⦃ r => (r = none ↔ p.val ∉ nats S.val) ∧
    ∀ j : Usize, r = some j → j.val < S.val.length ∧ (nats S.val)[j.val]! = p.val ∧ p.val ∉ (nats S.val).drop (j.val + 1) ⦄) ∧
  (∀ (l : list.List) (p : U8), l.bytes.val.length = 11 + l.n.val * pkLen l.set →
    list.List.key l p ⦃ r => bytes r.val = if 1 ≤ p.val ∧ p.val ≤ l.n.val then
      ((bytes l.bytes.val).drop (11 + pkLen l.set * (p.val - 1))).take (pkLen l.set) else [] ⦄) ∧
  (∀ (l : list.List), l.bytes.val.length = 11 + l.n.val * pkLen l.set →
    list.List.distinct l ⦃ r => r = true ↔ ((List.range l.n.val).map fun j =>
      ((bytes l.bytes.val).drop (11 + pkLen l.set * j)).take (pkLen l.set)).Nodup ⦄) ∧
  (∀ (set : mldsa.params.Set) (T : Usize) (last : U64) (keys : Slice (alloc.vec.Vec U8)),
    list.List.encode set T last keys ⦃ r => bytes r.val =
      if T.val < 256 ∧ keys.val.length < 256 ∧ ∀ k ∈ keys.val, k.val.length = pkLen set then
        Nilas.le 1 (setNum set) ++ Nilas.le 1 T.val ++ Nilas.le 1 keys.val.length ++ Nilas.le 8 last.val ++
          (keys.val.map fun k => bytes k.val).flatten else [] ⦄) ∧
  (∀ τ : certificate.Terms, τ.note.val.length + 17 ≤ Usize.max →
    certificate.Terms.encode τ ⦃ r => bytes r.val = (terms τ).bytes ⦄) ∧
  (∀ (l : list.List) (τ : certificate.Terms), certificate.Terms.fit τ l ⦃ r => r = true ↔
    τ.not_before.val ≤ τ.not_after.val ∧ τ.not_after.val ≤ l.not_after.val ∧ τ.note.val.length ≤ 255 ⦄) ∧
  (∀ (τ : certificate.Terms) (now : U64), certificate.Terms.cover τ now ⦃ r => r = true ↔
    τ.not_before.val ≤ now.val ∧ now.val ≤ τ.not_after.val ⦄) ∧
  (∀ (x : Slice U8) (a : Usize), x.val.length + 256 ≤ Usize.max → certificate.Terms.decode x a ⦃ r => match r with
    | .Ok (τ, e) => a.val + 17 ≤ x.val.length ∧ e.val = a.val + 17 + τ.note.val.length ∧ e.val ≤ x.val.length ∧
        τ.note.val.length ≤ 255 ∧ (terms τ).bytes = ((bytes x.val).drop a.val).take (e.val - a.val)
    | .Err k => k = .Malformed ∧ (a.val + 17 ≤ x.val.length →
        x.val.length < a.val + 17 + (x.val[a.val + 16]!).val) ⦄) ∧
  (∀ (l : list.List) (S pk : Slice U8) (τ : certificate.Terms), S.val.length < 256 → τ.note.val.length ≤ 255 →
    65 + S.val.length + pk.val.length + 17 + τ.note.val.length ≤ Usize.max →
    certificate.statement l S pk τ ⦃ r => bytes r.val =
      bytes l.hash.val ++ Nilas.le 1 S.val.length ++ bytes S.val ++ bytes pk.val ++ (terms τ).bytes ⦄) ∧
  ∀ (S pk : Slice U8) (τ : certificate.Terms), S.val.length < 256 → τ.note.val.length ≤ 255 →
    1 + S.val.length + pk.val.length + 17 + τ.note.val.length ≤ Usize.max →
    certificate.head S pk τ ⦃ r => bytes r.val = Nilas.le 1 S.val.length ++ bytes S.val ++ bytes pk.val ++ (terms τ).bytes ⦄

end Refine.Nilas
