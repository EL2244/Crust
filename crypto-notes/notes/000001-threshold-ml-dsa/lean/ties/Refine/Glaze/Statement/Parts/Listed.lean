import Refine.Glaze.Statement.Parts.KeyCheck
/-! # The key check in integers, the list and the entries (section 3 of specs/glaze-centred.md) -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (read par)
open _root_.Glaze (Checked)
open Nonce (wideOf)
open KeyCheck (part selfAdjoint K1 K3)
namespace Listed

/-- What the check reads of a row: the numbers of the check of section 5, the variance of polynomial l, the scale S with 64
bits after the point, and the smoothing constant of the format. -/
structure Row extends KeyCheck.Row where
  v₀ : ℤ × ℤ
  (scale smooth : ℤ)
def rowOf (d : params.Derived) : Row where
  toRow := KeyCheck.rowOf d
  v₀ := (d.var0.1.val - 16 ^ 2 * d.var0.2.val, d.var0.2.val)
  scale := d.scale.val
  smooth := match d.format with | .MlDsa65 => 1183 | .MlDsa87 => 941

/-! ## The program -/
variable (ρ : Row)

/-- cos(pi t (2 z + 1) / 256), with 48 bits after the point. -/
def cosine (t z : ℕ) : ℤ := (Rotation.cossin (2 ^ 39 * (t * (2 * z + 1) % 512))).1
/-- The value at root z of the self-adjoint element p, times 2^48. -/
def atRoot (p : ℕ → ℤ) (z : ℕ) : ℤ := 2 ^ 48 * p 0 + 2 * ∑ t ∈ Ico 1 128, p t * cosine t z
def reserve : ℤ := max ((32 * ρ.smooth ^ 2 * ρ.v₁.2 * 2 ^ 64).tdiv ρ.v₁.1) ((1200 ^ 2 * ρ.v₂.2 * 2 ^ 64).tdiv ρ.v₂.1)
def cover : ℤ := (2 ^ 64 * 2 ^ 64 : ℤ).tdiv (2 ^ 64 - reserve ρ)
/-- Step 1. -/
def gamma (x : List R) (D : ℤ) : R := .ofFn fun i => (part x 0 ρ.l i * (ρ.v₁.2 * 2 ^ 64)).tdiv (ρ.v₁.1 * D ^ 2) +
  (part x ρ.l (ρ.l + 1) i * (ρ.v₀.2 * 2 ^ 64)).tdiv (ρ.v₀.1 * D ^ 2) +
  (part x (ρ.l + 1) (ρ.l + ρ.k) i * (ρ.v₂.2 * 2 ^ 64)).tdiv (ρ.v₂.1 * D ^ 2)
variable (g : ℕ → ℤ)
def room : ℤ := 2 * ρ.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - ρ.tau * g 0
/-- Step 2. -/
def K4 : Prop := 0 ≤ room ρ g ∧ ρ.spread * (2 * ∑ t ∈ Ico 1 128, g t ^ 2).sqrt ≤ 100 * room ρ g
/-- Step 3. -/
def target (z : ℕ) : ℤ :=
  ρ.scale / 2 ^ 20 * (max (rounded (atRoot g z / 2 ^ 48 * cover ρ) 64) (2 ^ 44) * 2 ^ 64).sqrt / 2 ^ 76
/-- Step 4. -/
def cut (t : ℕ) : ℤ :=
  let v := (2 ^ 86 + ∑ z ∈ range 128, target ρ g z * cosine t z) / 2 ^ 87
  if t = 0 then v else min (max v (-364)) 364
/-- Step 5. -/
def kappa : R :=
  let least := (range 128).inf' (by simp) fun z => atRoot (cut ρ g) z - 2 ^ 16 * target ρ g z
  selfAdjoint ((List.range 128).map fun t => if t = 0 then cut ρ g 0 + (1 - least / 2 ^ 48) else cut ρ g t)
/-- KeyCheck: kappa and Gamma, or the first test that fails. -/
def check (x : List R) (D : ℤ) : Except key.KeyCheck (R × R) :=
  let g := gamma ρ x D
  let κ := kappa ρ (g[·]!)
  if ¬ K4 ρ (g[·]!) then .error .Upper else if (29524 : ℤ) < |κ[0]!| then .error .Range else if ¬ K3 ρ.toRow κ then .error .Pad
  else .ok (κ, g)
/-- The rest must have l + k polynomials and a scale from 1 to 2,520. -/
def verdict (d : params.Derived) (rest : key.Rest) : Except key.KeyCheck (R × R) :=
  if rest.x.length = (rowOf d).l + (rowOf d).k ∧ 1 ≤ rest.scale.val ∧ rest.scale.val ≤ 2520 then
    check (rowOf d) (rest.x.val.map ip) rest.scale.val
  else .error .Length
/-- design first tests the size and the format against the row. -/
def designed (row : params.Row) (d : params.Derived) (rest : key.Rest) : Except key.KeyCheck (R × R) :=
  if KeyCheck.Sized row d rest then verdict d rest else .error .Length
def told : core.result.Result (Ints × Std.Array I128 256#usize) key.KeyCheck → Except key.KeyCheck (R × R)
  | .Ok (κ, g) => .ok (ip κ, wideOf g)
  | .Err e => .error e

/-! ## Premises -/

/-- The numbers lie in ranges that hold all rows. The reserve is at most 1/8, and at each variance an entry of size 2^21
leaves no room. -/
structure Row.In : Prop where
  sizes : 1 ≤ ρ.k ∧ ρ.l + ρ.k ≤ 15 ∧ 32 ≤ ρ.tau ∧ ρ.tau ≤ 60 ∧ 2 ^ 12 ≤ ρ.spread ∧ ρ.spread ≤ 5490
  numbers : 0 ≤ ρ.b ∧ ρ.b < 2 ^ 16 ∧ 0 ≤ ρ.half ∧ ρ.half < 2 ^ 58 ∧ 2 ^ 82 ≤ ρ.scale ∧ ρ.scale < 2 ^ 85
  variances : ∀ v ∈ [ρ.v₁, ρ.v₀, ρ.v₂], 0 < v.2 ∧ v.2 < 2 ^ 31 ∧ 2 ^ 16 * v.2 ≤ v.1 ∧ v.1 < 2 ^ 49 ∧
    2 * ρ.half < ρ.tau * (2 ^ 42 * (v.2 * 2 ^ 64) / (v.1 * 2520 ^ 2))
  reserve : 0 ≤ ρ.smooth ∧ 8 * (32 * ρ.smooth ^ 2 * ρ.v₁.2) ≤ ρ.v₁.1 ∧ 8 * (1200 ^ 2 * ρ.v₂.2) ≤ ρ.v₂.1

/-! ## Claims -/

/-- **check::fit and check::run compute the verdict** on each rest, and never panic, and so does design. -/
def Computes : Prop := ∀ [Ext] d rest, (rowOf d).In → check.fit d rest ⦃ r => told r = verdict d rest ⦄ ∧
  (∀ steps, check.run d rest steps ⦃ r => told r.1 = verdict d rest ⦄) ∧
  ∀ row : params.Row, key.design row d rest ⦃ r =>
    told r = if KeyCheck.Sized row d rest then verdict d rest else .error .Length ⦄
/-- **test** gives the refusal of design, or hands its kappa to shape. -/
def Tests : Prop := ∀ [Ext] row d rest, (rowOf d).In → match designed row d rest with
  | .ok y => ∃ κ, ip κ = y.1 ∧ key.test row d rest = do let t ← key.shape row d rest κ; pure (.Ok t)
  | .error e => key.test row d rest = .ok (.Err e)
/-- The model's reading of a rest x / D and of kappa / S, with three deviations and the reserve of the specification. -/
def model (x : List R) (D : ℤ) (κ : R) (S : ℝ) : Checked (ρ.l + ρ.k) :=
  { KeyCheck.model ρ.toRow x D κ S (max (32 * ρ.smooth ^ 2 / (ρ.v₁.1 / ρ.v₁.2)) (1200 ^ 2 / (ρ.v₂.1 / ρ.v₂.2))) with
    dev j := if j.val < ρ.l then √(ρ.v₁.1 / ρ.v₁.2) else if j.val = ρ.l then √(ρ.v₀.1 / ρ.v₀.2) else √(ρ.v₂.1 / ρ.v₂.2) }
/-- **A pass gives the model's whole check** (Lemma N6 (b), without its margin at the roots), at D0 = 0.016. The real
scale S lies within 2^-10 of the row's, and B^2 within 2^-54. -/
def Passes : Prop := ∀ (ρ : Row) x D κ g (S : ℝ), ρ.In → x.length = ρ.l + ρ.k → 0 < D → check ρ x D = .ok (κ, g) →
  |ρ.scale / 2 ^ 64 - S| ≤ 1 / 2 ^ 10 → let M := model ρ x D κ S
  |2 * ρ.half / 2 ^ 64 - M.len ^ 2| ≤ 1 / 2 ^ 54 →
  K1 κ ∧ K3 ρ.toRow κ ∧ M.InRange ∧ M.Passes ρ.tau (ρ.spread / 100) 0.016
/-- **The 81 rows meet these premises** at the real scale, and their reserve is at least 0.128^2. -/
def AtRows : Prop := ∀ r d, IsRow r ∨ IsListed r → Derives r d → let S := realScale d
  (rowOf d).In ∧ |(d.scale.val : ℝ) / 2 ^ 64 - S| ≤ 1 / 2 ^ 10 ∧ |2 * (d.half_b2.val : ℝ) / 2 ^ 64 - (d.b.val / S) ^ 2| ≤ 1 / 2 ^ 54 ∧
  ∀ x D κ, 0.128 ^ 2 ≤ (model (rowOf d) x D κ S).reserve

/-! ## The list and the entries -/

/-- CheckList for a key of the class of the row c. A set has bit i for party i. -/
def CheckList (c : params.Row) (rows sets : List ℕ) : Prop :=
  rows.length < 256 ∧ rows.Pairwise (· < ·) ∧
  (∀ n ∈ rows, ∃ r, IsListed r ∧ r.number.val = n ∧ r.format = c.format ∧ r.widths = c.widths ∧ r.t = c.t ∧ r.n = c.n) ∧
  (∃ r, IsListed r ∧ r.number.val ∈ rows ∧ r.dev0.val ≠ 0) ∧ sets.Pairwise (· < ·) ∧
  ∀ s ∈ sets, c.n.val < 32 ∧ s < 2 ^ c.n.val ∧ ∃ r, IsListed r ∧ r.number.val ∈ rows ∧ r.signers.val = #{i ∈ range 32 | s.testBit i}
/-- **List::new is CheckList.** -/
def Lists : Prop := ∀ c (rows : Slice U8) (sets : Slice U32), list.List.new c rows sets ⦃ o =>
  o.map (fun l => (l.rows.val, l.sets.val)) = if CheckList c (nats rows.val) (nats sets.val) then some (rows.val, sets.val) else none ⦄
/-- **List::seed** reads 64 bytes of H_glaze/deal-list on the fresh bytes, the rows and the sets, each after its count. -/
def Seeds : Prop := Words64 → ∀ (l : list.List) fresh out, l.rows.length < 2 ^ 8 → l.sets.length < 2 ^ 32 → l.seed fresh out ⦃ r =>
  bytes r.val = digest cshake "glaze/deal-list" [bytes fresh.val, le 1 l.rows.length ++ bytes l.rows.val,
    le 4 l.sets.length ++ (nats l.sets.val).flatMap (le 4)] ⦄
/-- Integers in two's complement, w bytes each. -/
def signed (w : ℕ) (x : List ℤ) : Bytes := x.flatMap fun v => le w (v % 2 ^ (8 * w)).toNat
/-- H_glaze/entry under the key named g. -/
def stamp (g : Bytes) (e : list.Entry) : Bytes :=
  digest cshake "glaze/entry" [g, le 1 e.version.val, le 1 e.id.val, le 1 e.row.val, le 4 (setMask (nats e.set.val)), signed 4 [e.scale.val],
    signed 8 (e.share.val.flatMap (ints ·.val)), signed 8 (e.rest.val.flatMap (ints ·.val)), signed 4 (ints e.kappa.val),
    (nats e.set.val).flatMap ((strs e.pairs.val)[·]!)]
/-- The list names the row and the set, the set rises below N and holds the party, lengths and scale are the row's, and the version is 1. -/
def Names (l : list.List) (r : params.Row) (e : list.Entry) : Prop :=
  let polys := (par (setOf r.format)).l + (par (setOf r.format)).k
  (r.number ∈ l.rows.val ∧ e.set.length = r.signers.val ∧ (l.sets.val = [] ∨ setMask (nats e.set.val) ∈ nats l.sets.val)) ∧
  e.id ∈ e.set.val ∧ e.pairs.length = r.n.val ∧ e.share.length = polys ∧ e.rest.length = polys ∧
  e.scale.val = (Icc 1 (r.n.val - r.t.val + 1)).lcm id ∧ (∀ j ∈ e.set.val, j.val < r.n.val) ∧ (nats e.set.val).Pairwise (· < ·) ∧
  e.version.val = 1
/-- The share lies below 2^40 and, at N = T, is the rest. -/
def ShareFits (r : params.Row) (e : list.Entry) : Prop := (∀ x ∈ e.share.val, Small 40 (ip x)) ∧ (r.n = r.t → e.share = e.rest)
/-- **load** refuses an entry that fails Names, then a false digest, and then a share that fails ShareFits and another verdict or kappa than the check
gives, each of the three in its own word. Else it gives the key of the entry, with the values that key::shape forms from kappa. -/
def Loads : Prop := ∀ [Ext] g l (e : list.Entry), Words64 →
  ((¬ ∃ r, IsListed r ∧ r.number = e.row ∧ Names l r e) → list.load g l e = .ok (.Err .Unlisted)) ∧
  ∀ r d, IsListed r → r.number = e.row → Names l r e → params.derive r = .ok d →
    if stamp (bytes g.val) e = bytes e.digest.val ∧ ShareFits r e ∧
        ∃ y, verdict d ⟨e.rest, e.scale⟩ = .ok y ∧ y.1.toList.take 128 = ints e.kappa.val then
      ∃ κ, ip κ = selfAdjoint (ints e.kappa.val) ∧ list.load g l e = do
        let t ← key.shape r d ⟨e.rest, e.scale⟩ κ
        pure (.Ok ⟨e.id, e.share, e.scale, t, e.pairs, e.set, g, some l⟩)
    else list.load g l e = .ok (.Err (if stamp (bytes g.val) e = bytes e.digest.val then .Faulty else .Damaged))

/-- Witness: at each of the 81 rows the check passes the zero rest, on each scale. -/
def Met : Prop := ∀ r d, IsRow r ∨ IsListed r → Derives r d → ∀ D > 0, ∃ y, check (rowOf d) (.replicate ((rowOf d).l + (rowOf d).k) 0) D = .ok y

def Claim : Prop := (Computes ∧ Tests) ∧ Passes ∧ AtRows ∧ Lists ∧ Seeds ∧ Loads

end Listed
end Refine.Glaze
