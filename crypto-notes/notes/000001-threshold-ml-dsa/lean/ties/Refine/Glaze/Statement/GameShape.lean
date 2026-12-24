import Refine.Glaze.Statement.GameSharp
import Refine.Glaze.Statement.Parts.Errors
import Refine.Glaze.Statement.Parts.Start
import Refine.Glaze.Statement.Listed
import Glaze.Game.Statement.Series
/-! # The values kappa^-1 and phi of a key (key::shape)

Newton's steps begin at three starting values (Parts/Start), which meet the premise Starts of the game. -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Pair)
open Fips204 (R)
open Mldsa (par)
open scoped Matrix
open _root_.Glaze (Checked Elt times value)
open _root_.Glaze.Game (Starts rows Row)
open _root_.Glaze.Game.Spec (wide less inverted rooted nearest)
open Nonce (wideOf fraction restOf)

abbrev Start := (Fin 256 → ℤ) → Fin 256 → ℤ
variable (reciprocal root : Start)

/-- Newton's steps from Gamma and kappa at 96 bits to kappa^-1 / D and phi / D, as in the game's Spec.shape. -/
def newton (load k : Fin 256 → ℤ) (D : ℕ) : (Fin 256 → ℤ) × (Fin 256 → ℤ) :=
  let inverse := inverted k (reciprocal k); let square := wide inverse inverse
  let b := less 1 (wide load square); let s := less 1 (-wide b (rooted b (root b)))
  let scaled (a : Fin 256 → ℤ) (t : Fin 256) := if D = 1 then a t else nearest (a t * (2 ^ 96 / D)) 96
  (scaled inverse, scaled (wide square (inverted s (reciprocal s))))

/-- The tested values T hold the rest, kappa and the numbers of the row, and their kappa^-1 and phi are Newton's, on Gamma with
the variances of T. -/
structure Keeps (row : params.Row) (d : params.Derived) (rest : key.Rest) (κ : Ints) (T : key.Tested) : Prop where
  copied : T.rest = rest ∧ T.kappa = κ ∧ T.row = row.number ∧ T.bound = (d.m0, d.b) ∧ T.l.val = (par (setOf d.format)).l
  variances : pairs (T.variances.val ++ [T.wide]) =
    (pairs [d.var1, d.var2, d.var0]).map fun v => (v.1 - 16 ^ 2 * v.2, v.2)
  steps : let t := restOf T; let P := par (setOf d.format)
    ((t.inverse[·]), (t.phi[·])) = newton reciprocal root ((Nonce.weighed P.l P.k { t with scale := t.scale ^ 2 } t.x)[·])
      (fun e => nearest ((ip κ)[e] * 2 ^ 40 * d.inverse_scale.val) 70) t.scale.toNat
/-- The model M reads the rest, kappa, B and the variances, and passes its check with a reserve of at least 0.128^2. -/
structure Passed (row : params.Row) (d : params.Derived) (rest : key.Rest) (κ : Ints)
    (M : Checked ((par (setOf d.format)).l + (par (setOf d.format)).k)) : Prop where
  numbers : Derives row d ∧ Sized row d
  sizes : rest.x.length = (par (setOf d.format)).l + (par (setOf d.format)).k ∧ 1 ≤ rest.scale.val ∧ rest.scale.val ≤ 2 ^ 12
  short : KeyCheck.K1 (ip κ)
  reads : M.kappa = Nonce.real (ip κ) (realScale d) ∧ M.len = d.b.val / realScale d ∧ ∀ j, M.poly j = Nonce.real (ip rest.x.val[j.val]!) rest.scale.val ∧
    let v := if j.val < (par (setOf d.format)).l then d.var1 else if j.val = (par (setOf d.format)).l then d.var0 else d.var2
    M.dev j ^ 2 = (v.1.val - 16 ^ 2 * v.2.val) / v.2.val
  passes : M.InRange ∧ 0.128 ^ 2 ≤ M.reserve ∧ ∃ τ A D₀ : ℝ, 49 ≤ τ ∧ 0 ≤ A ∧ M.Passes τ A D₀
/-- At each root, the relative errors of kappa^-1 and phi are at most 2^-76 and 2^-64, and Gamma times the error of phi is at
most 75,100 units of 2^-81 (2^-64.8). -/
def Newton {n : ℕ} (M : Checked n) (t : Nonce.Rest) : Prop := ∀ j, let k := (value M.kappa j).re
  ‖k * value (fun e => t.scale * t.inverse[e] / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 76 ∧
  let s := √(1 - M.load j / k ^ 2); let e := ‖(k ^ 2 * (1 + s) : ℝ) * value (fun e => t.scale * t.phi[e] / 2 ^ 96) j - 1‖
  e ≤ 2⁻¹ ^ 64 ∧ (1 - s) * e ≤ 75100 * 2⁻¹ ^ 81

/-- **shape never panics on a rest that passed**, at both formats and with two or three variances. It keeps its inputs, runs
Newton's steps, and gives values in the ranges of the nonce and near their exact values. -/
def Shapes : Prop := ∀ [glaze.Ext] row d rest κ M, Words64 →
  Passed row d rest κ M → key.shape row d rest κ ⦃ T => Keeps Glaze.Start.reciprocal Glaze.Start.root row d rest κ T ∧
    Nonce.KeyIn (par (setOf d.format)).l (par (setOf d.format)).k (restOf T) ∧ Newton M (restOf T) ⦄
/-- **test and from_dealer give such values at each plain row**, for a rest that the check passes. from_dealer refuses the zero
rest, which the check passes. -/
def Tests : Prop := ∀ [glaze.Ext] row d rest κ g, Words64 → IsRow row → Derives row d → Listed.designed row d rest = .ok (ip κ, g) →
  let M := Listed.model (Listed.rowOf d) (rest.x.val.map ip) rest.scale.val (ip κ) (realScale d)
  ∃ T, key.test row d rest = .ok (.Ok T) ∧ Keeps Glaze.Start.reciprocal Glaze.Start.root row d rest κ T ∧ Small 31 (ip T.kappa) ∧
    Nonce.KeyIn (Listed.rowOf d).l (Listed.rowOf d).k (restOf T) ∧ Passed row d rest κ M ∧ Newton M (restOf T) ∧
    ∀ h : Std.Array I64 128#usize, KeyCheck.selfAdjoint (ints h.val) = ip κ → (∃ a ∈ rest.x.val, ip a ≠ 0) →
      key.from_dealer row d rest h T.variances T.bound 1#u8 = .ok (.Ok T)

/-- **load gives such values at each numbered row**, for an entry of version 1 that the list names, whose digest
is true, whose share is short and at N = T the rest, and whose rest and kappa are those of a pass of the check in integers. The key fits each group on
this row and key. -/
def Loaded : Prop := ∀ [glaze.Ext] g l (e : list.Entry) r d y, Words64 →
  IsListed r → r.number = e.row → Listed.Names l r e → params.derive r = .ok d →
  Listed.stamp (bytes g.val) e = bytes e.digest.val → Listed.ShareFits r e →
  Listed.verdict d ⟨e.rest, e.scale⟩ = .ok (KeyCheck.selfAdjoint (ints e.kappa.val), y) →
  ∃ K, list.load g l e = .ok (.Ok K) ∧ K.share = e.share ∧ (keyOf K).kappa = KeyCheck.selfAdjoint (ints e.kappa.val) ∧
    Keeps Glaze.Start.reciprocal Glaze.Start.root r d ⟨e.rest, e.scale⟩ K.tested.kappa K.tested ∧
    Small 31 (keyOf K).kappa ∧ Nonce.KeyIn (Listed.rowOf d).l (Listed.rowOf d).k (restOf K.tested) ∧
    (let M := Listed.model (Listed.rowOf d) (e.rest.val.map ip) e.scale.val (keyOf K).kappa (realScale d);
      Passed r d ⟨e.rest, e.scale⟩ K.tested.kappa M ∧ Newton M (restOf K.tested)) ∧
    ∀ (G : session.Group) O, G.row = r → G.derived = d → bytes g.val = digest O.H "glaze/pool-group" [(setting G).pk] →
      (setting G).tag.isSome = (setting G).centred → (keyOf K).Fits O (setting G)
/-- **load never panics**, on any entry, and each key that it gives meets the premises of the claims on a signer, in each group
that is made on its row. It takes any pair keys and at N > T each short share, since the digest has no key. -/
def LoadedParts : Prop := ∀ [glaze.Ext] g l (e : list.Entry), Words64 →
  list.load g l e ⦃ r => ∀ K, r = .Ok K → ∀ (G : session.Group) A L file Z, MadeListed G A L file →
    G.row.number = e.row → Proves G.proof Z →
    Premises G K (ownWith G A L K Z (file.map fun b => Centred.decode (bytes b.val))) ranges ⦄
/-- The part of Sigma_0^(-1/2) n in the range of Sigma_0^(-1/2) X has a norm of at most 30, as in the game's Row.Regular. -/
def Regular {m : ℕ} (M : Checked m) (n : List R) : Prop := ∀ v : Elt,
  let u := M.matrix *ᵥ v
  (∑ i, u i * ((n[i.divNat.val]!)[i.modNat] : ℤ) / M.dev i.divNat ^ 2) ^ 2 ≤ 30 ^ 2 * ∑ i, u i ^ 2 / M.dev i.divNat ^ 2
/-- **eta2 at all 81 rows.** Take such values on a scale of at most lcm(1, ..., N - T + 1), and the exact φ of section 5. For
each regular draw n_0 the centres are within 2^-44 of X kappa^-1 g_0 + n_0 - X φ w at the latent of exact draws. -/
def Centred : Prop := ∀ reciprocal root row d (rest : key.Rest) κ T M (c φ : Elt) n z r y rho z', IsRow row ∨ IsListed row →
  rest.scale.val ≤ ((Finset.Icc 1 (row.n.val - row.t.val + 1)).lcm id : ℕ) → Passed row d rest κ M → Keeps reciprocal root row d rest κ T →
  let l := (par (setOf d.format)).l; let k := (par (setOf d.format)).k; let t := restOf T
  Nonce.KeyIn l k t → Newton M t →
  (∀ j, let x := (value M.kappa j).re; value φ j = ((x ^ 2 * (1 + √(1 - M.load j / x ^ 2)))⁻¹ : ℝ)) →
  n.length = l + k → Regular M n → Errors.From z r y → Errors.Exact z y rho z' →
  let noise : _root_.Glaze.Vec ((l + k) * 256) := WithLp.toLp 2 fun p => Nonce.real n[p.divNat.val]! 1 p.modNat -
    (M.matrix *ᵥ (times φ *ᵥ Nonce.exactW l k t n)) p
  let code : _root_.Glaze.Vec ((l + k) * 256) := WithLp.toLp 2 fun p =>
    ((((Nonce.centres l k t (y.g.take 256) n)[p.divNat.val]!)[p.modNat] : ℤ) : ℝ) / 2 ^ 64
  ‖code - (M.party c).nonce (Errors.ideal r rho z') noise‖ ≤ 1 / 2 ^ 44
/-- Witness: at each of the 81 rows the premises of Centred and of CentredAll hold together. -/
def CentredMet : Prop := Words64 → ∀ row, IsRow row ∨ IsListed row → ∃ reciprocal root d, ∃ rest : key.Rest, ∃ κ T M, ∃ φ : Elt, ∃ n z r y rho z',
  rest.scale.val ≤ ((Finset.Icc 1 (row.n.val - row.t.val + 1)).lcm id : ℕ) ∧ Passed row d rest κ M ∧ Keeps reciprocal root row d rest κ T ∧
  Nonce.KeyIn (par (setOf d.format)).l (par (setOf d.format)).k (restOf T) ∧ Newton M (restOf T) ∧
  (∀ j, let x := (value M.kappa j).re; value φ j = ((x ^ 2 * (1 + √(1 - M.load j / x ^ 2)))⁻¹ : ℝ)) ∧
  n.length = (par (setOf d.format)).l + (par (setOf d.format)).k ∧ Regular M n ∧ Nonce.Drawn (par (setOf d.format)).l (par (setOf d.format)).k (restOf T) n ∧ Errors.From z r y ∧ Errors.Exact z y rho z'
/-- Witness: at each of the 81 rows some rest meets Passed, and at each numbered row
some list that List::new makes and some entry meet the premises of Loaded. -/
def ShapeMet : Prop :=
  (∀ row, IsRow row ∨ IsListed row → ∃ d rest κ M, Passed row d rest κ M) ∧
  ∀ r, IsListed r → ∀ g : Std.Array U8 64#usize, ∃ (l : list.List) (e : list.Entry), ∃ d y,
    (∃ c, Listed.CheckList c (nats l.rows.val) (nats l.sets.val)) ∧ r.number = e.row ∧ Listed.Names l r e ∧ params.derive r = .ok d ∧ Listed.stamp (bytes g.val) e = bytes e.digest.val ∧ Listed.ShareFits r e ∧
    Listed.verdict d ⟨e.rest, e.scale⟩ = .ok (KeyCheck.selfAdjoint (ints e.kappa.val), y)

/-- The game's values for a rest and a kappa. -/
def shapeOf (ρ : Row) : Shape := fun x κ =>
  let y := Glaze.Game.Spec.shape ρ reciprocal root x κ
  (.ofFn y.1, .ofFn y.2)
/-- **At the game's rows these are the game's values**, and under Starts they have the precision that sharpSeries asks of keys
that pass the game's check. -/
def Printed : Prop := ∀ reciprocal root (ρ : Row),
  (∀ row d rest κ T x h, d.format = .MlDsa65 → Keeps reciprocal root row d rest κ T → Holding ρ (restOf T) x →
    ip κ = .ofFn (Glaze.Game.selfAdjoint h) → d.inverse_scale.val = inverseScale ρ →
    shapeOf reciprocal root ρ x h = ((restOf T).inverse, (restOf T).phi)) ∧
  (ρ ∈ rows → Starts reciprocal root → (shapeOf reciprocal root ρ).Sharp ρ ∧
    (routine ρ (shapeOf reciprocal root ρ)).Meets (2 ^ (-44.25 : ℝ)))
/-- **The starts of the code meet the game's premise.** -/
def StartsServe : Prop := Starts Glaze.Start.reciprocal Glaze.Start.root
/-- The row r with the numbers d has the numbers of the game's row ρ. -/
def Same (ρ : Row) (r : params.Row) (d : params.Derived) : Prop := r.format = .MlDsa65 ∧ r.cell_bits.val = 10 ∧ r.dev0.val = 0 ∧
  r.signers.val = ρ.T ∧ r.dev1.val = ρ.dev₁ ∧ r.dev2.val = ρ.dev₂ ∧ d.m0.val = ρ.m₀ ∧ d.b.val = ρ.b
/-- **A rest that passes the code's check passes the game's**, at a row with the game's numbers. The values that shape keeps are then those of Printed. Each
row of Table 1 has the numbers of a row of the game, and Twelve names the numbered rows that have them. The step goes one way
and shows no rate, so the game's sound dealer does not carry to the crate's. -/
def InGame : Prop := (∀ a, params.ROWS = .ok a → ∀ r ∈ a.val, ∀ d, Derives r d → ∃ ρ ∈ rows, Same ρ r d) ∧
  ∀ ρ ∈ rows, ∀ row d (rest : key.Rest) x h, Derives row d → Same ρ row d → Flat (rest.x.val.map ip) x → rest.scale.val = ρ.D →
    let κ : R := .ofFn (Glaze.Game.selfAdjoint h)
    (∀ g, IsRow row ∨ IsListed row → Listed.verdict d rest = .ok (κ, g) → ρ.Passes x h) ∧
    ∀ reciprocal root κ' T, ip κ' = κ → Keeps reciprocal root row d rest κ' T →
      shapeOf reciprocal root ρ x h = ((restOf T).inverse, (restOf T).phi)

/-- **The centres on all draws, at all 81 rows.** Against the exact φ of section 5, the values that shape gives have errors of at most
75,100 units of 2^-81 in Errors.Close. So for each draw n_0 within the sampler's bound, regular or not, the centres are within
75,612 units of 2^-55 (2^-38.7) of X kappa^-1 g_0 + n_0 - X φ w at the latent of exact draws. -/
def CentredAll : Prop := ∀ reciprocal root row d (rest : key.Rest) κ T M (c φ : Elt) n z r y rho z', IsRow row ∨ IsListed row →
  Passed row d rest κ M → Keeps reciprocal root row d rest κ T →
  let l := (par (setOf d.format)).l; let k := (par (setOf d.format)).k; let t := restOf T
  Nonce.KeyIn l k t → Newton M t →
  (∀ j, let x := (value M.kappa j).re; value φ j = ((x ^ 2 * (1 + √(1 - M.load j / x ^ 2)))⁻¹ : ℝ)) →
  Errors.Close t M φ (75100 / 2 ^ 81) ∧ (Nonce.Drawn l k t n → Errors.From z r y → Errors.Exact z y rho z' →
    let noise : _root_.Glaze.Vec ((l + k) * 256) := WithLp.toLp 2 fun p => Nonce.real n[p.divNat.val]! 1 p.modNat -
      (M.matrix *ᵥ (times φ *ᵥ Nonce.exactW l k t n)) p
    let code : _root_.Glaze.Vec ((l + k) * 256) := WithLp.toLp 2 fun p =>
      ((((Nonce.centres l k t (y.g.take 256) n)[p.divNat.val]!)[p.modNat] : ℤ) : ℝ) / 2 ^ 64
    ‖code - (M.party c).nonce (Errors.ideal r rho z') noise‖ ≤ 75612 / 2 ^ 55)

end Refine.Glaze.Play
