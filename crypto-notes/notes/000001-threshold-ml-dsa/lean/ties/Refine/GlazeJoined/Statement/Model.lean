import Refine.GlazeJoined.Statement.Check
import Glaze.Joined.Statement.List
import Glaze.Joined.Statement.Argument
/-! # The text against the model of Glaze/Joined

The model covers the rows 211 to 214 in the plain form at 192 bits. On these the numbers of a row, the key check and the laws of both proofs are
the model's. The layout and the program of a pool are the model's own in Statement/Program. Statement/ModelMore joins steering and the values of the
verifier. Statement/PoolModel joins a run of a pool that ends to the engine's party. Statement/Tests and Statement/Widens join three tests of a signer, its score and the values of a tested key. Joined to nothing in the model are the rest of the signer, coordinator and provers, CheckList
and the dealer's tests, the rotation, the verdict of the verifier, the coin of the test of shortness but for
its exponent and power (Statement/Numbers), the entries,
secrets, ties and proofs of List, Toss and Link, the nonce, the hashes and draws of the verifier (the matrix,
points, positions and the tree), and what the model keeps ideal (seeds, hedge, names, keys of the channel, the reference string). So no bound of a game reaches the code. -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Aeneas Aeneas.Std Rust glaze_joined Classical Finset
open _root_.Glaze.Game.Joined (Line lines Spoken KeyClaim Kind Form spot keyForm)
open Glaze (F ip roundedUp rounded)
open Glaze.Centred (word)

/-- The row of the crate with the number of the line. -/
def Names (L : Line) (r : rows.Row) : Prop := IsRow r ∧ r.core.number.val = L.number ∧ r.form.kind.val = 1 ∧ r.form.level.val = 192
/-- **Rows.** Each line has its row, with the same record and the same numbers. -/
def Rows : Prop := ∀ L ∈ lines, (∃ r, Names L r) ∧ ∀ r f, Names L r → Follows r f → let x := L.follow
  record r = L.record.flatMap (word 8) ∧ numbers r = ⟨x.m₀, L.m₁, x.b, x.C, L.slack, x.N₁⟩ ∧ level r = x.level ∧ scaleOf r = L.D ∧
  (f.half_t.val, f.root.val, f.lift.val) = (x.halfT, x.root96, x.lift) ∧
  (f.check.scale.val, f.check.inverse_scale.val, f.check.half_b2.val) = (x.scale, x.inverse, x.half)
/-- **The key check.** On a rest at the scale of the line, it passes just if the model's check and its test on the length pass, with the same kappa. -/
def Checks : Prop := ∀ L ∈ lines, ∀ r f (rest : glaze.key.Rest) (x : Common.Pair), Names L r → Follows r f → rest.scale.val = L.D →
  rest.x.length = 11 → (∀ i, x.1 i = (ip rest.x.val[i.val / 256]!)[i.val % 256]!) → (∀ i, x.2 i = (ip rest.x.val[5 + i.val / 256]!)[i.val % 256]!) →
  (passed r f.check rest).toOption.map (·.toList.take 128) = ((L.keyCheck x).filter fun _ => L.Long x).map List.ofFn

/-- A law as a polynomial in the entries. -/
def form (κ : Kind) (pairs : List (ℕ × ℕ)) (g : Law) : Form κ := let x := Glaze.Game.Joined.entry (κ := κ)
  ∑ p ∈ range (17 * κ.rows), g.1 p • x p +
  (pairs.map fun r => ∑ c ∈ range 17, g.2.1 (17 * r.1 + c, 17 * r.2 + c) • (x (17 * r.1 + c) * x (17 * r.2 + c))).sum + MvPolynomial.C g.2.2
def order : List Glaze.Game.Joined.Law := (List.finRange 215).map .bit ++
  [.norm, .one, .top, .index, .index', .ends false, .ends true, .pad, .root] ++ (List.finRange 128).map .dual ++ [.last, .cut, .quotient, .score] ++
  (List.finRange 4).map .link ++ (List.finRange 4).map .tie ++ (List.finRange 70).map .test
/-- The statement s, the matrix G and the sent values m are those of t on the line L. -/
structure Says (L : Line) (t : Spoken) (s : Input) (G : List ℤ) (m : Sent) : Prop where
  (row : s.row = ⟨L.m₀, L.m₁, L.b, L.C, L.slack, L.N₁⟩ ∧ 0 ≤ L.N₁) (attempt : s.attempt = t.shown.n) (c : ∀ k : Fin 256, s.c[k.val] = t.shown.pick.2 k)
  (rotation : ∀ i l : Fin 257, s.rotation[257 * i.val + l.val]! = t.shown.O i l) (shifts : s.shifts = (t.shown.shifts.1.val, t.shown.shifts.2.val))
  (lambda : s.lambda = List.ofFn t.shown.lam) (upsilon : s.upsilon = List.ofFn fun j => List.ofFn (t.shown.Υ j))
  (values : s.tie = t.shown.t ∧ s.score = t.shown.o ∧ s.link = t.shown.link) (matrix : ∀ (j : Fin 70) (i : Fin 257), G[257 * j.val + i.val]! = t.G j i)
  (z : m.z = List.ofFn t.z) (flips : m.flips = List.ofFn fun i => (t.bits i).toNat) (masked : m.masked = List.ofFn t.y)
  (leaf : m.leaf.length = 267 ∧ ∀ x ∈ leafPlaces.zip m.leaf, ∀ h, t.leaf ⟨spot x.1, h⟩ = x.2)
  (later : m.later.length = 133 ∧ ∀ x ∈ laterPlaces.zip m.later, ∀ h, t.later ⟨spot x.1, h⟩ = x.2)
/-- **The laws and the offsets.** They are the model's, one by one. -/
def Laws : Prop := (∀ L t s G m, Says L t s G m →
    List.Forall₂ (fun g l => form .block narrow.pairs g = l.form L t) (laws narrow s G m) order ∧
    ∀ p < 833, m.offsets p = Glaze.Game.Joined.offset (κ := .block) t (spot p)) ∧
  ∀ s : KeyClaim, (keyLaws (List.ofFn fun j => List.ofFn (s.Υ j)) s.t).map (form .key keyPairs) =
    ((List.finRange 1286).map Sum.inl ++ (List.finRange 4).map Sum.inr).map (keyForm s)
/-- **The verifier reads a law as the model does.** -/
def Spreads : Prop := ∀ (κ : Kind) pairs (g : Law) (w : Fin 17 → F) (row : Fin κ.rows → F), (∀ r ∈ pairs, r.1 < κ.rows ∧ r.2 < κ.rows) →
  Glaze.Game.Joined.spread (form κ pairs g) w row = g.spread κ.rows pairs (w ∘ Fin.ofNat 17) (row ∘ Fin.ofNat κ.rows) ∧
  (form κ pairs g).coeff 0 = g.2.2

end Refine.GlazeJoined.Model
