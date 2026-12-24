import MoulinUnaided.Statement.ProgramsGive
import MoulinTracked.Signer.Statement.Kit
/-! # The program of a block, on the arithmetic black box

The black box is that of `MoulinUnaided.Statement.Programs`. The adversary names every share and every opened value, a run passes only
if each product is exact and each opened value is true, and then the shares of one honest party are drawn again among those that
fit. A block loads the key's masks as a batch does, forms the nonces of its 238 attempts from signs on lines in 18 directions, and
runs each attempt as a batch does, at the thresholds of the noise that follow the variance of this nonce. The public signs `A`
are an input. A block takes more than `2^24` fresh values and products, so its script has longer tapes.

*Merged into exact products:* the masks and openings by which the engine multiplies. The layout puts them back. -/
open Common Moulin Moulin.Proof
noncomputable section
namespace Block.Joined
open MoulinTracked.Lines (p18)

/-- An attempt of a block, by its number. -/
abbrev Tn := Fin 238
/-- A coordinate of a block, 2,816 for each attempt. -/
abbrev Coord := Fin 670208

namespace Box
open Classical Finset Function Shared.Games MoulinUnaided.Box
open MoulinTracked.Signer (lines18)
variable {G : Setup} {S S' α : Type}

/-! ## The nonces -/
section
variable [AddCommGroup S] [Module Fp S] (A : p18.Public) (pt : p18.Point → S) (own : Fin 2 × p18.Line → S) (l : p18.Line)
/-- What line `l` reads at its point `k`: the sign of the point times the public sign. -/
def read (k : Fin 97) : S := (Moulin.sign (A l k) : Fp) • pt (p18.point l k)
/-- The first sum of a line, with the factor `1/4` of the product. -/
def short : S := (4 : Fp)⁻¹ • ((40 : Fp) • own (0, l) + ∑ k : Fin 97 with k.val < 4, read A pt l k)
/-- The second sum of a line. -/
def long : S := (22 : Fp) • own (1, l) + ∑ k : Fin 97 with 4 ≤ k.val, (p18.weight l k : Fp) • read A pt l k
/-- The mixer on the entries of all lines, at the places that the block keeps. -/
def mixed (entry : p18.Line → S) (v : Coord) : S := ∑ l, (p18.mixer (v.castLE (by decide)) l : Fp) • entry l
/-- The nonces of a block, under the public signs `A`. -/
def nonces : Program S (Coord → S) := do
  let pt ← signs p18.Point
  let own ← signs (Fin 2 × p18.Line)
  let out ← signs Coord
  mul out (mixed (← mul (short A pt own) (long A pt own)))
end
/-- The coordinates of attempt `i`. -/
def slice (x : Coord → S) (i : Tn) : Both S :=
  (fun k => x ⟨2816 * i + k, by omega⟩, fun k => x ⟨2816 * i + 1280 + k, by omega⟩)

/-! ## The block -/
section
variable [AddCommGroup S] [Module Fp S] [One S]
/-- The noise `E`, at the thresholds for lines in 18 directions. -/
def noise : Program S S := do
  let U ← each 12 fun _ => num 23
  let nb ← bits (Fin 124)
  let lt ← each 13 fun k => (U (.ofNat 12 (min k 11))).less (lines18.threshold k)
  pure (∑ k, (2 : Fp) ^ (31 + min k.val 11) • lt k + ∑ j, (2 : Fp) ^ (j.val % 31) • nb j)
/-- One attempt, which is void if both candidates for `r` fail. -/
def attempt (r : Proof.Row) (m : KeyVec S) (x : Both S) : Program S (Option (Attempt S)) := do
  let gn ← noise
  let some c := (← candidate).or (← candidate) | pure none
  let u ← pairing r.sc1 r.sc2 x m.s
  let gate ← tied fun _ : Unit => tested x u m.gm (gn + c.val)
  let hot ← c.hot
  let cell ← tied fun _ : Unit => hot
  pure (some ⟨gate (), cell (), ← untied (Fin 256) (Fin 3), ← covering⟩)
end
/-- The outputs of a block. -/
structure Block (S : Type) where (entry : Loading S) (attempts : Tn → Option (Attempt S))
/-- A map on each shared value. -/
def Block.map (φ : S → S') (b : Block S) : Block S' := ⟨b.entry.map φ, fun i => (b.attempts i).map (Attempt.map φ)⟩
/-- **A block**, at the scales of the row `r`. -/
def block [AddCommGroup S] [Module Fp S] [One S] (r : Proof.Row) (A : p18.Public) : Program S (Block S) := do
  let e ← loading
  let x ← nonces A
  pure ⟨e, ← each 238 fun i => attempt r e.k.v (slice x i)⟩

/-! ## What the adversary names, and the new draw -/
/-- Each holder's shares of fresh values and products, in the order of the calls, and each opened value. -/
structure Long (G : Setup) where (tape : Option (Party G) → Fin (2 ^ 25) → Fp) (view : ℕ → Fp)
namespace Long
variable (x : Long G)
/-- The shares at the place `u` of the tapes. -/
def supply (u : ℕ) : Sh G := (fun o => nth (x.tape o) u, 0)
/-- The result of a program on the script. -/
def out (c : Program (Sh G) α) : Option α := c.out x.supply x.view 0 0
/-- Each product is exact and each opened value is true, on the sums over the parties `P` and the coordinator. -/
def True (P : Finset (Party G)) (c : Program (Sh G) α) : Prop := c.Exact (value P) x.supply x.view 0 0
/-- The shares of `h` are drawn again, uniformly among those that meet the test. -/
def redraw (h : Party G) (test : Long G → Prop) : PMF (Long G) :=
  let put (τ : Fin (2 ^ 25) → Fp) : Long G := ⟨update x.tape (some h) τ, x.view⟩
  (pick (fun τ => test (put τ)) (x.tape (some h))).map put
/-- The result after the new draw. -/
def again (P : Finset (Party G)) (h : Party G) (c : Program (Sh G) α) (o : α) : PMF α :=
  (x.redraw h (·.True P c)).map fun x' => (x'.out c).getD o
end Long

/-- The masks of the key with the keys of their rows, the secret signs, and for each attempt the bits of the noise, the mask `r`,
the masks of the digits and the keys of its rows. -/
abbrev Free := Auth Fp × (Fin 982 → F) × p18.Secret × (Tn → (Moulin.Coin × Fp) × (Fin 256 → Fin 3 → Fp) × Keys)
instance : Fintype Free := inferInstance
instance : Nonempty Free := ⟨0, 0, default, fun _ => ((default, 0), 0, 0)⟩
/-- The rows `z` with these values added, and with the nonces that `MoulinTracked.Lines` defines for the public signs `A`. -/
def Block.plus (z : Block Fp) (r : Proof.Row) (A : p18.Public) (d : Free) : Block Fp :=
  ⟨z.entry.plus d.1 d.2.1, fun i => (z.attempts i).map fun y => let n := d.2.2.2 i
    y.plus r d.1.v (MoulinTracked.Lines.Profile.nonce A d.2.2.1 i) (MoulinTracked.Signer.noise (K := lines18) n.1.1) n.1.2 n.2.1 n.2.2⟩
/-- **A block** gives, for all public signs and all opened values, once the shares of one party `h` are drawn again, the nonces of
uniform secret signs, uniform masks and MAC keys, and the noise `E` and the mask `r` from uniform bits, in each attempt that is
not void. The other shares stay as named. -/
def BlockGives : Prop := ∀ (G : Setup) (r : Proof.Row) A (P : Finset (Party G)) h (x : Long G) o, h ∈ P →
  x.out (block r A) = some o → x.True P (block r A) →
  (x.again P h (block r A) o).map (fun o' j => o'.map (share P j)) =
    (unif Free).map fun d j => if j = h then (o.map (stand P h)).plus r A d else o.map (share P j)
end Box
end Block.Joined
