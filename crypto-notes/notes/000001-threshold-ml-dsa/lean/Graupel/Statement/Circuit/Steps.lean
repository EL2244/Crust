import Graupel.Proof.RowsSpec
import Graupel.Statement.Circuit.NoiseBounds
import Graupel.Statement.Reductions.IdealGame
/-! # Graupel's circuit: switching keys, wires and steps

The file gives the 25 switching keys, the public rows that a block reads, and the kinds of steps on ciphertexts. A
program is a list of steps on earlier wires, and it holds public data alone. `Runs` says that given wires are a run of
a program on ciphertexts, and it reads no secret. `Clear` is the same program on ring elements, with no ciphertext.

The steps are a transcription of the operations of the reference code. A half of a ciphertext is an element of
`RingSk` that stands for its classes modulo the primes of its wire. A digit, or a part that a division drops, is any
element of the right class, and its size enters the bound. So a run is a relation that covers each way of rounding,
and not a function. That the evaluator's outputs come from such a run is a premise on the code (see
`Graupel.Evaluator.RunsCircuit`). The Lean text writes `S` for sk, `S2` for ok, `sub` for the mark of a ciphertext
under ok, `sbar` for the five rows that hold the conjugate of the signing key, and `tp` for π. -/
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Graupel.Proof.Rows
open Common (Pair)

/-- The form of a switching key: what it encrypts, its level, its count of special primes, and the place in the chain of
the first prime of each digit. -/
abbrev Shape := RowKind × ℕ × ℕ × List ℕ
/-- The 17 keys that a party derives from the table. An entry gives the form of the key, the number of its source in
`switchingKeys`, the count of switches by the source, and the working level. -/
def derived : Fin 17 → Shape × Fin 8 × ℕ × ℕ := ![
  ((.square, 18, 5, [0, 5, 9, 13]), 0, 1, 25), ((.moved (129, 0, 0, 0), 12, 5, [0, 4, 8]), 2, 6, 18),
  ((.moved (5, 0, 0, 0), 14, 5, [0, 4, 8, 11]), 5, 1, 20), ((.moved (25, 0, 0, 0), 13, 5, [0, 4, 8, 11]), 5, 2, 19),
  ((.moved (113, 0, 0, 0), 12, 5, [0, 4, 8]), 5, 4, 18), ((.moved (481, 0, 0, 0), 12, 5, [0, 4, 8]), 5, 8, 18),
  ((.moved (449, 0, 0, 0), 12, 5, [0, 4, 8]), 2, 1, 18), ((.moved (385, 0, 0, 0), 12, 5, [0, 4, 8]), 2, 2, 18),
  ((.moved (257, 0, 0, 0), 12, 5, [0, 4, 8]), 2, 4, 18), ((.moved (511, 0, 0, 0), 12, 5, [0, 4, 8]), 7, 3, 22),
  ((.moved (1, 0, 0, 1), 9, 4, [0, 3, 6]), 6, 1, 18), ((.moved (1, 0, 0, 2), 9, 4, [0, 3, 6]), 6, 2, 18),
  ((.moved (1, 0, 0, 3), 9, 4, [0, 3, 6]), 6, 3, 18), ((.moved (1, 0, 0, 4), 9, 4, [0, 3, 6]), 6, 4, 18),
  ((.moved (1, 0, 0, 5), 9, 4, [0, 3, 6]), 6, 5, 18), ((.moved (1, 0, 2, 0), 16, 5, [0, 4, 8, 12]), 7, 4, 27),
  ((.moved (1, 0, 4, 0), 16, 5, [0, 4, 8, 12]), 7, 2, 27)]
/-- A switching key: one of the eight in the table, in the order of `switchingKeys`, or one of the 17 derived keys. -/
inductive Name | dealt (i : Fin 8) | made (i : Fin 17)
namespace Name
/-- The form of the key. -/
def shape : Name → Shape | dealt i => switchingKeys.getD i (.square, 0, 0, []) | made i => (derived i).1
/-- The rows of the key, one for each digit. -/
def rows (n : Name) : List Row := keyDigits n.shape
/-- The automorphism that the key serves, or the identity for the keys on sk² and from sk to ok. -/
def map (n : Name) : Auto := match n.shape.1 with | .moved m => auto m | _ => .refl RingSk
/-- What the key encrypts: sk², or the image of sk under its map. Used in the proof alone. -/
def payload (n : Name) (S : RingSk) : RingSk := if n.shape.1 = .square then S ^ 2 else n.map S
/-- The key switches from sk to ok, so its rows lie under ok. -/
def sub (n : Name) : Bool := n.shape.1 = .switch
/-- The bound on the error of a row, before the factor `one`. A derived key has twice the bound of a key in the table. -/
def err : Name → ℝ | dealt _ => 42200 | made _ => 84400
end Name
/-- The first `s` special primes. -/
def specials (s : ℕ) : List ℕ := (chainPrimes.drop 29).take s
/-- The primes of level `l` with `s` special primes. -/
def primes (l s : ℕ) : List ℕ := chainPrimes.take l ++ specials s
/-- The two elements are equal modulo each prime of the list. -/
def Cong (ps : List ℕ) (x y : RingSk) : Prop := ∀ p ∈ ps, (p : RingSk) ∣ x - y
/-- The two ciphertexts are equal modulo each prime of the list, half by half. -/
def Congs (ps : List ℕ) (c d : RingSk × RingSk) : Prop := Cong ps c.1 d.1 ∧ Cong ps c.2 d.2

/-- The public data that a run reads. `key n g` is row `g` of key `n`, and `seed`, `sbar` and `gamma` are the other rows
under sk. `turned` holds the 48 seed ciphertexts that a party derives from the three seed rows, and `added` stands for
a bound on the noise of that derivation. -/
structure Ground where
  (key : Name → ℕ → RingSk × RingSk) (seed : Fin 3 → RingSk × RingSk) (sbar : Fin 5 → RingSk × RingSk) (gamma : RingSk × RingSk)
  (turned : Fin 48 → RingSk × RingSk) (added : Emb → ℝ)
/-- The secrets: sk, ok, the values of the three seed rows, the signing key, Γ, and the values that the 48 seed
ciphertexts carry. Used in the proof alone. -/
structure Hidden where (S : RingSk) (S2 : RingOk) (w : Fin 3 → Parts) (s : Pair) (γ : Gamma) (rows : Seeds)
/-- The value of seed ciphertext 16 b + d without noise: the value of seed row b after d images under X ↦ X ^ 5. Used in
the proof alone. -/
def rotated (w : Fin 3 → Parts) (r : Fin 48) : RingSk := (auto (5, 0, 0, 0) ^ (r.val % 16)) (RingSk.element (w ⟨r / 16, by omega⟩))
/-- The phase of a ciphertext under ok if `sub` holds, and else under sk. Used in the proof alone. -/
def Hidden.phase (h : Hidden) (sub : Bool) (c : RingSk × RingSk) : RingSk := c.1 + c.2 * if sub then RingSk.ofOk h.S2 else h.S
variable (G : Ground) (h : Hidden)
/-- The phase of each row of the key is the payload times its gadget at each of its primes, plus one error of size at most
`one * n.err` at each embedding. Used in the proof alone. -/
def Holds (n : Name) : Prop := ∀ g : Fin n.rows.length, ∃ E, (∀ σ : Emb, ‖σ E‖ ≤ one * n.err) ∧
  ∀ p ∈ n.rows[g].primes, (p : RingSk) ∣ h.phase n.sub (G.key n g) - (n.payload h.S * n.rows[g].gadget p + E)
/-- The same, with an error of norm at most 42,200 over coefficients. Used in the proof alone. -/
def Tight (n : Name) : Prop := ∀ g : Fin n.rows.length, ∃ E, size E ≤ 42200 ∧
  ∀ p ∈ n.rows[g].primes, (p : RingSk) ∣ h.phase n.sub (G.key n g) - (n.payload h.S * n.rows[g].gadget p + RingSk.element E)
/-- The keys meet their bounds, the values of the seed rows have norm at most `prf`, each coefficient of the signing key
is at most 32 in size, and the rows of the table have their phases with short errors. A seed row has no error beside
its value, which is π times its phase. The field `source` asks the tighter bound of the key for X ↦ X ^ 5, from which
the seed ciphertexts are derived. Used in the proof alone. -/
structure Dealt : Prop where
  (inside : Inside h.S) (sub : ∀ σ : Emb, ‖σ (RingSk.ofOk h.S2)‖ ≤ s2max) (seeds : ∀ b, size (h.w b) ≤ prf)
  (short : (∀ i, |h.s.1 i| ≤ 32) ∧ ∀ i, |h.s.2 i| ≤ 32) (keys : ∀ i, Holds G h (.dealt i))
  (seed : ∀ b, Cong (primes 29 0) (Rows.tp * h.phase false (G.seed b)) (RingSk.element (h.w b)))
  (sbar : ∀ i, ∃ E, size E ≤ 42200 ∧ Cong (primes 8 0) (Rows.tp ^ 4 * h.phase false (G.sbar i)) (RingSk.element (keyRowSum i h.s) + Rows.tp ^ 4 * RingSk.element E))
  (gamma : ∃ E, size E ≤ 42200 ∧
    Cong (primes 6 0) (h.phase false G.gamma) (RingSk.element (Pi.single 0 (padded h.γ)) * roundedQuotient P4 + RingSk.element E))
  (source : Tight G h (.dealt 5))
/-- The bound that the step `absorb` reads: a term for the values of the three seed rows, and the noise of the derivation. -/
def Ground.far (σ : Emb) : ℝ := one * prf * √3 + G.added σ
/-- Beside `Dealt`, the derived keys hold their payloads, and the seed ciphertexts carry values that equal the rotated
seed values modulo π and stay within `far`. Used in the proof alone. -/
structure Bounded : Prop extends Dealt G h where
  (made : ∀ i, Holds G h (.made i))
  (turned : ∀ r, Cong (primes 29 0) (Rows.tp * h.phase false (G.turned r)) (h.rows r) ∧ Rows.tp ∣ h.rows r - rotated h.w r)
  (far : ∀ σ, reach h.rows σ ≤ G.far σ)
/-- `D` holds digits of `f` for the key `n`, at level `l` and with `s` special primes in use, where `l` and `s` are at
most those of the key. The first `d` digits of the key cover all primes of the level. At each such prime, the digit
times the unused special primes equals `f`. -/
def Cuts (n : Name) (l s : ℕ) (f : RingSk) {d : ℕ} (D : Fin d → RingSk) : Prop := l ≤ n.shape.2.1 ∧ s ≤ n.shape.2.2.1 ∧
  ∃ hd : d ≤ n.rows.length, (∀ p ∈ chainPrimes.take l, ∃ g : Fin d, p ∈ n.rows[g.castLE hd].digit) ∧
    ∀ g : Fin d, ∀ p ∈ n.rows[g.castLE hd].digit, p ∈ chainPrimes.take l →
      (p : RingSk) ∣ (((specials n.shape.2.2.1).drop s).prod : ℕ) * D g - f
/-- A key switch before its division: the pair `kept` times the special primes in use, plus the digits times the rows of
the key. -/
def gathered (n : Name) (s : ℕ) (kept : RingSk × RingSk) {d : ℕ} (D : Fin d → RingSk) : RingSk × RingSk :=
  (specials s).prod • kept + ∑ g, D g • G.key n g

/-- A ciphertext `c` with its level, its count of special primes, the exponent `e` of its plaintext modulus π ^ e, the
mark `sub` if it is under ok, and its claim. Between a key switch or a step `extend` and the division, a wire lies on
special primes too, and the field `key` bounds the term on the errors of the switching key. -/
structure Wire where (level special e : ℕ) (sub : Bool) (c : RingSk × RingSk) (claim : Claim) (key : Emb → ℝ)
/-- The wire carries `v`: at its primes, π ^ e times the phase is `v` times the special primes plus π ^ e times an error
within `key`, and `v` meets the claim. Used in the proof alone. -/
def Wire.Good (x : Wire) (v : RingSk) : Prop := x.level ≤ 29 ∧ x.special ≤ 5 ∧ ∃ K,
  Cong (primes x.level x.special) (Rows.tp ^ x.e * h.phase x.sub x.c) ((specials x.special).prod * v + Rows.tp ^ x.e * K) ∧
    (∀ σ : Emb, ‖σ K‖ ≤ x.key σ) ∧ Meets h.S h.rows x.claim fun σ => σ v
/-- The wire lies on no special prime and has no open term of a key switch. -/
def Wire.Settled (x : Wire) : Prop := x.special = 0 ∧ x.key = 0
/-- The top `d` chain primes of level `l`. -/
def dropped (l d : ℕ) : List ℕ := (chainPrimes.take l).drop (l - d)
/-- The kinds of steps. The number `x`, the numbers in `terms` and those in `pairs` name earlier wires. `seed` and `sbar`
read a public ciphertext. `sum` adds wires times public factors and a constant. `image` applies the map of a key and
switches by it, or switches to ok. `product` adds products of pairs and switches by a key on sk². Both stop before the
division by the special primes. `extend` multiplies by special primes. `down` divides a wire with the exponent `e` and
the level `l` by its special primes and by `d` chain primes. `raise` and `widen` raise the exponent of π by `k`.
`fold`, `absorb` and `cover` change bounds alone. -/
inductive Step
  | seed (b : Fin 48) | sbar (i : Fin 5) | sum (terms : List (ℕ × RingSk)) (k0 : RingSk) | image (x : ℕ) (n : Name)
  | product (pairs : List (ℕ × ℕ)) (n : Name) | extend (x : ℕ) | down (x e l d : ℕ) | raise (x k : ℕ) | widen (x k : ℕ)
  | fold (x : ℕ) | absorb (x : ℕ) (a : Fin 8 → Fin 48 → RingSk) | cover (x : ℕ)
/-- The wires that a step reads. -/
def Step.inputs : Step → List ℕ
  | seed _ | sbar _ => [] | sum t _ => t.map (·.1) | product t _ => t.map (·.1) ++ t.map (·.2)
  | image x _ | extend x | down x .. | raise x _ | widen x _ | fold x | absorb x _ | cover x => [x]
/-- The bound on the sum of the digits times the errors of the key's rows, by the Cauchy-Schwarz inequality. -/
def keyTerm (n : Name) {d : ℕ} (D : Fin d → RingSk) (σ : Emb) : ℝ := √(∑ g, ‖σ (D g)‖ ^ 2) * (one * n.err * √d)
/-- The wire `o` is a result of the step on the wires `ws`. Each case fixes the ciphertext modulo the primes of `o`, up to
the choice of digits or of the dropped part, and gives the claim by its rule. A sum or a product may leave out upper
primes with no division. A product asks for flat claims. `raise` keeps the ciphertext and multiplies the carried value
by π ^ k, and `widen` divides the ciphertext by π ^ k and keeps the value. The claim on a row `sbar` is a fixed bound
on its payload plus the bound on its error. -/
def Step.Runs (ws : ℕ → Wire) (o : Wire) : Step → Prop
  | seed b => o = ⟨29, 0, 1, false, G.turned b, .seed b, 0⟩
  | sbar i => o = ⟨8, 0, 4, false, G.sbar i, .known 0 fun σ => 11 * 61440 * 1362236 * 32 + ‖σ Rows.tp ^ 4‖ * (one * 42200), 0⟩
  | sum t k0 => o.level ≤ 29 ∧ o.special ≤ 5 ∧
      (∀ j ∈ t, o.level ≤ (ws j.1).level ∧ (ws j.1).special = o.special ∧ (ws j.1).e = o.e ∧ (ws j.1).sub = o.sub) ∧
      (∃ y, Cong (primes o.level o.special) (Rows.tp ^ o.e * y) ((specials o.special).prod * k0) ∧
        Congs (primes o.level o.special) o.c ((t.map fun j => j.2 • (ws j.1).c).sum + (y, 0))) ∧
      o.claim = t.foldr (fun j k => ((ws j.1).claim.scale fun σ => σ j.2).add k) (.known (fun σ => σ k0) 0) ∧
      o.key = fun σ => (t.map fun j => ‖σ j.2‖ * (ws j.1).key σ).sum
  | image x n => let x := ws x; x.Settled ∧ x.sub = false ∧ n.shape.1 ≠ .square ∧ o.level = x.level ∧ o.e = x.e ∧ o.sub = n.sub ∧
      o.claim = (if n.sub then x.claim else x.claim.image n.map) ∧ ∃ (d : ℕ) (D : Fin d → RingSk), Cuts n o.level o.special (n.map x.c.2) D ∧
        Congs (primes o.level o.special) o.c (gathered G n o.special (n.map x.c.1, 0) D) ∧ o.key = keyTerm n D
  | product t n => n.shape.1 = .square ∧ o.sub = false ∧ (∀ j ∈ t.map (·.1) ++ t.map (·.2), (ws j).Settled ∧ (ws j).sub = false ∧
        o.level ≤ (ws j).level ∧ (ws j).e = o.e ∧ (ws j).claim.Flat) ∧
      o.claim = t.foldr (fun j k => ((ws j.1).claim.mul (ws j.2).claim).add k) (.known 0 0) ∧ ∃ (d : ℕ) (D : Fin d → RingSk),
        Cuts n o.level o.special (Rows.tp ^ o.e * (t.map fun j => (ws j.1).c.2 * (ws j.2).c.2).sum) D ∧
        Congs (primes o.level o.special) o.c (gathered G n o.special (Rows.tp ^ o.e • (t.map fun j => ((ws j.1).c.1 * (ws j.2).c.1,
          (ws j.1).c.1 * (ws j.2).c.2 + (ws j.1).c.2 * (ws j.2).c.1)).sum) D) ∧ o.key = keyTerm n D
  | extend x => let x := ws x; x.Settled ∧ o.special ≤ 5 ∧ o = { x with special := o.special, c := o.c } ∧
      Congs (primes o.level o.special) o.c ((specials o.special).prod • x.c)
  | down x e l d => let x := ws x; let top := dropped l d ++ specials x.special; x.e = e ∧ x.level = l ∧ d ≤ l ∧
      ∃ r c, Congs top x.c r ∧ Congs (primes (l - d) 0) (top.prod • c) (x.c - r) ∧ o = ⟨l - d, 0, e, x.sub, c,
        x.claim.down (dropped l d).prod e (fun σ => σ r.1 / top.prod) (fun σ => σ r.2 / top.prod)
          (fun σ => x.key σ / top.prod) x.sub, 0⟩
  | raise x k => let x := ws x; x.Settled ∧ o = { x with e := x.e + k, claim := x.claim.scale fun σ => σ Rows.tp ^ k }
  | widen x k => let x := ws x; x.Settled ∧ o = { x with e := x.e + k, c := o.c } ∧ Congs (primes x.level 0) (Rows.tp ^ k • o.c) x.c
  | fold x => o = { ws x with claim := (ws x).claim.fold }
  | absorb x a => ((ws x).claim.seeds = fun w σ => σ (Claim.orbit a w)) ∧ o = { ws x with claim := (ws x).claim.absorb a G.far }
  | cover x => o = { ws x with claim := o.claim, key := o.key } ∧ Covers o.claim (ws x).claim ∧ (ws x).key ≤ o.key
/-- The step on the carried values. A division fixes the value modulo π ^ e alone, a seed ciphertext modulo π, and a row
`sbar` modulo π ^ 4. Used in the proof alone. -/
def Step.Clear (w : Fin 3 → Parts) (s : Pair) (vs : ℕ → RingSk) (v : RingSk) : Step → Prop
  | seed b => Rows.tp ∣ v - rotated w b | sbar i => Rows.tp ^ 4 ∣ v - RingSk.element (keyRowSum i s)
  | sum t k0 => v = (t.map fun j => j.2 * vs j.1).sum + k0
  | image x n => v = if n.sub then vs x else n.map (vs x)
  | product t _ => v = (t.map fun j => vs j.1 * vs j.2).sum
  | down x e l d => Rows.tp ^ e ∣ ((dropped l d).prod : ℕ) * v - vs x
  | raise x k => v = Rows.tp ^ k * vs x
  | extend x | widen x _ | fold x | absorb x _ | cover x => v = vs x
/-- A list of steps. Step `i` makes wire `i`. -/
abbrev Program := List Step
/-- The wires are a run of the program: each step reads earlier wires alone, and its wire is a result of the step. -/
def Runs (P : Program) (ws : ℕ → Wire) : Prop := ∀ i : Fin P.length, (∀ j ∈ P[i].inputs, j < i) ∧ P[i].Runs G ws (ws i)
/-- The values follow the program in the clear. Used in the proof alone. -/
def Clear (P : Program) (w : Fin 3 → Parts) (s : Pair) (vs : ℕ → RingSk) : Prop := ∀ i : Fin P.length, P[i].Clear w s vs (vs i)

/-- For keys and rows that are `Bounded`, the step carries good wires to a good wire, whose value follows the step in the
clear. Used in the proof alone. -/
def Sound (t : Step) : Prop := ∀ G h ws vs o, Bounded G h → (∀ j ∈ t.inputs, (ws j).Good h (vs j)) → t.Runs G ws o →
  ∃ v, o.Good h v ∧ t.Clear h.w h.s vs v
/-- Each step is sound. Used in the proof alone. -/
def Steps : Prop := ∀ t, Sound t
/-- For keys and rows that are `Bounded`, each wire of a run carries a value that meets its claim, and the values follow
the program in the clear. Used in the proof alone. -/
def Carried : Prop := ∀ G h P ws, Bounded G h → Runs G P ws → ∃ vs, Clear P h.w h.s vs ∧ ∀ i < P.length, (ws i).Good h (vs i)
end Graupel.Proof.Noise
