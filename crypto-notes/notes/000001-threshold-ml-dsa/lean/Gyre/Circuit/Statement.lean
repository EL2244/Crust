import Gyre.Online.Statement
/-! # Gyre's circuits over the arithmetic black box

The *arithmetic black box* holds values of `F_q`, applies linear maps for free, supplies uniform values (the *tape*) and
opens, once a round, a list of products and a list of plain values. Key generation, the preparation of an attempt and
its completion on a message are written here as circuits over the box. A circuit is generic in the type `S` of what
one holds of a value: with `S = Fq` it runs in the clear, and with `S` a party's share or a whole sharing it is the
program of an engine. No party, threshold or network appears. The box is exact: each opened value is true and each
unopened value stays hidden. The adversary orders the steps, stops attempts and has unused tapes disclosed. An engine
has to supply exact openings and to hide all other values from its corrupt parties.

The claims say that the values which a prepared attempt hides are a fresh draw given all that it opened (as a bijection
on tapes that keeps the openings), that key generation gives the key distribution of ML-DSA-65, that the last three
openings are the view of the online game, that circuits commute with linear maps, that a forger against the box game
is a forger against the online game and so against the stock signer, and that the spare values seldom run out. -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
open scoped BigOperators
variable {S S' α β : Type} [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']

/-! ## The box -/
/-- One round: each gate `(x, y, l)` opens `x y - l`, and then each plain value opens. -/
structure Round (S : Type) where (gates : List (S × S × S)) (plain : List S)
/-- A circuit asks for a round, reads the opened values and goes on. It draws nothing: the tape is an argument. -/
inductive Circ (S α : Type)
  | ret (a : α)
  | ask (r : Round S) (k : List Fq → Circ S α)
def Circ.bind : Circ S α → (α → Circ S β) → Circ S β
  | ret a, f => f a
  | ask r k, f => ask r fun o => (k o).bind f
instance : Monad (Circ S) := { pure := .ret, bind := Circ.bind }
/-- The true answer to a round. -/
def Round.value (r : Round Fq) : List Fq := r.gates.map (fun g => g.1 * g.2.1 - g.2.2) ++ r.plain
/-- A run in the clear: the openings of all rounds, and the result. -/
def Circ.run : Circ Fq α → List (List Fq) × α
  | ret a => ([], a)
  | ask r k => (r.value :: (k r.value).run.1, (k r.value).run.2)
/-- Entry `i` of a vector, or 0 beyond its end. -/
def nth [Zero α] {n : ℕ} (v : Fin n → α) (i : ℕ) : α := if h : i < n then v ⟨i, h⟩ else 0
/-- A round of `n` gates and `k` plain values. The answer is read by position. -/
def opens (n : ℕ) (g : ℕ → S × S × S) (k : ℕ := 0) (v : ℕ → S := 0) : Circ S (ℕ → Fq) :=
  .ask ⟨(List.range n).map g, (List.range k).map v⟩ fun o => .ret (o.getD · 0)
/-- Goes on with the value if there is one, and else ends the circuit as void. -/
def orVoid (o : Option α) (f : α → Circ S (Option β)) : Circ S (Option β) := o.elim (pure none) f
/-- The product `x y`, from the opened `g = x y - l` and the mask `l`. -/
def held (g : Fq) (l : S) : S := g • 1 + l
def const (m : ℤ) : S := m • 1
/-- The product of a public ring element with each element of a shared vector, and of `A` with a shared vector. -/
def ringAct {n : ℕ} (a : Fin 256 → Fq) (v : Vec n S) (j : Fin n) (k : Fin 256) : S :=
  ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) • v (finProdFinEquiv (j, e))
def matAct (A : Mat) (v : Vec 5 S) : Vec 6 S := fun c => ∑ j, ringAct (A c.divNat j) v j c.modNat
def scaleAct {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n S) : Vec n S := fun i => ringAct (fun k => c k) v i.divNat i.modNat

/-! ## Small uniform values -/
/-- The places below `n` that pass a test, in order, if `m` or more pass. -/
def places (n m : ℕ) (p : ℕ → Prop) : Option (ℕ → ℕ) :=
  let l := (List.range n).filter fun i => decide (p i)
  if m ≤ l.length then some (l.getD · 0) else none
/-- The square root in `[0, (q - 1)/2]` of a square. It is written as a choice, and the method of Tonelli and Shanks
computes it. -/
def root (g : Fq) : Fq := epsilon fun s => s.val ≤ q / 2 ∧ s * s = g
def AllSquares (n : ℕ) (o : ℕ → Fq) : Prop := ∀ i < n, IsSquare (o i)
def AllCubes (n : ℕ) (o : ℕ → Fq) : Prop := ∀ i < n, ∃ s, s ^ 3 = o i
/-- Bits from uniform values `a` and their opened squares `o`: the sign of `a`. Zeros are skipped. There is no result if
fewer than `m` are left, or if an opened value is no square, which true values exclude. -/
def bitsOf (n m : ℕ) (a : ℕ → S) (o : ℕ → Fq) : Option (ℕ → S) :=
  if AllSquares n o then
    (places n m (o · ≠ 0)).map fun p i => (2 : Fq)⁻¹ • (1 + (root (o (p i)))⁻¹ • a (p i))
  else none
/-- Values in `{-1, 0, 1}` from uniform values `t`, their squares and their opened cubes `o`. With `s = o^1862315` a cube
root of `o`, the value `w = t/s` is a uniform cube root of 1, and `1898495^2 = -3`. -/
def tritsOf (n m : ℕ) (t sq : ℕ → S) (o : ℕ → Fq) : Option (ℕ → S) :=
  if AllCubes n o then
    (places n m (o · ≠ 0)).map fun p i => let r := (o (p i) ^ 1862315)⁻¹
      (1898495 : Fq)⁻¹ • (r • t (p i) - r ^ 2 • sq (p i))
  else none
/-- The number whose `len` bits start at place `i`, low bit first. -/
def number (b : ℕ → S) (i len : ℕ) : S := ∑ j ∈ range len, 2 ^ j • b (i + j)
/-- The count of ones among `len` bits from place `i`. -/
def ones (b : ℕ → S) (i len : ℕ) : S := ∑ j ∈ range len, b (i + j)
/-- A value uniform on `[-4, 4]`, the key distribution of ML-DSA-65, from two trits. -/
def small (trit : ℕ → S) (c : ℕ) : S := 3 • trit (2 * c) + trit (2 * c + 1)
/-- Slot `s` holds the 23 bits from place `23 s`. The product of its two factors is a non-residue exactly if its number
lies below `q = 2^23 - 2^13 + 1`. -/
def factor (b : ℕ → S) (i : ℕ) : S := ones b (23 * (i / 2) + 13) 10 +
  if i % 2 = 0 then const 296 else const 941781 + (const 13 - ones b (23 * (i / 2)) 13)
/-- Digits packed `m` to a value, low digit first. -/
def pack {n : ℕ} (m base : ℕ) (v : Fin n → S) (g : ℕ) : S := ∑ i ∈ range m, base ^ i • nth v (m * g + i)
/-- Digit `i` of values that pack `m` digits each. -/
def unpack (m base : ℕ) (o : ℕ → Fq) (i : ℕ) : ℕ := (o (i / m)).val / base ^ (i % m) % base

/-! ## Key generation -/
/-- 264 values for bits, 5,640 for trits and 5,640 masks of their squares. -/
abbrev KeyTape (S : Type) := Fin 11544 → S
/-- The key parts, and the seed `ρ` as 16 values of 16 bits. -/
structure Material (S : Type) where (s1 : Vec 5 S) (s2 : Vec 6 S) (rho : Fin 16 → S)
/-- Two rounds that read no matrix. `a`, `t` and `l` are the three parts of the tape. It is void if the 8 spare bits or
the 8 spare trits run out (see `Seldom`). -/
def keyPrepare (κ : KeyTape S) : Circ S (Option (Material S)) := do
  let a := nth κ; let t i := nth κ (264 + i); let l i := nth κ (5904 + i)
  let o₁ ← opens 5904 fun i => if i < 264 then (a i, a i, 0) else (t (i - 264), t (i - 264), l (i - 264))
  orVoid (bitsOf 264 256 a o₁) fun bit => do
  let sq i := held (o₁ (264 + i)) (l i)
  let o₂ ← opens 5640 fun i => (t i, sq i, 0)
  orVoid (tritsOf 5640 5632 t sq o₂) fun trit =>
  pure (some ⟨fun c => small trit c, fun c => small trit (1280 + c), fun j => number bit (16 * j) 16⟩)
/-- The seed opens, then `t = A s₁ + s₂` in full. -/
def keyFinish (E : Rho → Mat) (k : Material S) : Circ S (Rho × Vec 6 Fq) := do
  let o ← opens 0 0 16 (nth k.rho)
  let rho : Rho := fun j => .ofNat 256 (unpack 2 256 o j)
  let t ← opens 0 0 1536 (nth (matAct (E rho) k.s1 + k.s2))
  pure (rho, fun c => t c)

/-! ## One attempt -/
/-- 80,453 values for bits, 5,635 for trits, 5,635 masks of their squares, 2,830 scales of slots, 5,660 masks of their
products, and 24 groups of 1,536 masks for the rounding. -/
abbrev Tape (S : Type) := Fin 137077 → S
/-- What a prepared attempt keeps for its message. `d` is the opened value `D`, and `w₁ = e - D` modulo 16. -/
structure Ready (S : Type) where (xi m : Vec 5 S) (x e : Vec 6 S) (d : Vec 6 Fq)
/-- A round of `n` groups of products, one for each of the 1,536 coefficients, with the masks from group `g₀` on. It gives
the products by group and coefficient, and the `k` plain values. -/
def products (l : ℕ → S) (g₀ n : ℕ) (xy : ℕ → ℕ → S × S) (k : ℕ := 0) (v : ℕ → S := 0) :
    Circ S ((ℕ → ℕ → S) × (ℕ → Fq)) := do
  let o ← opens (n * 1536) (fun i => ((xy (i / 1536) (i % 1536)).1, (xy (i / 1536) (i % 1536)).2, l (g₀ * 1536 + i))) k v
  pure (fun g c => held (o (g * 1536 + c)) (l ((g₀ + g) * 1536 + c)), fun c => o (n * 1536 + c))
/-- The number of whole cells of `2^8` values above `D`. The rounding takes `q` from `D + R` exactly if `R ≥ 2^8 · cell D`, which can start up to 255 values before the sum reaches `q`. -/
def cell (d : Fq) : ℕ := (q - d.val) / 2 ^ 8
/-- The test `f` on `2 b + b'`, as a linear form in 1, the bits `b` and `b'` and their product `p`. -/
def twoBits (f : ℕ → Prop) (b b' p : S) : S := ∑ h : Fin 4, if f h then ![1 - b - b' + p, b' - p, b - p, p] h else 0
/-- Rounds 4 to 10. `u i c` and `b i c` are bit `i` of `u` and of `R` at coefficient `c`. Round 4 opens `D = x - R`. Then `wrap`
compares the bits 8 to 22 of `R` with `cell D`, two at a time, and `sign` is the sign of `(R mod 16) - u`. The result is `D` and
`E = u - (R mod 16) + wrap`, plus 16 if that lies below 1, so `E` lies in `[1, 16]`. -/
def rounding (l x : ℕ → S) (u b : ℕ → ℕ → S) : Circ S ((ℕ → S) × (ℕ → Fq)) := do
  let (p, d) ← products l 0 10 (fun g c => if g < 3 then (u (g + 1) c, b (g + 1) c) else (b (2 * g + 4) c, b (2 * g + 3) c))
    1536 fun c => x c - number (b · c) 0 23
  let test (f : ℕ → ℕ → Prop) (j c : ℕ) :=
    twoBits (f (cell (d c) / 2 ^ (2 * j + 1) % 4)) (b (2 * j + 10) c) (b (2 * j + 9) c) (p (3 + j) c)
  let above := test (· < ·); let equal := test (· = ·)
  let same (i c : ℕ) := 1 - u i c - b i c + 2 • p (i - 1) c
  let gap (i c : ℕ) := b i c - u i c
  let (r₅, _) ← products l 10 6 fun g c => match g with
    | 0 => (equal 0 c, if cell (d c) % 2 = 0 then 1 else b 8 c)
    | 1 => (equal 4 c, above 3 c) | 2 => (equal 4 c, equal 3 c)
    | 3 => (equal 6 c, above 5 c) | 4 => (equal 6 c, equal 5 c)
    | _ => (same 1 c, gap 0 c)
  let (r₆, _) ← products l 16 2 fun g c =>
    if g = 0 then (equal 1 c, above 0 c + r₅ 0 c) else (same 2 c, gap 1 c + r₅ 5 c)
  let (r₇, _) ← products l 18 2 fun g c =>
    if g = 0 then (equal 2 c, above 1 c + r₆ 0 c) else (same 3 c, gap 2 c + r₆ 1 c)
  let sign c := gap 3 c + r₇ 1 c
  let (r₈, _) ← products l 20 2 fun g c => if g = 0 then (r₅ 2 c, above 2 c + r₇ 0 c) else (sign c, sign c)
  let (r₉, _) ← products l 22 1 fun _ c => (r₅ 4 c, above 4 c + r₅ 1 c + r₈ 0 c)
  let wrap c := above 6 c + r₅ 3 c + r₉ 0 c
  let (r₁₀, _) ← products l 23 1 fun _ c => (1 - r₈ 1 c, 1 - wrap c)
  pure (fun c => number (u · c) 0 4 - number (b · c) 0 4 + wrap c + 8 • (r₈ 1 c + sign c) + 16 • r₁₀ 0 c, d)
/-- The ten rounds before the message. They read `A` alone. The first two lines name the six parts of the tape. The attempt
is void if its 3 spare bits, 3 spare trits or 14 spare slots run out (see `Seldom`). The bits are those of the 2,830
slots (23 each), then six for each coefficient of `m` from place 65,090, one for each of `m'` from 72,770, and four for each
of `u` from 74,306. The first 1,280 kept slots hold `ξ`, whose bits 3 to 22 give `⌊ξ/8⌋`, and the next 1,536 hold `R`. -/
def prepare (A : Mat) (τ : Tape S) : Circ S (Option (Ready S)) := do
  let a := nth τ; let t i := nth τ (80453 + i); let lt i := nth τ (86088 + i)
  let scales i := nth τ (91723 + i); let ls i := nth τ (94553 + i); let l i := nth τ (100213 + i)
  let o₁ ← opens 86088 fun i => if i < 80453 then (a i, a i, 0) else (t (i - 80453), t (i - 80453), lt (i - 80453))
  orVoid (bitsOf 80453 80450 a o₁) fun bit => do
  let sq i := held (o₁ (80453 + i)) (lt i)
  let o₂ ← opens 11295 fun i => if i < 5660 then (scales (i / 2), factor bit i, ls i) else (t (i - 5660), sq (i - 5660), 0)
  orVoid (tritsOf 5635 5632 t sq fun i => o₂ (5660 + i)) fun trit => do
  let o₃ ← opens 2830 fun s => (held (o₂ (2 * s)) (ls (2 * s)), held (o₂ (2 * s + 1)) (ls (2 * s + 1)), 0)
  orVoid (places 2830 2816 fun s => ¬ IsSquare (o₃ s)) fun slot => do
  let y : Vec 5 S := fun c => number bit (23 * slot c + 3) 20 - const 523776
  let m : Vec 5 S := fun c => small trit c + 9 • number bit (65090 + 6 * c) 6 - const 284
  let m' : Vec 6 S := fun c => small trit (1280 + c) + 9 • bit (72770 + c) - const 5
  let x : Vec 6 S := fun c => 16 • (matAct A (y - m) c + m' c + const 261880) + number bit (74306 + 4 * c) 4
  let (e, d) ← rounding l (nth x) (fun i c => bit (74306 + 4 * c + i)) fun i c => bit (23 * slot (1280 + c) + i)
  pure (some ⟨fun c => number bit (23 * slot c) 23, m, x, fun c => e c, fun c => d c⟩)
/-- The two or three rounds on `μ`, with no product: `E - 1`, then `ψ` and `ψ'`, and `m + 288` if the public test passes. -/
def finish (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 S) (r : Ready S) (mu : Bytes) : Circ S (Option Sig) := do
  let o ← opens 0 0 308 (pack 5 16 (r.e - 1))
  let w1 : Vec 6 (ZMod 16) := fun k => (unpack 5 16 o k : ℕ) + 1 - (r.d k).val
  let ct := take 48 (H (mu ++ w1Encode w1))
  let c := sampleInBall (H ct)
  let psi := r.xi + 8 • scaleAct c s1
  let psi' := r.x - 16 • scaleAct c ((fun k => t k • (1 : S)) - matAct A s1)
  let o ← opens 0 0 2816 fun i => if i < 1280 then nth psi i else nth psi' (i - 1280)
  let v : Online.View := (w1, fun i => o i, fun k => o (1280 + k))
  if Online.Passes t c v then
    let o ← opens 0 0 640 (pack 2 1024 (r.m + const 288))
    pure (some (Online.signature A t ct c v fun i => (unpack 2 1024 o i : ℤ) - 288))
  else pure none

/-! ## Hidden values -/
/-- The hidden values of an attempt: `ξ`, `m + 288`, `m' + 9` and `u`. -/
abbrev Draw := Vec 5 Fq × Vec 5 (Fin 576) × Vec 6 (Fin 18) × Vec 6 (ZMod 16)
def Draw.masks (δ : Draw) : Pair := (fun i => -288 + (δ.2.1 i).val, fun k => -9 + (δ.2.2.1 k).val)
/-- The prepared attempt with the hidden values `δ` and the opened value `D`. -/
def Draw.ready (A : Mat) (d : Vec 6 Fq) (δ : Draw) : Ready Fq :=
  let x := Online.scaled A δ.1 (Online.maskSample A δ.masks) δ.2.2.2
  ⟨δ.1, modq δ.masks.1, x, fun k => ((Online.rounded d x δ.2.2.2 k + (d k).val - 1).val + 1 : ℕ), d⟩
/-- The hidden values of a key: `s₁ + 4`, `s₂ + 4` and `ρ`. -/
abbrev KeyDraw := Vec 5 (Fin 9) × Vec 6 (Fin 9) × Rho
def KeyDraw.key (k : KeyDraw) : Pair := (fun i => -4 + (k.1 i).val, fun i => -4 + (k.2.1 i).val)
def KeyDraw.material (k : KeyDraw) : Material Fq :=
  ⟨modq k.key.1, modq k.key.2, fun j => ((nth k.2.2 (2 * j)).val + 256 * (nth k.2.2 (2 * j + 1)).val : ℕ)⟩
/-- The openings of `finish`, from `D` and what the online game shows. -/
def openings (d : Vec 6 Fq) (x : Online.Shown) : List (List Fq) :=
  [(List.range 308).map (pack 5 16 fun k => (((x.1.1 k + (d k).val - 1).val : ℕ) : Fq)),
    List.ofFn x.1.2.1 ++ List.ofFn x.1.2.2] ++
  x.2.elim [] fun m => [(List.range 640).map (pack 2 1024 (modq m + const 288))]

/-! ## The box game -/
/-- The adversary starts an attempt, sees the next opening of attempt `i`, gives a prepared attempt its message, or has
the whole tape of an attempt with no message disclosed, which ends that attempt. So it orders all steps, may leave any
attempt, and may learn all of a preparation that is never used. -/
inductive Call | start | step (i : ℕ) | message (i : ℕ) (m : Bytes) | disclose (i : ℕ)
/-- It gets the public key with all of `t`, and the two openings of `keyPrepare`. -/
abbrev Adversary := Online.Key → List (List Fq) → Prog Call (fun _ => List Fq) (Bytes × Sig)
/-- An attempt with its tape of `len` values after `n` steps, one with a message and the openings still to come, or one
that has ended. -/
inductive Attempt (len : ℕ) | before (τ : Fin len → Fq) (n : ℕ) | after (rest : List (List Fq)) | over
section Game
variable {Q : Type} {R : Q → Type} {σ ρ : Type} {len : ℕ}
/-- The answers to all calls, for the preparation `prep`. `sign r m` gives the openings of the prepared attempt `r` on the
message `m`. -/
def respond (prep : (Fin len → Fq) → Circ Fq (Option ρ)) (sign : ρ → Bytes → σ → Prog Q R (List (List Fq) × σ)) :
    Call → List (Attempt len) × σ → Prog Q R (List Fq × List (Attempt len) × σ)
  | .start, (as, s) => (fun τ => ([], as ++ [.before τ 0], s)) <$> sample (unif (Fin len → Fq))
  | .step i, (as, s) => pure <| match as[i]? with
    | some (.before τ n) => ((prep τ).run.1.getD n [], as.set i (.before τ (n + 1)), s)
    | some (.after (o :: rest)) => (o, as.set i (.after rest), s)
    | _ => ([], as, s)
  | .message i m, (as, s) => match as[i]? with
    | some (.before τ n) => match (prep τ).run with
      | (opened, some r) => if opened.length ≤ n then (fun x => ([], as.set i (.after x.1), x.2)) <$> sign r m s
          else pure ([], as, s)
      | _ => pure ([], as, s)
    | _ => pure ([], as, s)
  | .disclose i, (as, s) => pure <| match as[i]? with
    | some (.before τ _) => (List.ofFn τ, as.set i .over, s)
    | _ => ([], as, s)
end Game
variable (H : Bytes → Out) (E : Rho → Mat)
/-- The box game. There is one key generation, which the adversary cannot stop and start again, and a choice among `G` keys multiplies each bound by `G`. The
adversary loses if key generation is void. In the ordinary game it wins with a signature on a
message that no prepared attempt was given, so a message whose attempts were all rejected counts as given. In the strong
game it wins with any valid pair but those of accepted attempts. Each of these counts as given from its message on, also
if the attempt stops before its last opening, as a protocol does that finishes only the first accepted attempt. -/
def game (strong : Bool) (𝒜 : Adversary) : (World.plain H E).Prog Prop := do
  let (opened, some k) := (keyPrepare (← sample (unif (KeyTape Fq)))).run | pure False
  let (rho, t) := (keyFinish E k).run.2
  let pk := PK.of (rho, E rho) t
  let ((m, s), _, log) ← (𝒜 ((rho, E rho), t) opened).serve (respond (σ := Online.Log) (prepare (E rho)) fun r m log => do
    let c := (finish H (E rho) t k.s1 r (← digest (World.plain H E).hash pk m)).run
    pure (c.1, (m, c.2) :: log)) ([], [])
  pure ((← accepts (World.plain H E).hash 55 pk m s) ∧ if strong then (m, some s) ∉ log else m ∉ log.map Prod.fst)
/-- The forger of the online game. It runs `keyPrepare` for its openings alone and every preparation on a tape of its own,
and passes `D` and the message on. If key generation is void it returns a triple that no verifier accepts. -/
def toOnline (𝒜 : Adversary) : Online.Forger (.plain H E) := fun pk => do
  let (opened, some _) := (keyPrepare (← sample (unif (KeyTape Fq)))).run | pure ([], ⟨[], 0, fun _ => true⟩)
  Prod.fst <$> (𝒜 pk opened).serve (respond (prepare pk.1.2) fun r m _ =>
    (fun x => (openings r.d x, ())) <$> call (R := Two _ fun _ => Online.Shown) (Sum.inr (r.d, m))) ([], ())

/-! ## The claims -/
/-- A bijection exchanges the hidden values of a tape with any others and keeps every opening. So for a uniform tape, and
given all openings, a prepared attempt is `Draw.ready` of a fresh uniform draw. -/
def Prepares : Prop := ∀ A : Mat, ∃ Φ : Tape Fq × Draw ≃ Tape Fq × Draw, ∀ τ δ,
  (prepare A (Φ (τ, δ)).1).run = ((prepare A τ).run.1, (prepare A τ).run.2.map fun r => δ.ready A r.d)
/-- The same for key generation: given its two openings, `s₁` and `s₂` are uniform on `[-4, 4]` and `ρ` is uniform. Then `ρ`
and `t = A s₁ + s₂` open. -/
def Generates : Prop := (∃ Ψ : KeyTape Fq × KeyDraw ≃ KeyTape Fq × KeyDraw, ∀ κ k,
    (keyPrepare (Ψ (κ, k)).1).run = ((keyPrepare κ).run.1, (keyPrepare κ).run.2.map fun _ => k.material)) ∧
  ∀ (E : Rho → Mat) (k : KeyDraw), (keyFinish E k.material).run.2 = (k.2.2, image (E k.2.2) k.key)
/-- On a fresh draw, `finish` opens what an attempt of the online game shows, and gives its signature. -/
def Finishes : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes),
  (unif Draw).map (fun δ => (finish H A (image A s) (modq s.1) (δ.ready A d) mu).run) =
    Env.closed.law ((fun x => (openings d x.1, x.2)) <$> Online.attempt (fun x => pure (H x)) A s d mu)
/-- Every signature that the circuits give, on any tapes, passes the stock verifier with its limit of 55 hints. -/
def Signs : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) κ τ k r m s, (keyPrepare κ).run.2 = some k →
  let (rho, t) := (keyFinish E k).run.2
  let pk := PK.of (rho, E rho) t
  (prepare (E rho) τ).run.2 = some r →
  (finish H (E rho) t k.s1 r (take 64 (H (take 64 (H pk.encode) ++ m)))).run.2 = some s →
  Env.closed.Pr (accepts (fun x => pure (H x)) 55 pk m s) = 1
/-- The circuit with `φ` applied to each held value and `ψ` to the result. -/
def Circ.image (φ : S → S') (ψ : α → β) : Circ S α → Circ S' β
  | .ret a => .ret (ψ a)
  | .ask r k => .ask ⟨r.gates.map fun g => (φ g.1, φ g.2.1, φ g.2.2), r.plain.map φ⟩ fun o => (k o).image φ ψ
def Material.map (φ : S → S') (k : Material S) : Material S' := ⟨φ ∘ k.s1, φ ∘ k.s2, φ ∘ k.rho⟩
def Ready.map (φ : S → S') (r : Ready S) : Ready S' := ⟨φ ∘ r.xi, φ ∘ r.m, φ ∘ r.x, φ ∘ r.e, r.d⟩
/-- The circuits apply only linear maps to held values. With `S` the sharings of an engine and `φ` the map to the value,
a run on sharings asks for the rounds of the run in the clear. With `φ` the map to one party's share, that party computes
its share of every wire from its own shares and the opened values, whatever these are. The premise `φ 1 = 1` fits Shamir
shares. For additive shares, the 1 of `S'` is the party's share of the constant 1. -/
def Natural : Prop := ∀ (S S' : Type) [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']
  (φ : S →ₗ[Fq] S'), φ 1 = 1 →
  (∀ κ, keyPrepare (φ ∘ κ) = (keyPrepare κ).image φ (Option.map (Material.map φ))) ∧
  (∀ E k, keyFinish E (Material.map φ k) = (keyFinish E k).image φ id) ∧
  (∀ A τ, prepare A (φ ∘ τ) = (prepare A τ).image φ (Option.map (Ready.map φ))) ∧
  ∀ H A t s1 r mu, finish H A t (φ ∘ s1) (Ready.map φ r) mu = (finish H A t s1 r mu).image φ id
/-- A forger against the box game wins the online game exactly as often, with as many attempts as it gives messages. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (strong : Bool) (𝒜 : Adversary),
  (World.plain H E).Pr (game H E strong 𝒜) = (World.plain H E).Pr (Online.game _ strong (toOnline H E 𝒜)) ∧
  ∀ N, (∀ pk v, (𝒜 pk v).Calls (· matches .message ..) N) → Online.Starts _ (toOnline H E 𝒜) N
/-- The box game down to the stock signer: `Reduces` joined with the online game's theorem. For every function in place of
the hash and of ExpandA, an adversary that gives messages to at most `N` attempts forges no more often than a forger of a stock signer with all of `t` public and
`L ≥ 6` passes, up to one term of ML-DSA-65's MLWE for each of these attempts and the statistical loss. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (N L : ℕ) (𝒜 : Adversary),
  (∀ pk v, (𝒜 pk v).Calls (· matches .message ..) N) → 6 ≤ L →
  let W : World := .plain H E
  let B := toOnline H E 𝒜
  let loss : ℝ := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) + N / 2 ^ 299
  W.Pr (game H E false 𝒜) ≤ W.euf65 true L (Online.toStock W L B) +
    ∑ i ∈ range N, W.mlwe65 (Online.toMlwe W false L B i) + loss ∧
  W.Pr (game H E true 𝒜) ≤ W.suf65 true L (Online.toStock W L B) +
    ∑ i ∈ range N, W.mlwe65 (Online.toMlwe W true L B i) + loss + N * L / 2 ^ 25600 ∧
  ∀ pk, (Online.toStock W L B pk).Calls Sum.isRight N
/-- The spare values seldom run out: key generation is void with chance at most `2^-113`, and an attempt with chance at
most `2^-18`. -/
def Seldom : Prop := (unif (KeyTape Fq)).toOuterMeasure {κ | (keyPrepare κ).run.2 = none} ≤ 1 / 2 ^ 113 ∧
  ∀ A : Mat, (unif (Tape Fq)).toOuterMeasure {τ | (prepare A τ).run.2 = none} ≤ 1 / 2 ^ 18
end Gyre.Circuit
