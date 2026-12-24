import Moulin.Engine.Program
/-! # The steps of an honest party

A party is a program that draws from the engine's distributions and sends messages, each answered by the coordinator.
The steps are Upload, JointKey, Multiply, the program's rounds, the claims, Commit, Respond and Check, with the tests
E1 to E7 of the specification. A failed test ends the program.

*More than the protocol accepts:* a reply is tested for its ring and not for the ranges of its values, and it may hold more values than its round opens. Some
values are drawn earlier than in the specification, or for places that the run does not use, which changes no
distribution. Erasure is not modelled. -/
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {β : Type}

/-- The common string: the public elements `a` of ciphertexts and `ka` of the key, those of the commitment to masks (`ca`,
`cb`, `cm`), and the matrices `Ae` and `W` of the commitment to keys, which the specification calls U and V. -/
structure Crs (G : Setup) where
  (a : Fin 176 → O) (ka : Fin 1 → O) (ca cb cm : O) (Ae : Fin 6 → Fin 6 → O) (W : Party G → Fin 32 → Fin 6 → O)
/-- The elements of the three vectors whose length the projections test: phases, then keys and their noise, then the
randomness of commitments. -/
inductive Slot (G : Setup)
  | ph (k : Fin 176) | sk | uk | e0 (r : Fin 1) | e1 (r : Fin 1) | rk (j : Party G) (i : Fin 6) | e2 (j : Party G) (i : Fin 6)
  | e3 (g : Fin 32) deriving Fintype
/-- The relations that the final check proves: Ua, Ub, Ca, Cb, Ko, and 36 claims (12 linking claims and 24 opening
claims). -/
inductive Relation (G : Setup)
  | ua (j : Party G) (i : Fin 6) | ub (g : Fin 32) | ca | cb (g : Fin 42) | ko (r : Fin 1) | cl (c : Fin 36) deriving Fintype
/-- The secrets that the relations read. -/
inductive Part (G : Setup) | sk | uk | ck | rk (j : Party G) (i : Fin 6) | cn (g : Fin 42) | lk (r : Fin 1) deriving Fintype
/-- The fields of messages that hold ring elements. `tau` is the first move of the proof, and `z` its response. -/
inductive Field (G : Setup)
  | line (l : Relation G) | ct (k : Fin 176) | ka (r : Fin 1) | kb (r : Fin 1) | cm (g : Fin 42) | x (p : Fin 192)
  | tau (l : Relation G) | z (x : Part G) deriving Fintype
/-- The subring of each relation. -/
def Relation.stride : Relation G → ℕ | ua .. | ub _ => 16 | cb _ | cl _ => 128 | _ => 1
/-- The subring of each secret. -/
def Part.stride : Part G → ℕ | rk .. => 16 | cn _ => 128 | _ => 1
/-- The subring of each field. -/
def Field.stride : Field G → ℕ | line l | tau l => l.stride | cm _ => 128 | z p => p.stride | _ => 1
/-- The modulus of each relation. -/
def Relation.mod : Relation G → ℕ
  | ko _ => QK | cl c => if c.val < 4 then Q else if c.val < 8 then QK else if c.val < 12 then Q0 else Q | _ => Q0
/-- The step that sends the field: rounds 1 to 3, then 6 for Commit and 8 for Respond, however many rounds the program has. -/
def Field.step : Field G → ℕ | line (.ko _) => 2 | x _ => 3 | line (.cl _) | tau _ => 6 | z _ => 8 | _ => 1
/-- The field is a list with an entry for each party, and this is the entry of party `j`. All other fields are summed. -/
def Field.Of (j : Party G) : Field G → Prop | line (.ua i _) | tau (.ua i _) | z (.rk i _) => i = j | _ => False
/-- The columns of the projection matrices: the elements of the three vectors, with a rank below 128 in place of a party. -/
inductive Column (G : Setup)
  | ph (k : Fin 176) | sk | uk | e0 (r : Fin 1) | e1 (r : Fin 1) | rk (j : Fin 128) (i : Fin 6) | e2 (j : Fin 128) (i : Fin 6)
  | e3 (g : Fin 32) deriving Fintype
/-- The rank of party `j` in the set `S`: the number of its members below `j`. -/
def rankIn (S : Finset (Party G)) (j : Party G) : Fin 128 := .ofNat 128 #{i ∈ S | i < j}
/-- The column that an element reads in a run of the set `S`. -/
def column (S : Finset (Party G)) : Slot G → Column G
  | .ph k => .ph k | .sk => .sk | .uk => .uk | .e0 r => .e0 r | .e1 r => .e1 r | .rk j i => .rk (rankIn S j) i
  | .e2 j i => .e2 (rankIn S j) i | .e3 g => .e3 g
/-- Toss 1: the ternary matrices of the projections. Its size does not depend on the number of parties. -/
abbrev Coin1 (G : Setup) := Fin 256 → Column G → Fin 16384 → Fin 4
/-- Toss 2: the weights of the claims. -/
abbrev Coin2 := (Fin 12 → Fin 256 → Fin (Q - 1 + 1)) × (Fin 3 → Fin 192 × Cell ⊕ Fin 2097152 → Fp)
/-- Toss 3: the places and signs of the 32 coefficients of the challenge. -/
abbrev Coin3 := Equiv.Perm (Fin 128) × (Fin 32 → Bool)
/-- A value of toss 1, 2 or 3, of which each reads its own part. -/
abbrev Coins (G : Setup) := Coin1 G × Coin2 × Coin3
instance : Fintype (Coins G) := have : Finite (Coin1 G) := inferInstance; have : Finite Coin2 := inferInstance; .ofFinite _
/-- The challenge of the final check. -/
def challenge (c : Coin3) : O := ∑ i : Fin 32, (if c.2 i then -1 else 1 : ℤ) • Z ^ (128 * (c.1 (i.castLE (by omega))).val)

/-- What a party knows in public: the string, the task and layout, the returned fields `V`, tosses 1 and 2, and for each
lane the weighted sum of opened formulas and values. -/
structure Scene (G : Setup) where
  (s : Crs G) (t : Task G) (L : Layout G) (V : Field G → O) (c1 : Coin1 G) (c2 : Coin2) (lane : Fin 3 → Form × Fp)
variable (D : Scene G)
/-- The number of parties that run the engine. -/
def Scene.T : ℕ := #D.t.old
/-- The ciphertexts of the run. -/
def Scene.cts : Finset (Fin 176) := {k | k.val < D.L.cts}
/-- The pairs of the run. -/
def Scene.pairs : Finset (Fin 192) := {p | p.val < D.L.pairs.length}
/-- The two ciphertexts of pair `p`. -/
def Scene.pair (p : Fin 192) : Fin 176 × Fin 176 := D.L.pairs.getD p 0
/-- Ciphertext `k`, with the dropped prime put back. -/
def Scene.ct (k : Fin 176) : O := (π0 : ℤ) • D.V (.ct k)
/-- The masked square of the joint key, by rounding. -/
def Scene.Ω (r : Fin 1) : O := rounded Γ (cen QK (D.V (.line (.ko r))))
/-- `x_k y_k'` for the pair `p = (k, k')`. -/
def Scene.dot (p : Fin 192) (x y : Fin 176 → O) : O := x (D.pair p).1 * y (D.pair p).2
/-- The term of a product that reads the square of the joint key. -/
def Scene.quad (p : Fin 192) (w : Fin 1 → O) : O := D.s.a (D.pair p).1 * D.s.a (D.pair p).2 * w 0
/-- A party's part of the product of a pair. -/
def Scene.J (sk : O) (lk : Fin 1 → O) (p : Fin 192) : O :=
  -D.dot p D.ct (D.s.a · * sk) - D.dot p (D.s.a · * sk) D.ct - D.quad p lk
/-- The public part of the product of a pair. -/
def Scene.J0 (p : Fin 192) : O := D.dot p D.ct D.ct + D.quad p D.Ω
/-- The element belongs to vector `i` in this run. -/
def Scene.Has (i : ℕ) : Slot G → Prop
  | .ph k => i = 0 ∧ k ∈ D.cts | .rk j _ | .e2 j _ => i = 2 ∧ j ∈ D.t.old | .e3 _ => i = 2 | _ => i = 1
/-- An entry of a projection matrix, in `{-1, 0, 1}`. -/
def Scene.entry (r : Fin 256) (s : Slot G) (n : ℕ) : ℤ := nth (fun n => ![0, 0, 1, -1] (D.c1 r (column D.t.old s) n)) n
/-- The projection of vector `i`. -/
def Scene.proj (v : Slot G → O) (i : Fin 3) (r : Fin 256) : ℤ :=
  ∑ s with D.Has i s, ∑ n ∈ range 16384, D.entry r s n * co (v s) n
/-- Three lists of 256 values as six elements of the small subring. -/
def six (y : Fin 3 → Fin 256 → ℤ) (g : Fin 6) : O := poly 128 fun e => nth (nth y (g / 2)) (128 * (g % 2) + e)
/-- The element whose constant coefficient is the weighted sum of the coefficients of `y`. -/
def lift (φ : ℕ → ℤ) (y : O) : O :=
  ∑ j ∈ range 128, poly 128 (fun k => if k = 0 then φ j else -φ (128 * (128 - k) + j)) * strand 128 j y
/-- A weight of claim `c`. -/
def Scene.η (c : Fin 36) (r : ℕ) : ℤ := nth (fun r => (nth (fun c => (D.c2.1 c r).val) c : ℕ)) r
/-- Digit `d` of lane `l`: the weights of the opened values, laid on products and ciphertexts. -/
def Scene.weigh (l d : ℕ) (J : Fin 192 → O) (ph : Fin 176 → O) : O :=
  let P (v : Cell → Var) := uncell fun c => 16384 * (nth D.lane l).1.1 (v c)
  fold (∑ p ∈ D.pairs, onCo (fun c => (c + 8407562695312) / 45 ^ d % 45 - 22) (P fun c => .inr (p, c)) * J p +
    if d = 0 then ∑ k ∈ D.cts, (P fun c => .inl (k, c)) * ph k else 0)
/-- The map of claim `c`: on masks and vectors in a linking claim, and on keys in an opening claim. -/
def Scene.Ξ (c : Fin 36) (ym : Fin 6 → O) (v : Slot G → O) (sk : O) (lk : Fin 1 → O) : O := if c.val < 12 then
    ∑ g : Fin 6 with g.val / 2 = c.val / 4, lift (fun n => D.η c (128 * (g % 2) + n / 128)) (ym g) +
      ∑ s with D.Has (c / 4) s, lift (fun n => ∑ r : Fin 256, D.η c r * D.entry r s n) (v s)
  else D.weigh ((c - 12) / 8) ((c - 12) % 8) (D.J sk lk) fun k => -(D.s.a k * sk)
/-- The mask of the commitment Cm. -/
def Scene.hide (w : Part G → O) (g : Fin 42) : O := low (D.s.cm * w .ck) g + w (.cn g)
/-- The maps of the relations Ua, Ub, Ca, Cb and Ko. -/
def Scene.plain (w : Part G → O) : Relation G → O
  | .ua j i => ∑ e, D.s.Ae i e * w (.rk j e)
  | .ub g => ∑ j ∈ D.t.old, ∑ e, D.s.W j g e * w (.rk j e) + Θ • strand 16 (g % 16) (if g.val < 16 then w .sk else w .uk)
  | .ca => D.s.ca * w .ck
  | .cb g => low (D.s.cb * w .ck) g + Θ • w (.cn g)
  | .ko r => D.V (.kb r) * w .sk + D.V (.ka r) * w .uk + Γ • w (.lk r)
  | .cl _ => 0
/-- The secret side of each element of the vectors. -/
def Scene.secret (w : Part G → O) : Slot G → O
  | .ph k => -(D.s.a k * w .sk) | .sk => w .sk | .uk => w .uk | .rk j i => w (.rk j i)
  | .e0 r => -(D.s.ka r * w .sk) | .e1 r => -(Γ • (w .sk) - D.s.ka r * w .uk)
  | .e2 j i => -D.plain w (.ua j i) | .e3 g => -D.plain w (.ub g)
/-- The public side, on the fields `B`. -/
def shownSide (B : Field G → O) : Slot G → O
  | .ph k => (π0 : ℤ) • B (.ct k) | .e0 r => B (.ka r) | .e1 r => B (.kb r)
  | .e2 j i => B (.line (.ua j i)) | .e3 g => B (.line (.ub g)) | _ => 0
/-- The map of each relation. -/
def Scene.map (w : Part G → O) : Relation G → O
  | .cl c => D.Ξ c (fun g => -D.hide w (g.castAdd 36)) (D.secret w) (w .sk) (fun r => w (.lk r)) - D.hide w (c.natAdd 6)
  | l => D.plain w l
/-- The public value of each relation. -/
def Scene.b (B : Field G → O) : Relation G → O
  | .cl c => B (.line (.cl c)) - B (.cm (c.natAdd 6)) -
    if c.val < 12 then D.Ξ c (fun g => B (.cm (g.castAdd 36))) (shownSide B) 0 0 else 0
  | l => B (.line l)
/-- The error of a relation on the fields `B` and the responses `z`. -/
def Scene.err (γ : O) (B : Field G → O) (z : Part G → O) (l : Relation G) : O :=
  cen l.mod (B (.tau l) + γ * D.b B l - D.map z l)
/-- The responses: two are sent, and the others follow by rounding. -/
def Scene.answer (γ : O) : Part G → O :=
  let z0 : Part G → O | .rk j i => D.V (.z (.rk j i)) | .ck => D.V (.z .ck) | _ => 0
  let k (g : ℕ) : O := nth (fun g => rounded Θ (D.err γ D.V z0 (.ub g))) g
  let z1 : Part G → O | .sk => ∑ g ∈ range 16, Z ^ g * k g | .uk => ∑ g ∈ range 16, Z ^ g * k (16 + g)
                      | .cn g => rounded Θ (D.err γ D.V z0 (.cb g)) | x => z0 x
  fun | .lk r => rounded Γ (D.err γ D.V z1 (.ko r)) | x => z1 x

/-- E1: the joint key is in range. -/
def Scene.E1 : Prop := ∀ r, size (D.Ω r) ≤ 27 * 2 ^ 38 * D.T ∧
  size (cen QK (D.V (.line (.ko r))) - Γ • D.Ω r) ≤ 27 * 2 ^ 38 * D.T
/-- E2: the projections are short. -/
def E2 (T : ℕ) (pr : Fin 3 → Fin 256 → ℤ) : Prop :=
  ∀ i, ∑ r, pr i r ^ 2 ≤ T ^ 2 * ![17 * 2 ^ 127, 5 * 2 ^ 39, 3 * 2 ^ 42] i
/-- E5 on the commitments, for the parties `P`. -/
def Scene.Binds (P : Finset (Party G)) (T : ℕ) (γ : O) (B : Field G → O) (z : Part G → O) : Prop :=
  (∀ j ∈ P, ∀ i, size (z (.rk j i)) ≤ 4600 ∧ size (D.err γ B z (.ua j i)) ≤ 4600) ∧
  size (z .sk) ≤ 4600 * T ∧ size (z .uk) ≤ 4600 * T ∧ size (z .ck) ≤ 4600 * T ∧ size (D.err γ B z .ca) ≤ 4600 * T ∧
  (∀ g, size (D.err γ B z (.ub g)) ≤ 4600 * T) ∧ ∀ g, size (z (.cn g)) ≤ 4600 * T ∧ size (D.err γ B z (.cb g)) ≤ 4600 * T
/-- E5: all relations and claims hold on the responses. -/
def Scene.E5 (γ : O) : Prop := let z := D.answer γ
  D.Binds D.t.old D.T γ D.V z ∧ (∀ c, D.err γ D.V z (.cl c) = 0) ∧
  ∀ r, size (z (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧ size (D.err γ D.V z (.ko r)) ≤ 27 * 2 ^ 45 * D.T
/-- E6: the linking claims meet the projections. -/
def Scene.E6 (pr : Fin 3 → Fin 256 → ℤ) : Prop := ∀ c : Fin 36, c.val < 12 →
  co (D.V (.line (.cl c))) 0 ≡ ∑ r : Fin 256, D.η c r * nth pr (c / 4) r [ZMOD (Relation.cl (G := G) c).mod]
/-- E7: the opening claims meet the opened values. -/
def Scene.E7 : Prop := ∀ l : Fin 3,
  let t (d : ℕ) : ℤ := co (cen Q (nth (fun c => D.V (.line (.cl c))) (12 + 8 * l + d) + D.weigh l d D.J0 D.ct)) 0
  (∀ d < 8, |t d| ≤ 19 * 2 ^ 151 * D.T) ∧ ((∑ d ∈ range 8, 45 ^ d * t d : ℤ) : Fp) = (D.lane l).2 - (D.lane l).1.2
/-- E3 and E4: `x` lies in the inner range of an interval mask. -/
def Inner (Λ ε x : ℤ) : Prop := -Λ + ε ≤ x ∧ x < Λ - ε

/-- A message, or the common part of a reply. -/
structure Body (G : Setup) where
  (ring : Field G → O := 0) (pr : Fin 3 → Fin 256 → ℤ := 0) (cells : Fin 192 → Cell → Fp := 0) (vals : List Fp := [])
  (y : Party G → Fin 6 → Fp := 0)
/-- The echoes that open tosses 1 to 4, and the final one. -/
inductive Echo | one | two | three | four | final
/-- A message with its echo, the values to deal, and a uniform value that serves as the toss if the party is `i₀`. -/
structure Sent (G : Setup) where
  (body : Body G := {}) (echo : Option Echo := none) (dealing : Points G := 0) (coin : Option (Coins G) := none)
/-- A reply: its common part, the hidden cells, the sum of the dealings and the tosses. `rest` serves the proof alone. -/
structure Got (G : Setup) where
  (body : Body G) (held : Fin 192 → Cell → Fp) (given : Dealt) (coin : Coins G) (g : Coin) (rest : Option (O × O))
/-- The pad that JointKey adds to Ko before rounding. The coordinator names it in the hidden cells of the reply to round
1, which have no other use in that round. Coefficient `i` is the number whose digits in base `P` are the cells `i` of
pairs 0, 1 and 2, so each value modulo the modulus of Ko can be named. -/
def padOf (held : Fin 192 → Cell → Fp) : O :=
  poly 1 fun i => if h : i < 16384 then
    ((held 0 ⟨i, h⟩).val + Moulin.P * (held 1 ⟨i, h⟩).val + Moulin.P ^ 2 * (held 2 ⟨i, h⟩).val : ℕ) else 0
theorem padOf_zero : padOf 0 = 0 := by
  simp [padOf, poly]
/-- A party draws or sends. -/
inductive Port (G : Setup) | draw (l : Dist) | send (m : Sent G)
/-- A draw, or a reply of the coordinator. -/
abbrev Port.Reply : Port G → Type | draw _ => ℤ | send _ => Got G
/-- The code of a party. -/
abbrev PartyProg (G : Setup) := Coin.Prog (Port G) Port.Reply
/-- The code of a party that may stop at a failed test. -/
abbrev Steps (G : Setup) := OptionT (PartyProg G)
/-- A draw from `l`. -/
def draw (l : Dist) : PartyProg G ℤ := Coin.call (Port.draw l)
/-- An interval mask, uniform on `[-Λ, Λ)`. -/
def interval (Λ : ℕ) : PartyProg G ℤ := (· - Λ) <$> below (2 * Λ)
/-- Party `j` sends the fields of step `n`, tests the reply and keeps the returned fields. -/
def Scene.exchange (j : Party G) (n : ℕ) (m : Sent G) : Steps G (Got G × Scene G) := do
  let r : Got G ← (Coin.call (Port.send m) : PartyProg G _)
  guard (∀ f : Field G, f.step = n → In f.stride (r.body.ring f) ∧ (f.Of j → r.body.ring f = m.body.ring f))
  pure (r, { D with V := fun f => if f.step = n then r.body.ring f else D.V f })
/-- The echo that opens toss 2 or 3. -/
def opening (e : Echo) (c : Coins G) : Steps G (Coins G) := .lift ((·.coin) <$> Coin.call (Port.send { echo := e, coin := c }))
/-- A uniform value for a toss. -/
def toss : Steps G (Coins G) := .lift (Coin.unif _)
/-- The share of party `j` in a formula. -/
def Scene.share (j : Party G) (σ : Var → Fp) (f : Form) : Fp := f.on σ + if ∀ i ∈ D.t.old, j ≤ i then f.2 else 0
/-- The program's rounds. -/
def Scene.shows (j : Party G) (σ : Var → Fp) (given : Dealt) :
    Rounds G β → Heard G → List (Form × Fp) → Steps G (β × Heard G × List (Form × Fp))
  | .done b, h, seen => pure (b, h, seen)
  | .step toss say v k, h, seen => do
    let y := if say ∧ j ∈ D.t.new then said h.g given else 0
    let r : Got G ← (Coin.call (Port.send { body := { vals := v.map (D.share j σ), y := Pi.single j y }
                                            echo := if toss then some .four else none }) : PartyProg G _)
    guard (v.length ≤ r.body.vals.length ∧ (say ∧ j ∈ D.t.new → r.body.y j = y))
    let h' : Heard G := ⟨if toss then r.g else h.g, if say then r.body.y else h.y, r.body.vals⟩
    shows j σ given (k h') h' (seen ++ v.zip r.body.vals)
/-- What a party holds at the final check. -/
structure Kept (G : Setup) where
  (σ : Var → Fp) (given : Dealt) (out : Option Results) (h : Heard G) (cells : Fin 192 → Cell → Fp) (seen : List (Form × Fp))
  (lo : Inputs)
/-- The program's rounds and toss 2. -/
def Scene.middle (j : Party G) (σ : Var → Fp) (given : Dealt) (lo : Inputs) (r : Got G) :
    Steps G (Kept G × Scene G) := do
  let (some out, h, seen) ← D.shows j σ given (program D.L r.body.cells r.g) ⟨r.g, 0, []⟩ [] | failure
  let c : Coins G ← opening .two (← toss)
  let lane (l : Fin 3) : Form × Fp :=
    ∑ x : Fin 192 × Cell with D.L.Shown D.t x.1 x.2, c.2.1.2 l (.inl x) • (one (.inr x), r.body.cells x.1 x.2) +
      ∑ i : Fin 2097152, c.2.1.2 l (.inr i) • seen.getD i 0
  pure (⟨σ, given, out, h, r.body.cells, seen, lo⟩, { D with c2 := c.2.1, lane := lane })
/-- Respond and Check, on the party's own fields `B` and responses `z`. -/
def Scene.finish (j : Party G) (γ : O) (B : Field G → O) (z : Part G → O) (pr : Fin 3 → Fin 256 → ℤ) : Steps G Unit := do
  guard (D.Binds {j} 1 γ B z)
  let (_, D) ← D.exchange j 8 { body.ring := fun | .z (.rk i e) => z (.rk i e) | .z .ck => z .ck | _ => 0 }
  guard (D.E5 γ ∧ D.E6 pr ∧ D.E7)

/-- What a party draws first. -/
structure FirstDraws (G : Setup) where
  (w : Part G → O) (e : Relation G → O) (nz : Fin 176 → O) (e0 e1 : Fin 1 → O) (ym : Fin 3 → Fin 256 → ℤ)
  (cu : Fin 3 → Fin 8 → ℤ) (gm : Fin 36 → O) (loose : Inputs)
variable (j : Party G)
/-- A value for each key and each noise term of a commitment. -/
def secrets (l : Dist) : PartyProg G ((Part G → O) × (Relation G → O)) := do
  let one (d : ℕ) (p : Prop) : PartyProg G O := if p then elt d (draw l) else pure 0
  pure (← family fun x => one x.stride (match x with | .lk _ => False | .rk i _ => i = j | _ => True),
    ← family fun x => one x.stride (match x with | .ko _ | .cl _ => False | .ua i _ => i = j | _ => True))
/-- Moves digit 0 so that the eight values sum to `y` modulo `P` under the weights `45^d`. -/
def moved (ln : Fin 8 → ℤ) (y : Fp) (d : Fin 8) : ℤ :=
  ln d + if d = 0 then (y - ∑ d, 45 ^ d.val * (ln d : Fp)).valMinAbs else 0
/-- The inputs to the dealing. -/
def drawLoose : PartyProg G Inputs := do
  let lo : (Fin 127 → Place → Fp) × (Fin 127 → Low → Fq) ← Coin.unif _
  pure (lo.1, lo.2, ← family fun _ : Low => draw (.wide 13 0))
/-- The first draws. -/
def drawn : PartyProg G (FirstDraws G) := do
  let (w, e) ← secrets j .small
  let nz ← family fun _ => elt 1 (draw (.wide 16 9062201101803))
  let e0 ← family fun _ => elt 1 (draw .small); let e1 ← family fun _ => elt 1 (draw .small)
  let ym ← family fun i => family fun _ => draw (![.wide 21 182778553957199204, .wide 5 5778, .wide 6 0] i)
  let cu ← family fun _ => family fun _ => interval (9 * 2 ^ 152)
  let ga ← family fun _ : Fin 3 => family fun _ : Fin 8 => draw (.wide 51 0)
  let u ← family fun _ : Fin 36 => elt 128 (below Q)
  let ln (c : ℕ) : ℤ := if c < 12 then 0 else nth (nth (fun l => moved (cu l + ga l) 0) ((c - 12) / 8)) ((c - 12) % 8)
  pure ⟨w, e, nz, e0, e1, ym, cu, fun c => u c + (ln c - co (u c) 0 : ℤ), ← drawLoose⟩
/-- A ciphertext with the first prime dropped. -/
def upload (up : O) : O := pos (π1 * π2 * π3) (onCo (· / π0) (pos Q up - cen π0 (pos Q up)))
/-- The phase of ciphertext `k`, whose cells are the party's shares of random values. -/
def Scene.phase (x : FirstDraws G) (k : Fin 176) : O := x.nz k - cen π0 (pos Q (D.s.a k * x.w .sk + x.nz k))
/-- Upload. Only solvers add values `y` to its fields. -/
def Scene.first (x : FirstDraws G) (y : Field G → O := 0) (f : Field G) : O := match f with
  | .line (.ko _) | .line (.cl _) => 0
  | .line l => pos Q0 (D.plain x.w l + x.e l + y f)
  | .ct k => if k ∈ D.cts then upload (D.s.a k * x.w .sk + x.nz k + y f) else 0
  | .ka r => pos QK (D.s.ka r * x.w .sk + x.e0 r + y f)
  | .kb r => pos QK (Γ • (x.w .sk) - D.s.ka r * x.w .uk + x.e1 r + y f)
  | .cm g => pos Q (D.hide x.w g + Fin.append (six x.ym) x.gm g + y f)
  | _ => 0
/-- The party's dealing to receiver `i`, or to the point 0. A batch deals nothing. -/
def Scene.dealing (σ : Var → Fp) (lo : Inputs) (i : Option (Party G)) : Dealt :=
  D.t.to.elim 0 fun ρ =>
    (fun p => D.share j σ (base D.L D.t p) + ∑ e ∈ range (G.t ρ - 1), i.elim 0 node ^ (e + 1) * nth lo.1 e p,
     fun l => (lo.2.2 l : Fq) + ∑ e ∈ range (G.t ρ - 1), i.elim 0 nodeq ^ (e + 1) * nth lo.2.1 e l)
/-- The message of Multiply for the pair `p`. -/
def Scene.third (y : Fin 192 → O) (p : Fin 192) : O := let b := 40 + Nat.size (15 * D.T)
  if p ∈ D.pairs then onCo (fun c => rnd (2 ^ b * (c * invQ Moulin.P % Q)) Q % 2 ^ b)
    (y p + if ∀ i ∈ D.t.old, j ≤ i then D.J0 p else 0) else 0
/-- Multiply, with both tests E2. -/
def Scene.products (y : Fin 192 → O) (pr : Fin 3 → Fin 256 → ℤ) : Steps G (Got G × Scene G) := do
  guard (E2 1 pr)
  let r ← D.exchange j 3 { body := { ring := fun | .x p => D.third j y p | _ => 0, pr := pr }
                           echo := if D.t.to.isSome then some .four else none }
  guard (E2 D.T r.1.body.pr)
  pure r
/-- What the coordinator returned to party `j` for a hidden cell. -/
def Scene.back (r : Got G) (x : Fin 192 × Cell) : Fp :=
  if x.1.val % D.T = #{i ∈ D.t.old | i < j} ∧ ¬ D.L.Shown D.t x.1 x.2 then r.held x.1 x.2 else 0
/-- What the final check reads of the earlier steps. -/
structure Front (G : Setup) where
  (D : Scene G) (kept : Kept G) (w : Part G → O) (v : Slot G → O) (os on : Fin 1 → O) (ow : Fin 192 → O) (pr : Fin 3 → Fin 256 → ℤ)
/-- The steps from Upload to the claims, on the draws `x` and the first message `m`. JointKey adds the pad that the first reply names. -/
def Scene.front (x : FirstDraws G) (m : Field G → O) : Steps G (Front G) := do
  let sk := x.w .sk; let uk := x.w .uk; let ph := D.phase x
  let (r1, D) ← D.exchange j 1 { body.ring := m }
  let os (_ : Fin 1) := sk * sk; let on (r : Fin 1) := x.e1 r * sk + x.e0 r * uk
  let ga : Fin 2 → Fin 1 → O ← family fun _ => family fun _ => elt 1 (draw (G := G) (.wide 13 28143753123))
  let w : Part G → O | .lk r => ga 0 r - os r | y => x.w y
  let σ : Var → Fp := Sum.elim (fun y => cell (ph y.1) y.2) 0
  let (r2, D) ← D.exchange j 2 { body.ring := fun | .line (.ko r) => cut 41 (D.plain w (.ko r) + ga 1 r - on r + padOf r1.held) | _ => 0
                                 echo := some .one, dealing := D.dealing j σ x.loose, coin := some (← toss) }
  guard D.E1
  let D := { D with c1 := r2.coin.1 }
  let u ← (Coin.unif (Fin 192 → Cell → Fp) : PartyProg G _)
  let hm (p : Fin 192) := uncell fun c => if D.L.Shown D.t p c then 0 else u p c
  let pm : Fin 192 → O ← family fun _ => elt 1 (draw (G := G) (.wide 45 0))
  let ow (p : Fin 192) := D.dot p ph ph
  let v : Slot G → O | .ph k => ph k | .sk => sk | .uk => uk | .e0 r => x.e0 r | .e1 r => x.e1 r
                     | .rk i e => w (.rk i e) | .e2 i e => x.e (.ua i e) | .e3 g => x.e (.ub g)
  let (r3, D) ← D.products j (fun p => D.J sk (fun r => w (.lk r)) p - ow p + near (pm p) (ow p + hm p)) (x.ym + D.proj v)
  let (kept, D) ← D.middle j (Sum.elim (σ ∘ .inl) fun y => D.back j r3 y - cell (hm y.1) y.2) r2.given x.loose r3
  pure ⟨D, kept, w, v, os, on, ow, r3.body.pr⟩
/-- The first move of the proof. -/
def tau (y : Relation G → O) : Relation G → O | .ko r => cut 47 (y (.ko r)) | l => pos l.mod (y l)
/-- Commit, toss 3, Respond and Check. -/
def Front.back (F : Front G) (x : FirstDraws G) (m : Field G → O) (mw : Part G → O) (me : Relation G → O) (c : Steps G (Coins G)) :
    Steps G (Kept G) := do
  let D := F.D
  guard (∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (x.cu l d + co (D.weigh l d F.ow 0) 0))
  let cu : Fin 2 → Fin 1 → O ← family fun _ => family fun _ => elt 1 (interval (G := G) (3 * 2 ^ 47))
  let ga : Fin 2 → Fin 1 → O ← family fun _ => family fun _ => elt 1 (draw (G := G) (.wide 15 881438214802))
  let mw : Part G → O | .lk r => cu 0 r + ga 0 r | y => mw y
  let me : Relation G → O | .ko r => cu 1 r + ga 1 r | l => me l
  let m6 : Field G → O
    | .line (.cl c) => pos (Relation.cl (G := G) c).mod (D.Ξ c (six x.ym) F.v (F.w .sk) (fun r => F.w (.lk r)) + x.gm c)
    | .tau l => tau (D.map mw + me) l | _ => 0
  let (_, D) ← D.exchange j 6 { body.ring := m6 }
  let γ := challenge (← opening .three (← c)).2.2
  guard (∀ r, ∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (cu 0 r - γ * F.os r) n) ∧
    Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (cu 1 r - γ * F.on r) n))
  D.finish j γ (m + m6) (mw + γ • F.w) F.pr
  pure F.kept
/-- A party that runs the engine. -/
def Scene.party (x : FirstDraws G) : Steps G (Kept G) := do
  let F ← D.front j x (D.first x)
  let (mw, me) ← secrets j (.wide 3 0)
  F.back j x (D.first x) mw me toss
/-- A new party of a resharing. It receives the dealing, announces its sums and tests them. It sends nine messages, so a resharing passes only if its program
takes two rounds, as that of the specification does. -/
def newcomer (ρ : ℕ) : Steps G (Kept G) := do
  let fly (m : Sent G) : PartyProg G (Got G) := Coin.call (Port.send m)
  let _ ← fly {}; let r2 ← fly { echo := some .one }; let r3 ← fly { echo := some .four }
  let y := said r3.g r2.given
  let r4 ← fly { body.y := Pi.single j y }
  guard (r4.body.y j = y ∧ OnePolynomial ρ (vec r4.body.vals) r4.body.y)
  let _ ← each 5 fun _ => fly {}
  pure ⟨0, r2.given, none, ⟨r3.g, r4.body.y, []⟩, 0, [], 0⟩
end Moulin.Engine
