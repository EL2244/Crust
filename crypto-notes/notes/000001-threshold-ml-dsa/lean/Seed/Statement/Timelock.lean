import Seed.Statement.Keys
/-! # A sealed message stays secret until its view opens

A sender seals a message of 32 bytes to the stock ML-KEM-1024 key of a keyed view: Encaps gives (κ, c), and it sends c,
a 32-byte tag H(tag; κ, label, c, M) and M xor H(mask; κ, tag). A reader rebuilds the decapsulation key from the
secret s, with the seed of implicit rejection z = H(reject; pack s), runs stock Decaps and tests the tag.

This file states one key's game. The committee's draws are ideal (Seed.Statement.Keys): the adversary sees each
square, ω and t, and may ask for verdicts on any pair of label and bytes but the challenge's. That the offset, which
publishes s under the view's tail, shows nothing before the view opens is the game of Seed.Statement.Game.
ML-KEM's parts are parameters, and the bound names the advantages of reductions that are written out below, each of
which runs the adversary once. H(tag; ·), H(mask; ·) and H(reject; ·) are random oracles. The reductions draw these
tables whole for brevity, and Seed.Statement.Lazy shows them the same as reductions that draw lazily. FIPS 203
(Table 1) gives 2^-174.8 for the failure rate of ML-KEM-1024, which fails and failsStock stand for. It is not proved
here, and up to 2^80 hash calls and verdicts the two failure terms together are the largest of the bound's numbers.
Agree assumes that no second short pair fits the key, which Seed.Statement.Keys's OneKey bounds for a uniform matrix, so
for stock keys with matrix expansion taken as a random oracle. -/
noncomputable section
namespace Seed.Timelock
open Classical Common Seed.Keys

/-- Strings of 32 bytes, for keys, messages and tags; their sum is xor. -/
abbrev Word := Fin 256 → ZMod 2
abbrev Tag := Fin 256 → ZMod 2
/-- The encapsulation key: rho and the vector t = A s + e. -/
abbrev Ek := Rho × Keys.Vec
/-- FIPS 203's K-PKE.Encrypt and Decrypt, its hashes G, H and J, and the two steps of K-PKE.KeyGen: G on the seed d,
and PRF on σ, which gives the bits of SamplePolyCBD. Ex expands rho. C is the type of ciphertexts. -/
structure Kem (C : Type) where
  (Ex : Rho → Keys.Mat) (enc : Ek → Word → Word → C) (dec : Keys.Vec → C → Word) (G : Word → Word → Word × Word)
  (H : Ek → Word) (J : Word → C → Word) (gen : Word → Rho × Word) (prf : Word → Fin 8192 → Bool)
variable {C Lb : Type} (k : Kem C)
/-- The key (ek, s) from rho and (s, e). -/
def Kem.keyOf (r : Rho) (y : Fin 2 → Keys.Vec) : Ek × Keys.Vec := ((r, app (k.Ex r) (y 0) + y 1), y 0)
/-- Encaps on the message m gives (κ, c) (FIPS 203, Algorithm 17). -/
def Kem.encaps (ek : Ek) (m : Word) : Word × C := ((k.G m (k.H ek)).1, k.enc ek m (k.G m (k.H ek)).2)
/-- Decaps with z as the seed of implicit rejection (Algorithm 18). -/
def Kem.decaps (x : Ek × Keys.Vec) (z : Word) (c : C) : Word :=
  if (k.encaps x.1 (k.dec x.2 c)).2 = c then (k.encaps x.1 (k.dec x.2 c)).1 else k.J z c

/-- The random oracles H(tag; ·), H(mask; ·) and H(reject; ·). -/
abbrev Tables (Lb C : Type) := (Word × Lb × C × Word → Tag) × (Word × Tag → Word) × ((Fin 205 → Zp) → Word)
abbrev Sent (C : Type) := C × Tag × Word
/-- Locks M under the label l, on what Encaps gave. -/
def sealMsg (T : Tables Lb C) (x : Word × C) (l : Lb) (M : Word) : Sent C :=
  (x.2, T.1 (x.1, l, x.2, M), M + T.2.1 (x.1, T.1 (x.1, l, x.2, M)))
/-- Opens a sealed message under κ, or refuses it. -/
def openMsg (T : Tables Lb C) (κ : Word) (l : Lb) (b : Sent C) : Option Word :=
  if T.1 (κ, l, b.1, b.2.2 - T.2.1 (κ, b.2.1)) = b.2.1 then some (b.2.2 - T.2.1 (κ, b.2.1)) else none
/-- A reader's verdict with the secret s: stock Decaps with z = H(reject; pack s), then the tag. -/
def verdict (T : Tables Lb C) (x : Ek × Keys.Vec) (l : Lb) (b : Sent C) : Option Word :=
  openMsg T (k.decaps x (T.2.2 (pack x.2)) b.1) l b

inductive Call (Lb C : Type)
  | start | challenge (l : Lb) (M₀ M₁ : Word) | verdict (l : Lb) (b : Sent C)
  | tag (x : Word × Lb × C × Word) | mask (x : Word × Tag) | reject (u : Fin 205 → Zp)
abbrev Call.Reply : Call Lb C → Type
  | .start => (Fin 8224 → Zp) × Option ((Fin 44 → Zp) × Keys.Vec)
  | .challenge .. => Option (Sent C) | .verdict .. => Option Word | .tag _ => Tag | .mask _ => Word | .reject _ => Word
/-- The challenge that was asked, if any. -/
abbrev Held (Lb : Type) := Option (Lb × Word × Word)
/-- The answer to a call, given the committee's values a and ω, the vector t, the sender's (κ, c), the bit β, the
tables and the held challenge. The first call shows the squares, and ω and t if the view has a
key. A verdict on the challenge's own pair is refused. -/
def answer (a : Fin 8224 → Zp) (ω : Fin 44 → Zp) (t : Keys.Vec) (x : Word × C) (β : Bool) (T : Tables Lb C)
    (h : Held Lb) : (u : Call Lb C) → u.Reply
  | .start => (fun i => a i * a i, (secret a).map fun _ => (ω, t))
  | .challenge l M₀ M₁ => if (secret a).isSome ∧ h = none then some (sealMsg T x l (if β then M₁ else M₀)) else none
  | .verdict l b => ((secret a).map fun y => (k.keyOf (rho ω) y)).bind fun y =>
      if ∀ c ∈ h, (l, b) ≠ (c.1, sealMsg T x c.1 (if β then c.2.2 else c.2.1)) then verdict k T y l b else none
  | .tag y => T.1 y
  | .mask y => T.2.1 y
  | .reject u => T.2.2 u
def Call.step : Call Lb C → Held Lb → Held Lb
  | .challenge l M₀ M₁, none => some (l, M₀, M₁)
  | _, h => h

abbrev Adversary (Lb C : Type) := Prog (Call Lb C) Call.Reply Bool
variable [Fintype C] [Fintype Lb]
/-- The draws of the game: the committee's values a and ω, the sender's message, the bit and the tables. -/
abbrev Draws (Lb C : Type) := (Fin 8224 → Zp) × (Fin 44 → Zp) × Word × Bool × Tables Lb C
instance : Fintype (Draws Lb C) := .ofFinite _
/-- The key that the committee's values give, or none. -/
def keyOf (d : Draws Lb C) : Option (Ek × Keys.Vec) := (secret d.1).map (k.keyOf (rho d.2.1))
/-- The chance that the adversary guesses β. -/
def win (𝒜 : Adversary Lb C) : ℝ :=
  chance (fun (d : Draws Lb C) (u : Call Lb C) h =>
      (answer k d.1 d.2.1 (((keyOf k d).map (·.1.2)).getD 0)
        (k.encaps (((keyOf k d).map (·.1)).getD 0) d.2.2.1) d.2.2.2.1 d.2.2.2.2 h u, u.step h))
    none 𝒜 fun b d _ => b = d.2.2.2.1

/-! ## The reductions, each of which runs the adversary once -/
/-- Fresh values that a reduction draws. -/
abbrev Fresh (Lb C : Type) := (Fin 8224 → Zp) × Pick × Word × Bool × Tables Lb C
instance : Fintype (Fresh Lb C) := .ofFinite _
/-- Runs 𝒜 on the values a and ω, the key ek, the sender's (κ, c), the bit β and the tables. A verdict on c* reads κ*,
and others go to read. It returns whether 𝒜 guessed β, and the inputs of its calls H(reject; ·). -/
def run (a : Fin 8224 → Zp) (ω : Fin 44 → Zp) (ek : Ek) (read : C → Prog C (fun _ => Word) Word) (x : Word × C)
    (β : Bool) (T : Tables Lb C) (𝒜 : Adversary Lb C) : Prog C (fun _ => Word) (Bool × List (Fin 205 → Zp)) := do
  let r ← 𝒜.serve (fun u (st : Held Lb × List (Fin 205 → Zp)) => match u with
    | .verdict l b => (fun κ => (((secret a).map fun _ =>
        if ∀ c ∈ st.1, (l, b) ≠ (c.1, sealMsg T x c.1 (if β then c.2.2 else c.2.1)) then openMsg T κ l b else none).join,
        st)) <$> (if b.1 = x.2 then pure x.1 else read b.1)
    | .reject v => pure (T.2.2 v, st.1, v :: st.2)
    | u => pure (answer k a ω ek.2 x β T st.1 u, u.step st.1, st.2)) (none, [])
  pure (r.1 == β, r.2.2)
/-- For the hops on G and PRF: the game on the key from rho and bits b. It says whether 𝒜 won. -/
def onKey (𝒜 : Adversary Lb C) (r : Rho) (b : Fin 8192 → Bool) : Prog Empty (fun _ => Unit) Bool :=
  (do let y ← sample (unif (Fresh Lb C))
      let key := k.keyOf r (cbd b)
      Prod.fst <$> run k y.1 (fit r y.2.1) key.1 (fun c => pure (k.decaps key (y.2.2.2.2.2.2 (pack key.2)) c))
        (k.encaps key.1 y.2.2.1) y.2.2.2.1 y.2.2.2.2 𝒜).via fun c => pure (k.decaps (k.keyOf r (cbd b)) 0 c)
def advPrf (𝒜 : Adversary Lb C) : ℝ := |odds nofun (fun d : Rho × Word => onKey k 𝒜 d.1 (k.prf d.2))
  (fun b _ => b) - odds nofun (fun d : Rho × (Fin 8192 → Bool) => onKey k 𝒜 d.1 d.2) fun b _ => b|
def advG (𝒜 : Adversary Lb C) : ℝ :=
  |odds nofun (fun d : Word => onKey k 𝒜 (k.gen d).1 (k.prf (k.gen d).2)) (fun b _ => b) -
    odds nofun (fun d : Rho × Word => onKey k 𝒜 d.1 (k.prf d.2)) fun b _ => b|
/-- The two reductions to IND-CCA security of stock ML-KEM. Given ek and (κ, c*), each plants ek (fresh values give the
squares, and ω fits rho), runs 𝒜 with Decaps on each c but c*, and answers H(reject; ·) from its own table. toCca says
whether 𝒜 guessed β. toFind says whether Decaps of c* under the secret that some called input unpacks to gives κ. -/
def toCca (𝒜 : Adversary Lb C) (ek : Ek) (x : Word × C) : Prog C (fun _ => Word) Bool := do
  let y ← sample (unif (Fresh Lb C))
  (·.1) <$> run k y.1 (fit ek.1 y.2.1) ek call x y.2.2.2.1 y.2.2.2.2 𝒜
def toFind (𝒜 : Adversary Lb C) (ek : Ek) (x : Word × C) : Prog C (fun _ => Word) Bool := do
  let y ← sample (unif (Fresh Lb C))
  let o ← run k y.1 (fit ek.1 y.2.1) ek call x y.2.2.2.1 y.2.2.2.2 𝒜
  pure (decide (∃ v ∈ o.2, k.decaps (ek, unpack v) 0 x.2 = x.1))
/-- Stock ML-KEM-1024's IND-CCA game for B, on the seeds d and z of key generation, the message m and a uniform u,
which stands for κ* unless real. The oracle refuses c* (it answers zeros). -/
def cca (B : Ek → Word × C → Prog C (fun _ => Word) Bool) (real : Bool) : ℝ :=
  odds (fun (d : Word × Word × Word × Word) c =>
      let ek := (k.keyOf (k.gen d.1).1 (cbd (k.prf (k.gen d.1).2))).1
      if c = (k.encaps ek d.2.2.1).2 then 0 else k.decaps (k.keyOf (k.gen d.1).1 (cbd (k.prf (k.gen d.1).2))) d.2.1 c)
    (fun d => let ek := (k.keyOf (k.gen d.1).1 (cbd (k.prf (k.gen d.1).2))).1; let x := k.encaps ek d.2.2.1
      B ek (if real then x.1 else d.2.2.2, x.2)) fun b _ => b
/-- φ, the chance that an honest sealed message does not decrypt, under a key of FIPS 203's distribution on ideal draws,
and failsStock the same under keys from stock key generation (FIPS 203's own rate). -/
def fails : ℝ := share fun d : Rho × (Fin 8192 → Bool) × Word =>
  k.dec (k.keyOf d.1 (cbd d.2.1)).2 (k.encaps (k.keyOf d.1 (cbd d.2.1)).1 d.2.2).2 ≠ d.2.2
def failsStock : ℝ := share fun d : Word × Word =>
  k.dec (k.keyOf (k.gen d.1).1 (cbd (k.prf (k.gen d.1).2))).2
    (k.encaps (k.keyOf (k.gen d.1).1 (cbd (k.prf (k.gen d.1).2))).1 d.2).2 ≠ d.2

/-- Secrecy of a sealed message. N bounds the verdicts, and h the calls of H(tag; ·), H(mask; ·) and H(reject; ·) with
the verdicts. -/
def Hidden : Prop := ∀ (𝒜 : Adversary Lb C) (h N : ℕ),
  𝒜.Calls (· matches .tag _ | .mask _ | .reject _ | .verdict ..) h → 𝒜.Calls (· matches .verdict ..) N →
    |win k 𝒜 - 1 / 2| ≤ 1 / 2 ^ 261 + |cca k (toCca k 𝒜) true - cca k (toCca k 𝒜) false| +
      |cca k (toFind k 𝒜) true - cca k (toFind k 𝒜) false| + advG k 𝒜 + advPrf k 𝒜 + fails k + failsStock k +
      2 * (N + h) / 2 ^ 256
/-- Readers agree: a candidate u that is canonical and passes the reader's range test gives the verdicts of s, unless
a second pair in range fits the key. -/
def Agree : Prop := ∀ (T : Tables Lb C) (r : Rho) (y : Fin 2 → Keys.Vec) (u : Fin 205 → Zp) (l : Lb) (b : Sent C),
  (∀ g, (u g).val ≤ if g = 204 then 624 else 3124) → (∀ t, InRange 2 (y t)) →
  InRange 2 ((k.keyOf r y).1.2 - app (k.Ex r) (unpack u)) →
  (∀ y' ≠ y, (∀ t, InRange 2 (y' t)) → app (k.Ex r) (y' 0) + y' 1 ≠ app (k.Ex r) (y 0) + y 1) →
    verdict k T ((k.keyOf r y).1, unpack u) l b = verdict k T (k.keyOf r y) l b
/-- An honest sealed message opens to its message, unless it fails to decrypt. -/
def Opens : Prop := ∀ (T : Tables Lb C) (l : Lb) (M : Word),
  share (fun d : Rho × (Fin 8192 → Bool) × Word => verdict k T (k.keyOf d.1 (cbd d.2.1)) l
    (sealMsg T (k.encaps (k.keyOf d.1 (cbd d.2.1)).1 d.2.2) l M) ≠ some M) ≤ fails k
variable (Lb C) in
def Claim : Prop := ∀ k : Kem C, Hidden (Lb := Lb) k ∧ Agree (Lb := Lb) k ∧ Opens (Lb := Lb) k
end Seed.Timelock
