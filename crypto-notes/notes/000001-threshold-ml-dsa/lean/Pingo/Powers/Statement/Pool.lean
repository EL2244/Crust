import Pingo.Seeds.Statement.Sharing

/-! # The engine for the powers: one pool at one holder

What a holder computes in a run of the engine of section 5: its points of the drawn values, the term that it adds to each sum,
its pads, the wire `D` and its messages of Verdict. Each is a function of the streams and of the holder's *view*, the name of
the pool with the replies that it has got. The games are in `Statement.Game`.

**Model.**
* The streams are one table with a position for each value, named by a label of Table P and a group. A position holds a word,
  and its value is the word read by `red`. `Printed` fixes these as 255 bits reduced modulo `P = 2²⁵⁵ - 19`.
* A message has one value for each name of a series and one for the sum. A round uses some of these places, and the others are
  zero (`keep`). A reply to a round is a string of any type, and `read` says how a holder reads it. The reply to Verdict is a
  residue.
* The input of the hash that gives the name of a pool has any type, and `parse` says which inputs name a pool of this form under
  this key, with the holders, the series and the list of bytes.
* Each answer of the chain holds words for the weights, and only those of round 30 are read.
* The *secrets* are `λ`, the blind of the pool in proofs/pingo-helpers-ahead.md, and the coins `z`. The word *blind* is kept for the blinds `b_w` of Verdict. -/
noncomputable section
namespace Pingo.Powers
open Finset Function Classical

/-- What the engine reads of the layout of a pool: the holders by place, and the names of the series. -/
structure Layout (Party Ser : Type) (T : ℕ) where
  S : Fin T ↪ Party
  series : Finset Ser

/-- The types, sizes and public maps of the engine under one key. -/
structure Setting where
  /-- The holders of the key. -/
  Party : Type
  /-- Names of series. -/
  Ser : Type
  /-- The bytes of step 1. -/
  Nonce : Type
  /-- Names of pools and digests. -/
  Dg : Type
  /-- Inputs of the hash that gives names. -/
  Name : Type
  /-- Strings that a coordinator may return. -/
  Str : Type
  F : Type
  /-- What a stream holds for one value. -/
  Word : Type
  [party : Fintype Party] [ser : Fintype Ser] [nonce : Fintype Nonce] [dg : Fintype Dg] [word : Fintype Word]
  [nonce' : Nonempty Nonce] [dg' : Nonempty Dg] [word' : Nonempty Word] [field : Field F] [fin : Fintype F]
  (T f : ℕ)
  /-- The value of a word. -/
  red : Word → F
  place : Places T F
  corrupt : Finset Party
  /-- The layout and the list of bytes that an input holds, if it names a pool of this form under this key. -/
  parse : Name → Option (Layout Party Ser T × (Fin T → Nonce))
  /-- The reply to a round that a string holds, if it has one residue for each place. -/
  read : Layout Party Ser T → ℕ → Str → Option (Option Ser → F)

attribute [instance] Setting.party Setting.ser Setting.nonce Setting.dg Setting.word Setting.nonce' Setting.dg' Setting.word'
  Setting.field Setting.fin

namespace Setting
variable (G : Setting)

/-- An honest majority among the holders of a pool, and at most `f` corrupt parties. -/
structure Ok : Prop where
  one : 1 ≤ G.f
  majority : 2 * G.f + 1 ≤ G.T
  few : #G.corrupt ≤ G.f

/-- The numbers of proofs/pingo-helpers-ahead.md: residues modulo `P`, read from 255 bits, at most 32 holders and `2¹⁶` series, 32 bytes in step 1
and digests of 64 bytes. -/
structure Printed : Prop where
  values : ∃ (e : G.F ≃+* ZMod prime) (b : G.Word ≃ Seeds.Bits), ∀ w, e (G.red w) = Seeds.reduced (b w)
  holders : G.T ≤ 32
  series : Fintype.card G.Ser ≤ 2 ^ 16
  nonce : Fintype.card G.Nonce = 2 ^ 256
  digest : Fintype.card G.Dg = 2 ^ 512

abbrev Lay := Layout G.Party G.Ser G.T
abbrev Group := Finset G.Party
/-- The place of a series in rounds 1 to 30, or the place of the sum in round 31. As an index of secrets, `none` stands for
`λ` and a series for its coin `z`. -/
abbrev Place := Option G.Ser
abbrev Msg := G.Place → G.F
/-- The words for the weights `ϑ_u` in an answer of the chain, by series and by `u - 2`. -/
abbrev Coins := G.Ser → Fin 29 → G.Word

/-! ## Streams -/

/-- The positions of the streams of one group: the secrets `λ` and `z` under a name, and the first four rows of Table P. -/
inductive Label
  | secret (pid : G.Dg) (p : G.Place)
  | mask (pid : G.Dg) (r : Fin 32) (p : G.Place)
  | blind (g : G.Dg) (v : Fin G.T)
  | pad (r : Fin 32) (g : G.Dg) (p : G.Place)
  | verdict (g : G.Dg) (v : Fin G.T)

instance : Fintype G.Label := Fintype.ofEquiv _ (proxy_equiv% G.Label)

/-- The values of all streams of all groups. -/
abbrev Table := G.Label → G.Group → G.F

/-- Streams of independent uniform words. -/
def streams : PMF G.Table := (Common.unif (G.Label → G.Group → G.Word)).map fun w ℓ A => G.red (w ℓ A)

/-- A group is *hidden* if it has no corrupt member, so that its seed is secret. -/
def Secret (A : G.Group) : Prop := Disjoint A G.corrupt

variable {G}

/-- The streams that honest holders read: `hid` at hidden groups, and `known` at groups with a corrupt member. -/
def mix {ι : Type} (hid known : ι → G.Group → G.F) : ι → G.Group → G.F := fun ℓ A => if G.Secret A then hid ℓ A else known ℓ A

/-- The group `S ∖ U` that holds the seed of a set `U` of places. -/
def group (L : G.Lay) (U : Sets G.T G.f) : G.Group := (univ \ U.1).map L.S

/-- The group of two holders. -/
def pair (L : G.Lay) (j l : Fin G.T) : G.Group := {L.S j, L.S l}

/-- The holder at a place is honest. -/
def Honest (L : G.Lay) (j : Fin G.T) : Prop := L.S j ∉ G.corrupt

/-- `U*`: the corrupt places, filled up to `f` with the first honest ones. -/
def star (L : G.Lay) : Finset (Fin G.T) :=
  {j | ¬ Honest L j ∨ #{l | Honest L l ∧ l < j} + #{l | ¬ Honest L l} < G.f}

/-- A round as part of a label. -/
def round (r : ℕ) : Fin 32 := Fin.ofNat 32 r

/-! ## Wires -/

variable (G) in
/-- An element for each drawn value of a pool: the points of one holder, or the values. -/
structure Inputs where
  secret : G.Place → G.F
  mask : ℕ → G.Place → G.F

/-- The drawn values under the name `pid`, each read by `how` from its pieces over all sets. -/
def inputs (how : (Sets G.T G.f → G.F) → G.F) (L : G.Lay) (t : G.Table) (pid : G.Dg) : G.Inputs where
  secret p := how fun U => t (.secret pid p) (group L U)
  mask r p := how fun U => t (.mask pid (round r) p) (group L U)

/-- The points of the holder at place `j`. -/
def points (L : G.Lay) (j : Fin G.T) (t : G.Table) (pid : G.Dg) : G.Inputs := inputs (G.place.point · j) L t pid

/-- The values. -/
def values (L : G.Lay) (t : G.Table) (pid : G.Dg) : G.Inputs := inputs value L t pid

variable (G) in
/-- The replies so far, each with the words of its round. -/
abbrev Seen := List (G.Msg × G.Coins)

/-- The reply to round `r`, counted from 1. -/
def reply (v : G.Seen) (r : ℕ) : G.Msg := (v[r - 1]?.map Prod.fst).getD 0

/-- The weight `ϑ_{k+2}` of a series, from the call of round 30. -/
def weight (v : G.Seen) (a : G.Ser) (k : Fin 29) : G.F := (v[29]?.map fun s => G.red (s.2 a k)).getD 0

/-- The wire `μ_u` of a series: `λ`, and then the reply plus the mask. -/
def mu (v : G.Seen) (I : G.Inputs) (a : G.Ser) : ℕ → G.F
  | 0 => I.secret none
  | u + 1 => reply v (u + 1) (some a) + I.mask (u + 1) (some a)

/-- The form of a place in round `r`: `μ_{r-1} z` for a series, and `Φ = Σ ϑ_u (μ₁ μ_{u-1} - λ μ_u)` for the sum. -/
def form (L : G.Lay) (r : ℕ) (v : G.Seen) (I : G.Inputs) : G.Place → G.F
  | some a => mu v I a (r - 1) * I.secret (some a)
  | none => ∑ a ∈ L.series, ∑ k : Fin 29,
      weight v a k * (mu v I a 1 * mu v I a (k + 1) - I.secret none * mu v I a (k + 2))

/-- The places of round `r`. -/
def Uses (L : G.Lay) (r : ℕ) : G.Place → Prop
  | some a => a ∈ L.series ∧ 1 ≤ r ∧ r ≤ 30
  | none => r = 31

/-- The places of round `r`, with zeros elsewhere. -/
def keep (L : G.Lay) (r : ℕ) (m : G.Msg) : G.Msg := fun p => if Uses L r p then m p else 0

/-- The terms of round `r` with the factor `c`: the form less the mask. A holder takes its weight `L_j` and its points. -/
def term (c : G.F) (L : G.Lay) (r : ℕ) (v : G.Seen) (I : G.Inputs) : G.Msg :=
  keep L r fun p => c * (form L r v I p - I.mask r p)

/-- The *true reply* of round `r`, for the values `I`. -/
def truth (L : G.Lay) (r : ℕ) (v : G.Seen) (I : G.Inputs) : G.Msg := term 1 L r v I

/-- The wire `D`, after the reply to round 31. -/
def delta (v : G.Seen) (I : G.Inputs) : G.F := reply v 31 none + I.mask 31 none

/-- Each reply is the true one. -/
def IsTrue (L : G.Lay) (v : G.Seen) (I : G.Inputs) : Prop := ∀ r, 1 ≤ r → r ≤ v.length → reply v r = truth L r v I

variable (G) in
/-- A value for each series and each `u` from 1 to 30, by `u - 1`. -/
abbrev Output := G.Ser → Fin 30 → G.F

/-- The wires `μ₁, …, μ₃₀` of the series of the pool, and zero for other names. -/
def powers (L : G.Lay) (v : G.Seen) (I : G.Inputs) : G.Output := fun a u => if a ∈ L.series then mu v I a (u + 1) else 0

/-! ## Views and messages -/

variable (G) in
/-- The view of a holder: the name, and for each round so far the reply, the words and the digest. -/
structure View where
  pid : G.Dg
  steps : List (G.Msg × G.Coins × G.Dg)

namespace View
variable (v : G.View)
/-- The replies and the words. -/
def seen : G.Seen := v.steps.map fun s => (s.1, s.2.1)
/-- The number of replies. -/
def len : ℕ := v.steps.length
/-- The digest `g_r`, with `g₀ = pid`. -/
def digest : ℕ → G.Dg
  | 0 => v.pid
  | r + 1 => (v.steps[r]?.map fun s => s.2.2).getD v.pid
/-- The newest digest. -/
def now : G.Dg := v.digest v.len
/-- The view after one more reply. -/
def snoc (m : G.Msg) (c : G.Coins) (g : G.Dg) : G.View := ⟨v.pid, v.steps ++ [(m, c, g)]⟩
end View

/-- A pad is added toward a higher place and subtracted toward a lower one. -/
def sign (j l : Fin G.T) : G.F := if j < l then 1 else -1

/-- The pad of `j` toward `l` for the next round of the view. -/
def padOf (L : G.Lay) (v : G.View) (t : G.Table) (j l : Fin G.T) : G.Msg :=
  keep L (v.len + 1) fun p => sign j l * t (.pad (round (v.len + 1)) v.now p) (pair L j l)

/-- The terms of the holder at place `j` for the next round of the view. -/
def termOf (L : G.Lay) (v : G.View) (t : G.Table) (j : Fin G.T) : G.Msg :=
  term (G.place.weight j) L (v.len + 1) v.seen (points L j t v.pid)

/-- The message of the holder at place `j` for the next round: its terms plus its pads. -/
def message (L : G.Lay) (v : G.View) (t : G.Table) (j : Fin G.T) : G.Msg :=
  termOf L v t j + ∑ l ∈ univ.erase j, padOf L v t j l

/-- `L_j b_w(j) D(j)`, the term of the holder at place `j` toward the target `w`. -/
def blinded (L : G.Lay) (v : G.View) (t : G.Table) (w j : Fin G.T) : G.F :=
  G.place.weight j * G.place.point (fun U => t (.blind v.now w) (group L U)) j * delta v.seen (points L j t v.pid)

/-- The pad of `j` toward `l` in Verdict, for the target `w`. -/
def padTo (L : G.Lay) (v : G.View) (t : G.Table) (w j l : Fin G.T) : G.F := sign j l * t (.verdict v.now w) (pair L j l)

/-- `y^w_j`, the message of Verdict from place `j` toward the target `w`. At `w = j` it is the value that the holder keeps. -/
def toward (L : G.Lay) (v : G.View) (t : G.Table) (w j : Fin G.T) : G.F :=
  blinded L v t w j + ∑ l ∈ univ.erase j, padTo L v t w j l

/-- `κ` for the next round: the pads of honest holders toward corrupt ones, less the terms of the corrupt holders. -/
def kappa (L : G.Lay) (v : G.View) (t : G.Table) : G.Msg :=
  ∑ l with ¬ Honest L l, (∑ j with Honest L j, padOf L v t j l - termOf L v t l)

/-- `κ^w`, the like sum for Verdict toward `w`. -/
def kappaTo (L : G.Lay) (v : G.View) (t : G.Table) (w : Fin G.T) : G.F :=
  ∑ l with ¬ Honest L l, (∑ j with Honest L j, padTo L v t w j l - blinded L v t w l)

end Setting
end Pingo.Powers
