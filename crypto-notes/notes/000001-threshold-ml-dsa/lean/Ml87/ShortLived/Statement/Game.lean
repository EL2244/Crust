import Ml87.Common.Hardness
import Ml87.ShortLived.Ledger
-- A copy of `ShortLived.Statement.Game` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # One honest signer whose responses are open

Nilas and range keys share one core. A signer holds a short share `s` of a key. It shows a commitment
`Ā y` to a fresh short nonce in some public form, learns the challenge, and then opens `z = y₁ + c s₁` with no
rejection. Each opened response shows a little of `s`, so the signer keeps a *ledger*: at each of the 128 pairs of
complex roots `ζ` of `X^256 + 1` it adds up an upper bound of `|c(ζ)|²` over its sessions, and answers only while every
sum stays under a budget `B`. The adversary supplies the other parties' contributions as offsets, fixed before the
signer's own values appear, and plays everyone else.

This file states the game of that one signer. The reductions and the bound are in `ShortLived.Statement.Bound`. The
games of the designs reach this one by a guess of the signer's session and by hiding their commitments.

Units: a challenge is charged at root `j` the number `charge c j`, which lies between `2^32 |c(ζ_j)|²` and `3602 · 2^32`.
A budget `B` allows sums up to `B · 2^32`. -/
noncomputable section
namespace ShortLived
open Common Classical Finset Function

/-! ## The signer -/
/-- What fixes one signer: the distributions of its share and of its nonces, the budget `B`, the most sessions `cap`, the public
form `X` in which it shows `Ā y`, and how the high part `w₁` of the commitment follows from an offset and that form. In
Nilas `form` is `Enc_b` and `point` decodes the sum, steers and takes HighBits. Range keys use the same. -/
structure Signer where
  (share nonce : PMF Pair) (B cap : ℕ)
  (X Off : Type) (form : Vec 8 Fq → X) (point : Off → X → Vec 8 (ZMod 16))

/-- The adversary calls the hash `H`, fixes the key by a rotation `X^r` of the share and an offset, opens the session in slot
`k < cap` on a formatted message with a rotation `X^g` of the nonce and an offset, or asks for the response of a slot.
Slots may be opened in any order. -/
inductive Move (X Off : Type)
  | hash (x : Bytes) | key (r : ZMod 512) (o : Vec 8 Fq) | «open» (k : ℕ) (msg : Bytes) (g : ZMod 512) (o : Off) | answer (k : ℕ)
variable {S : Signer}
/-- The calls of the hash, which a quantum adversary may make in superposition. -/
def Move.isHash {X Off : Type} : Move X Off → Bool | .hash _ => true | _ => false
/-- A refused request gets `none` and changes nothing. -/
abbrev Move.Reply {X Off : Type} : Move X Off → Type
  | .hash _ => Out | .key .. => Option (Vec 8 Fq) | .open .. => Option X | .answer _ => Option (Vec 7 ℤ)
/-- A session: its digest `μ`, its challenge, the first part of its nonce and the nonce's rotation. -/
structure Session where (mu : Bytes) (c : Fin 256 → ℤ) (y : Vec 7 ℤ) (g : ZMod 512)
/-- Both parts of a pair turned by `X^g`. -/
def rotP (g : ZMod 512) (s : Pair) : Pair := (rot g s.1, rot g s.2)
/-- The signer's share, its key vector once fixed with the share's rotation, and its sessions by slot. -/

structure State (S : Signer) where (s : Pair) (t : Option (Vec 8 Fq)) (r : ZMod 512) (sessions : ℕ → Option Session)
/-- The charge at root `j` of the slots up to `k`: a session's own charge, and `worst` for a slot not yet opened. -/
def load (sessions : ℕ → Option Session) (k : ℕ) (j : Fin 128) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), (sessions i).elim worst fun e => charge e.c j
/-- A program whose calls go to `H`. -/
abbrev Prg := Prog Bytes fun _ => Out
variable (S)
/-- The signer's steps. The key is `Ā X^r s + o`, fixed once. A session draws a nonce, shows it, reads `w₁` at the given
offset and computes `μ` and `c` as FIPS 204's verifier does. A slot's response is given, as often as asked, only if the
load of all slots up to it fits the budget at every root. -/
def step (a : Rho × Mat) : (x : Move S.X S.Off) → State S → Prg (x.Reply × State S)
  | .hash x, st => (·, st) <$> call x
  | .key r o, st => pure (match st.t with
    | none => (some (image a.2 (rotP r st.s) + o), { st with t := some (image a.2 (rotP r st.s) + o), r := r })
    | some _ => (none, st))
  | .open k msg g o, st => match st.t, st.sessions k with
    | some t, none => if k < S.cap then do
        let y ← sample S.nonce
        let x := S.form (image a.2 (rotP g y))
        let mu ← digest call (PK.of a t) msg
        let (_, c) ← challengeOf call mu (S.point o x)
        pure (some x, { st with sessions := update st.sessions k (some ⟨mu, c, y.1, g⟩) })
      else pure (none, st)
    | _, _ => pure (none, st)
  | .answer k, st => pure (match st.sessions k with
    | some e => if ∀ j, load st.sessions k j ≤ S.B * 2 ^ 32 then (some (rot e.g e.y + scale e.c (rot st.r st.s.1)), st)
      else (none, st)
    | none => (none, st))

/-! ## The game -/
/-- The adversary gets the seed and the matrix, and outputs a formatted message with a list of signatures. -/
abbrev Adversary := Rho × Mat → Prog (Move S.X S.Off) Move.Reply (Bytes × List Sig)
variable {S}
/-- The high parts `w₁` that the verifier recomputes, with the hash `hash`. -/
def points (hash : Bytes → Prg Out) (pk : PK) (msg : Bytes) (sigs : List Sig) : Prg (List (Vec 8 (ZMod 16))) :=
  sigs.mapM fun s => (·.2.1) <$> recompute hash pk msg s
/-- The adversary wins with more distinct points, each with a signature that the stock verifier takes under the key, than
there are sessions on the message's digest. The reductions read the same test with a hash of their own. -/
def winsWith (S : Signer) (hash : Bytes → Prg Out) (a : Rho × Mat) (out : Bytes × List Sig) (t : Option (Vec 8 Fq))
    (sessions : ℕ → Option Session) : Prg Prop := match t with
  | none => pure False
  | some t => do
    let pk := PK.of a t
    let ok ← out.2.mapM (accepts hash 75 pk out.1)
    let ws ← points hash pk out.1 out.2
    let mu ← digest hash pk out.1
    pure ((∀ b ∈ ok, b) ∧ ws.Nodup ∧
      ((Finset.range S.cap).filter fun k => ∃ e ∈ sessions k, e.mu = mu).card < out.2.length)
variable (S)
/-- The game, in the random oracle model. -/
def game (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (step S a) ⟨s, none, 0, fun _ => none⟩
  winsWith S call a r.1 r.2.t r.2.sessions
def chance (𝒜 : Adversary S) : ℝ := Pr (game S 𝒜)
end ShortLived
