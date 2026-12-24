import MoulinHelped.Sealed.Party
import MoulinHelped.Model.Bytes.Encoding
/-! # The points and calls of the layer, with replies as values

A short form of the layer for the lemmas on the translated wrapper: the points that it reads, what a party asks of its keys, and handed tags. -/
noncomputable section
namespace Refine.HelpedLayer
open Classical Finset Function Common Common.Threshold
open MoulinMajority MoulinHelped MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α : Type}

/-- A view tag, a tag on failed, or a sum of such tags. -/
abbrev Mark := Fin 48 → Fin 256
/-- The hash that binds a seed or a run key. -/
abbrev Bind := Fin 192 → Fin 256
/-- The period and the bytes of the source. -/
abbrev Source := ℕ × Dig
/-- The eight streams of a dither. -/
abbrev Eight := Fin 8 → Stream
inductive Label | view | failed
/-- The sum of tags, bit by bit. -/
def total (l : List Mark) : Mark := l.foldr (fun a b k => a k ^^^ b k) 0
/-- The bytes m under the stream s. -/
def under (s : Stream) (m : Bytes) : Bytes := m.mapIdx fun k b => b ^^^ nth s k

/-- The inputs of hashes that name something: the identifier, the transcript hash of a batch, the start and the steps of an
online phase, and a private part with its sum of tags. -/
inductive Hashed (G : Setup)
  | rid (t : Task G) (nonces : Party G → Dig) | view (th : Dig) (r : Broadcast G) (list : Party G → Dig)
  | opening (th : Dig) (ts : List ℕ) (msg : Bytes) | next (th : Dig) (r : Broadcast G)
  | part (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sum : Option Mark)
/-- The uses of a pair key: a run key, a tag from a to b on an entry, and a view tag or a tag on failed. -/
inductive Keyed (G : Setup)
  | run (rid : Dig) (p : Party G × Party G) | echo (a b : Party G) (th : Dig) (e : Vals) | mark (l : Label) (a b : Party G) (v : Dig)
abbrev Keyed.Ans : Keyed G → Type | run .. => Dig | echo .. => Mac | mark .. => Mark
/-- The points of Hash, PRF and XOF. -/
inductive Point (G : Setup)
  | hash (x : Hashed G) | keyed (k : Dig) (u : Keyed G)
  | draw (hedge : Dig) (s : Source) | nonce (dr : Dig) (i : Party G) (period : ℕ) | secret (dr : Dig) (i : Party G) (period : ℕ)
  | seeds (sv th : Dig) (i : Party G) | streams (rk : Dig) (a b : Party G) | bindKey (rk rid : Dig) (p : Party G × Party G)
  | bindSeed (seed nonce : Dig) (i : Party G) (c : Fin 64) | dither (seed rid salt : Dig) (i : Party G) (c : Fin 64)
  | markHash (v : Dig) (a b : Party G) (y : Mark) | cover (l : Label) (sum : Mark) (v : Dig) (i : Party G)
abbrev Point.Ans : Point G → Type
  | keyed _ u => u.Ans | seeds .. => Fin 64 → Dig | streams .. => PairStreams | bindKey .. | bindSeed .. => Bind
  | dither .. => Eight | cover .. => Stream | _ => Dig
instance : Fintype Stream := .ofFinite _
def Keyed.law : (u : Keyed G) → PMF u.Ans | run .. => unif _ | echo .. => unif _ | mark .. => unif _
def Point.law : (x : Point G) → PMF x.Ans
  | keyed _ u => u.law | dither .. => unif _
  | hash _ => unif _ | draw .. => unif _ | nonce .. => unif _ | secret .. => unif _ | seeds .. => unif _ | streams .. => unif _
  | bindKey .. => unif _ | bindSeed .. => unif _ | markHash .. => unif _ | cover .. => unif _
/-- H, ExpandA and the hash of the tie weights, and the oracle of this file. -/
abbrev Oracle (G : Setup) := Ora ⊕ Point G
abbrev Oracle.Ans (G : Setup) : Oracle G → Type := Two Ora.Ans Point.Ans
def Oracle.law (G : Setup) : (z : Oracle G) → PMF (Oracle.Ans G z) := laws Ora.law Point.law

/-! ## What a process asks of its keys -/
/-- A sealed message: the tags for the other parties, the hashes of the expected tags in a last message, and the bytes under the stream. -/
abbrev Closed := List Mark × List Dig × Bytes
/-- Calls of oracles; the nonce and the seeds of a draw; a run key; a tag and its test; sealing among the parties s on the hash
v; the test of a sum; and the test of one handed tag. -/
inductive Want (G : Setup)
  | ora (z : Ora) | hash (x : Hashed G) | pub (x : Point G) | nonce (s : Source) | seeds (s : Source) (th : Dig)
  | runKey (j : Party G) (rid : Dig) | tag (j : Party G) (th : Dig) (e : Vals) | check (j : Party G) (th : Dig) (e : Vals) (y : Mac)
  | close (l : Label) (v : Dig) (s : Finset (Party G)) (last : Bool) (m : Bytes)
  | due (v : Dig) (s : Finset (Party G)) (sum : Mark) | expects (v : Dig) (j : Party G) (y : Mark)
abbrev Want.Ans : Want G → Type
  | ora z => z.Ans | pub x => x.Ans | seeds .. => Fin 64 → Dig | tag .. => Mac | close .. => Closed
  | check .. | due .. | expects .. => Bool | _ => Dig
abbrev Steps (G : Setup) := Prog (Want G) Want.Ans
def want (x : Want G) : Steps G x.Ans := .ask x .ret
/-- The parties of s but i, in rising order. -/
def others (s : Finset (Party G)) (i : Party G) : List (Party G) := (s.erase i).sort (· ≤ ·)
def at' (x : Point G) : Prog (Oracle G) (Oracle.Ans G) x.Ans := .ask (.inr x) .ret
/-- Party i answers from its pair keys, its hedge and the oracles. -/
def Want.real (i : Party G) (keys : Party G → Dig) (hedge : Dig) : (x : Want G) → Prog (Oracle G) (Oracle.Ans G) x.Ans
  | .ora z => .ask (.inl z) .ret
  | .hash x => at' (.hash x)
  | .pub x => at' x
  | .nonce s => do at' (.nonce (← at' (.draw hedge s)) i s.1)
  | .seeds s th => do at' (.seeds (← at' (.secret (← at' (.draw hedge s)) i s.1)) th i)
  | .runKey j rid => at' (.keyed (keys j) (.run rid (pairOf i j)))
  | .tag j th e => at' (.keyed (keys j) (.echo i j th e))
  | .check j th e y => (fun v => decide (y = v)) <$> at' (.keyed (keys j) (.echo j i th e))
  | .close l v s last m => do
    let give ← (others s i).mapM fun j => at' (.keyed (keys j) (.mark l i j v))
    let due ← (others s i).mapM fun j => at' (.keyed (keys j) (.mark l j i v))
    let hashes ← if last then ((others s i).zip due).mapM fun x => at' (.markHash v x.1 i x.2) else pure []
    pure (give, hashes, under (← at' (.cover l (total due) v i)) (List.replicate 48 0 ++ m))
  | .due v s sum => (fun l => decide (sum = total l)) <$> (others s i).mapM fun j => at' (.keyed (keys j) (.mark .view j i v))
  | .expects v j y => (fun v => decide (y = v)) <$> at' (.keyed (keys j) (.mark .view j i v))

/-! ## Handed tags -/
structure Proc (G : Setup) where
  (t : Task G) (source : Source) (nonce : Dig) (rid first th : Dig := 0) (past : List (Broadcast G) := []) (age : ℕ := 0)
  (live : Bool := true) (memory : Memory G := {}) (phase : ℕ → Dig × Dig := 0)
inductive Word (G : Setup) | nothing | complaint (j : Party G)
/-- The parties that tag the message formed after d replies: the holders alone after round 18. -/
def taggers (t : Task G) (d : ℕ) : Finset (Party G) := if 18 ≤ d then t.holders else t.parties
variable (a : Proc G) (i : Party G)
def Proc.depth : ℕ := if a.memory.batch.isSome then a.past.length + 1 else 0
def Proc.drop (w : Word G) : Steps G (Option (Word G × Proc G)) := pure (some (w, { a with live := false }))
/-- The party complains of the first party whose tag is not the expected one, and drops the batch. -/
def Proc.handed (marks : Party G → Mark) : Steps G (Option (Word G × Proc G)) := do
  let l := others (taggers a.t a.depth) i
  let ok ← l.mapM fun j => want (.expects a.th j (marks j))
  a.drop (((l.zip ok).find? (!·.2)).elim .nothing (.complaint ·.1))
end Refine.HelpedLayer
