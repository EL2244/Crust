import Rime.Reasons.Witness.HonestStatement
import Rime.Reasons.Witness.ToyWorlds
import Rime.Witness.Live.Base
/-! # Rime with reasons: witnesses and controls

Met, Names, AtSign, the first part of AtRecover and OtherReasons stand in the frame Each. Each clause has its own
world, and h is the honest party that this world fixes. Met shows that the premises of the bounds and of Closed in
Rime.Reasons.Statement.Claims hold together, for the hedged notion at δ = 0. For each face, setting of the tests,
reading of the cap on runs and win, one quantum adversary that starts with a layer wins with a chance above 0, and it
never wins if the game hides the names of parties.

Names says that h can name each other party at replies 1 to 4 and at Load, under the conditions that the checks set,
and AtSign says the same for each other signer at a Sign of h. In these runs the values of key generation of each
honest party but the named one are carried as that party sent them. At the last Reveal and the Sign so are its
commitment and its seed, while the sum in the Reveal is not traced. Each signature of an honest party in an answered
move is one that it sent, and all answered replies 1 are equal. The named party may be honest. The refused move may
hold any value for it. In the proofs that value is no forgery but at reply 2, where a name rests on a signature under the
named party's key, which is forged if this party is honest. AtRecover says that Load can name a party at
Recover, and that it never does so on data whose view, public values and box are those that a run of the party
certified. OtherReasons says that some party can give the reasons coordinator, malformed and nobody. Honest says that
an honest run names no party (Rime.Reasons.Witness.HonestStatement). Depends says that a name need not follow from the
messages and the table of the oracles.

*Limits.* Each run that a clause shows to exist takes one path on one table with many collisions, with toy primitives
that anyone can forge, and gives no rate. The win of Met comes by luck on the hash. The name does not help it: the
adversary hands in a void output unless it hears the name, which comes from Sign and depends on no secret. Its layer
has one slot, one input and an answer register with one value, so it does nothing for the win and shows no query in
superposition. No clause here shows a right side below 1. Rime.Reasons.Witness.Idle shows one for an adversary that
makes no move. At the 9 listed rows with N = T + 1 no deal is empty, so the clause on reply 1 says nothing there. The
name at Recover comes in a run in which nobody ran key generation, so it needs forged certifications, that of h among
them, and a guessed mac. No clause covers a party's own box under another view or other public values. On the toy
table Load names a party on such a box under other public values, through a collision.

Only the clause on Load says where the name comes from, and it does not say which check of Load gives it. For a party
below h, Load can also meet the clause on reply 4. In the proofs the names come from the checks on the digest of an
empty deal, a coin, a tag, an opening, the identifier of a pair key and a seed. No run names a party for an
invalid KEM key, the digest of a deal at reply 3, an image out of range, or Load's draws and images.

Depends holds at the 18 listed rows, of 30, that have T below N, on typed points, at reply 3 alone. Its two runs have
two run keys that give one 32-byte nonce and one 32-byte coin, and each of these collisions has a chance of about
2^-256 for a pair. The KEM of the proof has one public key for all secret keys and returns the secret at a string that
is no ciphertext. The other
parties are honest and do not run, so their signatures in reply 2 are forged. No control shows that a tell which shows
more secrets gives a forgery. The limits of Rime.Witness.Statement hold here. -/
open Rime.Model
noncomputable section
namespace Rime.Reasons.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Rime.Witness (Moves counts)
variable {ρ : Row} {W : World ρ.n}

/-- The reasons, less those that name a party. -/
def nameless (W : World ρ.n) : Tell ρ W (Option Why) :=
  ⟨none, fun y s => Option.filter (fun w => ∀ j, w ≠ .party j) <$> (why W.C y s).run⟩
/-- Some choice and some setting of the tests are allowed, and some numbers cover the advantages of each adversary. In the
frame, the caps of Closed and the hedged notion at δ = 0 hold. A quantum adversary F starts with a layer, and meets
the caps with one slot in one layer and no classical call, in the usual model too. Its cap on moves holds on all
branches, and its shadow makes at most one call. It wins with a chance above 0, and with the chance 0 if names are
hidden. -/
def Met : Prop := (∃ y : Choice, y.Ok) ∧ (∀ ρ ∈ liveRows, ∃ x : Tests, x.Ok ρ) ∧
  (∀ (ρ : Row) (W : World ρ.n) m U dl weak B ε, ∃ a, Covers (W := W) m U dl weak B ε a) ∧
  Each fun ρ W Φ x => Closed.Capped W ∧ (∃ d, (Notion.hedged 0 d : Notion W.identity).Ok) ∧
  ∀ least weak, ∃ (F : QuantumAdversary Φ (Option Why)) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧ (∃ enc, F.Usual Sum.isLeft enc 1 1 0) ∧
    (∀ i, ∃ l f k, l.Nonempty ∧ F.tree i = .layer l f k) ∧ Sends Sum.isLeft F.shadow N ∧ Sends Sum.isLeft (fun i => (F.tree i).skel) N ∧
    (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
    0 < chance (reasons W) x Φ (counts ρ) least weak F.shadow ∧ 0 < printed (reasons W) x Φ (counts ρ) least weak F.shadow ∧
    chance (nameless W) x Φ (counts ρ) least weak F.shadow = 0

/-- It sends the moves of l and then y, and gives what stands beside the reply to y. It stops with nothing if a reply is
not the one that l lists. -/
def asker (Φ : Face (signer ρ W)) (l : Moves ρ W) (y : Move ρ W) : Player Φ (Option Why) (Option Why) := fun _ =>
  l.foldr (fun c k => call (Sum.inr c.1) >>= fun r : Told (Option Why) c.1 => if r.1 = c.2 then k else pure none)
    (Prod.snd <$> call (Sum.inr y))
/-- The chance that each reply is the one that l lists and that the tell τ shows the reason w beside the reply to y. -/
def hears (τ : Tell ρ W (Option Why)) (x : Tests) (Φ : Face (signer ρ W)) (l : Moves ρ W) (y : Move ρ W) (w : Why) : ℝ :=
  (Game.on Φ.ν (setup.via Φ.text) (host τ x Φ) fun d _ => pure (decide (d = some w))).chance (asker Φ l y)
/-- The parties of the runs that l starts, by the number of the run, if each start is answered. -/
def starters (l : Moves ρ W) : List (Fin ρ.n) := l.filterMap fun c => match c.1 with | .start k => some k | _ => none
/-- The parties of the processes that l recovers, by the number of the process, if each Recover is answered. -/
def owners (l : Moves ρ W) : List (Fin ρ.n) := l.filterMap fun c => match c.1 with | .recover k _ => some k | _ => none
/-- A run of the party k sent u in l. -/
def SentBy (l : Moves ρ W) (k : Fin ρ.n) (u : Model.Message ρ W) : Prop :=
  ⟨.start k, some u⟩ ∈ l ∨ ∃ m r, (starters l)[m]? = some k ∧ ⟨.deliver m r, some u⟩ ∈ l
/-- The move brings the values of k as a run of k sent them in l: its message, its private message to the receiver, or its
certification with the view and the public values. It asks nothing of other moves, those of a session among them. -/
def Brings (l : Moves ρ W) (k : Fin ρ.n) : Move ρ W → Prop
  | .deliver _ (.one e) => SentBy l k (.one (e k))
  | .deliver _ (.two e) => SentBy l k (.two (e k))
  | .deliver m (.three e parcel) => ∃ i ps, (starters l)[m]? = some i ∧ SentBy l k (.three (e k) ps) ∧
      (k < i → ps[(above (G := setting ρ W) k).idxOf i]? = some (parcel k))
  | .deliver _ (.four e) => SentBy l k (.four (e k))
  | .recover _ r => SentBy l k (.certification r.view r.publicValues (r.certifications k))
  | _ => True
/-- The moves that bring signed values: reply 2 and Recover. -/
def Signed : Move ρ W → Prop | .deliver _ (.two _) | .recover .. => True | _ => False
/-- Each move of l is answered and brings the values of each honest party as they were sent before it, apart from unsigned
values of j. The move y brings those of each honest party other than j. All replies 1 in l are equal, so that the
signatures in reply 2 cover one view. -/
def Faithful (j : Fin ρ.n) (l : Moves ρ W) (y : Move ρ W) : Prop :=
  (∀ a c b, l = a ++ c :: b → refuses c.1 c.2 = false ∧ ∀ k ∉ W.C, k ≠ j ∨ Signed c.1 → Brings a k c.1) ∧
  (∀ k ∉ W.C, k ≠ j → Brings l k y) ∧ ∃ e, ∀ m e' u, ⟨.deliver m (.one e'), u⟩ ∈ l → e' = e

/-- The checks of reply 4 that come before Load, as the game runs them. -/
def opens (i : Fin ρ.n) : Run (setting ρ W) → Reply (setting ρ W) → Y (signer ρ W) Unit
  | .four _ _ vw₂ _ _ _ e₃ _ _ mine, .four e => do
    test (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ [])
    let pads ← (parties _).mapM fun j => (e j).elim (pure []) fun op => do
      let (head, pad) ← H (.image vw₂ j op); test ((e₃ j).images.map (·.1) = some head); pure (List.ofFn pad)
    test (∀ C, (do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?)) : Option (Vec 6 Fq)).isSome)
  | _, _ => failure
/-- The reason of a refused reply 4, shown only if these checks pass, so that a name comes from Load. -/
def fromLoad (W : World ρ.n) : Tell ρ W (Option Why) := ⟨none, fun
  | .deliver m r, s => OptionT.run do let (i, a) ← need s.runs[m]?; opens i (← need a) r; why W.C (.deliver m r) s
  | _, _ => pure none⟩
/-- After faithful moves, a run of h refuses a reply of the form r and names j. Parties count from 0 here and from 1 in a
reason. -/
def Named (τ : Tell ρ W (Option Why)) (x : Tests) (Φ : Face (signer ρ W)) (j : Fin ρ.n) {E : Type} (r : E → Reply (setting ρ W)) : Prop :=
  ∃ l m e, (starters l)[m]? = some W.h ∧ Faithful j l (.deliver m (r e)) ∧ 0 < hears τ x Φ l (.deliver m (r e)) (.party (j + 1))
/-- h can name j at reply 1 if j has an empty deal and its digest is tested, at reply 2, at reply 3 if j is below h, at
reply 4 if j deals a piece, and at Load in reply 4 if j is below h. -/
def Names : Prop := Each fun ρ W Φ x => ∀ j ≠ W.h,
  (x.emptyDeals → (∃ k, j < k ∧ sent (G := setting ρ W) j k = []) → Named (reasons W) x Φ j .one) ∧
  Named (reasons W) x Φ j .two ∧
  (j < W.h → Named (reasons W) x Φ j (uncurry .three)) ∧
  (dealtBy (G := setting ρ W) j ≠ [] → Named (reasons W) x Φ j .four) ∧
  (j < W.h → Named (fromLoad W) x Φ j .four)
/-- At a process of its own, k took Commit and Reveal on this content, and sent the commitment cms k and the seed sd k. -/
def Joins (l : Moves ρ W) (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (sum : Masked.Wraps ρ) (ctx msg : Bytes) (sd : Fin ρ.n → Seed)
    (k : Fin ρ.n) : Prop := ∃ m hd salt o, (owners l)[m]? = some k ∧ ⟨.request m (.commit hd salt), some o⟩ ∈ l ∧ o.1 = cms k ∧
  ⟨.request m (.reveal hd S cms sum ctx msg), some (sd k)⟩ ∈ l
/-- After faithful moves that end in a Reveal on S at a process of h, the Sign under the same handle names the signer j.
Each honest signer other than j sent its commitment and its seed as the Reveal and the Sign bring them. The sum in the
Reveal is not traced. -/
def AtSign : Prop := Each fun ρ W Φ x => ∀ j ≠ W.h, ∀ S : SignerSet (setting ρ W), W.h ∈ S.1 → j ∈ S.1 →
  ∃ l₀ m hd cms sum ctx msg u sd, let l := l₀ ++ [⟨.request m (.reveal hd S cms sum ctx msg), some u⟩]
    (owners l)[m]? = some W.h ∧ Faithful j l (.request m (.sign hd sd)) ∧
    (∀ k ∈ S.1, k ∉ W.C → k ≠ j → Joins l S cms sum ctx msg sd k) ∧
    0 < hears (reasons W) x Φ l (.request m (.sign hd sd)) (.party (j + 1))
/-- Recover of h can name each party below h. At each table of the typed oracles, Recover on data with the view, the
public values and the box that a run of the party certified shows no reason, or the reason malformed or nobody. -/
def AtRecover : Prop := (Each fun _ W Φ x => ∀ j < W.h, ∃ p r, 0 < hears (reasons W) x Φ [⟨.name p, ()⟩] (.recover W.h r) (.party (j + 1))) ∧
  ∀ (ρ : Row) (W : World ρ.n) (g : (z : Ora (signer ρ W)) → z.Ans) x (s : Model.State ρ W) i a e (r : RecoveryData (setting ρ W)) σ o, ∀ p ∈ s.description,
    some (.certification r.view r.publicValues ((r.certifications i).1, σ), o) ∈ (fixed g (Model.round x p (s.seed i) i a (.four e)).run).support →
    ∀ y ∈ (fixed g (answer (reasons W) x (.recover i r) s)).support, y.1.2 ∈ [none, some .malformed, some .nobody]
/-- The reasons coordinator, malformed and nobody can be heard. Honest reaches refused, and keyCheck at the rows with
stock pieces, on typed points. -/
def OtherReasons : Prop := Each fun _ W Φ x => ∀ w ∈ [Why.coordinator, .malformed, .nobody], ∃ l y, 0 < hears (reasons W) x Φ l y w

/-- In some world with no corrupt party that meets the premises, on one table, h starts and answers replies 1 and 2 with
the same messages in two runs from one setup (Goes: at the table, the moves can get the listed replies and lead to the
state). It refuses the same reply 3 in both, and names party 1 in one run and party 2 in the other. -/
def Depends : Prop := ∀ ρ ∈ allowed, ρ.t < ρ.n → ∃ (W : World ρ.n) (g : (z : Ora (signer ρ W)) → z.Ans), W.C = ∅ ∧
  Live.Scheme.Binds W.identity ∧ Live.Sound W ∧ (∃ U dl, Bound.Fit (G := setting ρ W) U dl) ∧ (counts ρ).Under W ∧ Closed.Capped W ∧
  (∀ z, g z ∈ z.law.support) ∧ ∀ x, ∃ vk s₀ l s s' p r₁ r₂ e parcel t t', (vk, s₀) ∈ (fixed g setup).support ∧
    l.map (·.1) = [.name p, .start W.h, .deliver 0 r₁, .deliver 0 r₂] ∧
    Live.Goes g (answer (reasons W) x) s₀ l s ∧ Live.Goes g (answer (reasons W) x) s₀ l s' ∧
    ((none, some (.party 1)), t) ∈ (fixed g (answer (reasons W) x (.deliver 0 (.three e parcel)) s)).support ∧
    ((none, some (.party 2)), t') ∈ (fixed g (answer (reasons W) x (.deliver 0 (.three e parcel)) s')).support
/-- The witnesses and controls. -/
def Claims : Prop := Met ∧ Names ∧ AtSign ∧ AtRecover ∧ OtherReasons ∧ Honest ∧ Depends
end Rime.Reasons.Witness
