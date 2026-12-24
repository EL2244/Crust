import Rime.Mldsa87.Proof.KeyGeneration.Up
import Rime.Mldsa87.Proof.Prf
/-! # Key generation at ML-DSA-87: the steps of the proof and the terms of the bound

The proof goes from the inner game to the game after key generation (dealtGame). It first moves the parties' seeds to
private tables (seeded), pays for forgeries under identity keys and for collisions, and guesses the run r of the
honest party h that certifies the attacked key. For each r below qG it then walks through levels 0 to 13 of the box of
secrets, and a last summand pays for a repeated nonce. Solvers.terms collects the price, and the bounds of the signing
forms put their own bound on dealtGame into it.

The party h is fixed before the game, and qG caps the runs of that party. Each of its runs adds one summand, so the
bound grows with qG. Steps on random oracles are paid by the gains v. A step that hides inputs has the form √p ≤ √(p'
+ E) + X, and a step on collisions or small ranges adds a term. In this module G.n is the number of parties, and N
counts messages. -/
noncomputable section
namespace Rime.Mldsa87.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G}
/-- The calls that a signer of party i never makes: a key identifier, F under a pair key in a setting with no pair keys,
and F under a pair key with itself. -/
def Barred (i : Party G) {P : Type} : Ask G P → Bool
  | .own (.id ..) | .pair _ (.id ..) => true | .pair j _ => ¬ G.pairs ∨ j = i | _ => false
/-- The premises of the steps: the threshold lies between 1 and the number of parties, the party h is honest, C' contains
the corrupt set, ld is the dealer of the piece of C', the cap qRun on runs is at most 2^256, the answers of the
session hash are countable, and a signature that the identity scheme returns verifies. One step of the signer makes at
most w calls, none of them barred. -/
structure Fit (T : Signer G) (C' : PieceSet G) (ld : Party G) (w : ℕ) : Prop where
  (pos : 1 ≤ G.t) (le : G.t ≤ G.n) (honest : Honest G.W.h) (sub : G.W.C ⊆ C'.1) (lead : dealer C' = some ld)
  (small : G.W.qRun ≤ 2 ^ 256)
  (count : ∀ x, Countable (T.A x))
  (sound : ∀ x c m rnd s, G.W.identity.sign (G.W.identity.gen x).2 c m rnd = some s → G.W.identity.verify (G.W.identity.gen x).1 c m s)
  (work : ∀ g a r x l, Law.Calls (fun _ => true) (T.step g a r x l) w ∧ Law.Calls (Barred a.i) (T.step g a r x l) 0)
/-- The gains for hiding, collisions and small ranges are not negative. -/
def Pos (v : Gains) : Prop := ∀ k n, (∀ μ, 0 ≤ μ → 0 ≤ v.hideX k n μ ∧ 0 ≤ v.hideE k n μ ∧ 0 ≤ v.collide k n μ) ∧ ∀ M, 0 ≤ v.factor k n M
/-- A bound on the calls of one step of each game and layer here, for a signer whose step makes at most w calls. G.width
is the number of parties plus the number of pieces. -/
def work (G : Setting) (w : ℕ) : ℕ := 200 * (G.width + 1) ^ 2 + 5 * w
/-- A bound on the calls of honest code for N messages, with the first and the last step. -/
def calls (G : Setting) (w N : ℕ) : ℕ := work G w * (N + 2)
/-- A bound on the calls that the box makes for one call of H or ExpandA. It differs from Setting.width. -/
def width (G : Setting) : ℕ := max 2 (#G.W.C + 1)

/-- How honest code of party i reads the oracles when its seed is replaced by a private table. -/
def priv (i : Party G) : (z : Ora T) → Low T z.Ans
  | .h (.identity _) => cell (.seed i .host) | .h (.run _ V r) => cell (.seed i (.run V r))
  | .h (.mac _ gid j x) => cell (.seed i (.mac gid j x)) | .h (.box _ m) => cell (.seed i (.box m))
  | z => base z
/-- The party whose code answers a call. It is h for a call that reads no seed. -/
def partyOf (s : State T) : Call T → Party G
  | .start i | .recover i _ | .away i _ => i | .step m _ => (s.runs[m]?.map (·.1)).getD G.W.h | _ => G.W.h
/-- The answer of the inner game, with the seed of the acting party replaced by its private table. The adversary's own
oracle calls go to the oracles. -/
def answer₁ (x : Call T) (s : State T) : Low T (x.Reply × State T) := (Mldsa87.answer x s).via (if x.isOra then base else priv (partyOf s x))
/-- The inner game with a private table for each party in place of H under its seed. -/
def seeded (T : Signer G) (c : Win) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (laws Ora.law Cell.law) (V := Below T)
    (do let xi ← each G.n fun i => if Honest i then some <$> cell (T := T) (.seed i .host) else pure none
        let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
        pure (vk, (⟨0, vk, none, [], [], [], fun _ => T.empty, []⟩ : State T)))
    answer₁ fun f s => Hop.raise ((game T c).last f s) |>.via base

/-- A caller of the box of secrets. It ends with a context, a message and two signatures, or with none. -/
abbrev Caller (T : Signer G) := Unit → Prog (Op T) Op.Reply (Option Dealt.Output)
/-- The honest parties. -/
abbrev HonestParty (G : Setting) := {i : Party G // Honest i}
/-- The keys of F that the proof hides: each honest party's own key, the pair keys of honest pairs if the
setting has pair keys, and the key of the hidden piece. -/
abbrev HiddenKey (G : Setting) := HonestParty G ⊕ {x : HonestParty G × HonestParty G // G.pairs ∧ x.1.1 < x.2.1} ⊕ Unit
/-- A layer from the inner game to forgery under one of the honest identity keys. -/
abbrev ToEuf (T : Signer G) := Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) (HonestParty G → G.W.identity.VK)
  (Signing G.W.identity (HonestParty G)) (Option (HonestParty G × Signed × G.W.identity.Sig))
/-- A layer from the box of secrets to the game on the ML-KEM keys of up to qRun runs. -/
abbrev ToKem (T : Signer G) := Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) Unit (Pairing.Reply G.W.kem (ι := Fin G.W.qRun)) Bool
/-- A layer from the box of secrets to the game on F under the hidden keys. -/
abbrev ToPrf (T : Signer G) := Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) Unit (fun c : HiddenKey G × Use => c.2.Ans) Bool
/-- A layer from the box of secrets to the game after key generation. -/
abbrev Bottom (T : Signer G) := Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output
/-- A claim, under Fit, on each adversary of the inner game that gains no more than v and sends at most N messages. The
last argument of P bounds the calls of honest code. -/
def Outer (P : ∀ {G} (T : Signer G) (_ : Win) (_ : PieceSet G) (_ : Party G) (_ : Attacker T) (_ : Gains) (_ : ℕ), Prop) : Prop :=
  ∀ G (T : Signer G) c C' ld w A (v : Gains) N, Fit T C' ld w → v.Bounds Call.isOra A → Sends Call.isOra A N → P T c C' ld A v (calls G w N)
/-- A claim, under Fit, on each caller of the box that gains no more than v and sends at most M messages. P reads the
caller's chance at each level, v, M and a bound on the box's own calls. -/
def Inner (P : ∀ {G} (T : Signer G) (_ : Win) (_ : PieceSet G) (_ : Party G) (_ : Caller T) (_ : ℕ → ℝ) (_ : Gains) (_ _ : ℕ), Prop) : Prop :=
  ∀ G (T : Signer G) c C' ld w B (v : Gains) M, Fit T C' ld w → v.Bounds Op.isOra B → Sends Op.isOra B M →
    P T c C' ld B (fun lv => (boxed C' ld lv T c).chance B) v M (calls G w M)
/-- The bound of one step that moves the inputs of H that hold one of m secret values of s bits to private tables. The
gains for hiding are read at b / 2^s, which bounds the chance that an input holds such a value, and m² / 2^(s+1) pays
for two equal values. -/
def Hop (v : Gains) (n : ℕ) (left right : ℝ) (b m s : ℕ) : Prop :=
  Near left right (v.hideX 1 n (b / 2 ^ s)) (v.hideE 1 n (b / 2 ^ s) + m ^ 2 / (2 * 2 ^ s))
/-- From the inner game to seeded: the parties' seeds of 32 bytes are hidden. -/
def Seeds : Prop := Outer fun {G} T c _ _ A v n => Hop v n ((game T c).chance A) ((seeded T c).chance A) G.n G.n 256
/-- From seeded to level 0 of the box. The step pays for a collision of 64-byte digests and for a forgery under each
honest identity key, and sums over the guess r. The summand at r = qG pays for a repeated nonce. -/
def Shell (toEuf : ∀ {G} (T : Signer G), ToEuf T) : Prop := Outer fun {G} T c C' ld A v n => (seeded T c).chance A ≤
  v.collide 1 n (1 / 2 ^ 512) + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((toEuf T).run A)) +
  ∑ r ∈ range (G.W.qG + 1), (boxed C' ld 0 T c).chance ((upper C' ld T r).run A)
/-- Levels 0 to 2. The first step pays for two runs with the same 32 fresh bytes, and the second hides the run values. -/
def Draws : Prop := Inner fun {G} _ _ _ _ _ b v _ n => b 0 ≤ b 1 + G.W.qRun ^ 2 / 2 ^ 257 ∧ Hop v n (b 1) (b 2) G.W.qRun G.W.qRun 512
/-- Level 2 to 3: the values under which the runs deal are hidden. -/
def Roles : Prop := Inner fun {G} _ _ _ _ _ b v _ n => Hop v n (b 2) (b 3) G.W.qRun G.W.qRun 512
/-- Level 3 to 4: G.n² qRun terms of IND-CCA, one for each place j of an encapsulation and each run i. The program toPair
draws one seed for each of the qRun runs in its first step, so at a large cap qRun these terms name no feasible
program. A program that draws each seed when a call first needs it has the same advantage (cca_late). -/
def Kems (toKem : ∀ {G} (T : Signer G), Win → PieceSet G → Party G → ToKem T) : Prop := Inner fun {G} T c C' ld B b _ _ _ =>
  b 3 ≤ b 4 + ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run B))
/-- Level 4 to 5: the shared keys, the root values and the coin of h, of 32 bytes each, are hidden. -/
def Names : Prop := Inner fun {G} _ _ _ _ _ b v _ n => Hop v n (b 4) (b 5) G.n (G.n ^ 2 + G.n + 1) 256
/-- Levels 5 to 7: the pair values, and then the values that are hashed to pair keys, are hidden. -/
def Pads : Prop := Inner fun {G} _ _ _ _ _ b v _ n =>
  Hop v n (b 5) (b 6) (G.n ^ 2) (G.n ^ 2) 512 ∧ Hop v n (b 6) (b 7) (G.n ^ 2) (G.n ^ 2) 512
/-- Levels 7 to 9: the seeds for C' of 32 bytes, and then the opening string of ld of 48 bytes, are hidden. -/
def Lates : Prop := Inner fun {G} _ _ _ _ _ b v _ n => Hop v n (b 7) (b 8) G.W.qRun G.W.qRun 256 ∧ Hop v n (b 8) (b 9) 1 1 384
/-- Level 9 to 10: one term prf for each hidden key. -/
def Randoms (toPrf : ∀ {G} (T : Signer G), Win → PieceSet G → Party G → ToPrf T) : Prop := Inner fun {G} T c C' ld B b _ _ _ =>
  b 9 ≤ b 10 + ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run B) ())
/-- Level 10 to 11: ρ, sid and A are planted, at one term factor (the gain for small ranges) for each corrupt party. -/
def Tosses : Prop := Inner fun {G} _ _ _ _ _ b v _ n => b 10 ≤ b 11 + #G.W.C * v.factor (width G) n (2 ^ 512)
/-- Levels 11 to 13. The first step costs one term factor, and the second pays for early guesses and repeated nonces. -/
def Opens : Prop := Inner fun {G} _ _ _ _ _ b v M n =>
  b 11 ≤ b 12 + v.factor (width G) n (2 ^ 512) ∧ b 12 ≤ b 13 + (G.W.qRun * M + 1 : ℕ) / 2 ^ 256
/-- A caller that sends at most M messages and never names target runs wins at level 2 with a chance of at most qRun M /
2^256. -/
def Idles : Prop := Inner fun {G} _ _ _ _ B b _ M _ => Law.Calls (· matches .star _) (B ()) 0 → b 2 ≤ (G.W.qRun * M : ℕ) / 2 ^ 256
/-- The chance at level 13 is at most the chance in the game after key generation under the last layer. -/
def Ends (bottom : ∀ {G} (T : Signer G), PieceSet G → Party G → Bottom T) : Prop := Inner fun T c C' ld B b _ _ _ =>
  b 13 ≤ (dealtGame T c C').chance ((bottom T C' ld).run B)
/-- The layer upper forwards each oracle call, and each of its steps makes at most work G w calls of the box. -/
def Counts : Prop := ∀ G (T : Signer G) C' ld w r, Fit T C' ld w → (upper C' ld T r).Profile Call.isOra Op.isOra id ∧
  (upper C' ld T r).Steps Call.isOra (fun _ => true) (fun _ => True) (work G w)

/-- The arguments (b, m, s) of the seven uses of Hop between levels 1 and 9. -/
def hops (G : Setting) : List (ℕ × ℕ × ℕ) := [(G.W.qRun, G.W.qRun, 512), (G.W.qRun, G.W.qRun, 512), (G.n, G.n ^ 2 + G.n + 1, 256),
  (G.n ^ 2, G.n ^ 2, 512), (G.n ^ 2, G.n ^ 2, 512), (G.W.qRun, G.W.qRun, 256), (1, 1, 384)]
/-- The four layers that the bound names. -/
structure Solvers where
  (toEuf : ∀ {G} (T : Signer G), ToEuf T) (toKem : ∀ {G} (T : Signer G), Win → PieceSet G → Party G → ToKem T)
  (toPrf : ∀ {G} (T : Signer G), Win → PieceSet G → Party G → ToPrf T) (bottom : ∀ {G} (T : Signer G), PieceSet G → Party G → Bottom T)
/-- The layer from the inner game to the game after key generation, for run r. -/
def Solvers.toDealt (S : Solvers) (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) := (upper C' ld T r).comp (S.bottom T C' ld)
/-- The summand for run r, given a bound x on the game after key generation. It adds G.n² qRun terms of IND-CCA, one term
prf for each hidden key, and the prices of the other steps. M bounds the messages to the box and n the box's own
calls. -/
def Solvers.run (S : Solvers) (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (v : Gains) (M n r : ℕ) (x : ℝ) : ℝ :=
  let B := (upper C' ld T r).run A
  (√(x
      + ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((S.toKem T c C' ld).run B))
      + ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((S.toPrf T c C' ld).run B) ()) + (#G.W.C + 1) * v.factor (width G) n (2 ^ 512)
      + G.W.qRun ^ 2 / 2 ^ 257 + (G.W.qRun * M + 1 : ℕ) / 2 ^ 256
      + ((hops G).map fun x => v.hideE 1 n (x.1 / 2 ^ x.2.2) + x.2.1 ^ 2 / (2 * 2 ^ x.2.2)).sum)
    + ((hops G).map fun x => v.hideX 1 n (x.1 / 2 ^ x.2.2)).sum) ^ 2
/-- The bound on the inner game for N messages, given a bound x r on the game after key generation for each run r below
qG. It holds the price of collisions, one term euf for each honest party, the sum over the runs, a term for a repeated
nonce, and the price of hiding the seeds. -/
def Solvers.terms (S : Solvers) (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) (w : ℕ) (A : Attacker T) (v : Gains) (N : ℕ)
    (x : ℕ → ℝ) : ℝ := let M := calls G w N
  (√(v.collide 1 M (1 / 2 ^ 512) + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((S.toEuf T).run A))
      + ∑ r ∈ range G.W.qG, S.run T c C' ld A (v.under id M) M (calls G w M) r (x r)
      + (√((G.W.qRun * M : ℕ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 + (v.under id M).hideE 1 (calls G w M) (G.W.qRun / 2 ^ 512)
        + G.W.qRun ^ 2 / (2 * 2 ^ 512)) + (v.under id M).hideX 1 (calls G w M) (G.W.qRun / 2 ^ 512)) ^ 2
      + (v.hideE 1 M (G.n / 2 ^ 256) + G.n ^ 2 / (2 * 2 ^ 256))) + v.hideX 1 M (G.n / 2 ^ 256)) ^ 2
/-- Under Fit and Pos, the chance in the inner game is at most the terms at the chances in dealtGame of the programs that
toDealt makes of the adversary. -/
def Bound (S : Solvers) : Prop := ∀ G (T : Signer G) c C' ld w A (v : Gains) N, Fit T C' ld w → Pos v →
  v.Bounds Call.isOra A → Sends Call.isOra A N →
  (game T c).chance A ≤ S.terms T c C' ld w A v N fun r => (dealtGame T c C').chance ((S.toDealt T C' ld r).run A)
/-- The terms grow with the inner bounds x r. -/
def Grows (S : Solvers) : Prop := ∀ G (T : Signer G) c C' ld w A (v : Gains) N (x x' : ℕ → ℝ), Pos v →
  (∀ r < G.W.qG, x r ≤ x' r) → S.terms T c C' ld w A v N x ≤ S.terms T c C' ld w A v N x'
/-- The tools and the steps together give Bound. -/
def Joins : Prop := ∀ S : Solvers, Tools → Seeds → Shell S.toEuf → Draws → Roles → Kems S.toKem → Names → Pads → Lates →
  Randoms S.toPrf → Tosses → Opens → Idles → Ends S.bottom → Counts → Bound S
end Rime.Mldsa87.Keygen
