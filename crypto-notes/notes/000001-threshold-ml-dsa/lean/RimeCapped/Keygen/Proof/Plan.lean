import RimeCapped.Keygen.Proof.Up
import RimeCapped.Keygen.Proof.Tools
/-! # The plan of the proof for key generation

The chain runs from the inner game to the game with private tables for the seeds (seeded), to a sum over the runs r of
h of the box of secrets at level 0 under upper, through the levels 1 to 13, and to the game after key generation under
the layer bottom. The propositions Seeds to Ends state these steps, one or two each. Idles bounds the summand r = qG,
which no run of h reaches. Solvers.terms joins their prices. -/
noncomputable section
namespace RimeCapped.Keygen.Hops
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G}
/-- The calls that a signer does not make: key identifiers, and pair keys that it does not have. -/
def Barred (i : Party G) {P : Type} : Ask G P → Bool
  | .own (.id ..) | .pair _ (.id ..) => true | .pair j _ => ¬ G.pairs ∨ j = i | _ => false
/-- What the chain takes: all corrupt parties lie in C', ld alone holds the hidden piece, and a step of a signer makes at most w calls. -/
structure Fit (T : Signer G) (C' : PieceSet G) (ld : Party G) (w : ℕ) : Prop where
  (pos : 1 ≤ G.t) (le : G.t ≤ G.n) (honest : Honest G.W.h) (sub : G.W.C ⊆ C'.1) (lead : dealer C' = some ld)
  (alone : ∀ j, j ≠ ld → j ∈ C'.1)
  (small : G.W.qRun ≤ 2 ^ 256)
  (count : ∀ x, Countable (T.A x))
  (sound : ∀ x c m rnd s, G.W.identity.sign (G.W.identity.gen x).2 c m rnd = some s → G.W.identity.verify (G.W.identity.gen x).1 c m s)
  (work : ∀ g a x l, Law.Calls (fun _ => true) (T.step g a x l) w ∧ Law.Calls (Barred a.i) (T.step g a x l) 0)
/-- Gains that are not negative. -/
def Pos (v : Gains) : Prop := ∀ k n, (∀ μ, 0 ≤ μ → 0 ≤ v.hideX k n μ ∧ 0 ≤ v.hideE k n μ ∧ 0 ≤ v.collide k n μ) ∧ ∀ M, 0 ≤ v.factor k n M
/-- A bound on the calls of one step of a party or a layer, and on those of N moves. -/
def work (G : Setting) (w : ℕ) : ℕ := 300 * (G.width + 1) ^ 2 + 5 * w
def calls (G : Setting) (w N : ℕ) : ℕ := work G w * (N + 2)
def width (G : Setting) : ℕ := max 2 (#G.W.C + 1)

/-- The oracles as party i reads them, with a private table in place of each call that holds its seed. -/
def priv (i : Party G) : (z : Ora T) → Low T z.Ans
  | .h (.identity _) => cell (.seed i .host) | .h (.run _ V r) => cell (.seed i (.run V r))
  | .h (.mac _ gid j x) => cell (.seed i (.mac gid j x)) | .h (.box _ m) => cell (.seed i (.box m))
  | z => base z
/-- The party whose seed a call uses. -/
def partyOf (s : State T) : Call T → Party G
  | .start i | .recover i _ | .away i _ => i | .step m _ => (s.runs[m]?.map (·.1)).getD G.W.h | _ => G.W.h
/-- The game's answer with private tables for the seeds. -/
def answer₁ (x : Call T) (s : State T) : Low T (x.Reply × State T) := (Keygen.answer x s).via (if x.isOra then base else priv (partyOf s x))
def seeded (T : Signer G) (c : Win T) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (laws Ora.law Cell.law) (V := Below T)
    (do let xi ← each G.n fun i => if Honest i then some <$> cell (T := T) (.seed i .host) else pure none
        let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
        pure (vk, (⟨0, vk, none, [], [], [], fun _ => T.empty⟩ : State T)))
    answer₁ fun f s => Hop.raise ((game T c).last f s) |>.via base

/-- A caller of the box of secrets. -/
abbrev Caller (T : Signer G) := Unit → Prog (Op T) Op.Reply (Option Dealt.Output)
/-- The honest parties. -/
abbrev HonestParty (G : Setting) := {i : Party G // Honest i}
/-- The keys of F that the adversary does not hold: each honest party's own key, the pair keys of honest pairs, and the
key of the hidden piece. -/
abbrev HiddenKey (G : Setting) := HonestParty G ⊕ {x : HonestParty G × HonestParty G // G.pairs ∧ x.1.1 < x.2.1} ⊕ Unit
/-- A layer from the game to forgery under the honest identity keys. -/
abbrev ToEuf (T : Signer G) := Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) (HonestParty G → G.W.identity.VK)
  (Signing G.W.identity (HonestParty G)) (Option (HonestParty G × Signed × G.W.identity.Sig))
/-- A layer from the box of secrets to the game on the ML-KEM keys of up to qRun runs. -/
abbrev ToKem (T : Signer G) := Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) Unit (Pairing.Reply G.W.kem (ι := Fin G.W.qRun)) Bool
/-- A layer from the box of secrets to F under the hidden keys. -/
abbrev ToPrf (T : Signer G) := Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) Unit (fun c : HiddenKey G × Use => c.2.Ans) Bool
/-- A layer from the box of secrets to the game after key generation. -/
abbrev Bottom (T : Signer G) := Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output
def Outer (P : ∀ {G} (T : Signer G) (_ : Win T) (_ : PieceSet G) (_ : Party G) (_ : Attacker T) (_ : Gains) (_ : ℕ), Prop) : Prop :=
  ∀ G (T : Signer G) c C' ld w A (v : Gains) N, Fit T C' ld w → v.Bounds Call.isOra A → Sends Call.isOra A N → P T c C' ld A v (calls G w N)
def Inner (P : ∀ {G} (T : Signer G) (_ : Win T) (_ : PieceSet G) (_ : Party G) (_ : Caller T) (_ : ℕ → ℝ) (_ : Gains) (_ _ : ℕ), Prop) : Prop :=
  ∀ G (T : Signer G) c C' ld w B (v : Gains) M, Fit T C' ld w → v.Bounds Op.isOra B → Sends Op.isOra B M →
    P T c C' ld B (fun lv => (boxed C' ld lv T c).chance B) v M (calls G w M)
def Hop (v : Gains) (n : ℕ) (left right : ℝ) (b m s : ℕ) : Prop :=
  Near left right (v.hideX 1 n (b / 2 ^ s)) (v.hideE 1 n (b / 2 ^ s) + m ^ 2 / (2 * 2 ^ s))
def Seeds : Prop := Outer fun {G} T c _ _ A v n => Hop v n ((game T c).chance A) ((seeded T c).chance A) G.n G.n 256
def Shell (toEuf : ∀ {G} (T : Signer G), ToEuf T) : Prop := Outer fun {G} T c C' ld A v n => (seeded T c).chance A ≤
  v.collide 1 n (1 / 2 ^ 512) + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((toEuf T).run A)) +
  ∑ r ∈ range (G.W.qG + 1), (boxed C' ld 0 T c).chance ((upper C' ld T r).run A)
def Draws : Prop := Inner fun {G} _ _ _ _ _ b v _ n => b 0 ≤ b 1 + G.W.qRun ^ 2 / 2 ^ 257 ∧ Hop v n (b 1) (b 2) G.W.qRun G.W.qRun 512
def Roles : Prop := Inner fun {G} _ _ _ _ _ b v _ n => Hop v n (b 2) (b 3) G.W.qRun G.W.qRun 512
def Kems (toKem : ∀ {G} (T : Signer G), Win T → PieceSet G → Party G → ToKem T) : Prop := Inner fun {G} T c C' ld B b _ _ _ =>
  b 3 ≤ b 4 + ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run B))
def Names : Prop := Inner fun {G} _ _ _ _ _ b v _ n => Hop v n (b 4) (b 5) G.n (G.n ^ 2 + G.n + 1) 256
def Pads : Prop := Inner fun {G} _ _ _ _ _ b v _ n =>
  Hop v n (b 5) (b 6) (G.n ^ 2) (G.n ^ 2) 512 ∧ Hop v n (b 6) (b 7) (G.n ^ 2) (G.n ^ 2) 512
def Lates : Prop := Inner fun {G} _ _ _ _ _ b v _ n => Hop v n (b 7) (b 8) 1 1 256 ∧ Hop v n (b 8) (b 9) 1 1 384
def Randoms (toPrf : ∀ {G} (T : Signer G), Win T → PieceSet G → Party G → ToPrf T) : Prop := Inner fun {G} T c C' ld B b _ _ _ =>
  b 9 ≤ b 10 + ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run B) ())
def Tosses : Prop := Inner fun {G} _ _ _ _ _ b v _ n => b 10 ≤ b 11 + #G.W.C * v.factor (width G) n (2 ^ 512)
def Opens : Prop := Inner fun {G} _ _ _ _ _ b v M n =>
  b 11 ≤ b 12 + v.factor (width G) n (2 ^ 512) ∧ b 12 ≤ b 13 + (G.W.qRun * M + 1 : ℕ) / 2 ^ 256
def Idles : Prop := Inner fun {G} _ _ _ _ B b _ M _ => Law.Calls (· matches .star _) (B ()) 0 → b 2 ≤ (G.W.qRun * M : ℕ) / 2 ^ 256
def Ends (bottom : ∀ {G} (T : Signer G), PieceSet G → Party G → Bottom T) : Prop := Inner fun T c C' ld B b _ _ _ =>
  b 13 ≤ (dealtGame T c C').chance ((bottom T C' ld).run B)
def Counts : Prop := ∀ G (T : Signer G) C' ld w r, Fit T C' ld w → (upper C' ld T r).Profile Call.isOra Op.isOra id ∧
  (upper C' ld T r).Steps Call.isOra (fun _ => true) (fun _ => True) (work G w)

def hops (G : Setting) : List (ℕ × ℕ × ℕ) := [(G.W.qRun, G.W.qRun, 512), (G.W.qRun, G.W.qRun, 512), (G.n, G.n ^ 2 + G.n + 1, 256),
  (G.n ^ 2, G.n ^ 2, 512), (G.n ^ 2, G.n ^ 2, 512), (1, 1, 256), (1, 1, 384)]
structure Solvers where
  (toEuf : ∀ {G} (T : Signer G), ToEuf T) (toKem : ∀ {G} (T : Signer G), Win T → PieceSet G → Party G → ToKem T)
  (toPrf : ∀ {G} (T : Signer G), Win T → PieceSet G → Party G → ToPrf T) (bottom : ∀ {G} (T : Signer G), PieceSet G → Party G → Bottom T)
def Solvers.toDealt (S : Solvers) (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) := (upper C' ld T r).comp (S.bottom T C' ld)
def Solvers.run (S : Solvers) (T : Signer G) (c : Win T) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (v : Gains) (M n r : ℕ) (x : ℝ) : ℝ :=
  let B := (upper C' ld T r).run A
  (√(x
      + ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((S.toKem T c C' ld).run B))
      + ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((S.toPrf T c C' ld).run B) ()) + (#G.W.C + 1) * v.factor (width G) n (2 ^ 512)
      + G.W.qRun ^ 2 / 2 ^ 257 + (G.W.qRun * M + 1 : ℕ) / 2 ^ 256
      + ((hops G).map fun x => v.hideE 1 n (x.1 / 2 ^ x.2.2) + x.2.1 ^ 2 / (2 * 2 ^ x.2.2)).sum)
    + ((hops G).map fun x => v.hideX 1 n (x.1 / 2 ^ x.2.2)).sum) ^ 2
def Solvers.terms (S : Solvers) (T : Signer G) (c : Win T) (C' : PieceSet G) (ld : Party G) (w : ℕ) (A : Attacker T) (v : Gains) (N : ℕ)
    (x : ℕ → ℝ) : ℝ := let M := calls G w N
  (√(v.collide 1 M (1 / 2 ^ 512) + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((S.toEuf T).run A))
      + ∑ r ∈ range G.W.qG, S.run T c C' ld A (v.under id M) M (calls G w M) r (x r)
      + (√((G.W.qRun * M : ℕ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 + (v.under id M).hideE 1 (calls G w M) (G.W.qRun / 2 ^ 512)
        + G.W.qRun ^ 2 / (2 * 2 ^ 512)) + (v.under id M).hideX 1 (calls G w M) (G.W.qRun / 2 ^ 512)) ^ 2
      + (v.hideE 1 M (G.n / 2 ^ 256) + G.n ^ 2 / (2 * 2 ^ 256))) + v.hideX 1 M (G.n / 2 ^ 256)) ^ 2
def Bound (S : Solvers) : Prop := ∀ G (T : Signer G) c C' ld w A (v : Gains) N, Fit T C' ld w → Pos v →
  v.Bounds Call.isOra A → Sends Call.isOra A N →
  (game T c).chance A ≤ S.terms T c C' ld w A v N fun r => (dealtGame T c C').chance ((S.toDealt T C' ld r).run A)
def Grows (S : Solvers) : Prop := ∀ G (T : Signer G) c C' ld w A (v : Gains) N (x x' : ℕ → ℝ), Pos v →
  (∀ r < G.W.qG, x r ≤ x' r) → S.terms T c C' ld w A v N x ≤ S.terms T c C' ld w A v N x'
def Joins : Prop := ∀ S : Solvers, Tools → Seeds → Shell S.toEuf → Draws → Roles → Kems S.toKem → Names → Pads → Lates →
  Randoms S.toPrf → Tosses → Opens → Idles → Ends S.bottom → Counts → Bound S
end RimeCapped.Keygen.Hops
