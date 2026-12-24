import Rime.BoundSessions.Proof.Agreement.Game
import Rime.BoundSessions.Proof.Agreement.KeyBox
import Rime.BoundSessions.Proof.Agreement.OldDealt
import Rime.BoundSessions.Proof.KeyGeneration.Plan
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Fit Hop Pos alone calls hops width)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Bottom Caller Cell Cell.law Counts Op Op.isOra ToEuf ToKem ToPrf W answer₁ base cell claim upper)
end Rime.BoundSessions.Agreement.Keygen
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G}

def seeded (T : Signer G) (c : Event) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (laws Ora.law Cell.law) (V := Below T)
    (do let xi ← each G.n fun i => if Honest i then some <$> cell (T := T) (.seed i .host) else pure none
        let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
        pure (vk, (⟨0, vk, none, [], [], [], fun _ => T.empty, []⟩ : State T)))
    answer₁ fun f s => Hop.raise ((game T c).last f s) |>.via base

def Outer (P : ∀ {G} (T : Signer G) (_ : Event) (_ : PieceSet G) (_ : Party G) (_ : Attacker T) (_ : Gains) (_ : ℕ), Prop) : Prop :=
  ∀ G (T : Signer G) c C' ld w A (v : Gains) N, Fit T C' ld w → v.Bounds Call.isOra A → Sends Call.isOra A N → P T c C' ld A v (calls G w N)
def Inner (P : ∀ {G} (T : Signer G) (_ : Event) (_ : PieceSet G) (_ : Party G) (_ : Caller T) (_ : ℕ → ℝ) (_ : Gains) (_ _ : ℕ), Prop) : Prop :=
  ∀ G (T : Signer G) c C' ld w B (v : Gains) M, Fit T C' ld w → v.Bounds Op.isOra B → Sends Op.isOra B M →
    P T c C' ld B (fun lv => (boxed C' ld lv T c).chance B) v M (calls G w M)
def Seeds : Prop := Outer fun {G} T c _ _ A v n => Hop v n ((game T c).chance A) ((seeded T c).chance A) G.n G.n 256
def Shell (toEuf : ∀ {G} (T : Signer G), ToEuf T) : Prop := Outer fun {G} T c C' ld A v n => (seeded T c).chance A ≤
  v.collide 1 n (1 / 2 ^ 512) + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((toEuf T).run A)) +
  ∑ r ∈ range (G.W.qG + 1), (boxed C' ld 0 T c).chance ((upper C' ld T r).run A)
def Draws : Prop := Inner fun {G} _ _ _ _ _ b v _ n => b 0 ≤ b 1 + G.W.qRun ^ 2 / 2 ^ 257 ∧ Hop v n (b 1) (b 2) G.W.qRun G.W.qRun 512
def Roles : Prop := Inner fun {G} _ _ _ _ _ b v _ n => Hop v n (b 2) (b 3) G.W.qRun G.W.qRun 512
def Kems (toKem : ∀ {G} (T : Signer G), Event → PieceSet G → Party G → ToKem T) : Prop := Inner fun {G} T c C' ld B b _ _ _ =>
  b 3 ≤ b 4 + ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run B))
def Names : Prop := Inner fun {G} _ _ _ _ _ b v _ n => Hop v n (b 4) (b 5) G.n (G.n ^ 2 + G.n + 1) 256
def Pads : Prop := Inner fun {G} _ _ _ _ _ b v _ n =>
  Hop v n (b 5) (b 6) (G.n ^ 2) (G.n ^ 2) 512 ∧ Hop v n (b 6) (b 7) (G.n ^ 2) (G.n ^ 2) 512
def Lates : Prop := Inner fun {G} _ _ _ _ _ b v _ n => Hop v n (b 7) (b 8) G.W.qRun G.W.qRun 256 ∧ Hop v n (b 8) (b 9) 1 1 384
def Randoms (toPrf : ∀ {G} (T : Signer G), Event → PieceSet G → Party G → ToPrf T) : Prop := Inner fun {G} T c C' ld B b _ _ _ =>
  b 9 ≤ b 10 + ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run B) ())
def Tosses : Prop := Inner fun {G} _ _ _ _ _ b v _ n => b 10 ≤ b 11 + #G.W.C * v.factor (width G) n (2 ^ 512)
def Opens : Prop := Inner fun {G} _ _ _ _ _ b v M n =>
  b 11 ≤ b 12 + v.factor (width G) n (2 ^ 512) ∧ b 12 ≤ b 13 + (G.W.qRun * M + 1 : ℕ) / 2 ^ 256
def Idles : Prop := Inner fun {G} _ _ _ _ B b _ M _ => Law.Calls (· matches .star _) (B ()) 0 → b 2 ≤ (G.W.qRun * M : ℕ) / 2 ^ 256
def Ends (bottom : ∀ {G} (T : Signer G), PieceSet G → Party G → Bottom T) : Prop := Inner fun T c C' ld B b _ _ _ =>
  b 13 ≤ (dealt T c C').chance ((bottom T C' ld).run B)

structure Solvers where
  (toEuf : ∀ {G} (T : Signer G), ToEuf T) (toKem : ∀ {G} (T : Signer G), Event → PieceSet G → Party G → ToKem T)
  (toPrf : ∀ {G} (T : Signer G), Event → PieceSet G → Party G → ToPrf T) (bottom : ∀ {G} (T : Signer G), PieceSet G → Party G → Bottom T)
def Solvers.toDealt (S : Solvers) (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) := (upper C' ld T r).comp (S.bottom T C' ld)
def Solvers.run (S : Solvers) (T : Signer G) (c : Event) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (v : Gains) (M n r : ℕ) (x : ℝ) : ℝ :=
  let B := (upper C' ld T r).run A
  (√(x
      + ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((S.toKem T c C' ld).run B))
      + ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((S.toPrf T c C' ld).run B) ()) + (#G.W.C + 1) * v.factor (width G) n (2 ^ 512)
      + G.W.qRun ^ 2 / 2 ^ 257 + (G.W.qRun * M + 1 : ℕ) / 2 ^ 256
      + ((hops G).map fun x => v.hideE 1 n (x.1 / 2 ^ x.2.2) + x.2.1 ^ 2 / (2 * 2 ^ x.2.2)).sum)
    + ((hops G).map fun x => v.hideX 1 n (x.1 / 2 ^ x.2.2)).sum) ^ 2
def Solvers.terms (S : Solvers) (T : Signer G) (c : Event) (C' : PieceSet G) (ld : Party G) (w : ℕ) (A : Attacker T) (v : Gains) (N : ℕ)
    (x : ℕ → ℝ) : ℝ := let M := calls G w N
  (√(v.collide 1 M (1 / 2 ^ 512) + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((S.toEuf T).run A))
      + ∑ r ∈ range G.W.qG, S.run T c C' ld A (v.under id M) M (calls G w M) r (x r)
      + (√((G.W.qRun * M : ℕ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 + (v.under id M).hideE 1 (calls G w M) (G.W.qRun / 2 ^ 512)
        + G.W.qRun ^ 2 / (2 * 2 ^ 512)) + (v.under id M).hideX 1 (calls G w M) (G.W.qRun / 2 ^ 512)) ^ 2
      + (v.hideE 1 M (G.n / 2 ^ 256) + G.n ^ 2 / (2 * 2 ^ 256))) + v.hideX 1 M (G.n / 2 ^ 256)) ^ 2
def Bound (S : Solvers) : Prop := ∀ G (T : Signer G) c C' ld w A (v : Gains) N, Fit T C' ld w → Pos v →
  v.Bounds Call.isOra A → Sends Call.isOra A N →
  (game T c).chance A ≤ S.terms T c C' ld w A v N fun r => (dealt T c C').chance ((S.toDealt T C' ld r).run A)
def Grows (S : Solvers) : Prop := ∀ G (T : Signer G) c C' ld w A (v : Gains) N (x x' : ℕ → ℝ), Pos v →
  (∀ r < G.W.qG, x r ≤ x' r) → S.terms T c C' ld w A v N x ≤ S.terms T c C' ld w A v N x'
def Joins : Prop := ∀ S : Solvers, Tools → Seeds → Shell S.toEuf → Draws → Roles → Kems S.toKem → Names → Pads → Lates →
  Randoms S.toPrf → Tosses → Opens → Idles → Ends S.bottom → Counts → Bound S
end Rime.BoundSessions.Agreement.Keygen
