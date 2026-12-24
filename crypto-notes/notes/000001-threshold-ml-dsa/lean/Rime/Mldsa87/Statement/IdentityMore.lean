import Rime.Mldsa87.Model.WantedGame
import Rime.Mldsa87.Statement.AdaptiveClosed
import Rime.Mldsa87.Statement.IdentityClosed
import Rime.Mldsa87.Statement.IdentityFlags
/-! # Rime at ML-DSA-87: hedged identity keys with wanted attempts and under adaptive corruption -/
open Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.MaskedForm.Model.Adaptive Rime.Mldsa87.MaskedForm.Model.Closed Rime.Mldsa87.MaskedForm.Model.Wanted
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
open Rime.Mldsa87.MaskedForm Rime.Mldsa87.MaskedForm.Model.Closed
variable {ρ : Row} {W : World ρ.n}

/-- The bounds on the weak win with wanted attempts, with the new right sides at the adversary under drop. -/
def WantEach (P : Premise) : Prop :=
  Bound.Each fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) (v : Gains) N, Rarely W.identity δ → x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Wanted.chance x (typed _) k False true A ≤ onTyped δ d C' ld y true (dropped A) v N) ∧
    ∀ w, Wired w → ∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Wanted.chance x (both (code w) whole) k False true A ≤ onBoth δ d C' ld y true (dropped A) v N ∧
      Wanted.chance x (both (code w) whole) k True true A ≤ onFewest δ d C' ld y true (dropped A) v N
/-- The same on both hashes for the win that counts the adversary's calls itself. -/
def WantPrinted : Prop := Bound.Each fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) N, Rarely W.identity δ → x.Ok ρ → k.Under W →
  ∀ w, Wired w → ∀ whole A out, Sends Sum.isLeft A N →
  Wanted.printed x (both (code w) whole) k True true A ≤ onFewest δ d C' ld y true (capped k out (dropped A)) (Gains.counted k.qH) N
/-- The bound with numbers of Rime.Mldsa87.Statement.IdentityClosed, for the weak win with wanted attempts and a classical
adversary on both hashes. -/
def WantClosed : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Capped W →
  ∀ δ d (x : Tests) (k : Counts) q N w whole (A : Wanted.Player (both (code w) whole) (Output ρ W)), Rarely W.identity δ → x.Ok ρ → k.Under W →
    Wired w → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Closed.size ρ W whole q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) d C' ld true (inner h (dropped A)) ε (a h)) →
      Wanted.chance x _ k True true A ≤ ∑ h ∈ univ \ W.C, (Closed.side ρ W true ε (a h) + added ρ W N δ ε)) ∧
    ∀ a, Covers d C' ld true (direct (dropped A)) ε a → Wanted.chance x _ k False true A ≤ Closed.side ρ W true ε a + added ρ W N δ ε

open Rime.Mldsa87.MaskedForm.Model.Adaptive in
/-- The views of Rime.Mldsa87.Statement.Adaptive, with the new right sides. -/
def Views (δ : ℝ) (d : W.identity.Sig) (P : View ρ W → Prop) : Prop :=
  P { points ρ W with side := fun cs => onTyped (W := recast W cs) δ d } ∧ ∀ w, Wired w →
    P { Adaptive.streams w with side := fun cs C' ld y weak B => onBoth (W := recast W cs) δ d C' ld y weak B } ∧
    P { cutStreams w with side := fun cs C' ld y weak B => onBoth (W := recast W cs) δ d C' ld y weak B }
open Rime.Mldsa87.MaskedForm.Model.Adaptive in
/-- The bounds under adaptive corruption, with the new right sides. -/
def AdaptEach (P : Premise) : Prop :=
  ∀ ρ ∈ allowed, ∀ (W : World ρ.n) δ d, Rarely W.identity δ → Views δ d fun V : View ρ W => ∀ (x : Tests) (k : Counts) least weak (y : Choice)
    (v : Gains) N A (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n), y.Ok → x.Ok ρ → k.Under W →
    (∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (C' cs) (ld cs)) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    Adaptive.chance V.face x ρ.t k least weak A ≤
      ∑ cs ∈ pairs W ρ.t least weak, V.side cs (C' cs) (ld cs) y weak (V.reduce x cs A) (v.under id (V.own N)) N
open Rime.Mldsa87.MaskedForm.Model.Adaptive in
/-- The same for the win that counts the adversary's calls itself. -/
def AdaptPrinted : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) δ d, Rarely W.identity δ → Views δ d fun V : View ρ W =>
  ∀ (x : Tests) (k : Counts) least weak (y : Choice) N A out (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n),
    y.Ok → x.Ok ρ → k.Under W → (∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (C' cs) (ld cs)) → Sends Sum.isLeft A N →
    Adaptive.printed V.face x ρ.t k least weak A ≤ ∑ cs ∈ pairs W ρ.t least weak,
      V.side cs (C' cs) (ld cs) y weak (V.reduce x cs (Adaptive.capped k out A)) ((Gains.counted k.qH).under id (V.own N)) N
open Rime.Mldsa87.MaskedForm.Model.Adaptive in
/-- The bound with numbers of Rime.Mldsa87.Statement.AdaptiveClosed, at the hedged advantages. Each side grows by added, a
term of Rime.Mldsa87.Statement.IdentityClosed. -/
def AdaptClosed : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Capped W →
  ∀ δ (d : W.identity.Sig) (x : Tests) (k : Counts) least weak q N w whole (A : Adaptive.Player (both (code w) whole) (Output ρ W))
    (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n), Rarely W.identity δ → x.Ok ρ → k.Under W → Wired w →
    (∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (C' cs) (ld cs)) → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N →
    let ε := eps (Closed.size ρ W true (q + ownCalls ρ N) N)
    ∀ a : Guess ρ → Advantages, (∀ cs ∈ pairs W ρ.t least weak,
      Covers (W := recast W cs) d (C' cs) (ld cs) weak (guessedInner x cs A) ε (a cs)) →
      Adaptive.chance (both (code w) whole) x ρ.t k least weak A ≤
        ∑ cs ∈ pairs W ρ.t least weak, (Closed.side ρ W weak ε (a cs) + added ρ W N δ ε)
/-- The claims together. -/
def More : Prop := (Three WantEach ∧ WantPrinted ∧ WantClosed) ∧ Three AdaptEach ∧ AdaptPrinted ∧ AdaptClosed
end Rime.Mldsa87.MaskedForm.Model.Identity
