import Rime.Model.WantedGame
import Rime.Proof.AdaptiveClaims
import Rime.Proof.FlagsClaims
import Rime.Proof.IdentityClaims
open Rime.Bound Rime.Encoding Rime.Model.Adaptive Rime.Model.Closed Rime.Model.Wanted
noncomputable section
namespace Rime.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime Rime.Model.Closed
variable {ρ : Row} {W : World ρ.n}
abbrev Premise := ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop
def Three (E : Premise → Prop) : Prop :=
  E (fun o A v => Pos v ∧ v.Bounds o A) ∧ E (fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q) ∧
  E fun {I Q α R} o A v => ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h

def FlagsEach (P : Premise) : Prop :=
  EachMasked fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak (v : Gains) N, Rarely W.identity δ → x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Flags.chance x (typed _) k False weak A ≤ onTyped δ d C' ld y weak (Flags.lifted A) v N) ∧
    ∀ w, Flags.Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Flags.chance x (bytes (code w) whole) k False weak A ≤ onBytes δ d C' ld y weak (Flags.lifted A) v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Flags.chance x (both (code w)) k False weak A ≤ onBoth δ d C' ld y weak (Flags.lifted A) v N ∧
      Flags.chance x (both (code w)) k True weak A ≤ onFewest δ d C' ld y weak (Flags.lifted A) v N
def FlagsPrinted : Prop := EachMasked fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak N, Rarely W.identity δ → x.Ok ρ → k.Under W →
  ∀ w, Flags.Wired w → ∀ A out, Sends Sum.isLeft A N →
  Flags.printed x (both (code w)) k True weak A ≤ onFewest δ d C' ld y weak (capped k out (Flags.lifted A)) (Gains.counted k.qH) N
def FlagsClosed : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Capped W →
  ∀ δ d (x : Tests) (k : Counts) weak q N w (A : Flags.Player (both (code w)) (Output ρ W)), Rarely W.identity δ → x.Ok ρ → k.Under W →
    Flags.Wired w → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Model.Closed.size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) d C' ld weak (inner h (Flags.lifted A)) ε (a h)) →
      Flags.chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, (Model.Closed.side ρ W weak ε (a h) + added ρ W N δ ε)) ∧
    ∀ a, Covers d C' ld weak (direct (Flags.lifted A)) ε a → Flags.chance x _ k False weak A ≤ Model.Closed.side ρ W weak ε a + added ρ W N δ ε

def WantEach (P : Premise) : Prop :=
  EachMasked fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) (v : Gains) N, Rarely W.identity δ → x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Wanted.chance x (typed _) k False true A ≤ onTyped δ d C' ld y true (dropped A) v N) ∧
    ∀ w, Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Wanted.chance x (bytes (code w) whole) k False true A ≤ onBytes δ d C' ld y true (dropped A) v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Wanted.chance x (both (code w)) k False true A ≤ onBoth δ d C' ld y true (dropped A) v N ∧
      Wanted.chance x (both (code w)) k True true A ≤ onFewest δ d C' ld y true (dropped A) v N
def WantPrinted : Prop := EachMasked fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) N, Rarely W.identity δ → x.Ok ρ → k.Under W →
  ∀ w, Wired w → ∀ A out, Sends Sum.isLeft A N →
  Wanted.printed x (both (code w)) k True true A ≤ onFewest δ d C' ld y true (capped k out (dropped A)) (Gains.counted k.qH) N
def WantClosed : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Capped W →
  ∀ δ d (x : Tests) (k : Counts) q N w (A : Wanted.Player (both (code w)) (Output ρ W)), Rarely W.identity δ → x.Ok ρ → k.Under W →
    Wired w → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Model.Closed.size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) d C' ld true (inner h (dropped A)) ε (a h)) →
      Wanted.chance x _ k True true A ≤ ∑ h ∈ univ \ W.C, (Model.Closed.side ρ W true ε (a h) + added ρ W N δ ε)) ∧
    ∀ a, Covers d C' ld true (direct (dropped A)) ε a → Wanted.chance x _ k False true A ≤ Model.Closed.side ρ W true ε a + added ρ W N δ ε

def onFull {w : Wire (setting ρ W)} (δ : ℝ) (d : W.identity.Sig) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
    (A : Player (Shake.full (code w)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  Wide.hidden (Shake.spotted v) (30 * calls (setting ρ W) (Share.work ρ) N)
    (onBytes δ d C' ld y weak (Shake.narrowed (code w) A) ((Shake.spotted v).under (· + 1) 0) N)
def Full : Prop := EachMasked fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak (v : Gains) N, Rarely W.identity δ → x.Ok ρ → k.Under W →
  ∀ w : Wire (setting ρ W), Wired w → ∀ A, Pos v → v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
  chance x (Shake.full (code w)) k False weak A ≤ onFull δ d C' ld y weak A v N

open Rime.Model.Adaptive in
def Views (δ : ℝ) (d : W.identity.Sig) (P : View ρ W → Prop) : Prop :=
  P { points ρ W with side := fun cs => onTyped (W := recast W cs) δ d } ∧ ∀ w, Wired w →
    P { Adaptive.strings w with side := fun cs C' ld y weak B => onBytes (W := recast W cs) δ d C' ld y weak B } ∧
    P { cutStrings w with side := fun cs C' ld y weak B => onBytes (W := recast W cs) δ d C' ld y weak B } ∧
    P { Adaptive.streams w with side := fun cs => onFull (W := recast W cs) δ d } ∧
    P { cutStreams w with side := fun cs => onFull (W := recast W cs) δ d }
open Rime.Model.Adaptive in
def AdaptEach (P : Premise) : Prop :=
  ∀ ρ ∈ allowed, ∀ (W : World ρ.n) δ d, Rarely W.identity δ → Views δ d fun V : View ρ W => ∀ (x : Tests) (k : Counts) least weak (y : Choice)
    (v : Gains) N A (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n), y.Ok → x.Ok ρ → k.Under W →
    (∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (C' cs) (ld cs)) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    Adaptive.chance V.face x ρ.t k least weak A ≤
      ∑ cs ∈ pairs W ρ.t least weak, V.side cs (C' cs) (ld cs) y weak (V.reduce x cs A) (v.under id (V.own N)) N
open Rime.Model.Adaptive in
def AdaptPrinted : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) δ d, Rarely W.identity δ → Views δ d fun V : View ρ W =>
  ∀ (x : Tests) (k : Counts) least weak (y : Choice) N A out (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n),
    y.Ok → x.Ok ρ → k.Under W → (∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (C' cs) (ld cs)) → Sends Sum.isLeft A N →
    Adaptive.printed V.face x ρ.t k least weak A ≤ ∑ cs ∈ pairs W ρ.t least weak,
      V.side cs (C' cs) (ld cs) y weak (V.reduce x cs (Adaptive.capped k out A)) ((Gains.counted k.qH).under id (V.own N)) N
def More : Prop := (Three FlagsEach ∧ FlagsPrinted ∧ FlagsClosed) ∧ (Three WantEach ∧ WantPrinted ∧ WantClosed) ∧ Full ∧
  Three AdaptEach ∧ AdaptPrinted
end Rime.Model.Identity
