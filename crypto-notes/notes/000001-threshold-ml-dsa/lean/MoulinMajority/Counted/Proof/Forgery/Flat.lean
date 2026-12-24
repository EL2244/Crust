import MoulinMajority.Counted.Forgery
import MoulinMajority.Counted.Proof.Programs.LawFlat
open Cost Shared.Gauss MoulinMajority.Counted.Programs
noncomputable section
namespace MoulinMajority.Counted.Forgery
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
open Common (Layer Nothing)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {I α I' Q Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type}

abbrev Low := Fin 1280 → Fin 256
abbrev High := Fin (2 ^ 25 - 1280) → Fin 256
inductive Part | hash | low | high
abbrev Part.Ans : Part → Type | hash => Common.Dig | low => Low | high => High
def Part.bits : Part → ℕ | hash => 512 | low => 10240 | high => 2 ^ 28 - 10240
def Part.law : (p : Part) → PMF p.Ans | hash => unif _ | low => unif _ | high => unif _
abbrev Parts (Z : Type) : Z × Part → Type := fun z => z.2.Ans
def cat (u : Low) (v : High) : Stream := fun i => if h : i.val < 1280 then u ⟨i, h⟩ else v ⟨i - 1280, by omega⟩
def full (z : Z) : Prog (Z × Part) (Parts Z) Stream := cat <$> call (R := Parts Z) (z, .low) <*> call (R := Parts Z) (z, .high)
def short (z : Z) : Prog (Z × Part) (Parts Z) Stream := (cat · 0) <$> call (R := Parts Z) (z, .low)
def funWay : (z : Bool × Fun) → Prog (Fun × Part) (Parts Fun) z.2.Ans
  | (_, .hash y) => call (R := Parts Fun) (.hash y, .hash)
  | (true, .g w y) => full (Fun.g w y) | (true, .prf key w y) => full (Fun.prf key w y)
  | (false, .g w y) => short (Fun.g w y) | (false, .prf key w y) => short (Fun.prf key w y)
def evenWay : (z : Bool × (Fun ⊕ Place)) → Prog ((Fun ⊕ Place) × Part) (Parts (Fun ⊕ Place)) (Programs.Even z.2)
  | (_, .inl (.hash y)) => call (R := Parts (Fun ⊕ Place)) (.inl (.hash y), .hash)
  | (true, .inl (.g w y)) => full (Sum.inl (Fun.g w y)) | (true, .inl (.prf key w y)) => full (Sum.inl (Fun.prf key w y))
  | (true, .inr x) => full (Sum.inr x)
  | (false, .inl (.g w y)) => short (Sum.inl (Fun.g w y)) | (false, .inl (.prf key w y)) => short (Sum.inl (Fun.prf key w y))
  | (false, .inr x) => short (Sum.inr x)
inductive Piece | h (y : Bytes) | a (rho : Shared.Gauss.Key) | tie (rid : Common.Dig) (ω : Omega) (l : Fin 21)
abbrev Piece.Ans : Piece → Type | h _ => Out | a _ => Mat | tie .. => Low
def Piece.law : (z : Piece) → PMF z.Ans | h _ => unif _ | a _ => unif _ | tie .. => unif _
def oraWay : (z : Box.Ora) → Prog Piece Piece.Ans z.Ans
  | .h y => call (Piece.h y) | .a rho => call (Piece.a rho) | .tie rid ω => each 21 fun l => call (Piece.tie rid ω l)
def spot (tag : ℕ) (a w y : Val) (n : ℕ) : ℕ × Val := (1, pair (pair (Val.num tag) (pair a (pair w y))) (Val.num n))
def bytesOf {n : ℕ} (w : Val) : Fin n → Fin 256 := fun i => .ofNat 256 (w.nat / 256 ^ i.val)
def partOf : (p : Part) → Val → p.Ans | .hash => bytesOf | .low => bytesOf | .high => bytesOf
def pieceAt : Piece → ℕ × Val
  | .h y => (1, pair (pair (Val.num 1) (code y)) (Val.num 2048)) | .a rho => (2, code rho)
  | .tie rid ω l => spot 2 (Val.num 0) (code (label "tie")) (code (tieBytes rid ω l)) 10240
def pieceOf : (z : Piece) → Val → z.Ans | .h _ => outOf | .a _ => decode | .tie .. => bytesOf
def funSpot : Fun × Part → ℕ × Val
  | (.hash y, p) => spot 3 (Val.num 0) (Val.num 0) (code y) p.bits | (.g w y, p) => spot 4 (Val.num 0) (code w) (code y) p.bits
  | (.prf key w y, p) => spot 5 (code key) (code w) (code y) p.bits
def evenSpot : (Fun ⊕ Place) × Part → ℕ × Val
  | (.inl f, p) => funSpot (f, p) | (.inr x, p) => spot (6 + x.1) (Val.num x.2.1) (code x.2.2.1) (code x.2.2.2) p.bits

def rowAt (w y : Bytes) : Option (Common.Dig × Omega × Fin 21) :=
  if h : w = label "tie" ∧ ∃ x : Common.Dig × Omega × Fin 21, y = tieBytes x.1 x.2.1 x.2.2 then some h.2.choose else none
def joined (u : Low) (v : High) : ℕ := digits u + digits v * 2 ^ 10240
def answers (hash : Bytes → Prog Q R Out) (expand : Shared.Gauss.Key → Prog Q R Mat) (ora : (z : Piece) → Prog Q R z.Ans)
    (gen : Bytes → Bytes → (p : Part) → Prog Q R p.Ans) (pub : (z : Fun × Part) → Prog Q R z.2.Ans) : (z : Call G) → Prog Q R z.Reply
  | .h y => hash y | .a rho => expand rho | .hash y => pub (.hash y, .hash)
  | .prf key w y => joined <$> pub (.prf key w y, .low) <*> pub (.prf key w y, .high)
  | .g w y => joined <$> (rowAt w y).elim (gen w y .low) (fun x => ora (.tie x.1 x.2.1 x.2.2)) <*> gen w y .high
  | .committee .. | .outside .. | .start .. | .reply .. | .abort _ | .sign .. | .hedge .. | .refused .. => pure none
def cellOf (t : Programs.Shelf G) (w y : Bytes) : Fun ⊕ Place := (t.nameOf w y).elim (.inl (.g w y)) fun c => .inr (2, c, w, y.drop 67)
def heldOf (t : Programs.Shelf G) (w y : Bytes) : Option Stream := (t.nameOf w y).bind fun c => t.held (c, w, y.drop 67)
def partIn (u : Stream) : (p : Part) → p.Ans
  | .hash => fun _ => 0 | .low => fun i => u ⟨i, by omega⟩ | .high => fun i => u ⟨i + 1280, by omega⟩
def shelved (t : Programs.Shelf G) (cell : (z : (Fun ⊕ Place) × Part) → Prog Q R z.2.Ans) (w y : Bytes) (p : Part) : Prog Q R p.Ans :=
  (heldOf t w y).elim (cell (cellOf t w y, p)) fun u => pure (partIn u p)
@[reducible] def flat (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α') (pre : I' → I')
    (ans : L.σ → (z : Call G) → Prog (Q' ⊕ L.Z) (Two R' L.V) z.Reply) : Layer (Party G → Bytes) (Call.Reply (G := G)) α I' R' α' where
  σ := L.σ
  Z := L.Z
  V := L.V
  ν := L.ν
  first i := L.first (pre i)
  host
    | .committee ρ d, s => L.host (.committee ρ d) s | .outside h ct y i j u v, s => L.host (.outside h ct y i j u v) s
    | .start j d, s => L.host (.start j d) s | .reply c u v, s => L.host (.reply c u v) s | .abort c, s => L.host (.abort c) s
    | .sign c d, s => L.host (.sign c d) s | .hedge y n, s => L.host (.hedge y n) s | .refused c o, s => L.host (.refused c o) s
    | .h y, s => (·, s) <$> ans s (.h y) | .a y, s => (·, s) <$> ans s (.a y) | .hash y, s => (·, s) <$> ans s (.hash y)
    | .g w y, s => (·, s) <$> ans s (.g w y) | .prf key w y, s => (·, s) <$> ans s (.prf key w y)
  last := L.last
theorem flat_call (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α') (pre ans) (z : Call G) (h : z.isOra) (s) :
    (flat L pre ans).host z s = (·, s) <$> ans s z := by
  cases z <;> first | rfl | simp [Call.isOra, Call.kind] at h

variable (k : Kit G) (M : ℕ)
abbrev coreL (last : α → State G → Box.X Bool) := limited' (split (core last) Piece.law oraWay) Beneath.isOra (2 ^ 29 * (M + 2)) noBeneath
abbrev safeL := limited' (split (marked (safe k false) heavy) (V' := Parts Fun) (fun z => Part.law z.2) funWay) Linking.Sec.isOra (2 ^ 30 * (M + 2)) noSec
abbrev kemChain (last : α → State G → Box.X Bool) :=
  ((((wireL k M α).comp (vault false (Party G → Bytes) α)).comp (coreL M last)).comp (safeL k M)).comp (manyL k M)
abbrev KemZ := (((Empty ⊕ Empty) ⊕ Piece) ⊕ Fun × Part) ⊕ Empty
abbrev KemV : KemZ → Type := Two (Two (Two (Two Nothing Nothing) Piece.Ans) (Parts Fun)) Nothing
def kemOra (z : Piece) : Prog (Q ⊕ KemZ) (Two R KemV) z.Ans := call (R := Two R KemV) (.inr (.inl (.inl (.inr z))))
def kemFun (z : Fun × Part) : Prog (Q ⊕ KemZ) (Two R KemV) z.2.Ans := call (R := Two R KemV) (.inr (.inl (.inr z)))
def kemAns : (z : Call G) → Prog (Q ⊕ KemZ) (Two R KemV) z.Reply :=
  answers (fun y => kemOra (.h y)) (fun rho => kemOra (.a rho)) kemOra (fun w y p => kemFun (.g w y, p)) kemFun
abbrev kemFlat (last : α → State G → Box.X Bool) := flat (kemChain k M last) (clip k) fun _ => kemAns
def kemAt : KemZ → ℕ × Val := Sum.elim (Sum.elim (Sum.elim (Sum.elim Empty.elim Empty.elim) pieceAt) funSpot) Empty.elim
def kemOf : (z : KemZ) → Val → KemV z
  | .inl (.inl (.inr z)) => pieceOf z | .inl (.inr z) => partOf z.2
  | .inl (.inl (.inl (.inl e))) | .inl (.inl (.inl (.inr e))) | .inr e => e.elim

open MoulinMajority.Reduction
abbrev relayL := limited' (split (marked (relay' k Win) heavier) (V' := Parts (Fun ⊕ Place)) (fun z => Part.law z.2) evenWay) Beneath.isOra
  (2 ^ 19 * (M + 2)) noBeneath
abbrev innerL (G : Setup) := limited' (split (keyFree G.caps) Piece.law oraWay) IdealSigner.Call.isOra (2 ^ 21 * (M + 2)) noBox
abbrev upChain (κ : ℕ) :=
  (((((wireL k M Win).comp (vault true (Party G → Bytes) Win)).comp (relayL k M)).comp (simL M G)).comp (oneL M G κ)).comp (innerL M G)
abbrev keyChain (κ : ℕ) := (upChain k M κ).comp (keyL M G)
abbrev sisChain (κ : ℕ) := (upChain k M κ).comp (sisL M G)
abbrev UpZ := ((((Empty ⊕ Empty) ⊕ (Fun ⊕ Place) × Part) ⊕ Empty) ⊕ Empty) ⊕ Piece
abbrev UpV : UpZ → Type := Two (Two (Two (Two (Two Nothing Nothing) (Parts (Fun ⊕ Place))) Nothing) Nothing) Piece.Ans
section
variable {V : Z → Type}
def upOra (z : Piece) : Prog (Q ⊕ UpZ ⊕ Z) (Two R (Two UpV V)) z.Ans := call (R := Two R (Two UpV V)) (.inr (.inl (.inr z)))
def upCell (z : (Fun ⊕ Place) × Part) : Prog (Q ⊕ UpZ ⊕ Z) (Two R (Two UpV V)) z.2.Ans :=
  call (R := Two R (Two UpV V)) (.inr (.inl (.inl (.inl (.inl (.inr z))))))
def upAns (hash : Bytes → Prog (Q ⊕ UpZ ⊕ Z) (Two R (Two UpV V)) Out) (t : Programs.Shelf G) (rho : Shared.Gauss.Key) (A : Mat) (set : Chain.Cover) :
    (z : Call G) → Prog (Q ⊕ UpZ ⊕ Z) (Two R (Two UpV V)) z.Reply :=
  answers (fun y => (set y).elim (hash y) pure) (fun x => if x = rho then pure A else upOra (.a x)) upOra (shelved t upCell)
    fun z => upCell (.inl z.1, z.2)
end
abbrev keyFlat (κ : ℕ) := flat (keyChain k M κ) id fun s =>
  upAns (fun y => call (R := Two Nothing (Two UpV fun _ : Bytes => Out)) (.inr (.inr y))) s.1.1.1.1.2.2 (rhoOf s.1.2.2.2.1) s.1.2.2.1 s.2.2.set
abbrev sisFlat (κ : ℕ) := flat (sisChain k M κ) id fun s =>
  upAns (fun y => call (R := Two (fun _ : Bytes => Out) (Two UpV Nothing)) (.inl y)) s.1.1.1.1.2.2 (rhoOf s.1.2.2.2.1) s.1.2.2.1 s.2.2.set
def upAt : UpZ → ℕ × Val :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim Empty.elim Empty.elim) evenSpot) Empty.elim) Empty.elim) pieceAt
def upOf : (z : UpZ) → Val → UpV z
  | .inr z => pieceOf z | .inl (.inl (.inl (.inr z))) => partOf z.2
  | .inl (.inl (.inl (.inl (.inl e)))) | .inl (.inl (.inl (.inl (.inr e)))) | .inl (.inl (.inr e)) | .inl (.inr e) => e.elim
def keyAt : UpZ ⊕ Bytes → ℕ × Val := Sum.elim upAt hAt
def keyRead : (z : UpZ ⊕ Bytes) → Val → Two UpV (fun _ => Out) z | .inl z => upOf z | .inr _ => outOf
def sisAt : UpZ ⊕ Empty → ℕ × Val := Sum.elim upAt Empty.elim
def sisOf : (z : UpZ ⊕ Empty) → Val → Two UpV Nothing z | .inl z => upOf z | .inr e => e.elim
end MoulinMajority.Counted.Forgery
