import MoulinMajority.Sealed.OnBytes.Keys.Game
/-! # From the game on bytes with key generation to the process

The relay works as in `OnBytes/Relay`, for the further points too. It first reads the directory and the hash of the committee, and then keeps the names and the public parts of the shares
that parties store. It finds the point that an input names by a choice, so its calls are counted and its work is not. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

variable (T : Site) (pk : Party G → Bytes) (cx : Bytes)
/-- What a call names beside the atoms of OnBytes/Relay: a half, coins or the key of the wide integers, one stream of wide integers, or one late pad. -/
inductive Atom (G : Setup) | whole (x : More G) | wide (seed : Dig) (j : Fin 4) | pad (k rid : Dig) (a b : Party G) (h : Bool)
def Atom.input : Atom G → Option Fun
  | whole x => T.input pk cx x
  | wide seed j => some (wideIn seed j)
  | pad k rid a b h => if (T.setting pk).Names [a, b] then some (padIn k rid a b h) else none
def _root_.MoulinMajority.Sealed.OnBytes.Keys.More.fixes : (x : More G) → x.Ans → ℕ → Option (Fin 256)
  | .half .., y => ((List.ofFn y)[·]?) | .coins .., y => ((List.ofFn y)[·]?) | .source _, y => ((List.ofFn y)[·]?) | .wide _, _ | .pad .., _ => fun _ => none
/-- The private oracles of the relay: a string for each input, and a value for each point. -/
abbrev Own (G : Setup) := (Fun ⊕ Point G) ⊕ More G
abbrev Own.Ans (G : Setup) : Own G → Type := Two (Two Fun.Ans Point.Ans) More.Ans
abbrev Wide (G : Setup) := Oracle G ⊕ Own G
abbrev Wide.Ans (G : Setup) : Wide G → Type := Two (Oracle.Ans G) (Own.Ans G)
abbrev Wides (G : Setup) := Prog (Wide G) (Wide.Ans G)
def below (x : More G) : Wides G x.Ans := .ask (.inl (.inr x)) .ret
def Atom.answer (f : Fun) : Atom G → Wides G f.Ans
  | whole x => do
    let y ← below x
    .ask (.inr (.inl (.inl f))) fun w => .ret (ofBytes f fun k => (x.fixes y k).getD (bytesOf f w k))
  | wide seed j => (fun y => ofBytes f (nth (y j))) <$> below (.wide seed)
  | pad k rid a b h => do
    let y ← below (.pad k rid a b)
    .ask (.inr (.inl (.inl f))) fun w => .ret (ofBytes f (nth (Stream.fill (fun k => bytesOf f w k) (modulus h) fun n => if h then (y n).2.val else (y n).1.val)))
/-- The calls of OnBytes/Relay among these oracles. -/
def widened : (z : Broad G) → Wides G (Broad.Ans G z) | .inl z => .ask (.inl (.inl z)) .ret | .inr c => .ask (.inr (.inl c)) .ret
/-- A further point has bytes that name it. -/
def Site.Reads : More G → Prop | .wide _ => True | .pad _ _ a b => (T.setting pk).Names [a, b] | x => (T.input pk cx x).isSome
def back : (z : Octet G) → Wides G (Octet.Ans G z)
  | .inl (.inr (.inl f)) => if h : ∃ a : Atom G, a.input T pk cx = some f then h.choose.answer f
    else (OnBytes.back (T.setting pk) (.inr (.inl f))).via widened
  | .inl z => (OnBytes.back (T.setting pk) z).via widened
  | .inr x => if T.Reads pk cx x then .ask (.inr (.inr x)) .ret else below x
variable (K : MoulinMajority.Kem)
abbrev Relayed (G : Setup) := Prog (Threshold.Move (RealKem.real K (T.wire (G := G))) ⊕ Own G) (Two Threshold.Move.Reply (Own.Ans G))
def asMove : (z : Wide G) → Relayed T K G (Wide.Ans G z) | .inl z => .ask (.inl (.oracle z)) .ret | .inr c => .ask (.inr c) .ret
abbrev Start (G : Setup) := (types G Unit).Pub × (Party G → Option (RealKem.real K (T.wire (G := G))).State)
/-- The relay. -/
def relay (G : Setup) (α : Type) : Common.Layer (Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) α (Start T K G)
    (Threshold.Move.Reply (S := RealKem.real K (T.wire (G := G)))) α where
  σ := (Party G → Bytes) × Bytes × (Party G → List (Bytes × KeyInfo))
  Z := Own G
  V := Own.Ans G
  ν := laws (laws Fun.law Point.law) More.law
  first x := do
    let pk ← each G.n fun j => (.ask (.inl (.ideal none j)) fun y => .ret (y.getD []) : Relayed T K G Bytes)
    .ask (.inr (.inl (.inl (hashIn "cohort" [T.bytes pk])))) fun cx => .ret (x, pk, List.ofFn cx, fun _ => [])
  host
    | .oracle z, s => (·, s) <$> (back T s.1 s.2.1 z).via (asMove T K)
    | .step i run x, s => do
      let o ← x.elim (pure ∘ .inl) fun b => .inr <$> ((lifted (T.order s.1 s.2.1 (s.2.2 i) b)).via (back T s.1 s.2.1)).via (asMove T K)
      .ask (.inl (.step i run o)) fun y => .ret (y, s.1, s.2.1, update s.2.2 i (s.2.2 i ++ (y.bind fun z => z.1.stored.map (z.1.name, ·)).toList))
    | .corrupt i, s => .ask (.inl (.corrupt i)) fun y => .ret (y, s)
    | .ideal c j, s => .ask (.inl (.ideal c j)) fun y => .ret (y, s)
  last a _ := pure a
end MoulinMajority.Sealed.OnBytes.Keys.Making
