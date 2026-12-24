import Common.Hops.Statement.LastCall
import Rime.Estimates.Repair.Proof.KeyGeneration.EndSpec
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Cd
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α : Type}
def glue (y : Dig) (v : Key) : Coin := fun i => if h : i.val < 64 then y ⟨i, h⟩ else v ⟨i - 64, by omega⟩
abbrev Point (G : Setting) := Dig × Party G × Key
abbrev Place (G : Setting) := Dig × (Party G → Key)
abbrev Masks (G : Setting) := Point G ⊕ Unit × Dig
abbrev Masks.Ans : Masks G → Type := SmallRange.Cell (Point G) Dig fun _ : Unit => Key
def Masks.law : (z : Masks G) → PMF z.Ans | .inl _ => unif Dig | .inr _ => unif Key
abbrev Spot (G : Setting) := Masks G ⊕ Bool × Place G
abbrev Spot.Ans : Spot G → Type := Two Masks.Ans fun _ => Key × Dig
abbrev Opened (G : Setting) := Option (Place G × Key × Dig)
abbrev Look (T : Signer G) := Prog (Ora T ⊕ Spot G) (Two Ora.Ans Spot.Ans)
def ora (z : Ora T) : Look T z.Ans := call (Sum.inl z)
def mine (z : Spot G) : Look T z.Ans := call (Sum.inr z)
def head (x : Point G) : Look T Dig := mine (.inl (.inl x))
def mask (y : Dig) : Look T Key := mine (.inl (.inr ((), y)))
def row (tossed : Bool) (a : Place G) : Look T (Key × Dig) := mine (.inr (tossed, a))
def reads (d : Opened G) : (z : Ora T) → Look T z.Ans
  | .h (.coin p j c) => if Honest j then ora (.h (.coin p j c)) else do
      let y ← head (p, j, c); (fun m => glue y (xor c m)) <$> mask y
  | .h (.rho V c) => match d with
    | some (a, r) => if c G.W.h ≠ a.2 G.W.h then row false (V, c)
        else if (V, c) = a then pure r else row true (V, update c G.W.h 0)
    | none => row false (V, c)
  | z => ora z
def openings (cs : Party G → Key) (ds : Party G → Coin) : Look T (Party G → Key) :=
  each G.n fun j => if Honest j then pure (cs j) else xor ((ds j).drop 64 32) <$> mask ((ds j).take 64)
def relist (pid : Dig) (e : Party G → Key) : Look T (Party G → Coin) :=
  each G.n fun j => if Honest j then pure 0 else ora (.h (.coin pid j (e j)))
abbrev Over (T : Signer G) := Prog (Op T ⊕ Spot G) (Two Op.Reply Spot.Ans)
def look (p : Look T α) : Over T α := p.via fun | .inl z => call (Sum.inl (Op.pub z)) | .inr z => call (Sum.inr z)
def relay (x : Op T) : Over T x.Reply := call (Sum.inl x)
def host : (x : Op T) → Dig × Opened G → Over T (x.Reply × Dig × Opened G)
  | .pub z, s => (·, s) <$> look (reads s.2 z)
  | .make m i p b, s => (fun r => (r, if r.isSome then p else s.1, s.2)) <$> relay (.make m i p b)
  | .toss V cs ds, s => do
    let e ← look (openings cs ds)
    match ← relay (.toss V cs (← look (relist s.1 e))) with
    | some k => let x := update e G.W.h k; (fun r => (some k, s.1, some ((V, x), r))) <$> look (ora (.h (.rho V x)))
    | none => pure (none, s)
  | x, s => (·, s) <$> relay x
def digest (T : Signer G) : Layer Unit (Op.Reply (T := T)) (Option Dealt.Output) Unit (Op.Reply (T := T)) (Option Dealt.Output) where
  σ := Dig × Opened G
  Z := Spot G
  V := Spot.Ans
  ν := laws Masks.law fun _ => unif _
  first _ := pure ((), 0, none)
  host := host
  last o _ := pure o
def bottom {G : Setting} (T : Signer G) (C' : PieceSet G) (ld : Party G) : Bottom T := (digest T).comp (Keygen.bottom T C' ld)

def Forms : Prop := Inner fun T c C' ld B b v _ n =>
  b 10 ≤ (boxed C' ld 11 T c).chance ((digest T).run B) + v.factor 1 n (2 ^ 512)
def toll (G : Setting) (v : Gains) (M n : ℕ) : ℝ := v.factor 1 n (2 ^ 512) +
  (v.under (max · 2) ((G.n + 1) * (M + 2))).factor (width G) n (2 ^ 512) + (G.W.qRun * M + 1 : ℕ) / 2 ^ 256
def Closes : Prop := Inner fun {G} T c C' ld B b v M n =>
  b 10 ≤ (dealtGame T c C').chance ((bottom T C' ld).run B) + toll G v M n

variable (C' : PieceSet G) (ld : Party G)
abbrev toDealt (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) := (upper C' ld T r).comp (bottom T C' ld)
def data (s : (bottom T C' ld).σ) : Opened G × Data G := (s.1.2, s.2.1.data)
abbrev Aside (T : Signer G) : Empty ⊕ Spot G ⊕ Ora T ⊕ Cell G → Type := Two Nothing (Two Spot.Ans (Below T))
def readsOf (d : Opened G × Data G) : (x : Call T) →
    Prog (Dealt.Call T ⊕ Empty ⊕ Spot G ⊕ Ora T ⊕ Cell G) (Two Dealt.Call.Reply (Aside T)) x.Reply
  | .ora z => right ((reads d.1 z).via fun | .inl z => right (answerOf ld d.2 z) | .inr z => call (Sum.inr (Sum.inl z)))
  | .name _ => pure () | .start _ | .step .. | .request .. | .away .. => pure none | .recover .. => pure (false, [])
  | .spare .. => pure none | .adopt .. => pure (false, [], [])
def Profiled : Prop := ∀ G (T : Signer G) C' ld w r, Fit T C' ld w → let L := toDealt T C' ld r
  L.Reads Call.isOra Dealt.Call.isOra (data C' ld ·.2) (readsOf ld) (max · 2) ∧
  ∃ Inv, (∀ s, Inv s → (data C' ld s.2).2.Fits ld) ∧
    L.Steps Call.isOra (Sum.elim Dealt.Call.isOra fun _ => true) Inv (3 * work G w * (work G w + 2)) ∧
    L.Steps Call.isOra (onBelow Dealt.Call.isOra) Inv (w + 1) ∧ L.Steps Call.isOra (onBelow (!Dealt.Call.isOra ·)) Inv 1
def Flat : Prop := ∀ G (T : Signer G) (z : Spot G), ∃ (_ : Fintype z.Ans) (_ : Nonempty z.Ans), (digest T).ν z = unif z.Ans

def Xors (Γ : Type) [AddCommGroup Γ] (code : (β : Type) → β → Γ) : Prop :=
  ∀ y c, ∃ b, ∀ m, code Coin (glue y (xor c m)) = b + code Coin (glue y m)
def Sorts : Prop := ∀ G (T : Signer G) ld j, 2 ≤ j → ∀ (Γ : Type) [AddCommGroup Γ] (code : (β : Type) → β → Γ), Xors Γ code →
  ∃ side : (z : _) → Aside T z → Γ,
    ((∀ x : Call T, x.isOra → Injective (code x.Reply)) → ∀ z, Injective (code (Aside T z)) → Injective (side z)) ∧
    Hop.Sorted Call.isOra Dealt.Call.isOra (fun x => code x.Reply) (fun y => code y.Reply) side (readsOf (T := T) ld) j
def XorsMet : Prop := ∀ (Γ : Type) [AddCommGroup Γ] (code : (β : Type) → β → Γ),
  ∃ code' : (β : Type) → β → Γ × (Fin 768 → ZMod 2), Xors _ code' ∧ Injective (code' Coin) ∧
    ∀ β, Injective (code β) → Injective (code' β)
def XorsFail : Prop := (∃ code : (β : Type) → β → ZMod (2 ^ 768), Injective (code Coin)) ∧
  ∀ code : (β : Type) → β → ZMod (2 ^ 768), Injective (code Coin) → ¬ Xors _ code
end Rime.Estimates.Repair.Still.Keygen.Cd
