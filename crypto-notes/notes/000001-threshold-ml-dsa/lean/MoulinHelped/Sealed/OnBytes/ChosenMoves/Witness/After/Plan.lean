import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.RunPlan
import MoulinHelped.Sealed.OnBytes.Keys.Witness.SignsStatement
/-! # The batch and the phase at one process of the new committee: what the table gives and what follows -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.RunSix
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Common.Hop (eval)
open MoulinHelped.Sessions (types holding Mac share Shares)
open MoulinHelped.ByteMove.Six (Tri Sit S1 tb zeros Plain)

/-- The identifier of the batch, and each context of pads. -/
def two : Dig := fun _ => 2
/-- The parts of the task of the batch. The hash of the new committee has the bytes 1, and the name and the hash of the key are 0. -/
def partsB : List Bytes := [text "moulin-h-1", [2], [4], List.ofFn (fun _ => 1 : Dig), counted [1, 2, 3], zeros 64, counted [1, 2, 3], zeros 64, text "sealed"]
/-- The values at the points that party j reads in the batch and the phase. -/
structure Valued (γ : (z : Oracle Tri) → Oracle.Ans Tri z) (h : Oracles) (j : Sit) (T : Table Tri) : Prop where
  ora : ∀ z, γ (.inl z) = h z
  rid : ∀ row : List Dig, row.length = 3 → γ (.inr (.hash (.rid partsB row))) = two
  (view : ∀ a b c, γ (.inr (.hash (.view a b c))) = (0 : Dig)) (next : ∀ a b, γ (.inr (.hash (.next a b))) = (0 : Dig)) (part : ∀ y, γ (.inr (.hash (.part y))) = (0 : Dig))
  (opening : ∀ a b c d, γ (.inr (.hash (.opening a b c d))) = two) (deposit : ∀ a b, γ (.inr (.hash (.deposit a b))) = two) (context : ∀ a b, γ (.inr (.hash (.context a b))) = two)
  nonce : ∀ d p, p < 2 ^ 64 → γ (.inr (.nonce d j p)) = (0 : Dig)
  mark : ∀ k l a b v, γ (.inr (.keyed k (.mark l a b v))) = (0 : Mark)
  echo : ∀ k, ∀ a ∈ S1, ∀ b ∈ S1, ∀ v (x y : Bytes), x.length < 2 ^ 64 → y.length < 2 ^ 64 → γ (.inr (.keyed k (.echo a b v (.inl (x, y))))) = (0 : Mac)
  audit : ∀ r w, γ (.inr (.audit r w)) = (0 : Stream)
  cover : ∀ l s v i, γ (.inr (.cover l s v i)) = (0 : Stream)
  run : ∀ k i, ∃ rk : Dig, γ (.inr (.keyed k (.run two (Sessions.pairOf j i)))) = rk ∧ γ (.inr (.streams rk j i)) = T j i ∧ γ (.inr (.streams rk i j)) = T i j
  dither : ∀ x y z c, ditherAt j (γ (.inr (.dither x y z j c))) = 0
  markHash : ∀ v a b y, γ (.inr (.markHash v a b y)) = (0 : Dig)
  pad : ∀ k, ∀ i ∈ S1, i ≠ j → γ (.inr (.keyed k (.pad two (Sessions.pairOf j i)))) = lane (Sessions.pairOf j i)
/-- The answers to party j, whose pair keys and hedge are 0. -/
def asks (g : (z : Oracle Tri) → Oracle.Ans Tri z) (j : Sit) (x : Want Tri) : x.Ans := eval g (x.real j (fun _ => 0) 0)
/-- What the process a does with the bytes y. -/
def fed (N : Setting Tri Unit) (g : (z : Oracle Tri) → Oracle.Ans Tri z) (j : Sit) (l : Shares Tri) (ar : List (Request (types Tri Unit))) (a : Proc Tri) (y : Feed) :
    Option (Word Tri × Proc Tri) := eval (asks g j) (a.take j N.form l ar (eval (asks g j) (a.reads j N.form l y)))
def first (key : KeyInfo) : Proc Tri := { t := tb key, source := (2 ^ 64 * 2, 0), nonce := 0, parts := partsB }
/-- The strings of an input are short. -/
def Small : Feed → Prop | .reply y | .handed y | .sign _ y | .online _ y => y.length < 2 ^ 60 | .stop => True
/-- A request has four parts. -/
def Whole (y : Feed) : Prop := ∀ k z, y = .sign k z → ∃ a b c d, decodeParts z = some [a, b, c, d]
/-- Nineteen replies of the batch, the request for four rounds and three replies of the phase. Each is taken, none fails, and the words of rounds 1 and 4 give a valid signature. -/
def ProcPart : Prop := ∀ (key : KeyInfo), key.committee = 1 → ∀ (v : Sit → Vals) (c : ℕ → Vals), (∀ j ∈ S1, v j = curve 1 c (Tri.point j)) →
  ∃ (T : Table Tri) (feed : ℕ → Sit → Feed) (St : ℕ → Sit → Proc Tri → Prop) (w₁ w₄ : Sit → Bytes) (σ : Sig), Plain T ∧ (∀ n j, Small (feed n j) ∧ Whole (feed n j)) ∧ (∀ j, St 0 j (first key)) ∧
    (∀ (N : Setting Tri Unit) l ar γ n a, ∀ j ∈ S1, Valued γ Chain.table j T → n < 23 → Admits j l (tb key) → share l (tb key) j = some (v j) →
      (n = 19 → ⟨holding Tri Unit N.level (l.map (·.2.1)) key, (tb key).signers, [], .attempts [0]⟩ ∈ ar) → St n j a →
      a.t = tb key ∧ (∀ w, a.falls j N.form (eval (asks γ j) (a.reads j N.form l (feed n j))) w = false) ∧
      ∃ y b, fed N γ j l ar a (feed n j) = some (y, b) ∧ b.t = tb key ∧ b.rid = two ∧ b.depth ≠ 0 ∧ a.age = n ∧ St (n + 1) j { b with age := a.age + 1 } ∧
        let w := printed j N.form (faceOf b.memory (feed n j).slot) y
        (n = 19 → w = .octets (w₁ j)) ∧ (n = 22 → w = .octets (w₄ j))) ∧
    eval Chain.table (Keys.Making.finish (tb key) key [] (fun _ => []) w₁ w₄) = some σ ∧ (∀ j ∈ S1, w₄ j ≠ List.replicate 7040 0) ∧
    ∀ msg, fixed Chain.table (do KeyOnly.accepts hash 55 (key.pk (← call (Box.Ora.a key.rho))) msg σ) = .pure True
end MoulinHelped.Sealed.OnBytes.RunSix
