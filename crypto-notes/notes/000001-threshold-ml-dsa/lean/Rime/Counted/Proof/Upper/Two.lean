import Rime.Counted.Proof.Protocol.Two
import Rime.Counted.Proof.Upper.Tool
open Common Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Protocol
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {c c' c'' c₁ c₂ c₃ c₄ : Code} {a a' b k m n n' n'' n₁ n₂ n₃ n₄ s : ℕ}
  {α β : Type} {J : Port (Keygen.Op x.T) Keygen.Op.Reply} [U : Under J θ φ] [L : Lends E x φ] {p : Description x.G} {i j : Party x.G}

def viewTwo (p : Description x.G) (i : Party x.G) (V : Dig) (e₁ : Party x.G → FirstEntry) (mine : SecondEntry x.G × Shake.Mark Bytes)
    (e : Party x.G → SecondEntry x.G × Shake.Mark Bytes) : Y x.T Dig := do
  let pid ← H (.description p); test (e i = mine)
  all (others i) fun j => do
    let d ← Shake.roundDigest V j (e j).1; test (x.G.W.identity.verify (p.keys j) (context "round") d.bytes (e j).2)
  test (∀ j, x.k.valid (e j).1.ek)
  all (parties x.G) fun j => do let d : Dig ← H (.coin pid j (e j).1.coin); test (d = (e₁ j).coin)
  view V 2 fun j => .two (e j).1
abbrev rounds (b : ℕ) : _root_.Cost.Rep (Party x.G → SecondEntry x.G × Shake.Mark Bytes) := listed (both (sized 12805) (sized b))
def viewTwoP (x : Caps) : Price := { a := 166200, β := 6, call := 20, long := 1, bit := 127000, μ := 5 }
theorem viewTwo_made (x : Caps) : Made 1290 fun c => Given x fun E φ θ δ _ => ∀ (p : Description x.G) i V e₁ a s e t u w o y q z
    [Has (named θ φ) p t] [Has (sized 4) i u] [Has (sized 514) V w] [Has (listed one) e₁ o] [Has (sized 12805) a y] [Has Protocol.mark s q]
    [Has (rounds φ.β) e z], _root_.Cost.Ex E δ (textPort θ φ) (pair (pair (pair t (pair u w)) (pair o y)) (pair q z))
      (viewTwo p i V e₁ (a, s) e).run (maybe (sized 514)) c ((viewTwoP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U p i V e₁ a s e t u w o y q z _ _ _ _ _ _ _ => ?_, ?_⟩
  · unfold viewTwo
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply bindI; intro pid; apply testI; intro _; apply bindI; intro _; apply testI; intro _; apply bindI; intro _
      exact inferInstance
    rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [viewTwoP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def sendTo (i : Party x.G) (m : ℕ) (V : Dig) (j : Party x.G) (ek : B 1568) (y : List Key) : W x.T ((B 1568 × List Key) × Dig × Dig) :=
  if Honest j then (fun r : Parcel x.G × Dig => (r.1, r.2, (0 : Dig))) <$> OptionT.mk (call (Op.send i j V y))
  else text i m do
    let k : Key ← H (.draw 0 V (.m (number j) ek)); let z : B 1568 × Key ← pure (x.k.enc ek k)
    let s : Dig ← H (.pair z.2 V (number i) (number j) z.1); let pad : Fin x.G.width → Key ← H (.pad s); let h ← pure (hide y pad)
    let d : Dig ← H (.tag s h); let g : Dig ← H (.give s); pure ((z.1, h), d, g)
abbrev certifiedTo : _root_.Cost.Rep ((B 1568 × List Key) × Dig × Dig) := both (sized 16433) (both (sized 514) (sized 514))
def sendP (x : Caps) : Price := { a := 30300 + 131000 * hold x, op := 1, call := 4, bit := 30100, μ := 1, big := 1 }
theorem send_made (x : Caps) : Made 3440 fun c => Given x fun E φ θ δ J => ∀ (i : Party x.G) m V j ek y t u w o q z
    [Has (sized 4) i t] [Has (sized 301) m u] [Has (sized 514) V w] [Has (sized 4) j o] [Has (sized 12546) ek q] [Has (many (sized 258) (hold x)) y z],
    _root_.Cost.Ex E δ J (pair (pair t (pair u w)) (pair o (pair q z))) (sendTo i m V j ek y).run (maybe certifiedTo) c ((sendP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U i m V j ek y t u w o q z _ _ _ _ _ _ => ?_, ?_⟩
  · unfold sendTo
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply iteI
      · intro _; apply mapThen; apply bindI; intro r; exact endI
      intro _; apply textOf
      apply bindI; intro k; apply holdI (both (sized 12546) (sized 258)); intro z; apply bindI; intro s; apply bindI; intro pad
      apply holdI (many (sized 258) (hold x)); intro h; apply bindI; intro d; apply bindI; intro g
      exact done (evBoth (small Field.out (by have := hold_le (x := x); omega)) inferInstance)
    rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [sendP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

def imagesOf (i : Party x.G) (m : ℕ) (V : Dig) (A : Mat) (l : List (Fin 64 × Pair)) : W x.T (Option (Dig × List Wide)) :=
  (pure (l.map fun y => asCode (Common.image A y.2)) : W x.T _) >>= fun ims =>
  if i = x.dl then some <$> OptionT.mk (call (Op.image V ims)) else if dealtBy i = [] then pure none else text i m do
    let si : Seed ← H (.dealDraw 0 (.opening V)); let z : Dig × (Fin (dealtBy i).length → Wide) ← H (.image V i si)
    pure (some (z.1, List.zipWith (fun y z => asCode (Wide.xor y z)) (ims.map fun y => asCode (Wide.of y)) (List.ofFn z.2)))
def imagesP (x : Caps) : Price := { a := 325000000 * hold x, req := 1, call := 1, op := 1, bit := 1960, big := 1 }
theorem images_made (x : Caps) : Made 8890 fun c => Given x fun E φ θ δ J => ∀ (i : Party x.G) m V A l t u w o q
    [Has (sized 4) i t] [Has (sized 301) m u] [Has (sized 514) V w] [Has (sized 192073) A o] [Has (many (both (sized 10) (pairs 9)) (hold x)) l q],
    _root_.Cost.Ex E δ J (pair (pair t (pair u w)) (pair o q)) (imagesOf i m V A l).run (maybe (Protocol.images 10)) c ((imagesP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U i m V A l t u w o q _ _ _ _ _ => ?_, ?_⟩
  · unfold imagesOf
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply holdI (many six (hold x)); intro ims; apply iteI
      · exact fun _ => inferInstance
      intro _; apply iteI
      · exact fun _ => endI
      intro _; apply textOf; apply bindI; intro si; apply bindI; intro z; exact sub (done inferInstance)
    rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [imagesP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
