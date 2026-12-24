import Common.Hops.Statement.Solver
import Rime.Proof.OpenSessions.Plan
open Common.Hop
noncomputable section
namespace Rime.Sess
open Classical Finset Shared.Games Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n}
def terms (C' : PieceSet (setting ℓ W)) (c : Win) (v : Gains) (N : ℕ) (B : Player ℓ W) (x : ℝ) : ℝ :=
  let n := work ℓ * (N + 2); let μ : ℝ := seedCount W / 2 ^ 384
  v.collide 1 n (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 384 + seedCount W ^ 2 / 2 ^ 385 +
    (if c = .weak then 0 else ∑ j : Signers W, euf W.identity ((toSigner W.identity j).run ((toForge C').run B))) +
    (√(x + streams W.prf ((toStreams ℓ W (c = .weak)).run ((toTries C').run B) ()) + W.qS * ℓ.K * void ℓ ^ 2 +
      v.factor 1 n (2 ^ 512) + v.hideE 1 n μ) + v.hideX 1 n μ) ^ 2
def Bound : Prop := Each fun ℓ W C' c B => ∀ (v : Gains) N, v.Bounds isOra B → Sends isOra B N →
  (dealtGame (Sig ℓ W) c C').chance B ≤ terms C' c v N B ((triesOpen ℓ W (c = .weak)).chance ((toTries C').run B))
def Rises : Prop := ∀ (ℓ : Line) (W : World ℓ.n) (C' : PieceSet (setting ℓ W)) c (v : Gains) N B x x',
  0 ≤ v.hideX 1 (work ℓ * (N + 2)) (seedCount W / 2 ^ 384) → x ≤ x' → terms C' c v N B x ≤ terms C' c v N B x'
def Codes : Prop := ∀ j, 2 ≤ j → (∀ (ℓ : Line) (W : World ℓ.n), Coded (R' := Tries.Call.Reply (ℓ := ℓ)) isOra Tries.Call.isOra
    (fun t : Cells ℓ W => reads (T := Sig ℓ W)
    (fun x => overlaid (base true) x { Kept.empty with cells := t }) fun y => above (Tries.Call.f (ℓ := ℓ) y)) j) ∧
  ∀ (G : Setting) (T : Signer G), Coded (R' := fun _ : Bytes => Out) (V := Dealt.Ora.Ans (T := T)) Dealt.Call.isOra (fun _ => true)
    (fun _ : Unit => reads (fun x => call (Sum.inr (Dealt.Ora.s x))) fun y => call (Sum.inl y)) j
end Rime.Sess
