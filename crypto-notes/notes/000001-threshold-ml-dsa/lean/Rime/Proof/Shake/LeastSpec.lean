import Rime.Proof.Shake.Spec
open Rime.Bound Rime.Encoding Rime.Model
noncomputable section
namespace Rime.Shake.Least
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n} {σ VK α : Type}

section
variable (h : Fin ρ.n)
def moveReply : Reply ρ W σ → Reply ρ (Model.counting W h) σ
  | .one e => .one e | .two e => .two fun j => (⟨(e j).1.ek, (e j).1.coin⟩, (e j).2)
  | .three e l => .three (fun j => moveThird h (e j)) l | .four e => .four e
def moveRec (r : Rec ρ W σ) : Rec ρ (Model.counting W h) σ := ⟨r.V, ⟨r.pub.rho, r.pub.sid, r.pub.ids, r.pub.img⟩, r.seals⟩
def backSent : Sent ρ (Model.counting W h) σ → Sent ρ W σ
  | .one e => .one e | .two e => .two (⟨e.1.ek, e.1.coin⟩, e.2)
  | .three e l => .three ⟨e.tags, e.rootId, e.pairIds, e.sessionKey, e.images⟩ l | .four op => .four op
  | .sealed vw pub s => .sealed vw ⟨pub.rho, pub.sid, pub.ids, pub.img⟩ s
def moveMove : Move ρ W σ → Move ρ (Model.counting W h) σ
  | .name p => .name ⟨p.name, p.keys⟩ | .start i => .start i | .deliver m r => .deliver m (moveReply h r)
  | .recover i r => .recover i (moveRec h r) | .ack i gid => .ack i gid | .request m y => .request m (moveReq h y)
def backReply : (y : Move ρ W σ) → (moveMove h y).Reply → y.Reply
  | .name _, r | .recover .., r | .ack .., r => r
  | .start _, r | .deliver .., r => Option.map (backSent h) r
  | .request _ .offer, r | .request _ (.commit ..), r | .request _ (.reveal ..), r | .request _ (.sign ..), r => r
variable {w : Wire (setting ρ W)}
def moved (A : Player ρ W σ (code w).L) : Player ρ (Model.counting W h) σ (code (wire h w)).L := fun vk =>
  (fun f => ⟨moveRec h f.record, f.ctx, f.msg, f.sig⟩) <$> (A vk).via fun
    | .inl z => call (Sum.inl z)
    | .inr y => backReply h y <$> call (Sum.inr (moveMove h y))
def carried (S : Coded (code w).L W.identity.VK σ) : Coded (code (wire h w)).L (Model.counting W h).identity.VK σ := S
end
def Union : Prop := ∀ (ρ : Row) (W : World ρ.n) (σ : Type) (w : Wire (setting ρ W)) (S : Coded (code w).L W.identity.VK σ)
    (A : Player ρ W σ (code w).L),
  (∀ x k weak, (game x (code w) S k True weak).chance A ≤
    ∑ h ∈ univ \ W.C, (game x (code (wire h w)) (carried h S) k False weak).chance (moved h A)) ∧
  ∀ h, (Wired w → Wired (wire h w)) ∧ (∀ c, S.Ok c → (carried h S).Ok c) ∧
    (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (moved h A)) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (moved h A) N

section
variable {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Wire (setting ρ (marked W₀ lab σ))} (S : Coded (code w).L VK σ) (c : ℕ)
def fewest (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
    (A : Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W₀.C, side (W₀ := Model.counting W₀ h) (lab := lab) (w := wire h w) (carried h S) c C' ld y weak (moved h A) v N
end
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (x : Tests) (k : Model.Counts) weak
    (v : Gains) N A, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    (game x (code w) S k True weak).chance A ≤ fewest S c C' ld y weak A v N
def Fewest : Prop := (Each fun o A v => Pos v ∧ v.Bounds o A) ∧ (Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q) ∧
  Each fun {I Q α R} o A v =>
    ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h

section
variable (x : Tests) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) (k : Model.Counts) (least : Prop) (weak : Bool)
def counting : Game (Keys ρ W) (Replies ρ W σ C.L) (Output ρ W σ × ℕ) :=
  .on (law C.L) (opening C S) (host x C S) fun f s => (· && decide (f.2 ≤ k.qH)) <$> final C S k least weak f.1 s
def printed (A : Player ρ W σ C.L) : ℝ := (counting x C S k least weak).chance fun vk =>
  (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0
end
def capped {L : ℕ} (k : Model.Counts) (d : Output ρ W σ) (A : Player ρ W σ L) : Player ρ W σ L :=
  fun vk => Roster.Core.cut Sum.isLeft d (A vk) k.qH
def Printed : Prop := Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (x : Tests)
    (k : Model.Counts) weak N A d, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → Sends Sum.isLeft A N →
  printed x (code w) S k True weak A ≤ fewest S c C' ld y weak (capped k d A) (Gains.counted k.qH) N
def Claims : Prop := Union ∧ Fewest ∧ Printed
end Rime.Shake.Least
