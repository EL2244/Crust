import Rime.Proof.Claims
import Rime.Proof.Shake.Down
/-! # Rime: the identity scheme as code on both functions

The identity scheme calls SHAKE256 and SHAKE128 of the game. The premise Ok says that it draws nothing, that each
algorithm makes at most c calls, and that a public key is computed with no input of SHAKE256 of 128 bytes or more. The
map lab from seeds to keys is a device of the reduction, and Shows asks that the bytes of such a key begin with its
seed. A seed followed by zeros meets this. For an encoding of keys in which some 32 bytes begin no key, the claims say
nothing. The bounds are on the win with no cap on calls, for the runs of the party h. The term for identity keys
stands twice, in a game that holds both functions and lets the forger name rnd. The hashes inside ML-KEM-1024 stay off
the two functions. There is no strong win and no form with numbers. -/
open Rime.Bound Rime.Encoding Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {σ VK : Type}

def long : Hash → Bool | .inr y => 128 ≤ y.length | .inl _ => false
def Coded.Each {L : ℕ} (S : Coded L VK σ) (P : ∀ {β : Type}, Code L β → Prop) : Prop :=
  (∀ xi, P (S.key xi)) ∧ (∀ xi c m rnd, P (S.sign xi c m rnd)) ∧ ∀ vk c m s, P (S.verify vk c m s)
structure Coded.Ok {L : ℕ} (S : Coded L VK σ) (c : ℕ) : Prop where
  (plain : S.Each Drawless) (costs : S.Each fun p => Law.Calls (fun _ => true) p c) (short : ∀ xi, Law.Calls long (S.key xi) 0)
/-- The bytes of the key lab xi begin with the seed xi. -/
def Shows (e : VK → Bytes) (lab : Key ↪ VK) : Prop := ∀ xi, seedOf e (lab xi) = xi
/-- The premises on the scheme and on the map lab. -/
structure Coded.Ready {L : ℕ} (S : Coded L VK σ) (c : ℕ) (e : VK → Bytes) (lab : Key ↪ VK) : Prop extends S.Ok c where
  shows : Shows e lab
def Always (P : ∀ (ρ : Row) (W₀ : World ρ.n) (VK σ : Type) (lab : Key ↪ VK) (w : Wire (setting ρ (marked W₀ lab σ)))
    (_ : Coded (code w).L VK σ) (_ : ℕ), Prop) : Prop :=
  ∀ ρ ∈ allowed, ∀ W₀ VK σ lab w S c, Wired w → S.Ready c w.vk lab → P ρ W₀ VK σ lab w S c

section
variable {W : World ρ.n}
def fixedScheme (W : World ρ.n) (L : ℕ) : Coded L W.identity.VK W.identity.Sig :=
  ⟨fun xi => pure (W.identity.gen xi).1, fun xi c m rnd => pure (W.identity.sign (W.identity.gen xi).2 c m rnd), fun vk c m s => pure (W.identity.verify vk c m s)⟩
def sameReply : Reply ρ W W.identity.Sig → Rime.Reply (setting ρ W)
  | .one e => .one e | .two e => .two e | .three e l => .three e l | .four e => .four e
def sameRec (r : Rec ρ W W.identity.Sig) : RecoveryData (setting ρ W) := ⟨r.V, r.pub, r.seals⟩
def sameSent : Model.Message ρ W → Sent ρ W W.identity.Sig
  | .one e => .one e | .two e => .two e | .three e l => .three e l | .four e => .four e | .certification vw pub s => .sealed vw pub s
def sameMove : Move ρ W W.identity.Sig → Model.Move ρ W
  | .name p => .name p | .start i => .start i | .deliver m r => .deliver m (sameReply r) | .recover i r => .recover i (sameRec r)
  | .ack i gid => .ack i gid | .request m y => .request m y
def sameBack : (y : Move ρ W W.identity.Sig) → (sameMove y).Reply → y.Reply
  | .name _, r | .recover .., r | .ack .., r | .request .., r => r | .start _, r | .deliver .., r => Option.map sameSent r
def same (C : Whole.Coding (signer ρ W)) (A : Player ρ W W.identity.Sig C.L) : Model.Player (full C) (Model.Output ρ W) := fun vk =>
  (fun f => ⟨sameRec f.record, f.ctx, f.msg, f.sig⟩) <$> (A vk).via fun
    | .inl z => call (Sum.inl z) | .inr y => sameBack y <$> call (Sum.inr (sameMove y))
end
def Covers : Prop := ∀ (ρ : Row) (W : World ρ.n) (C : Whole.Coding (signer ρ W)) x k least weak A,
  (game x C (fixedScheme W C.L) k least weak).chance A = chance x (full C) k least weak (same C A)

def own (ρ : Row) (c N : ℕ) : ℕ := (ρ.n + 1) * (c + 4) * (N + 2)
def stray (W : World ρ.n) (c : ℕ) (v : Gains) (N : ℕ) : ℝ :=
  2 * max 0 ((v.under id (own ρ c N)).search 1 ((work (setting ρ W) (Share.work ρ) + ρ.n * c) * (2 * N + 2)) (1 / 2 ^ 512))
def Tied : Prop := Always fun _ W₀ _ σ lab w S c => ∀ x k least weak A (v : Gains) N, v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
  (game x (code w) S k least weak).chance A ≤ chance x (full (code w)) k least weak ((lift (code w) S).run A) +
    stray (marked W₀ lab σ) c v N
def Passed : Prop := Always fun ρ _ _ _ _ w S c => ∀ A (v : Gains) N, Sends Sum.isLeft A N →
  (v.Bounds Sum.isLeft A → (v.under id (own ρ c N)).Bounds Sum.isLeft ((lift (code w) S).run A)) ∧
  Sends Sum.isLeft ((lift (code w) S).run A) N
section
variable {W : World ρ.n} {w : Wire (setting ρ W)}
def spotted (v : Gains) : Gains := v.under (max · 1) 0
def onFull (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (y : Choice) (weak : Bool) (A : Model.Player (full (code w)) (Model.Output ρ W))
    (v : Gains) (N : ℕ) : ℝ := Wide.hidden (spotted v) (30 * calls (setting ρ W) (Share.work ρ) N)
  (onBytes C' ld y weak (narrowed (code w) A) ((spotted v).under (· + 1) 0) N)
def typedOf (A : Model.Player (full (code w)) (Model.Output ρ W)) : Rime.Attacker (signer ρ W) :=
  (Whole.toTyped (code w) true).run ((toBytes (code w) true).run ((Model.down ρ W _).run (narrowed (code w) A)))
end
def Full : Prop := EachMasked fun ρ W C' ld y => ∀ (x : Tests) (k : Model.Counts) weak (v : Gains) N, x.Ok ρ → k.Under W →
  ∀ w : Wire (setting ρ W), Wired w → ∀ A, Pos v → v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
  chance x (full (code w)) k False weak A ≤ onFull C' ld y weak A v N
section
variable {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Wire (setting ρ (marked W₀ lab σ))} (S : Coded (code w).L VK σ)
def forges (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) (A : Player ρ (marked W₀ lab σ) σ (code w).L) : ℝ :=
  (forging S).chance ((forger (code w) S use i).run ((marker (code w) S).run A))
end
def Forgers : Prop := Always fun ρ W₀ _ σ lab w S _ => ∀ A i, let T := signer ρ (marked W₀ lab σ); let B := typedOf ((lift (code w) S).run A)
  euf (marks lab σ) ((toSigner _ i).run ((Shell.toEuf T).run B)) ≤ forges S false i A ∧
  euf (marks lab σ) ((toSigner _ i).run ((Shell.toEuf T).run ((Whole.toRec T).run B))) ≤ forges S true i A

def keyed {G : Setting} (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) (w : ℕ) (A : Rime.Attacker T) (v : Gains) (N : ℕ)
    (x : ℕ → ℝ) (e : ℝ) : ℝ := let M := calls G w N
  (√(v.collide 1 M (1 / 2 ^ 512) + e
      + ∑ r ∈ range G.W.qG, solvers.run T c C' ld A (v.under id M) M (calls G w M) r (x r)
      + (√((G.W.qRun * M : ℕ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 + (v.under id M).hideE 1 (calls G w M) (G.W.qRun / 2 ^ 512)
        + G.W.qRun ^ 2 / (2 * 2 ^ 512)) + (v.under id M).hideX 1 (calls G w M) (G.W.qRun / 2 ^ 512)) ^ 2
      + (v.hideE 1 M (G.n / 2 ^ 256) + G.n ^ 2 / (2 * 2 ^ 256))) + v.hideX 1 M (G.n / 2 ^ 256)) ^ 2
def headed (G : Setting) (v : Gains) (n : ℕ) (e : ℝ) : ℝ := let μ : ℝ := G.n / 2 ^ 256
  max 0 (v.search 1 n (72 / 2 ^ 512)) + (√(v.collide 1 n (1 / 2 ^ 512) + max 0 (v.search 1 n (72 / 2 ^ 256)) + e
    + v.hideE 1 n μ + G.n ^ 2 / (2 * 2 ^ 256)) + v.hideX 1 n μ) ^ 2
section
variable {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Wire (setting ρ (marked W₀ lab σ))} (S : Coded (code w).L VK σ) (c : ℕ)
def side (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
    (A : Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  let W := marked W₀ lab σ; let G := setting ρ W; let T := signer ρ W; let k := Share.work ρ
  let B := typedOf ((lift (code w) S).run A)
  let v₁ := spotted (v.under id (own ρ c N)); let v₂ := v₁.under (· + 1) 0; let v₃ := v₂.under (Whole.weight true) 0
  stray W c v N + Wide.hidden v₁ (30 * calls G k N) (zero W v₂ N +
    (keyed T (Model.claim weak) C' ld k B v₃ (2 * N) (fun r => masked C' y weak ((toDealt T C' ld r).run B)
        (v₃.under (max · (width G)) ((k + 1) * (2 * N + 2))) (2 * N + 2)) (∑ i, forges S false i A)
      + headed G v₃ (2 * calls G k (2 * N)) (∑ i, forges S true i A)))
end

def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (x : Tests) (k : Model.Counts) weak
    (v : Gains) N A, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    (game x (code w) S k False weak).chance A ≤ side S c C' ld y weak A v N
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
def Host : Prop :=
  (∀ (ρ : Row) (W : World ρ.n) (σ : Type) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) x k least weak z s,
    (game x C S k least weak).host (.inl z) s = .ask (.inr z) fun r => .ret (r, s)) ∧
  ∀ (L : ℕ) (VK σ : Type) (S : Coded L VK σ) z s, (forging S).host (.inl z) s = .ask (.inr z) fun r => .ret (r, s)
def Met : Prop := ∀ ρ ∈ allowed, ∃ (W₀ : World ρ.n) (VK σ : Type) (lab : Key ↪ VK) (w : Wire (setting ρ (marked W₀ lab σ)))
  (S : Coded (code w).L VK σ) (c : ℕ) (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n),
  Wired w ∧ S.Ready c w.vk lab ∧ Bound.Fit C' ld ∧ S.Each fun p => p matches .ask ..
def Claims : Prop := Covers ∧ Tied ∧ Passed ∧ Full ∧ Forgers ∧ Bound ∧ Counted ∧ Quantum ∧ Host ∧ Met
end Rime.Shake
