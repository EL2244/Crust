import Rime.Proof.Shake.LeastSpec
import Rime.Statement.Identity
open Rime.Bound Rime.Model
noncomputable section
namespace Rime.Shake.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Rime.Identity (unformat price)
variable {ρ : Row} {σ α VK : Type}

def coded {L : ℕ} (S : Coded L VK σ) : SigScheme Hash (Ans L) where
  PK := VK
  SK := Key
  Sig := σ
  keygen := do let xi ← sample (unif Key); let vk ← S.key xi; pure (vk, xi)
  sign xi m := (unformat m).elim (pure none) fun y => do S.sign xi y.1 y.2 (← sample (unif Key))
  verify vk m s := (unformat m).elim (pure False) fun y => (· = true) <$> S.verify vk y.1 y.2 s
def hedged {L : ℕ} (S : Coded L VK σ) (B : (coded S).Forger (Bytes × σ)) : ℝ := (coded S).euf (.random (lawU L)) B

def strip (L : ℕ) (VK : Type) (d : σ) : Layer VK (Signs L σ) (Option (Rime.Signed × σ)) VK
    (Two (Ans L) fun _ : Bytes => Option σ) (Bytes × σ) where
  σ := Unit
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, ())
  host
    | .inl z, s => .ask (.inl (.inl z)) fun r => .ret (r, s)
    | .inr (y, _), s => if y.1.length < 256 then .ask (.inl (.inr (format y.1 y.2))) fun r => .ret (r, s) else .ret (none, s)
  last a _ := pure (a.elim ([], d) fun y => (format y.1.1 y.1.2, y.2))
section
variable {W₀ : World ρ.n} {lab : Key ↪ VK} (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (S : Coded C.L VK σ) (use : Bool)
def runOf : Model.Move ρ (marked W₀ lab σ) → (chain C use).σ → ℕ
  | .start _, s => s.2.2.2.2.1.runs.length | .deliver m _, _ => m | _, _ => 0
def routed (m : ℕ) : (c : Shell.Sg (setting ρ (marked W₀ lab σ)) ⊕ (chain C use).Z) →
    Solving C (Two (Signing (marks lab σ) (HonestParty (setting ρ (marked W₀ lab σ)))) (chain C use).V c)
  | .inr (.inr (.inr (.inr (.inr z)))) => (Identity.fresh m z).via fun z => route C use (.inr (.inr (.inr (.inr (.inr z)))))
  | c => route C use c
def forger (i : HonestParty (setting ρ (marked W₀ lab σ))) : Layer (Keys ρ (marked W₀ lab σ)) (Mid ρ (marked W₀ lab σ) σ C.L)
    (Model.Output ρ (marked W₀ lab σ)) VK (Signs C.L σ) (Option (Rime.Signed × σ)) :=
  { Shake.forger C S use i with
    host := fun
      | .inl (.inl z), s => .ask (.inl (.inl z)) fun r => .ret (r, s)
      | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> ((chain C use).host (.inr y) s.2).via (routed C use (runOf C use y s.2))
      | .inr (j, y, rnd), s => if j = i.1 then .ask (.inl (.inr (y, rnd))) fun r => .ret (r, s)
          else if j ∈ W₀.C ∨ 256 ≤ y.1.length then .ret (none, s) else
            (·, s) <$> asked C (do S.sign (s.1 j) y.1 y.2 (← sample (unif Key))) }
end
section
variable {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Encoding.Wire (setting ρ (marked W₀ lab σ))} (S : Coded (code w).L VK σ) (d : σ)
def forges (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) (A : Player ρ (marked W₀ lab σ) σ (code w).L) : ℝ :=
  hedged S ((strip (code w).L VK d).run ((forger (code w) S use i).run ((marker (code w) S).run A)))
variable (c : ℕ)
def inner (ρ : Row) (c : ℕ) (v : Gains) (N : ℕ) : Gains :=
  ((spotted (v.under id (own ρ c N))).under (· + 1) 0).under (Whole.weight true) 0
def priced (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ))) (A : Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  price (setting ρ (marked W₀ lab σ)) (Share.work ρ) (inner ρ c v N) (2 * N) 0 (forges S d use i A)
def side (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
    (A : Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  let W := marked W₀ lab σ; let G := setting ρ W; let T := signer ρ W; let k := Share.work ρ
  let B := typedOf ((lift (code w) S).run A)
  let v₁ := spotted (v.under id (own ρ c N)); let v₂ := v₁.under (· + 1) 0; let v₃ := inner ρ c v N
  stray W c v N + Wide.hidden v₁ (30 * calls G k N) (zero W v₂ N +
    (keyed T (Model.claim weak) C' ld k B v₃ (2 * N) (fun r => masked C' y weak ((toDealt T C' ld r).run B)
        (v₃.under (max · (width G)) ((k + 1) * (2 * N + 2))) (2 * N + 2)) (∑ i, priced S d c false i A v N)
      + headed G v₃ (2 * calls G k (2 * N)) (∑ i, priced S d c true i A v N)))
def fewest (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
    (A : Player ρ (marked W₀ lab σ) σ (code w).L) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W₀.C, side (W₀ := counting W₀ h) (lab := lab) (w := wire h w) (Least.carried h S) d c C' ld y weak (Least.moved h A) v N
end

def Forgers : Prop := Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) ld d A (v : Gains) N i,
  Bound.Fit C' ld → v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
  let T := signer ρ (marked W₀ lab σ); let B := typedOf ((lift (code w) S).run A)
  euf (marks lab σ) ((toSigner _ i).run ((Shell.toEuf T).run B)) ≤ priced S d c false i A v N ∧
  euf (marks lab σ) ((toSigner _ i).run ((Shell.toEuf T).run ((Whole.toRec T).run B))) ≤ priced S d c true i A v N
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (x : Tests) (k : Model.Counts) weak
    (v : Gains) N A d, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    (game x (code w) S k False weak).chance A ≤ side S d c C' ld y weak A v N ∧
    (game x (code w) S k True weak).chance A ≤ fewest S d c C' ld y weak A v N
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
def Printed : Prop := Always fun ρ W₀ _ σ lab w S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (x : Tests)
    (k : Model.Counts) weak N A out d, Bound.Fit C' ld → y.Ok → x.Ok ρ → k.Under (marked W₀ lab σ) → Sends Sum.isLeft A N →
  Least.printed x (code w) S k True weak A ≤ fewest S d c C' ld y weak (Least.capped k out A) (Gains.counted k.qH) N
def Claims : Prop := Forgers ∧ Bound ∧ Counted ∧ Quantum ∧ Printed
end Rime.Shake.Identity
