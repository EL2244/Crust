import Rime.Proof.IdentityClaims
import Rime.Proof.OtherGroups.Claims
noncomputable section
namespace Rime.Model.OtherGroups.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Identity Rime.Model.Identity
variable {ρ : Row} {W : World ρ.n}

def macR (j : Fin ρ.n) (p : Description (setting ρ W)) (V pub : Dig) (i : ℕ) (secret : Bytes) : Low W (Option Dig) := do
  let o : Option _ ← ask (.away j (.certify (.inl p) V pub i secret [] (← sample (unif Key))))
  pure (o.map (·.1))
def openedR (j : Fin ρ.n) (p : Description (setting ρ W)) (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) :
    OptionT (Low W) (Group (setting ρ W) × Held (setting ρ W)) := do
  let g ← OptionT.mk (own (check p r).run); let pub ← OptionT.mk (own (H (.publicValues r.publicValues)).run)
  let b := r.certifications i; let n := number (G := setting ρ W) i
  let pad ← OptionT.mk (ask (.away j (.reopen (.inl p) r.view pub n b.1 b.2))); let secret := xorBytes b.1.1 pad.bytes
  let mac ← OptionT.mk (macR j p r.view pub n secret)
  if mac = b.1.2 then pure (g, ← OptionT.mk (own (load r.publicValues i (keys secret)).run)) else failure
def homeR (W : World ρ.n) : Layer (Keys ρ W) (Ask.Reply (W := W)) (Output ρ W) (Keys ρ W) (Call.Reply (T := signer ρ W))
    (Forgery (setting ρ W)) :=
  { home W [] with host := fun
    | .inl z, u => .ask (.inl (.ora z)) fun r => .ret (r, u)
    | .inr (.inl y), u => (fun r => (r.1, { u with named := u.names y, links := r.2 })) <$> passed (relay y u.links)
    | .inr (.inr (.recover j p i r)), u => if Takes u.vk u.named j p i then
        (fun o => (o.isSome, { u with side := u.side.add o })) <$> (openedR j p i r).run else pure (false, u)
    | .inr (.inr (.request m y)), u => (fun r => (r.1, { u with side := r.2 })) <$> own (u.side.request m y) }

def Same : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (k : Counts) weak δ (A : Player W) N, Sound W → k.Under W → Rarely W.identity δ →
  Sends Sum.isLeft A N →
  (game ⟨true, true⟩ k False weak).chance A ≤ (Rime.game (signer ρ W) (claim weak)).chance ((homeR W).run A) + N * δ
def Hedges : Prop := ∀ (ρ : Row) (W : World ρ.n) (A : Player W), Hedged (T := signer ρ W) ((homeR W).run A)
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachMasked fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak (v : Gains) N (A : Player W), Rarely W.identity δ → x.Ok ρ →
    k.Under W → P Sum.isLeft A v → Sends Sum.isLeft A N → (game x k False weak).chance A ≤ zero W v N + N * δ +
      Identity.termsMasked δ d C' y (claim weak) ld ((homeR W).run A) (v.under id (calls (setting ρ W) (Share.work ρ) N)) (2 * N)
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
def Claims : Prop := Same ∧ Hedges ∧ Bound ∧ Counted ∧ Quantum
end Rime.Model.OtherGroups.Identity
