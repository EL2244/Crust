import Rime.Model.Signing
noncomputable section
namespace Rime.Live
open Classical Finset Function Shared.Games Common
variable {I Q α : Type} {R : Q → Type} {G : Setting}
abbrev Play {Q : Type} (R : Q → Type) := List ((x : Q) × R x)
def script : Play R → Prog Q R (Play R)
  | [] => .ret []
  | c :: l => .ask c.1 fun r => (⟨c.1, r⟩ :: ·) <$> script l
def Plays (Γ : Game I R α) (l : Play R) : Prop := l ∈ (fixed (fun _ => ())
  (aside Γ.ν (Γ.first () >>= fun y => Prod.fst <$> (script l).serve Γ.host y.2))).support
/-- A signature that verifies under a key fits one context and message. The witnesses ask this of their toy scheme alone.
It is no premise of a bound, and ML-DSA-87 does not meet it, since two messages can have one μ. -/
def Scheme.Binds (L : Scheme) : Prop := ∀ vk c m c' m' s, L.verify vk c m s → L.verify vk c' m' s → c = c' ∧ m = m'
def Fair {n : ℕ} (W : World n) (t l : ℕ) : Prop := #W.C = l ∧ l < t ∧ W.h ∉ W.C ∧ Scheme.Binds W.identity
/-- The KEM decapsulates each of its own ciphertexts. It is no premise of a bound, and ML-KEM-1024 need not meet it. The
claims on honest runs and on T corrupt parties take it as a premise, so they leave out a KEM that can fail. -/
def Sound {n : ℕ} (W : World n) : Prop := ∀ d m, W.kem.dec (W.kem.gen d).2 (W.kem.enc (W.kem.gen d).1 m).1 = (W.kem.enc (W.kem.gen d).1 m).2
variable {T : Signer G}
def started (l : Play (Call.Reply (T := T))) : List (Party G) :=
  l.filterMap fun c => match c with | ⟨.start i, some _⟩ => some i | _ => none
def recovered (l : Play (Call.Reply (T := T))) : List (Party G) :=
  l.filterMap fun c => match c with | ⟨.recover i _, (true, _)⟩ => some i | _ => none
def Keyed (l : Play (Call.Reply (T := T))) : Prop := ∃ r : RecoveryData G, ∀ i, Honest i →
  (∃ m rp, (started l)[m]? = some i ∧ ⟨.step m rp, some (.certification r.view r.publicValues (r.certifications i))⟩ ∈ l) ∧ ⟨.recover i r, (true, [])⟩ ∈ l
def sizes : List (ℕ × ℕ × ℕ) := [(2, 3, 1), (2, 2, 1), (2, 2, 0)]

def SessionMasked {ρ : Row} {W : World ρ.n} (l : Play (Call.Reply (T := Masked.signer ρ W))) : Prop :=
  ∃ S : SignerSet (Masked.setting ρ W), ∃ cms sealed ctx M m, ∀ j ∈ S.1, Honest j → ∃ s k u salt sd o,
    (recovered l)[s]? = some j ∧ (∃ r, ⟨.request s k (.commit u salt), some r⟩ ∈ l) ∧
    (∃ r, ⟨.request s k (.reveal u S cms sealed ctx M), some r⟩ ∈ l) ∧ ⟨.request s k (.sign u sd), some o⟩ ∈ l ∧ (o m).isSome
end Rime.Live
