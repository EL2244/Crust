import Rime.Model.Encoding
import Rime.Model.FewerAttempts
/-! # Rime: different inputs of the hash have different bytes

OneOpen and OneMasked say that, under a wire that fits, two typed inputs of H have the same string only if they are
equal. They speak of inputs whose fields fit their encoding and whose strings have under 2^64 bytes. -/
open Common Rime.Masked
noncomputable section
namespace Rime.Encoding
open Function Shared.Games
variable {G : Setting}
/-- Different identity keys, encapsulation keys and ciphertexts have different encodings. An identity key has the 2,592
bytes of ML-DSA-87, and an encapsulation key the 1,568 bytes of ML-KEM-1024. -/
structure Wire.Fits (w : Wire G) : Prop where
  (vk : Injective w.vk) (ek : Injective w.ek) (ct : Injective w.ct)
  (vkLen : ∀ x, (w.vk x).length = 2592) (ekLen : ∀ x, (w.ek x).length = 1568)
def SizedEntry : Entry G → Prop
  | .one e => e.deals.length < 5
  | .three e => e.tags.length < 5 ∧ e.pairIds.length = (if G.pairs then e.tags.length else 0) ∧ (e.sessionKey.isSome ↔ ¬ G.pairs) ∧
      ∀ x ∈ e.images, x.2 ≠ []
  | _ => True
def Sized : Point G → Prop
  | .other _ => False
  | .description p => p.name.length < 256
  | .entry e => SizedEntry e
  | .publicValues P => ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2
  | .draw _ _ (.m j _) | .mac _ _ j _ | .certify _ j _ | .view _ j _ _ => j < 2 ^ 16
  | .round _ i j _ | .pair _ _ i j _ => i < 2 ^ 16 ∧ j < 2 ^ 16
  | _ => True
def SizedMasked {ρ : Row} {W : World ρ.n} : Masked.Point ρ W → Prop | .challenges _ cts => ∀ k, (cts k).length = 48 | _ => True
def Shared : Point G → Prop
  | .id _ | .piece .. | .pieceKey .. | .dealDraw .. | .rootKey _ | .coin .. | .dealDigest .. | .rho .. | .pairKey _ | .image .. => False
  | _ => True
def MaskedForm (pre : String) : Prop := pre = "rime/masked-65/" ∨ pre = "rime/flags-65/"
def allOpen {ℓ : Line} {W : World ℓ.n} (w : Wire (Open.setting ℓ W)) : Point (Open.setting ℓ W) ⊕ Open.Point ℓ W → Bytes :=
  Sum.elim (input w) inputOpen
def allMasked {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) : Point (Masked.setting ρ W) ⊕ Masked.Point ρ W → Bytes :=
  Sum.elim (input w) (inputMasked w.pre)
def OneOpen : Prop := ∀ ℓ ∈ lines, ∀ W (w : Wire (Open.setting ℓ W)), w.Fits → w.pre = "rime/open-65/" →
  Set.InjOn (allOpen w) {x | Sum.elim Sized (fun _ => True) x ∧ (allOpen w x).length < 2 ^ 64}
def OneMasked : Prop := ∀ ρ ∈ allowed, ∀ W (w : Wire (Masked.setting ρ W)), w.Fits → MaskedForm w.pre →
  Set.InjOn (allMasked w) {x | Sum.elim Sized SizedMasked x ∧ (allMasked w x).length < 2 ^ 64}
end Rime.Encoding
