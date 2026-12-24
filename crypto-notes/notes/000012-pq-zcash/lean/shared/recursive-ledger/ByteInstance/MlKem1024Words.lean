import ByteInstance.WordsBlake3
import LedgerRules.DisclosureDelivery
/-! ML-KEM-1024 and the diversified KEM on words; both are parameters, on bytes. -/
variable [WalletNet.Prims]
namespace WalletNet
open LedgerRules LedgerRules.ChainCircuits
def kems (op : UInt8) (a b : ByteArray) : ByteArray := Prims.kems op a b
def kemMs (op : UInt8) (a b : List W) : List W := toWords (kems op (ofWords a) (ofWords b))
def kemWs (f : UInt8 → List W → List W → List W) : PS W := ⟨0, 0, 0, 0, fun s => f 0 [s.1, s.2] [], fun e => !(f 2 e []).isEmpty,
  fun e m => let r := f 1 e [m]; (r.take 49, r.getD 49 .z), fun s c => (f 3 [s.1, s.2] c).headD .z, fun x _ => x, fun _ => 0, fun s c => (f 3 [s.1, s.2] c).getD 1 .z != .z⟩
def psN (g t : Nat) : PS W := psB g t (kemWs kemMs)
def dk (op : UInt8) (a b : ByteArray) : ByteArray := Prims.dk op a b
def dkM (op : UInt8) (a b : List W) : List W := toWords (dk op (ofWords a) (ofWords b))
def dkW (u : UInt8) : PD W := let n (j : Nat) : W := .ofNat (j % 2 ^ 128)
  ⟨0, 0, 0, 0, fun s j g => dkM u [s, n j, g] [], fun m => .ofNat (m.toNat % 2 ^ 247),
    fun j e m a => let r := dkM (u + 1) e [n j, m, a]; ((r.headD .z).toNat, r.tail),
    fun s a c => let r := dkM (u + 2) [s, a, n c.1] c.2; ((r.headD .z).toNat, r.getD 1 .z),
    fun m a j p => (toWords (dk (u + 3) (ofWords [m, a, n j, p]) .empty)).headD .z, fun x _ => x, fun _ => 0⟩
def vsN : Nat → Vs W | 3 => vsDv (dkW 0) | 10 => .inr (pd74 (dkW 4)) | 4 => vsLT (psN 8 2) | 5 => vsWG (psN 8 2) | _ => vsDf (psN 8 2)
def adrV (o : Ops W) (P : Par) (au vr : W) (j : Nat) : Vs W → Adr W | .inl X => X.adr o P au vr j | .inr X => X.adr o P au vr j
def getYV (o : Ops W) (l : List W) : Vs W → Option (List (ChainCircuits.Payee W)) | .inl X => X.getYs o l | .inr X => X.getYs o l
def prefV (T : Tab W) (br : U) (p : Nat) : Vs W := let r := DefaultFormat.row T br; (r[p % r.length]?.map (·.1)).getD (vsN 2)
end WalletNet
