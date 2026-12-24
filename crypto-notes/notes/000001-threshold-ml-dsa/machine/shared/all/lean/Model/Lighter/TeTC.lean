import Model.Lighter.TeTA
import Model.Lighter.TeTB
import Model.Reject.NumL
import Model.Smooth.ExpBounds
/-! The checks for the tail: definitions. cu and cl have the scale 2^100, ku and kl the scale 10^22. -/
namespace Lighter.TeT
open Sig Sig.Noise Sm Rej.Num
def okn (F A : List Nat) (cu cl n lo hi : Nat) : Bool :=
  Nat.ble (GN F A n * SC * 2 ^ 100) (cu * lo * (𝐔 * 𝐔)) &&
  (Nat.blt (16 * (F.length - 1)) n || Nat.ble (cl * hi * (𝐔 * 𝐔)) (GN F A n * SC * 2 ^ 100)) &&
  (n % 16 != 0 || Nat.ble (2 * F.getD (n / 16) 0 * SC) (2 * F.getD 0 0 * lo + SC))
noncomputable def go (F A : List Nat) (cu cl rl rh f : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ => true) (fun _ ih n lo hi => okn F A cu cl n lo hi &&
    force (lo * rl / SC) fun lo' => force (hi * rh / SC + 1) fun hi' => force (n + 1) fun n' => ih n' lo' hi') f
def nI (n : Nat) : Iv := Iv.ratio n 1
noncomputable def fI {α : Type} (I : Iv) (k : Iv → α) : α := force I.lo fun a => force I.hi fun b => k ⟨a, b⟩
def PdI (d q b x : Iv) : Iv :=
  (((d.mul d).mul (x.mul x)).add ((q.mul d).mul (b.mul (((nI 2).mul x).sub b)))).add ((nI 2).mul ((q.mul q).mul (b.mul b)))
/-- The closed forms: u is λ, l is λ^S, h is λ^-(S-1). -/
noncomputable def closed (cu cl ku kl : Nat) (u l h : Iv) : Bool :=
  fI (u.mul u) fun q => fI (q.sub Iv.one) fun d => fI (l.sub Iv.one) fun b => fI (Iv.one.add ((nI 8388607).mul l)) fun a =>
  fI ((nI 8388609).sub l) fun x => fI ((PdI d q b x).mul (l.mul l)) fun p => fI (PdI d q b a) fun p' =>
  fI (((d.mul d).mul d).mul (nI (𝐒 * 𝐒 * 𝐒))) fun w => fI ((p.sub p').mul w.inv) fun Q =>
  fI ((u.sub Iv.one).mul (nI 𝐒)) fun z => fI (b.mul z.inv) fun m => fI ((nI 2).mul ((m.mul m).mul (m.mul m))) fun M =>
  Nat.ble SC q.lo && Nat.ble SC l.lo && Nat.ble SC u.lo && Nat.ble l.hi (nI 8388609).lo && Nat.ble b.hi ((nI 2).mul x).lo &&
  Nat.ble b.hi ((nI 2).mul a).lo && Nat.ble p'.hi p.lo && Nat.blt 0 w.lo && Nat.blt 0 z.lo && Nat.ble Q.hi M.lo &&
  Nat.ble ((((nI cu).mul h).mul Q).hi * 10 ^ 22) (ku * 2 ^ 100 * SC) &&
  Nat.ble (kl * 2 ^ 100 * SC) ((((nI cl).mul h).mul (M.sub Q)).lo * 10 ^ 22)
def ePos (a b : Nat) : Iv := ⟨posLo SC 100 a b, posHi SC 100 a b⟩
def eNeg (a b : Nat) : Iv := ⟨negLo SC 100 a b, negHi SC 100 a b⟩
/-- L' is a / b. -/
noncomputable def chk (F A : List Nat) (a b cu cl ku kl : Nat) : Bool :=
  Nat.blt 0 b && Nat.blt (𝐒 * b) a && Nat.ble (F.getD 0 0 * 2 ^ 100) (cu * 𝐔) &&
  (fI (eNeg (𝐒 * b) a) fun r => go F A cu cl r.lo r.hi (16 * F.length) 0 SC SC) &&
  fI (ePos b a) fun u => fI (ePos (𝐒 * b) a) fun l => fI (eNeg (8388607 * b) a) fun h => closed cu cl ku kl u l h
end Lighter.TeT
