import Refine.Rime87.Statement.Coordinator
import Refine.Rime87.Statement.Outside
import Refine.Rime87.Abs.Poly
/-! # The picks that a signer hands to the coordinator beside it

Under the option of wanted attempts this value passes from a signer to the coordinator, so each of its fields is fixed here.
It has private fields and no encoding, so it stays inside one process, and the coordinator trusts that Sign made it. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
open Classical Aeneas Aeneas.Std Rust rime Rime.Mldsa87.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-- A pick is the candidate that steering chose for an attempt. The code's pick x is the model's pick y among the cells C, for
the message hash mu: the offset of the cells, the high bits of some candidate j, its hash of 64 bytes and its challenge. -/
structure IsPick (x : rime.steer.Pick) (C : Cells) (mu : Bytes) (y : Pick) : Prop where
  shift : x.shift.val = C.shift.val
  w1 : x.w1.val.length = 8 ∧ ∃ j, (∀ i : Fin (8 * 256), coef x.w1.val i = (C.w1 j i).val) ∧ y.point = mu ++ w1Encode (C.w1 j)
  ctilde : bytes x.ctilde.val = y.ctilde ∧ x.ctilde.val.length = 64
  c : pz x.c = y.c ∧ admissible y.c = true
/-- The code's picks are the model's picks p on the opened sums W. -/
def ArePicks (g : Group (G φ κ)) (l : List (Option rime.steer.Pick)) (mu : Bytes) (W : Fin ρ.K → Vec 8 Fq) (p : Fin ρ.K → Option Pick) : Prop :=
  l.length = ρ.K ∧ ∀ k : Fin ρ.K, Option.Rel (fun x y => IsPick x (cells g.A ρ.hidden (W k)) mu y) l[k.val]! (p k)
/-- The picks name the key, and the message hash, commitments and padded sum of z, and hold the picks of the wanted attempts
under the pad. No claim says that equal names give equal keys, or equal commitments equal pads, which rests on the hash. -/
def IsPicked (O : Oracles φ κ) (g : Group (G φ κ)) (c : wanted.Picks) (z : Masked.Session ρ (φ.world87 κ)) (pad : Masked.Wraps ρ)
    (want : Fin ρ.K → Bool) : Prop :=
  dig c.gid = g.gid ∧ bytes c.mu.val = z.mu ∧ bytes c.cms.val = members z.S.1 (z.commits ·) ∧ bytes c.sum.val = wraps z.sum ∧
    ArePicks g c.all.val z.mu (fun k => openSum ρ.t (z.sum k - pad k))
      (cut want (value (oracle O) () (Masked.picks g hf z pad)))
/-- These public values leave one value of the code, and the program that gives its picks calls the hash 16 K times at most. -/
def Determined : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ) g z pad,
  (∀ c c' want, IsPicked O g c z pad want → IsPicked O g c' z pad want → c = c') ∧
  Law.Calls (fun _ => true) (Masked.picks g (hf (φ := φ) (κ := κ)) z pad) (16 * ρ.K)
end Rime.Mldsa87.MaskedForm.Tie
