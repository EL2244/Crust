import Model.Lighter.PoChk
/-! The check of a row, with the tables evaluated once. -/
namespace Lighter.Po
open Rej Rej.Num
noncomputable def withL (l : List Nat) : (List Nat → Bool) → Bool :=
  List.rec (fun k => k []) (fun x _ ih k => force x fun x' => ih fun t => k (x' :: t)) l
theorem withL_eq (l : List Nat) : ∀ k, withL l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih => intro k; show force x (fun x' => withL l fun t => k (x' :: t)) = _; rw [force_eq]; exact ih _
noncomputable def cpK (l : List Nat) (k : Nat) : (List Nat → Bool) → Bool :=
  Nat.rec (fun f => withL (1 :: List.replicate 79 0) f) (fun _ ih f => ih fun t => withL (CoefAux.convGo l t []) f) k
theorem cpK_eq (l : List Nat) : ∀ k f, cpK l k f = f (cpN l k)
  | 0, f => withL_eq (1 :: List.replicate 79 0) f
  | k + 1, f => by
    show cpK l k (fun t => withL (CoefAux.convGo l t []) f) = f (CoefAux.convD l (cpN l k))
    rw [cpK_eq l k, withL_eq, CoefAux.convD, normL_eq]
noncomputable def Cert.rowsOk' (c : Cert) (n k : Nat) : Bool :=
  withL (c.e.take 80) fun l => cpK l (k + 1) fun cp => rowOk n (k + 1) cp (c.rows.getD k []) (c.low.getD k 0)
theorem Cert.rowsOk_of {c : Cert} {n k : Nat} (h : c.rowsOk' n k = true) : c.rowsOk n k = true := by
  rwa [Cert.rowsOk', withL_eq, cpK_eq] at h
/-- Checks with an odd base: numbers that differ in their low bits keep the kernel's tables fast. -/
noncomputable def momOk' (p : Part) (zb K : Nat) (m : List Nat) : Bool :=
  force (2 ^ K + 1) fun B => force p.den fun den => force m.length fun H => Nat.ble 1 H && Nat.blt (2 ^ p.signs * (zb + 1) ^ (2 * H)) B &&
    m.all (Nat.blt · B) && Nat.beq (outerP den B H p.rows p.a 0) (pack B m)
end Lighter.Po
