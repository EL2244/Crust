import Faest.Spec.Reductions
/-!
# Hypotheses on the CRT tables, and the statistical part of the bound
-/
namespace Faest
namespace Ctx
variable (C : Ctx)

/-- The properties of the tables (spec §6.2 and the checks of App. B.6) that the proof uses. The spec
lists more (irreducible `M_i`, `deg W_crt z < n_Δ`), which are not needed. `regenTables` satisfy these (`RegenTablesOK`). -/
structure TablesOK : Prop where
  /-- `deg M_i = d_i` -/
  deg : ∀ i, i < C.P.tau → 2 ^ C.P.d i ≤ C.T.Mi i ∧ C.T.Mi i < 2 ^ (C.P.d i + 1)
  /-- `M_tree = ∏ M_i` -/
  prod : C.T.Mtree = (List.range C.P.tau).foldl (fun acc i => clmul acc (C.T.Mi i)) 1
  /-- equation (2): `W_crt z mod M_i` is block `i` of `z` -/
  crt : ∀ z i, i < C.P.tau → pmod (matVec C.T.Wcrt z).toNat (C.T.Mi i) = C.idx z i
  /-- equation (3): the product `ū · Δ` from the small products and the gates -/
  mult : ∀ (u : C.K) (δ : C.Chal), (u * C.delta δ).val =
    matVec C.T.Wtree (C.concatBlocks fun i =>
        pmod (clmul u.val.toNat (C.delta δ).val.toNat) (C.T.Mi i)) ^^^
      matVec C.T.Wgate (bvOfFn _ fun e => dot (C.T.F.getD e 0) u.val && dot (C.T.G.getD e 0) δ)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Queries to the genuine oracle in the simulated game, including verification. -/
def qhat (q : Tag → Nat) (qs : Nat) : Tag → Nat
  | .H0 => q .H0 + qs + 2
  | .H1 => q .H1 + (C.P.tau + 1) * (qs + 1)
  | .H20 => q .H20 + qs + 2
  | .H21 => q .H21 + 1
  | .H22 => q .H22 + 1
  | .H23 => q .H23 + 1
  | .H3 => q .H3
  | .H4 => q .H4 + qs + 2
  | .H5 => q .H5 + C.P.nmult * (qs + 1)
  | .H7 => q .H7
  | .Hlbl => q .Hlbl

/-- Soundness of the proof system, for `h t` queries to oracle `t`. -/
def epsSnd (h : Tag → Nat) : Rat :=
  let l := C.P.lam
  (h .H23 : Rat) * (7 + C.P.tau / 2 ^ (4 * C.P.w)) / 2 ^ l
  + h .H22 * (1 + 1 / 2 ^ 38) / 2 ^ l
  + h .H21 * (1 + ((C.P.ell + 6 : Nat) : Rat) ^ 5 / 2 ^ 64) * 2 ^ (3 * C.P.nD) / 2 ^ (4 * l)
  + h .H1 * (h .H1 + h .H21) / 2 ^ (2 * l)
  + h .H21 * (h .H21 + h .H22) / 2 ^ (8 * l + 64)
  + h .H22 * (h .H22 + h .H23) / 2 ^ (3 * l + 64)

/-- Failure of the signing simulation. -/
def epsSim (h : Tag → Nat) (qs : Nat) : Rat :=
  let l := C.P.lam
  (qs : Rat) * (h .H21 + qs) / 2 ^ C.P.ell
  + qs * (3 * h .H21 + h .H22 + qs) / 2 ^ (8 * l + 64)
  + qs * (3 * h .H22 + h .H23 + qs) / 2 ^ (3 * l + 64)
  + qs * qs * C.P.nmult * l / 2 ^ (l + 128)
  + 2 ^ (2 * l + 128) / (fact (l + 1) : Rat)
  + h .H20 * h .H20 / 2 ^ (2 * l)

/-- Ambiguous leaf commitments: statistical for FAEST, assumption A3 for FAEST-EM. -/
noncomputable def epsAmb (A : C.Forger) (h : Tag → Nat) : Rat :=
  if C.P.em then C.advInj (C.injAdv A)
  else (C.P.tau * min (h .H0) (2 ^ 128) : Nat) / 2 ^ (C.P.lam + 1)

end Ctx
end Faest
