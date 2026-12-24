import Meta.Num
import Sylvanite.Spec.Fips202.Lanes
import Sylvanite.Gen.ParamsPrf
import Sylvanite.Gen.Suites
/-!
The constants of suites.rs and params_prf.rs as canonical JSON (sorted keys, no spaces). The
parameter digest pd is SHAKE256 of this text after a fixed prefix, and tools/consts/check.py compares the text with
SPEC.md and params/suites.json.
-/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Numbers

/-- ASCII text. -/
abbrev Text := List Char

def nat (n : ℕ) : Text := Nat.toDigits 10 n
def int (z : ℤ) : Text := if z < 0 then '-' :: nat z.natAbs else nat z.natAbs
def arr (l : List Text) : Text := '[' :: List.intercalate [','] l ++ [']']
def quote : Char := Char.ofNat 34
def obj (l : List (String × Text)) : Text :=
  '{' :: List.intercalate [','] (l.map fun kv => quote :: kv.1.toList ++ quote :: ':' :: kv.2) ++ ['}']

/-- Little-endian words as an integer. -/
def words (l : List U64) : ℕ := l.foldr (fun w a => w.val + 2 ^ 64 * a) 0

-- The patterns name every field, so a new field of the Rust types cannot be left out unseen.
def ladder : params.Ladder → Text
  | ⟨len, steps⟩ => arr ((steps.val.take len.val).map fun z => arr [int z.1.val, int z.2.val])

def client : params.ClientNizk → Text
  | ⟨log_d, k, rows, mu, ell, eta, grind⟩ =>
    obj [("ell", nat ell.val), ("eta", nat eta.val), ("grind", nat grind.val), ("k", nat k.val),
      ("log_d", nat log_d.val), ("mu", nat mu.val), ("rows", nat rows.val)]

def group (d : ℕ) : params.Group → Text
  | ⟨first, count, f2, fb, spectral, nb, bd⟩ =>
    obj [("bd", arr ((bd.val.take (if spectral then d / 2 else 0)).map (nat ·.val))),
      ("count", nat count.val), ("f2", nat f2.val), ("fb", nat fb.val), ("first", nat first.val),
      ("nb", nat nb.val), ("spectral", nat spectral.toNat)]

def key (d : ℕ) : params.PkNizk → Text
  | ⟨log_d, k, rows, ell, eta, rho, grind, jg, tg2, zbg, lad_g, groups⟩ =>
    obj [("ell", nat ell.val), ("eta", nat eta.val), ("grind", nat grind.val),
      ("groups", arr (groups.val.map (group d))), ("jg", nat jg.val), ("k", nat k.val),
      ("lad_g", ladder lad_g), ("log_d", nat log_d.val), ("rho", nat rho.val),
      ("rows", nat rows.val), ("tg2", nat tg2.val), ("zbg", nat zbg.val)]

/-- Every constant of a suite except pd, with the field constants and the cosine table. -/
def json : params.Suite → Text
  | ⟨id, mode, deg, n, d, s, m, tau, cts, slots, n_main, reps, fold, q, qb, prim, e, beta, _, t,
      du, dv, weight, j1, j2, t1_sq, t2_sq, zb1, zb2, b_sq, w_sq, lc_sq, fh_sq,
      lad_r, lad_w, lad_y1, lad_y2, lad_beta, kappa_beta, cl, pk⟩ =>
    obj [("b_sq", nat b_sq.val), ("beta", nat beta.val), ("client", client cl),
      ("cos_t", arr (suites.COS_T.val.map (int ·.val))), ("cts", nat cts.val), ("d", nat d.val),
      ("deg", nat deg.val), ("du", nat du.val), ("dv", nat dv.val), ("e", nat e.val),
      ("fh_sq", nat fh_sq.val), ("fold", nat fold.val), ("g", nat (words params_prf.PRF_G.val)),
      ("gen", nat prim.val), ("id", nat id.val), ("j1", nat j1.val), ("j2", nat j2.val),
      ("kappa_beta", nat kappa_beta.val), ("l", nat (words params_prf.PRF_L.val)),
      ("lad_beta", ladder lad_beta), ("lad_r", ladder lad_r), ("lad_w", ladder lad_w),
      ("lad_y1", ladder lad_y1), ("lad_y2", ladder lad_y2), ("lc_sq", nat lc_sq.val),
      ("m", nat m.val), ("mode", nat mode.val), ("n", nat n.val), ("n_main", nat n_main.val),
      ("p", nat (words params_prf.PRF_P.val)), ("pk", key d.val pk), ("q", nat q.val),
      ("qb", nat qb.val), ("reps", nat reps.val), ("s", nat s.val), ("slots", nat slots.val),
      ("t", arr ((t.val.take d.val).map (int ·.val))), ("t1_sq", nat t1_sq.val),
      ("t2_sq", nat t2_sq.val), ("tau", nat tau.val), ("w_sq", nat w_sq.val),
      ("weight", nat weight.val),
      ("y0", nat (words (if d.val = 256 then params_prf.Y0_256 else params_prf.Y0_64).val)),
      ("zb1", nat zb1.val), ("zb2", nat zb2.val)]

/-- The digest of SPEC 2.2, as a little-endian integer. -/
def digestOf (t : Text) : ℕ :=
  (Fips202.shake256 (("Sylvanite-v1-params".toList ++ t).map fun c => BitVec.ofNat 8 c.toNat) num(digestBytes)).foldr
    (fun b a => b.toNat + 256 * a) 0

/-- pd is the digest of the other constants. -/
def PdOk (S : params.Suite) : Prop := digestOf (json S) = words S.pd.val

end Sylvanite.Impl.Numbers
