import Model.AL.Game
import Model.Stmt
/-! Legal histories with adaptive corruption. -/
namespace E2E.AL
open Lean.Grind MM Fields Classical Skel E2E.AD

abbrev VHA := List (VQA × VAA)
/-- Run n after the corruption of the places pl. -/
def more (pl : List (Nat × Id)) (n : Nat) (R : Par) : Par := { R with C := fun j => R.C j || decide ((n, j) ∈ pl) }
def remark (pl : List (Nat × Id)) : VH → VH
  | [] => []
  | (.new R, a) :: h => (.new (more pl (VH.pars h).length R), a) :: remark pl h
  | x :: h => x :: remark pl h
/-- The calls of the vault, where each run has its present set. Entries of corrupted places stay. -/
def flat : VHA → VH
  | [] => []
  | (.q x _, .a a) :: h => (x, a) :: flat h
  | (.q .., .opened ..) :: h => flat h
  | (.corruption pl _, _) :: h => remark pl (flat h)
/-- The sizes by run. -/
def sizesOf (h : VHA) : List (Nat × Nat) := h.reverse.filterMap fun x => match x with | (.q (.new _) N, .a _) => some N | _ => none

def Gen (h : VH) (cap : Caps) : Prop := (∀ x ∈ h, ¬ x.1.final) ∧ h.blocks ≤ cap.blk ∧ (h.firsts .keygen).length ≤ cap.kg
/-- Place i of run n stands. -/
def Here (h : VH) (n : Nat) (i : Id) : Prop := ∃ R, h.pars[n]? = some R ∧ R.C i = false
def Extra (nC : Nat) (cap : Caps) (h : VH) (N : Nat × Nat) : VQ → Prop
  | .new R => h.pars.length < cap.run ∧ Start nC N R
  | .form n i _ => Here h n i
  | .encResp n i .. => Here h n i
  | .store n i .. => Here h n i
  | .guess _ p _ => ∀ m j k d, h.Stored m j p k d → Here h m j
  | _ => True
def LegalN (G : End) (E : Env) (h : VH) (cap : Caps) : VQ → Prop
  | .forge n k M σ => Gen h cap ∧ LegalEnd G h n k M σ
  | x => Legal E h cap x
/-- The places are not corrupted and are parties, each run stays within its bounds and follows the run that stored its key, and the disks are
those of places that are corrupted. -/
structure LegalCorruption (cap : Caps) (h : VH) (ns : List (Nat × Nat)) (pl : List (Nat × Id)) (ps : List Party) : Prop where
  gen : Gen h cap
  nodup : pl.Nodup
  can : ∀ x ∈ pl, ∃ R N, h.pars[x.1]? = some R ∧ ns[x.1]? = some N ∧ R.C x.2 = false ∧ (x.2.val < 128 → x.2.val < N.1) ∧
    (more pl x.1 R).Ok
  follows : ∀ n m k d R R', h.Parent n m k d → h.pars[n]? = some R → h.pars[m]? = some R' → Follows (more pl n R) (more pl m R')
  disks : ∀ p ∈ ps, ∃ m j k d, h.Stored m j p k d ∧ (m, j) ∈ pl
def LegalA (G : End) (E : Env) (nC : Nat) (cap : Caps) (h : VHA) : VQA → Prop
  | .q x N => LegalN G E (flat h) cap x ∧ Extra nC cap (flat h) N x
  | .corruption pl ps => LegalCorruption cap (flat h) (sizesOf h) pl ps

section
variable (G : End) (E : Env) (nC : Nat) (cap : Caps) (S : Sys VQA VAA)
noncomputable def guardA : Sys VQA VAA where
  σ := VHA × S.σ
  init := S.init.map fun s => ([], s)
  step s q := if LegalA G E nC cap s.1 q then (S.step s.2 q).map fun r => (r.1, ((q, r.1) :: s.1, r.2)) else .zero
/-- The chance of the event W on the history. -/
noncomputable def valA (W : VHA → Prop) {α : Type} (T : Prog VQA VAA α) : Rat :=
  (guardA G E nC cap S).init.E fun s => (T.run (guardA G E nC cap S).step s).Pr fun r => decide (W r.2.1)
end
/-- The last call is a forgery under the key generation number j. -/
def WonA (j : Nat) : VHA → Prop
  | (.q (.forge n ..) _, .a (.bit true)) :: h => (VH.firsts (flat h) .keygen)[j]? = some n
  | _ => False
noncomputable def wonA (G : End) (E : Env) (nC : Nat) (cap : Caps) (S : Sys VQA VAA) (j : Nat) {α : Type} (T : Prog VQA VAA α) : Rat :=
  valA G E nC cap S (WonA j) T

end E2E.AL
