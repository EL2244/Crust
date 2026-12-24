import Model.Stmt
namespace E2E
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (toq)
attribute [local instance] Semiring.natCast Ring.intCast

/-- An answer of XOF(tie; rid, sd, ·): 86 rows of 2,816 bytes. -/
abbrev VB := Fin 86 → Fin 2816 → Fin 256
def VB.rows (v : VB) : List (List Int) := (List.finRange 86).map fun l => (List.finRange 2816).map fun n => (((v l n).val % 16 : Nat) : Int) - 8
abbrev TieTab := Table (Rid × List FP) VB
/-- s and Γ modulo P, and s_1 modulo q. -/
def keySec (x : Nat → Int) : Sec :=
  ⟨fun n => if n < 2816 then (x n : FP) else if n < 2944 then (((rowL.Gam x).coeff (n - 2816) : Int) : FP) else 0,
   fun n => if n < 1280 then (x n : Fq) else 0⟩
/-- The honest parties of committee d, as places. -/
def Setup.good (U : Setup) (d : Nat) : List Id := ((U.com d).parties.filter fun i => !(U.com d).cor i).map oldId
def atId (d : Nat) (i : Id) : Party := (d, Fin.ofNat 128 i.val)
/-- Each stored share descends from a key generation of the game and holds the public key that was born there, and a key
generation gives one public key. -/
def Rooted (s : World) : Prop :=
  (∀ p d, s.disk p = some d → ∃ n r, d.name.root = some r ∧ s.runs[n]? = some r ∧ Born s n d.key) ∧
  s.runs.Nodup ∧ ∀ n k k', Born s n k → Born s n k' → k = k'
/-- proofs/moulin-majority.md, section 3: For each key there is one secret s such that, for each reported sharing, every honest party of its committee stored a
share, the shares lie on one sharing of degree f of s and Γ modulo P and of s_1 modulo q, and s passes the key test with t = Ā s.
A key is a key generation with all sharings that descend from it; by Rooted they all hold its public key. A party has its mark
once it has output its report. -/
def Consistent (U : Setup) (E : Env) (s : World) (v : VSt) : Prop :=
  Rooted s ∧ ∀ r : Rid, ∃ x : Nat → Int, ∀ p d, s.mark p = true → s.disk p = some d → d.name.root = some r →
    (∀ i ∈ U.good p.1, ∃ d', s.disk (atId p.1 i) = some d' ∧ d'.name = d.name ∧ d'.key = d.key) ∧
    FitS (U.com p.1).f (U.good p.1) (fun i => (v.disk (atId p.1 i)).sec) (keySec x) ∧
    Short x ∧ rowL.KeyTest x ∧ tOf (E.xa d.key.ρ) x = d.key.t

/-- The history of the vault, kept beside it. -/
noncomputable def vaultH (E : Env) (s : VH × VSt) (q : VQ) : Prog LQ LA (VA × (VH × VSt)) :=
  (vault E s.2 q).map fun r => (r.1, ((q, r.1) :: s.1, r.2))

end E2E
