import Moulin.Stmt
import Moulin.Enc
import Fips.Use
import Model.Cons
/-! The second statement: reports and stored shares are sound. -/
namespace Threshold.Moulin
open Skel E2E Classical

/-- A call in the past: the process before it, what was seen of it, and the stored shares that it wrote. -/
structure Past (σ : Type) where
  P : Proc σ
  seen : List (Ev Bytes)
  wrote : List (Id × Bytes × Bytes)
variable {Q σ : Type} (m : Machine Q σ) (W : Num → Com)
/-- The game, with a record of all calls. -/
noncomputable def stepL (s : World σ × List (Past σ)) (c : Cmd Q) : Prog Q Y (Threshold.Ans × World σ × List (Past σ)) :=
  (step m W s.1 c).map fun r => (r.1, r.2, (match c, r.1 with
    | .call h .., .seen l => s.1.procs[h]?.toList.map fun P => ⟨P, l, r.2.files.take (r.2.files.length - s.1.files.length)⟩
    | _, _ => []) ++ s.2)
/-- The call reported the name y and the key pk: the public part of the store now starts with 5 and pk. -/
def Past.Reports (x : Past σ) (y pk : Bytes) : Prop :=
  (m.view x.P.store).take 1953 ≠ 5 :: pk ∧ replies x.seen = [(y, [])] ∧ ((stored x.seen).getD []).take 1953 = 5 :: pk
/-- The name, the key (pk and t) and the share in a stored share. -/
def nameIn (z : Id × Bytes × Bytes) : Bytes := z.2.1.take 64
def keyIn (z : Id × Bytes × Bytes) : Bytes := (z.2.1.drop 64).take 6560
def shareIn (z : Id × Bytes × Bytes) : Bytes := z.2.2.take 17088
/-- Each honest party of committee d has a stored share with the name y. All these stored shares hold pk and t = A s, and shares of s and Γ modulo P
and of s_1 modulo q on polynomials of degree f. s has entries in [-4, 4] and passes the key test. Each stored share comes with its matrix A. -/
def Shared (fs : List ((Id × Bytes × Bytes) × Mat)) (d : Num) (y pk : Bytes) (s : Nat → Int) : Prop :=
  Short s ∧ rowL.KeyTest s ∧ ∃ (k : Key) (fam : Place → Sec), k.pk = pk ∧
    FitS (W d).f (((List.finRange 128).filter fun i => Honest W (d, i.val)).map oldId) fam (keySec s) ∧
    ∀ i : Fin 128, Honest W (d, i.val) → (∃ z ∈ fs, z.1.1 = (d, i.val) ∧ nameIn z.1 = y) ∧ ∀ z ∈ fs, z.1.1 = (d, i.val) → nameIn z.1 = y →
      keyIn z.1 = pk ++ encQ k.t ∧ tOf z.2 s = k.t ∧ shareIn z.1 = encP (tab 2944 (fam (oldId i)).p) ++ encQ (tab 1280 (fam (oldId i)).q)
/-- The call reported the name y with the key pk, or wrote a stored share with the name y and the key pk, t. -/
def Past.Names (x : Past σ) (y key : Bytes) : Prop := x.Reports m y key ∨ ∃ z ∈ x.wrote, y = nameIn z ∧ key = keyIn z
/-- Stored shares of one name hold one key, and one share at each party. Each key was written by a key generation, and each key that counts
as born was reported by one. X gives a secret to each name: reported names are shared, a resharing keeps the key and the secret of the
name in its task, and all stored shares and reports from one session of a key generation have one key and one secret. -/
def Sound (w : World σ) (fs : List ((Id × Bytes × Bytes) × Mat)) (past : List (Past σ)) : Prop :=
  (∀ z ∈ fs, ∀ z' ∈ fs, nameIn z.1 = nameIn z'.1 → keyIn z.1 = keyIn z'.1 ∧ (z.1.1 = z'.1.1 → shareIn z.1 = shareIn z'.1)) ∧
  (∀ z ∈ fs, ∃ x ∈ past, x.P.task.e = .keygen ∧ ∃ z' ∈ x.wrote, keyIn z' = keyIn z.1) ∧
  (∀ pk, w.Born m pk → ∃ x ∈ past, ∃ y, x.P.task.e = .keygen ∧ x.Reports m y pk) ∧
  ∃ X : Bytes → Nat → Int, (∀ x ∈ past, ∀ y pk, x.Reports m y pk → Shared W fs x.P.who.1 y pk (X y)) ∧
    ∀ x ∈ past, ∀ y key, x.Names m y key →
      (x.P.task.e = .join → X y = X (x.P.task.inp.take 64) ∧ ∃ z ∈ fs, nameIn z.1 = x.P.task.inp.take 64 ∧ key <+: keyIn z.1) ∧
      ∀ x' ∈ past, ∀ y' key' r ns, x'.Names m y' key' → x.P.task.e = .keygen → x'.P.task.e = .keygen → x.P.In W x.P.who r ns →
        x'.P.In W x'.P.who r ns → (key <+: key' ∨ key' <+: key) ∧ X y = X y'
/-- A call has faulted, or no session is without a good party and the stored shares, each with ExpandA of the first 32 bytes of its key, are not sound. -/
noncomputable def lost (m : Machine XQ σ) (s : World σ × List (Past σ)) : Orc Bool :=
  if s.1.flag then .ret true else (s.1.files.mapM fun z => Fips.matA ((keyIn z).take 32)).map fun l =>
    decide (¬ s.1.NoGood W ∧ ¬ Sound m W s.1 (s.1.files.zip l) s.2)
/-- For all families and adversaries, with the budgets of Secure: the chance of a loss is at most the bound. -/
def Sure (code : Entry → Lang.Proc) (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans Unit → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (Cmd XQ) Threshold.Ans Unit) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    Prog.Budget Cmd.isXof A q → Prog.Budget Cmd.isCall A n → Prog.Budget Cmd.isMake A k → Prog.Budget Cmd.isKeyRun A r →
    Prog.Budget Cmd.isKeygen A g →
    (((A.via (stepL (codeMachine code) W) (start _, [])).bind fun s => lost W (codeMachine code) s.2).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      21 / 20 * (g * tieLoss (q + 2 ^ 33 * (n + 1)) + advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 1)) n (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
end Threshold.Moulin
