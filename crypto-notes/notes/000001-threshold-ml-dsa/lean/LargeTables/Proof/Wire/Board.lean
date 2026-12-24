import LargeTables.Statement.Wire.Translator

/-! # Messages apart from the signer: jobs, posts and the record of the board -/
noncomputable section
namespace LargeTables.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name)
open MoulinCores (Chal)
variable {p : Profile} (R : Rings p)

/-- All that the messages under a label read, but for blinds and covers. Only the points of C⁺ are read in mine. By position: the value ϖ, the verdict
bits and the response. -/
structure Job where
  (A : Mat) (mine : p.Party → Mine R) (noise : p.Party → Pair) (μ : Vec 5 Fq) (coin : p.Toss)
  (under : ℕ → Chal → R.long.P) (bit : ℕ → Fin 128 → Prop) (resp : ℕ → Chal → Vec 5 Fq)
/-- The calls of the board: Hash, a message, the test of a keeper on the view of its first release, and a showing on the view that sent the body. -/
inductive Post
  | hash (z : Hash R) | send (j : p.Party) (l : Label p) (J : Job R) (chals : List Chal) | test (j : p.Party) (v : View p) (π : Proof R)
  | show (j : p.Party) (v : View p) (i : Fin 16) (k : R.K)
variable {R} in
abbrev Post.Reply : Post R → Type | hash z => z.Val | send _ l .. => l.Msg R × l.Shut R | test .. | «show» .. => Prop
abbrev Env := Prog (Post R) Post.Reply
/-- Blinds by position and rank. -/
abbrev Blinds := Fin 16 → Fin p.T → R.K
/-- Covers by position. -/
abbrev Covers := Fin 16 → LinearMap.ker R.long.tr

variable {R} (C C' : Finset p.Party)
/-- The view before the last request. -/
def before (v : View p) : View p := if v.counts.length ≤ 1 then numbered v else { v with counts := v.counts.dropLast }
/-- The entry with the rank of l in S. -/
def ranked (b : Fin p.T → R.K) (S : Finset p.Party) (l : p.Party) : R.K := ∑ i : Fin p.T with i.val = #{l' ∈ S | l' < l}, b i
namespace Job
variable (J : Job R)
def coinAt (n : Name) (j : p.Party) : R.K := R.ptsK.fill R.slotK C' (R.enc J.coin) (fun c => (J.mine c).coin n) j
def blindAt (b : Blinds R) (v : View p) (i : Fin 16) (j : p.Party) (r : Fin p.T) : R.K :=
  R.ptsK.fill R.slotK C' (b i r) (fun c => ((J.mine c).attempt (position v i).attempt).blind r) j
/-- The verdict bit at the reported number. -/
def Passes (v : View p) (i : ℕ) : Prop := J.bit i (cellOf v i)
def bitAt (v : View p) (i : ℕ) (j : p.Party) : R.K :=
  R.ptsK.fill R.slotK C' (if J.Passes v i then 1 else 0) (fun c => ((J.mine c).kit (position v i).kit).bit (cellOf v i)) j
/-- The terms of j among O. -/
def term (b : Blinds R) (j : p.Party) : (l : Label p) → Finset p.Party → l.Msg R
  | .commit a, O => let μ := weighted (R := R) O j (bundled (R := R) C' J.μ (fun c => ((J.mine c).attempt a).μ) j)
    (modq (J.noise j).1 - μ, modq (J.noise j).2 + J.A.app μ)
  | .list l, O => R.ptsK.weight R.slotK O j * J.coinAt C' l.coin j
  | .number v, O => fun l => R.ptsK.weight R.slotK O j * ranked (J.blindAt C' b v 0 j) O l * (J.coinAt C' v.list.coin j - (v.toss.map R.enc).getD 0)
  | .release v, O => fun i => let w (l : p.Party) := R.ptsK.weight R.slotK O j * ranked (J.blindAt C' b v i j) O l
    (fun l => w l * (1 - J.bitAt C' v i j), fun l => w l * J.bitAt C' v i j)
/-- The points of numbers with the values y. -/
def numbersOf (chals : List Chal) (v : View p) (y : Fin 16 → R.long.P) (j : p.Party) : Numbers R := fun i => if i.val < v.list.positions.length then
  R.long.fill {R.base} C' (fun _ => y i) (fun c => (J.mine c).numbers chals v i) j else 0
/-- The values z + ϖ. -/
def masked (chals : List Chal) (z : Covers R) (i : Fin 16) : R.long.P := z i + J.under i (chals.getD i 0)
/-- The points of the response. -/
def responseAt (chals : List Chal) (v : View p) (i : ℕ) (j : p.Party) : Vec 5 Fq :=
  bundled (R := R) C' (J.resp i (chals.getD i 0)) (fun c => (J.mine c).response (position v i).attempt (chals.getD i 0)) j
/-- The true numbers. -/
def numbers (chals : List Chal) : List Long := chals.zipIdx.map fun x => (R.long.tr (J.under x.2 x.1)).val
/-- The sums of Commit. -/
def sums (a : Name) : Vec 5 Fq × Vec 6 Fq :=
  (fun i => ∑ j ∈ p.wide a i \ C, ((J.noise j).1 i : Fq) - J.μ i, fun i => ∑ j ∈ p.narrow a i \ C, ((J.noise j).2 i : Fq) + J.A.app J.μ i)
/-- The sum of all terms and keys under a label, for the keys k of the honest signers. -/
def total (b : Blinds R) : (l : Label p) → l.Msg R → l.Msg R
  | .commit a, _ => J.sums C a
  | .list _, _ => R.enc J.coin
  | .number v, k => fun l => ranked (b 0) v.list.signers l * (R.enc J.coin - (v.toss.map R.enc).getD 0) + k l
  | .release v, k => fun i => let β : R.K := if J.Passes v i then 1 else 0
    (fun l => ranked (b i) v.list.signers l * (1 - β) + (k i).1 l, fun l => ranked (b i) v.list.signers l * β + (k i).2 l)
end Job

variable (R) in
/-- What posts and the replies of tests fix: who has sent, jobs, the last view of a party on a coin, the keepers whose test held, the views of step 2
that completed on the true coin, the positions that passed, and the blinds and covers that have shown through a sum. -/
structure Rec where
  who : Label p → Finset p.Party := fun _ => ∅
  jobs : Label p → Option (Job R × List Chal) := fun _ => none
  bases : Listing p → Option (Job R) := fun _ => none
  last : p.Party → Name → Option (View p) := fun _ _ => none
  (cleared : Set (p.Party × View p) := ∅) (opened : Set (View p) := ∅) (passed : Set (Listing p × ℕ) := ∅) (blinds covers : Set Name := ∅)
namespace Rec
variable (B : Rec R)
/-- The message of j is the last honest one among O. -/
def Last (l : Label p) (O : Finset p.Party) (j : p.Party) : Prop := (O \ C).erase j ⊆ B.who l
/-- Coin and numbers are true, and no earlier position passes. -/
def Live (J : Job R) (chals : List Chal) (v : View p) (i : ℕ) : Prop := numbered v ∈ B.opened ∧ v.numbers = J.numbers chals ∧ ∀ k < i, ¬ J.Passes v k
/-- The positions whose sums show with this message. -/
def Shows (J : Job R) (chals : List Chal) (j : p.Party) (v : View p) (i : ℕ) : Prop :=
  Released v i ∧ B.Last C (.release v) v.list.signers j ∧ B.Live J chals v i
/-- Each honest party sends once under a label, all on one job. Its views on a coin form one chain, and a keeper releases after its test. -/
def Allows : Post R → Prop
  | .hash _ => True
  | .send j l J chals => j ∉ C ∧ j ∉ B.who l ∧ (B.jobs l = none ∨ B.jobs l = some (J, chals)) ∧ match l with
    | .commit _ => True
    | .list l => j ∈ l.signers ∧ #l.signers = p.T ∧ l.positions ≠ [] ∧ l.positions.length ≤ p.most ∧ l.items.Nodup ∧ B.last j l.coin = none ∧
        (B.bases l = none ∨ B.bases l = some J)
    | .number v => v.toss ≠ none ∧ v = numbered v ∧ B.last j v.list.coin = some { list := v.list } ∧ B.bases v.list = some J ∧
        chals.length = v.list.positions.length
    | .release v => v.toss ≠ none ∧ v.counts ≠ [] ∧ (∀ c ∈ v.counts, 0 < c) ∧ v.sent ≤ v.list.positions.length ∧ v.numbers.length = v.list.positions.length ∧
        B.last j v.list.coin = some (before v) ∧ B.jobs (.number (numbered v)) = some (J, chals) ∧
        (j ∈ keepers v.list.signers → v.counts.length = 1 → (j, v) ∈ B.cleared)
  | .test j v _ => j ∈ B.who (.number (numbered v)) ∧ j ∈ keepers v.list.signers ∧ v.counts.length = 1 ∧ v.numbers.length = v.list.positions.length
  | .show j v i _ => j ∈ B.who (.release v) ∧ Released v i
/-- A sum shows no blind and no cover that has shown before. -/
def Fresh : Post R → Prop
  | .send j (.number v) J _ => B.Last C (.number v) v.list.signers j →
      if v.toss = some J.coin then ∀ x ∈ v.list.positions, x.kit ∉ B.covers else (position v 0).attempt ∉ B.blinds
  | .send j (.release v) J chals => ∀ i, B.Shows C J chals j v i → (position v i).attempt ∉ B.blinds
  | _ => True
/-- The record after a message. -/
def sent (j : p.Party) (l : Label p) (J : Job R) (chals : List Chal) : Rec R :=
  let B' := { B with who := update B.who l (insert j (B.who l)), jobs := update B.jobs l (some (J, chals)) }
  let seen (v : View p) := update B.last j (update (B.last j) v.list.coin (some v))
  match l with
  | .commit _ => B'
  | .list l => { B' with bases := update B.bases l (some J), last := seen { list := l } }
  | .number v => let done := B.Last C (.number v) v.list.signers j
    { B' with
      last := seen v, opened := {u | u ∈ B.opened ∨ u = v ∧ done ∧ v.toss = some J.coin}
      covers := {κ | κ ∈ B.covers ∨ done ∧ v.toss = some J.coin ∧ ∃ x ∈ v.list.positions, x.kit = κ}
      blinds := {a | a ∈ B.blinds ∨ done ∧ v.toss ≠ some J.coin ∧ a = (position v 0).attempt} }
  | .release v => { B' with
      last := seen v, blinds := {a | a ∈ B.blinds ∨ ∃ i, B.Shows C J chals j v i ∧ a = (position v i).attempt}
      passed := {y | y ∈ B.passed ∨ ∃ i, B.Shows C J chals j v i ∧ J.Passes v i ∧ y = (v.list, i)} }
/-- The record after an allowed post with its reply. -/
def after : (x : Post R) → x.Reply → Rec R
  | .send j l J chals, _ => B.sent C j l J chals
  | .test j v _, r => { B with cleared := {y | y ∈ B.cleared ∨ r ∧ y = (j, v)} }
  | _, _ => B
/-- The replies of a strict board: a test holds only on true numbers of an opened view, and a showing only on a position that has passed. -/
def Strict : (x : Post R) → x.Reply → Prop
  | .test _ v _, r => r → numbered v ∈ B.opened ∧ ∃ y ∈ B.jobs (.number (numbered v)), v.numbers = y.1.numbers y.2
  | .show _ v i _, r => r → (v.list, i.val) ∈ B.passed
  | _, _ => True
end Rec
def Post.refuse : (x : Post R) → x.Reply | hash (.wrap ..) | hash (.lock ..) | hash (.body ..) => 0 | send .. => 0 | test .. | «show» .. => False
/-- Beside a strict board each post is allowed and fresh. -/
def Fair {α : Type} : Env R α → Rec R → Prop
  | .ret _, _ => True
  | .draw l k, B => ∀ b ∈ l.support, Fair (k b) B
  | .ask x k, B => B.Allows C x ∧ B.Fresh C x ∧ ∀ r, B.Strict x r → Fair (k r) (B.after C x r)
/-- Calls of Hash, tests and showings. -/
def counted : Post R → Bool | .send .. => false | _ => true
structure Fine : Prop where (ok : p.Ok) (rings : R.Ok) (two : p.f + 2 ≤ p.T) (sub : C ⊆ C') (card : #C' = p.f)

end LargeTables.Wire
