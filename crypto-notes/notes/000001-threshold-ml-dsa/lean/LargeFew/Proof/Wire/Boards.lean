import LargeFew.Statement.Wire.Translator
import Common.Tools.OracleTable

/-! # Two boards: coins with MACs, and sums with keys

The messages are apart from the book. A board answers posts on the cells of Table. Each board has cells of its own, and passes reads of all others on. -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name)
open LargeTables (Long statistic index)
open scoped ENNReal
variable {p : Profile} (R : Rings p)

abbrev OnCells := Prog (Table R) Table.Val
/-- Code of the statement that calls the tables alone. -/
abbrev Bare := With R Empty fun _ => Unit
variable {R}
def onCells {α : Type} (q : Bare R α) : OnCells R α := q.via fun | .inr z => call (R := Table.Val) z
/-- The chance that a caller returns True beside a board. -/
def win {X σ : Type} {Y : X → Type} (h : (x : X) → σ → OnCells R (Y x × σ)) (s : σ) (D : Prog X Y Prop) : ℝ≥0∞ :=
  mean (lawWith (ro Table.law) (D.serve h s) fun _ => none) fun r => ind r.1.1
/-- Each post meets P on the record, along the replies that meet ok. -/
def Fair {X ρ α : Type} {Y : X → Type} (P : ρ → X → Prop) (ok : (x : X) → Y x → Prop) (after : ρ → (x : X) → Y x → ρ) : Prog X Y α → ρ → Prop
  | .ret _, _ => True
  | .draw l k, B => ∀ b ∈ l.support, Fair P ok after (k b) B
  | .ask x k, B => P B x ∧ ∀ r, ok x r → Fair P ok after (k r) (after B x r)
variable (C C' : Finset p.Helper) (Cs : Finset p.Signer)

/-! ## Coins and MACs -/
namespace Toss
variable (R) in
/-- A read of a cell of the other board, a call on a commitment, Salts, the MACs of a hand-off, the test of Take, List, and the test of told seeds. The mark ok says
whether the functionality lets the test pass. -/
inductive Post
  | other (z : Table R) | hash (j : p.Signer) (n i : ℕ) (e : Word) | draw (j : p.Signer) (n coins : ℕ) | macs (a : p.Helper) (x : p.Req)
  | take (j : p.Signer) (x : p.Req) (mac : Word) (ok : Prop) | list (j : p.Signer) (l : Listing p) (last : Prop)
  | test (j : p.Signer) (l : Listing p) (own : Word) (e : Seeds p) (ok : Prop)
/-- List gives the signer that is barred, the seeds that were found, and the seed that leaves. -/
abbrev Post.Reply : Post R → Type
  | other z => z.Val | hash .. => Digest | draw .. => Fin p.most → Digest | macs .. => p.Signer → Word | take .. | test .. => Prop
  | list .. => Option p.Signer × Seeds p × Word
/-- The cells of this board. -/
def Mine : Table R → Prop | .hash (.commit ..) | .mac .. | .seed .. | .seal .. => True | _ => False
/-- The true commitment. -/
def sealed (j : p.Signer) (n i : ℕ) : Bare R Digest := do look (.hash (.commit j n i (← look (.seed j n i))))
/-- Coins.barred on the true commitments. -/
def barring (M : Coins p) (l : Listing p) (j : p.Signer) : Bare R (Option p.Signer) := do
  let c ← each p.N' fun i => if i ∈ l.signers \ Cs then sealed i (l.coin.1.salt i) l.coin.2 else pure 0
  pure ({i ∈ l.signers \ Cs | c i ≠ l.root i}.min.or (if ∃ i ∈ l.signers ∩ Cs, M.found l i = none then some j else none))
def real : (x : Post R) → Coins p → OnCells R (x.Reply × Coins p)
  | .other z, M => (·, M) <$> call (R := Table.Val) z
  | .hash j n i e, M => onCells ((fun c => (c, M.hear j n i e c)) <$> look (.hash (.commit j n i e)))
  | .draw j n coins, M => onCells ((·, M) <$> each p.most fun i => if i.val < coins then sealed j n i else pure 0)
  | .macs a x, M => onCells ((·, M) <$> macs Cs x a)
  | .take j x mac _, M => onCells ((·, M) <$> macsHold C j x mac)
  | .list j l last, M => onCells do
    let b ← if last then barring Cs M l j else pure none
    pure ((b, fun i => (M.found l i).getD 0, ← look (.seed j (l.coin.1.salt j) l.coin.2)), M)
  | .test j l own e _, M => onCells ((fun c => (Gives j l own e c, l.signers.toList.foldl (fun M i => M.hear i (l.coin.1.salt i) l.coin.2 (e i) (c i)) M)) <$>
    opening (look <| .hash <| .commit · · · ·) l e)
def lean : (x : Post R) → Coins p → OnCells R (x.Reply × Coins p)
  | .other z, M => (·, M) <$> call (R := Table.Val) z
  | .hash j n i e, M => onCells ((fun c => (c, M.hear j n i e c)) <$> M.read j n i e)
  | .draw j n coins, M => onCells ((·, M) <$> each p.most fun i => if i.val < coins then look (.seal j n i) else pure 0)
  | .macs a x, M => onCells ((·, M) <$> macs Cs x a)
  | .take j x mac ok, M => onCells ((fun t => (t ∧ ok, M)) <$> macsHold C j x mac)
  | .list j l last, M => onCells do
    let b ← if last then M.barred Cs l j else pure none
    let e ← sample (unif Word)
    (fun S => ((b, fun i => (M.found l i).getD 0, e), S)) <$> M.tie j (l.coin.1.salt j) l.coin.2 e
  | .test j l own e ok, M => onCells ((fun t => (t.1 ∧ ok, t.2)) <$> M.test j l own e)
variable (p) in
/-- Salts with their numbers of coins, the list on which a seed has left, MACs that were sent, tests of Take, barred signers, and the seeds of complete lists with no ⊥. -/
structure Rec where
  (drawn : p.Signer → ℕ → Option ℕ := fun _ _ => none) (left : p.Signer × ℕ × ℕ → Option (Listing p × Word) := fun _ => none)
  (sent : Set (p.Helper × p.Req) := ∅) (tried : Set (p.Signer × p.Req) := ∅)
  (barred : Listing p → Option p.Signer := fun _ => none) (settled : Listing p → Option (Seeds p) := fun _ => none)
namespace Rec
variable (B : Rec p)
/-- The seed of i that has left on the list l. -/
def seedOn (l : Listing p) (i : p.Signer) : Option Word := (B.left (i, l.coin.1.salt i, l.coin.2)).bind fun y => if y.1 = l then some y.2 else none
def Allows : Post R → Prop
  | .other z => ¬ Mine z
  | .draw j n coins => j ∉ Cs ∧ B.drawn j n = none ∧ coins ≤ p.most
  | .take j x _ ok => (j, x) ∉ B.tried ∧ (¬ ok → ∃ a ∈ x.helpers \ C, p.self j ≠ some a ∧ (a, x) ∉ B.sent)
  | .list j l last => j ∈ l.signers \ Cs ∧ #l.signers = p.T ∧ (∃ c ∈ B.drawn j (l.coin.1.salt j), l.coin.2 < c) ∧
      B.left (j, l.coin.1.salt j, l.coin.2) = none ∧ (last ↔ ∀ i ∈ (l.signers \ Cs).erase j, B.seedOn l i ≠ none)
  | .test j l own e ok => B.seedOn l j = some own ∧ (¬ ok → B.barred l = some j ∨ ∃ e' ∈ B.settled l, e' ≠ e)
  | _ => True
def after : (x : Post R) → x.Reply → Rec p
  | .draw j n coins, _ => { B with drawn := update B.drawn j (update (B.drawn j) n (some coins)) }
  | .macs a x, _ => { B with sent := insert (a, x) B.sent }
  | .take j x .., _ => { B with tried := insert (j, x) B.tried }
  | .list j l last, r => { B with
      left := update B.left (j, l.coin.1.salt j, l.coin.2) (some (l, r.2.2)), barred := update B.barred l ((B.barred l).or r.1)
      settled := if last ∧ (B.barred l).or r.1 = none then
        update B.settled l (some (update (fun i => if i ∈ l.signers ∩ Cs then r.2.1 i else (B.seedOn l i).getD 0) j r.2.2)) else B.settled }
  | .test _ l .., r => if r then { B with barred := update B.barred l ((B.barred l).or {i ∈ l.signers \ Cs | B.seedOn l i = none}.min) } else B
  | _, _ => B
end Rec
/-- The replies of a strict board. -/
def Strict : (x : Post R) → x.Reply → Prop
  | .take _ _ _ ok, r | .test _ _ _ _ ok, r => r → ok
  | .list _ l last, r => ∀ b ∈ r.1, last ∧ b ∈ l.signers \ Cs
  | _, _ => True
abbrev Just {α : Type} (D : Prog (Post R) Post.Reply α) (B : Rec p) : Prop := Fair (Rec.Allows C Cs) (Strict Cs) (Rec.after Cs) D B
def Calls {α : Type} (D : Prog (Post R) Post.Reply α) (g u : ℕ) : Prop := Law.Calls (· matches .hash ..) D g ∧
  Law.Calls (fun | .draw .. | .take .. | .list .. | .test .. => true | _ => false) D u
end Toss

/-! ## Sums and keys -/
variable (R) in
/-- All that the messages under a name read, beside the cells. -/
structure Job where (key : Key) (vault : Vault p) (named : Named R)
namespace Job
variable (J : Job R)
/-- The noise is zero at corrupt makers, and its first part outside R₁. -/
def Ok (x : p.Req) : Prop := ∀ n ∈ x.allAttempts, ∀ t, (p.maker x n t ∈ C → J.vault.noise x n t = 0) ∧ (p.T₁ ≤ t.val → (J.vault.noise x n t).1 = 0)
/-- Two jobs agree on all that belongs to x. -/
def Agree (x : p.Req) (J' : Job R) : Prop := J.key = J'.key ∧ J.named = J'.named ∧
  (∀ n ∈ x.allAttempts, J.vault.nonces n = J'.vault.nonces n ∧ J.vault.noise x n = J'.vault.noise x n) ∧ ∀ κ ∈ x.allKits, J.vault.kits κ = J'.vault.kits κ
def number (v : View p) (i : ℕ) : Long := statistic J.key.2 (J.vault.nonces (v.list.at i).attempt) (chal v i) + (J.vault.kits (v.list.at i).kit).mask
/-- The verdict bit at the told number. -/
def Passes (v : View p) (i : ℕ) : Prop := (J.vault.kits (v.list.at i).kit).Passes (index (v.told.getD i 0))
def verdict (v : View p) (i : ℕ) : Option (Vec 5 Fq) :=
  if J.Passes v i then some (modq (∑ t, J.vault.noise v.list.coin.1 (v.list.at i).attempt t).1 + modq (scale (chal v i) J.key.2.1)) else none
/-- All told numbers up to the last answered position are true, and no earlier position passes. -/
def Live (v : View p) (i : ℕ) : Prop := (∀ n < v.answered, v.told[n]? = some (J.number v n)) ∧ ∀ n < i, ¬ J.Passes v n
/-- What Mask and Release show at the last message. -/
def Shows (v : View p) (d : Shown) : Prop := ∀ i : Fin 16, (Masks v i → d.1 i = some (J.number v i)) ∧
  d.2 i = if Answers v i ∧ J.Live v i then some (J.verdict v i) else none
end Job
variable (R) in
/-- A view on which a signer sends steps 2 to 4. -/
structure Sound (v : View p) : Prop where
  steps : v.steps ≠ []
  short : v.picks.length ≤ v.list.positions.length ∧ v.list.positions.length ≤ p.longest
  items : v.list.items.Nodup ∧ ∀ y ∈ v.list.positions, v.list.coin.1.Pairs y.attempt y.kit
  told : ∀ t, ∀ y ∈ v.steps[t]?, y.numbers = numbers R (upTo v t) y.said ∧ Formed R (upTo v t) y.said ∧
    (upTo v t).told.length + y.numbers.length = (upTo v t).picks.length
namespace Sum
variable (R) in
/-- A read of a cell of the other board, a call of Hash, a hand-off, a message for steps 2 to 4, a response and a showing. -/
inductive Post
  | other (z : Table R) | hash (z : Hash R) | hand (a : p.Helper) (x : p.Req) (J : Job R) (Ω : Name → Vec 6 Fq) (done : Set p.Helper)
  | step (j : p.Signer) (v : View p) (y : p.Helper → Wires R) (d : Option Shown) | respond (j : p.Signer) (v : View p) (i : ℕ)
  | show (j : p.Signer) (v : View p) (i : ℕ) (k : R.K) (ok : Prop)
abbrev Post.Reply : Post R → Type
  | other z => z.Val | hash z => z.Val | hand .. => Rows R × (Fin p.most → Slot R → Vec 6 Fq) | step .. => Message R | respond .. => Vec 5 Fq | «show» .. => Prop
def real : (x : Post R) → Sums R → OnCells R (x.Reply × Sums R)
  | .other z, M => (·, M) <$> call (R := Table.Val) z
  | .hash z, M => onCells ((·, M) <$> look (.hash z))
  | .hand a x J .., M => onCells ((·, M) <$> hand C C' Cs J.key J.vault J.named x a)
  | .step j v .., M => onCells ((·, M) <$> send C Cs j v)
  | .respond j v i, M => onCells ((·, M) <$> respond C j v i)
  | .show j v i k _, M => onCells ((fun y => (k = y, M)) <$> look (.sigma v i j true))
def lean : (x : Post R) → Sums R → OnCells R (x.Reply × Sums R)
  | .other z, M => (·, M) <$> call (R := Table.Val) z
  | .hash (.lock v i j k), M => onCells ((·, M) <$> M.read v i j k)
  | .hash z, M => onCells ((·, M) <$> look (.hash z))
  | .hand a x _ Ω done, M => onCells (M.handing C done Ω a x)
  | .step j v y d, M => onCells (M.fake C Cs y j v d)
  | .respond j v i, M => onCells ((·, M) <$> look (.ahead v i j))
  | .show j v i k ok, M => onCells ((fun y => (k = y ∧ ok, M)) <$> look (.sigma v i j true))
variable (R) in
/-- The first job under each name, who has handed and who has sent, the kits whose Mask is complete, and the positions and attempts that have passed. -/
structure Rec where
  (jobs : p.Req → Option (Job R) := fun _ => none) (handed : Set (p.Helper × p.Req) := ∅) (who : View p → Finset p.Signer := fun _ => ∅)
  (kits : Finset Name := ∅) (passed : Set (Listing p × ℕ) := ∅) (won : Set Name := ∅)
/-- The kits that a view masks. -/
def maskedKits (v : View p) : Finset Name := ({i | Masks v i.val} : Finset (Fin 16)).image fun i => (v.list.at i).kit
namespace Rec
variable (B : Rec R)
/-- The rules, for at most k kits. -/
def Allows (k : ℕ) : Post R → Prop
  | .other z => Toss.Mine z
  | .hash z => ¬ Toss.Mine (.hash z)
  | .hand a x J Ω done => a ∉ C ∧ (a, x) ∉ B.handed ∧ Fits x ∧ J.Ok C x ∧ (∀ J' ∈ B.jobs x, J.Agree x J') ∧
      (∀ n ∈ x.allAttempts, Ω n = image J.key.1.2 (∑ t, J.vault.noise x n t)) ∧ done = {l | l = a ∨ (l, x) ∈ B.handed}
  | .step j v y d => j ∈ v.list.signers \ Cs ∧ j ∉ B.who v ∧ Sound R v ∧ ((before v).steps ≠ [] → j ∈ B.who (before v)) ∧
      (∀ v', j ∈ B.who v' → v'.list.coin = v.list.coin → ∃ t, v' = upTo v t) ∧ (d ≠ none ↔ (v.list.signers \ Cs).erase j ⊆ B.who v) ∧
      (∃ J ∈ B.jobs v.list.coin.1, y = J.named.points ∧ ∀ d' ∈ d, J.Shows v d') ∧
      ∀ d' ∈ d, Disjoint (maskedKits v) B.kits ∧ #(B.kits ∪ maskedKits v) ≤ k ∧ ∀ i : Fin 16, (d'.2 i).join ≠ none → (v.list.at i).attempt ∉ B.won
  | .respond j v i => j ∈ B.who v ∧ Answers v i
  | .show j v i _ ok => j ∈ B.who v ∧ Answers v i ∧ (¬ ok → (v.list, i) ∉ B.passed)
def after : (x : Post R) → x.Reply → Rec R
  | .hand a x J .., _ => { B with jobs := update B.jobs x ((B.jobs x).or (some J)), handed := insert (a, x) B.handed }
  | .step j v _ d, _ => { B with
      who := update B.who v (insert j (B.who v)), kits := if d = none then B.kits else B.kits ∪ maskedKits v
      passed := {y | y ∈ B.passed ∨ ∃ d' ∈ d, ∃ i : Fin 16, (d'.2 i).join ≠ none ∧ y = (v.list, i.val)}
      won := {a | a ∈ B.won ∨ ∃ d' ∈ d, ∃ i : Fin 16, (d'.2 i).join ≠ none ∧ a = (v.list.at i).attempt} }
  | _, _ => B
end Rec
def Strict : (x : Post R) → x.Reply → Prop | .show _ _ _ _ ok, r => r → ok | _, _ => True
abbrev Just {α : Type} (k : ℕ) (D : Prog (Post R) Post.Reply α) (B : Rec R) : Prop := Fair (fun B => Rec.Allows C Cs B k) Strict Rec.after D B
def Calls {α : Type} (D : Prog (Post R) Post.Reply α) (g u : ℕ) : Prop := Law.Calls (· matches .hash _) D g ∧ Law.Calls (· matches .show ..) D u
end Sum

end LargeFew.Wire
