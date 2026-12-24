import Model.AK.BoxX
import Model.AX.Set
/-! All parties over the store, with adaptive corruption. -/
namespace E2E.AX
open MM Fields Classical Skel E2E E2E.RO E2E.AK
variable {K : Kem1}

inductive RCmdA (K : Kem1) | c (x : RCmd K) | corrupt (p : Party)
/-- Keys and hedge, if the party has a key. -/
inductive RAnsA (K : Kem1) | a (x : RAns K) | opened (x : Option (K.EK × K.DK × Bytes))
/-- met: parties that have made a key; gone: those of them that are corrupted. The other corrupt parties claim their keys. -/
structure ZA (K : Kem1) where
  U : Setup
  met : List Party := []
  gone : List Party := []
  s : RWorld K := {}
def Cor (U : Setup) (p : Party) : Prop := (U.com p.1).cor p.2 = true
def up {α : Type} : BP K α → AP K α
  | .ret x => .ret x
  | .ask q k => .ask (.q q) fun a => match a with | .a y => up (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => up (k b)
/-- The party that acts. -/
def partySlot (s : RWorld K) : RCmd K → Option Party
  | .ek p | .okRun p _ | .task p .. | .hear p .. => some p
  | .first h .. | .reply h .. | .handed h _ | .fin h | .request h .. | .unseal h .. | .phase h .. | .check h .. | .free h .. | .drop h
  | .copy h => (s.procs[h]?).map (·.p)
  | _ => none
/-- The party and all key places without a claimed key have made their keys. -/
def Keyed (U : Setup) (met : List Party) (p : Party) (hd : Head) : Prop :=
  p ∈ met ∧ ∀ j ∈ keyPlaces (U.par hd) (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2),
    (U.par hd).C j = false → partyAt hd j ∈ met
/-- No process names the committee d. -/
def Unread (s : RWorld K) (d : Nat) : Prop := ∀ P ∈ s.procs, P.hd.desc ≠ d ∧ P.hd.newDesc ≠ d
/-- A corrupted party whose key no process has read turns into a party that claims its key. -/
noncomputable def ZA.free (z : ZA K) (p : Party) : ZA K :=
  if p ∈ z.gone ∧ Unread z.s p.1 then { z with gone := z.gone.filter (· ≠ p), s := { z.s with eks := upd z.s.eks p none } } else z
noncomputable def rctrlA (cap : Caps) (E : Env) (np : Nat) (named : Bool) (z : ZA K) (q : RCmdA K) : AP K (RAnsA K × ZA K) :=
  let go := fun (U : Setup) (x : RCmd K) (l : List Party) =>
    (up (rctrl U cap E np named z.s x)).map fun r => (RAnsA.a r.1, { z with s := r.2, met := l ++ z.met })
  let no : AP K (RAnsA K × ZA K) := .ret (.a .quiet, z)
  let U0 := z.U.less z.gone
  match q with
  | .c x => if ∃ p, partySlot z.s x = some p ∧ Cor z.U p then no else match x with
    | .ro c => .ask (.adv c) fun a => match a with | .adv b _ => .ret (.a (.big b), z) | _ => Prog.fail
    | .ek p => go z.U (.ek p) [p]
    | .setEk p e => if Cor U0 p then go z.U (.setEk p e) [] else no
    | .task p hd name per seed => if Keyed U0 z.met p hd then go U0 (.task p hd name per seed) [] else no
    | x => go z.U x []
  | .corrupt p =>
    if ¬ z.U.Can p then .ret (.a .quiet, z.free p)
    else if p ∈ z.met then .ask (.corruption p) fun a => match a with
      | .opened e d y => .ret (.opened (some (e, d, y)), { z with U := z.U.add p, gone := p :: z.gone })
      | _ => Prog.fail
    else .ret (.opened none, { z with U := z.U.add p, s := { z.s with eks := upd z.s.eks p none } })
/-- Borne, for heads that are admitted; its failure persists under adaptive corruption. -/
def BorneA (U : Setup) (s : RWorld K) : Prop :=
  ∀ hd rid L, (U.par hd).Ok → Opens U s hd rid → Supports U hd L → ∃ i ∈ (U.par hd).hon L, OneLine U s rid i
theorem borneA {U : Setup} {s : RWorld K} (h : Borne U s) : BorneA U s := fun hd rid L _ => h hd rid L

abbrev RAdvA (K : Kem1) (α : Type) := Env → Prog (RCmdA K) (RAnsA K) α
/-- An end reads the committees as they stand then. -/
abbrev EndA (K : Kem1) (α : Type) := Env → α → Setup → RWorld K → BP K Bool
noncomputable def rprogA (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (pr : Setup → RWorld K → Prop) {α : Type} (A : RAdvA K α)
    (fin : EndA K α) (E : Env) : AP K Bool :=
  ((A E).via (rctrlA cap E np named) { U := U }).bind fun r => if pr r.2.U r.2.s then up (fin E r.1 r.2.U r.2.s) else .ret false
noncomputable def rplayA (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (pr : Setup → RWorld K → Prop) {α : Type} (A : RAdvA K α)
    (fin : EndA K α) (S : Sys (BQA K) (BAA K)) : Rat :=
  envLaw.E fun E => ((rprogA U cap np named pr A fin E).out S).Pr id
noncomputable def rforgedA : EndA K (Key × Bytes × Bytes) := fun E o U s => rforged (RSigned U) E o s
def OnlyHA {α : Type} (fin : EndA K α) : Prop := ∀ E o U s, Prog.Budget BQ.isCall (fin E o U s) 0
def RCmdA.cost (c : RCmd K → Nat) (n : Nat) : RCmdA K → Nat | .c x => c x | .corrupt _ => n
/-- Calls of H, of the other oracle, other commands (corruptions among them), and those that let a process decapsulate. -/
def WithinA {α : Type} (A : RAdvA K α) (qH qR qM qA : Nat) : Prop :=
  ∀ E, Prog.Budget (RCmdA.cost RCmd.isHash 0) (A E) qH ∧ Prog.Budget (RCmdA.cost RCmd.isRo 0) (A E) qR ∧
    Prog.Budget (RCmdA.cost RCmd.isMsg 1) (A E) qM ∧ Prog.Budget (RCmdA.cost RCmd.isKeyed 0) (A E) qA
/-- The store with labels over the ideal store. -/
noncomputable def boxLE (K : Kem1) (cd : Codec) (nk cm : Nat) : Sys (BQA K) (BAA K) :=
  over boxL {} (boxX (early (boxI cd true)) nk cm)

def isCutA : RCmdA K → RAnsA K → Bool | .c q, .a a => q.isHear && a.isCut | _, _ => false
def stopA {α : Type} : Prog (RCmdA K) (RAnsA K) α → Prog (RCmdA K) (RAnsA K) (Option α)
  | .ret x => .ret (some x)
  | .ask q k => .ask q fun a => if isCutA q a then .ret none else stopA (k a)
  | .coin d k => .coin d fun b => stopA (k b)
def orCutA {α : Type} (fin : EndA K α) : EndA K (Option α) := fun E o U s => match o with | some x => fin E x U s | none => .ret true
inductive StopsA {α : Type} : Prog (RCmdA K) (RAnsA K) α → Prog (RCmdA K) (RAnsA K) (Option α) → Prop
  | ret (x) : StopsA (.ret x) (.ret (some x))
  | coin {β : Type} (d : Dist β) {f g} : (∀ b, StopsA (f b) (g b)) → StopsA (.coin d f) (.coin d g)
  | ask (q) {f g} : (∀ a, isCutA q a = false → StopsA (f a) (g a)) → StopsA (.ask q f) (.ask q g)
def StmtNoCutA (K : Kem1) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (α : Type) (A : RAdvA K α)
    (A' : RAdvA K (Option α)) (fin : EndA K α), np ≤ 2 ^ 120 → (∀ E, StopsA (A E) (A' E)) →
  rplayA U cap np named BorneA A' (orCutA fin) (boxLE K cd nk cm) ≤ rplayA U cap np named BorneA A fin (boxLE K cd nk cm)

end E2E.AX
