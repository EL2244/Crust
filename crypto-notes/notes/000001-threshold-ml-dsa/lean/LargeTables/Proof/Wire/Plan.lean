import LargeTables.Proof.Wire.Ops

/-! # The four boards, and the steps between them -/
noncomputable section
namespace LargeTables.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Shares)
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

variable (R) in
/-- Terms and shut points before the streams of bodies, the points under wraps that were opened, and the values that were set over Hash. -/
structure Mem where
  (sent : (l : Label p) → p.Party → l.Msg R := fun _ _ => 0) (shut : (l : Label p) → p.Party → l.Shut R := fun _ _ => 0)
  (opened : View p → Option (p.Party → Numbers R) := fun _ => none) (set : (z : Hash R) → Option z.Val := fun _ => none)
def Mem.keep (M : Mem R) (j : p.Party) (l : Label p) (m : l.Msg R) (z : l.Shut R) : Mem R :=
  { M with sent := update M.sent l (update (M.sent l) j m), shut := update M.shut l (update (M.shut l) j z) }
def coversO (v : View p) : Ops R (Covers R) := coversWith (fun κ => op (.cell (.cover κ))) v
/-- The blinds that the terms under a label read. -/
def blindsO : Label p → Ops R (Blinds R)
  | .number v => each 16 fun i => if i = 0 then op (.cell (.blind (position v i).attempt)) else pure 0
  | .release v => each 16 fun i => if Released v i then op (.cell (.blind (position v i).attempt)) else pure 0
  | _ => pure 0
/-- The keys of the honest members of S for one use. -/
def keysO (S : Finset p.Party) (u : Use) (v : View p) (i : ℕ) : Ops R (Terms R) :=
  each p.N fun l => if l ∈ S \ C then op (.cell (.table (.key u v i l))) else pure 0
/-- All keys under a label. -/
def allKeys : (l : Label p) → Ops R (l.Msg R)
  | .number v => keysO C v.list.signers .wrap v 0
  | .release v => each 16 fun i => do pure (← keysO C v.list.signers .lock v i, ← keysO C v.list.signers .next v i)
  | _ => pure 0
/-- The true points under the wrap or the locks. -/
def shutO (j : p.Party) (J : Job R) (chals : List Chal) : (l : Label p) → Ops R (l.Shut R)
  | .number v => do
    let y := J.numbersOf C' chals v (J.masked chals (← coversO v)) j
    pure ((y, ← ops (macs C v j y)) + (← op (.own (.wrap v j)) : Numbers R × Terms R))
  | .release v => each 16 fun i => if Released v i then (fun x : Vec 5 Fq => J.responseAt C' chals v i j + x) <$> op (.own (.lock v i j)) else pure 0
  | _ => pure 0
def bodiesO (j : p.Party) : (l : Label p) → Ops R (l.Msg R × l.Shut R)
  | .release v => (fun b : Fin 16 → (Terms R × Terms R) × Vec 5 Fq => (Label.gather j (.release v) fun _ i => (b i).1, fun i => (b i).2)) <$>
      each 16 fun i => if p.chain ∧ Released v i then op (.own (.body v i j)) else pure 0
  | _ => pure 0
/-- The keys that the message of j shows. -/
def shownKeys (B : Rec R) (j : p.Party) (J : Job R) (chals : List Chal) : Label p → Set (KeyAt p)
  | .number v => {c | B.Last C (.number v) v.list.signers j ∧ v.toss = some J.coin ∧ ∃ l ∈ v.list.signers \ C, c = ⟨.wrap, v, 0, l⟩}
  | .release v => {c | ∃ i, B.Shows C J chals j v i ∧ ∃ l ∈ v.list.signers \ C, c = ⟨if J.Passes v i then .lock else .next, v, i, l⟩}
  | _ => ∅
/-- The terms of j, where the last one completes the sum of all senders to total. -/
def completed (B : Rec R) (M : Mem R) (j : p.Party) (l : Label p) (J : Job R) (total u : l.Msg R) : l.Msg R :=
  l.gather j fun O => if B.Last C l O j then total - ∑ i ∈ O ∩ C, (J.mine i).term i J.A 0 l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
/-- The signers of a label of the steps after the message. -/
def Label.signers : Label p → Finset p.Party | commit _ => ∅ | list l => l.signers | number v | release v => v.list.signers

variable (R) in
abbrev Sender := (j : p.Party) → (l : Label p) → Job R → List Chal → Rec R → Mem R → Ops R ((l.Msg R × l.Shut R) × Mem R)
/-- The messages of the protocol. -/
def realSend : Sender R := fun j l J chals _ M => do
  let b ← blindsO l; let pads : Sym2 p.Party → l.Msg R ← op (.cell (.table (.pads l))); let keys ← ops (keyed j l)
  let u := l.gather j fun O => J.term C' b j l O + keys + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))
  pure ((u, ← shutO C C' j J chals l) + (← bodiesO j l), M)
/-- Pads are gone. An entry is uniform, or completes its sum. -/
def padSend : Sender R := fun j l J chals B M => do
  let (b, k) ← if B.Last C l l.signers j then do pure (← blindsO l, ← allKeys C l) else pure (0, 0)
  let m := completed C B M j l J (J.total C b l k) (← sample (l.any R))
  let z ← shutO C C' j J chals l
  pure ((m, z) + (← bodiesO j l), M.keep j l m z)
/-- The total that the translator names, on true values. -/
def namedTotal (B : Rec R) (j : p.Party) (J : Job R) (chals : List Chal) : (l : Label p) → Ops R (l.Msg R)
  | .commit a => pure (J.sums C a)
  | .list _ => pure (R.enc J.coin)
  | .number v => if B.Last C (.number v) v.list.signers j ∧ v.toss = some J.coin then keysO C v.list.signers .wrap v 0 else sample (unif (Terms R))
  | .release v => do
    let u ← sample ((Label.release v).any R)
    each 16 fun i => if B.Shows C J chals j v i then
      (if J.Passes v i then (·, (u i).2) <$> keysO C v.list.signers .lock v i else ((u i).1, ·) <$> keysO C v.list.signers .next v i) else pure (u i)
/-- The streams of all honest wraps are set on the values y. -/
def unwrapO (J : Job R) (chals : List Chal) (v : View p) (y : Fin 16 → R.long.P) (M : Mem R) : Ops R (Mem R) :=
  (v.list.signers \ C).toList.foldlM (fun (M : Mem R) l => do
    let z := Hash.wrap v l (← op (.cell (.table (.key .wrap v 0 l)))); let y := J.numbersOf C' chals v y l
    pure { M with set := update M.set z (some (M.shut (.number v) l - (y, ← ops (macs C v l y)))) })
    { M with opened := update M.opened v (some (J.numbersOf C' chals v y)) }
/-- The streams of all honest locks at position i are set. -/
def unlockO (J : Job R) (chals : List Chal) (v : View p) (i : Fin 16) (M : Mem R) : Ops R (Mem R) :=
  (v.list.signers \ C).toList.foldlM (fun (M : Mem R) l => do
    let h := Hash.lock v i l (← op (.cell (.table (.key .lock v i l))))
    pure { M with set := update M.set h (some ((M.shut (.release v) l : Fin 16 → Vec 5 Fq) i - J.responseAt C' chals v i l)) }) M
/-- The messages of the translator on true values. The values under the wraps come from val. -/
def lockSend (val : Job R → List Chal → View p → Ops R (Fin 16 → R.long.P)) : Sender R := fun j l J chals B M => do
  let total ← namedTotal C B j J chals l
  let m := completed C B M j l J total (← sample (l.any R))
  let z ← sample (l.noise R); let b ← bodiesO j l; let M := M.keep j l m z
  let M ← match l with
    | .number v => if B.Last C (.number v) v.list.signers j ∧ v.toss = some J.coin then do unwrapO C C' J chals v (← val J chals v) M else pure M
    | .release v => (List.finRange 16).foldlM (fun M (i : Fin 16) => if B.Shows C J chals j v i.val ∧ J.Passes v i then unlockO C C' J chals v i M else pure M) M
    | _ => pure M
  pure ((m, z) + b, M)
/-- From the covers, or drawn with the true traces. -/
def byCovers (J : Job R) (chals : List Chal) (v : View p) : Ops R (Fin 16 → R.long.P) := J.masked chals <$> coversO v
def byTraces (J : Job R) (chals : List Chal) (_ : View p) : Ops R (Fin 16 → R.long.P) :=
  each 16 fun i => sample (given (unif R.long.P) fun y => ((R.long.tr y).val : Long) = (J.numbers chals).getD i 0)
/-- The points that the keeper j computes are y at all other honest signers. -/
def Agrees (π : Proof R) (v : View p) (j : p.Party) (y : p.Party → Numbers R) : Prop := ∀ l ∈ (v.list.signers \ C).erase j, π.at j (y j) (R.long.pts.x l) = y l
/-- The test as a probe. If strict holds, the reply is also cut to sound tests. -/
def probed (strict : Prop) (j : p.Party) (v : View p) (π : Proof R) (B : Rec R) (_ : Mem R) : Ops R Prop :=
  (B.jobs (.number (numbered v))).elim (pure False) fun y => do
    let ok : Prop ← if numbered v ∈ B.opened then (fun z => Agrees C π v j (y.1.numbersOf C' y.2 v (y.1.masked y.2 z))) <$> coversO v else pure False
    (fun t : Prop => t ∧ (strict → ok)) <$> op (.probe ok (.keeper j v π y.1 y.2))
/-- The test of the translator, on the points that it has opened. -/
def recalled (j : p.Party) (v : View p) (π : Proof R) (_ : Rec R) (M : Mem R) : Ops R Prop :=
  (M.opened (numbered v)).elim (pure False) fun y => (· ∧ Agrees C π v j y) <$> ops (π.holds C v j (y j))
/-- A board from its messages and its test. If strict holds, a showing counts only on a position that has passed. -/
def board (f : Sender R) (t : p.Party → View p → Proof R → Rec R → Mem R → Ops R Prop) (strict : Prop) (x : Post R) (s : Rec R × Mem R) :
    Ops R (x.Reply × Rec R × Mem R) :=
  if s.1.Allows C x then match x with
    | .hash z => (·, s) <$> (s.2.set z).elim (op (.hash z)) pure
    | .send j l J chals => do
      let r ← f j l J chals s.1 s.2; op (.opens (shownKeys C s.1 j J chals l)); pure (r.1, s.1.sent C j l J chals, r.2)
    | .test j v π => (fun r => (r, s.1.after C (.test j v π) r, s.2)) <$> t j v π s.1 s.2
    | .show j v i k => let ok := (v.list, i.val) ∈ s.1.passed
      (fun r : Prop => (r ∧ (strict → ok), s)) <$> op (.probe ok (.key ⟨.lock, v, i, j⟩ k))
  else pure (x.refuse, s)
def realO := board (R := R) C (realSend C C') (probed C C' False) False
def padO := board (R := R) C (padSend C C') (probed C C' False) False
def lockO := board (R := R) C (lockSend C C' byCovers) (probed C C' True) True
def leanO := board (R := R) C (lockSend C C' byTraces) (recalled C) True
/-- An environment with a board around the operations. -/
def beside' (h : (x : Post R) → Rec R × Mem R → Ops R (x.Reply × Rec R × Mem R)) (D : Env R Prop) : Ops R Prop := Prod.fst <$> D.serve h ({}, {})

/-- Pads, and the sums of weighted points. It is exact. -/
def StepPads : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (D : Env R Prop), Fine (R := R) C C' →
  win₁ C C' (beside' (realO C C') D) ≤ win₁ C C' (beside' (padO C C') D)
/-- Boards are proper callers. -/
def StepProper : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (D : Env R Prop),
  Proper (beside' (padO C C') D) ∧ Proper (beside' (lockO C C') D)
/-- On the second host, wraps and locks are set late, and a blind or a body under a shut chain hides its sum. -/
def Moves : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (D : Env R Prop), Fine (R := R) C C' → Fair C D {} →
  win₂ C C' (beside' (padO C C') D) ≤ win₂ C C' (beside' (lockO C C') D) ∧ lose₂ C C' (beside' (padO C C') D) ≤ lose₂ C C' (beside' (lockO C C') D)
/-- Each call of Hash, test and showing adds at most 1/|K|. -/
def Rare : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (D : Env R Prop) (n : ℕ), Fine (R := R) C C' → Fair C D {} →
  Law.Calls counted D n → lose₂ C C' (beside' (lockO C C') D) ≤ n * .ofReal p.luck
/-- A cover that shows once gives a uniform value with its trace. It is exact. -/
def StepLean : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (D : Env R Prop), Fine (R := R) C C' → Fair C D {} →
  win₁ C C' (beside' (lockO C C') D) ≤ win₁ C C' (beside' (leanO C C') D)

end LargeTables.Wire
