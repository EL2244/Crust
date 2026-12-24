import MoulinCores.Proof.Wire.Plan
import MoulinCores.Proof.Cells

/-! # Boards between pads and locks

The keys and blinds of the keeper that is treated apart, and its last values before wrap and lock, are cells that are drawn at their
first read. A log holds the calls of `Hash` that the table answers. The test at the end asks whether one of them holds the true keys. -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} (R : Rings p)

/-- An attempt with a view. -/
abbrev Lab := Name × View
/-- The last values and the response of a message of Release. -/
abbrev Hid := (Fin (p.f + 1) → R.Λ .pass) × Vec 5 Fq
abbrev Four := ∀ t, R.Λ t
inductive Cell | keys (l : Lab) | blinds (l : Lab) | inner (l : Lab)
abbrev Cell.Val : Cell → Type | .keys _ | .blinds _ => Four R | .inner _ => Hid R
def Cell.law : (c : Cell) → PMF (c.Val R) | .keys _ | .blinds _ | .inner _ => unif _
abbrev Code := Prog Cell (Cell.Val R)
abbrev Tbl := Tab (Table.Val (R := R))
abbrev Cells := Tab (Cell.Val R)
/-- What a complete Release has shown of the keeper that is treated apart: key plus blind times wire, with the wires. -/
structure Shown where (owner : p.Party) (sum wire : Four R) (lie : Prop)
structure St where
  B : Board R := {}
  T : Tbl R := fun _ => none
  log : List (Hash R) := []
  shown : Lab → Option (Shown R) := fun _ => none

variable {R} (C C' : Finset p.Party)
def cell (c : Cell) : Code R (c.Val R) := call (R := Cell.Val R) c
def hid (m : Last R) : Hid R := (m.1 .pass, m.2)
def put (m : Last R) (h : Hid R) : Last R := (update m.1 .pass h.1, h.2)
def merge (n : Fin (p.f + 1)) (s : R.Secrets) (k β : Four R) : R.Secrets := fun t => update (s t) n (k t, β t)
/-- The keeper that is treated apart. -/
def lone (J : Job R) : p.Party := R.keeper J.setting.crew (apart (R := R) C' J.setting.crew)
/-- The honest signers. -/
def crowd (J : Job R) : Finset p.Party := p.signers J.setting.crew \ C

/-! ## Boards as hosts on the table -/
/-- The table answers its calls. The boards make no call of `H`. -/
def tab : (x : Bytes ⊕ Table R) → Tbl R → PMF (Two (fun _ => Out) Table.Val x × Tbl R)
  | .inl _, T => pure (0, T)
  | .inr z, T => ro Table.law z T
def onTable (h : Host R) (x : Post R) (s : Board R × Tbl R) : PMF (x.Reply × Board R × Tbl R) := under tab h x s
/-- The caller with `H` as its own draws. -/
def absorb (D : Caller R Prop) : Prog (Post R) Post.Reply Prop := Prod.fst <$> D.serve (σ := Bytes → Option Out)
  (fun | .inl z, T => sample (ro (fun _ => unif Out) z T) | .inr x, T => (·, T) <$> call x) fun _ => none

def secP (l : Label) (T : Tbl R) : PMF ((R.Secrets × R.Weights) × Tbl R) := lawWith tab (secretsOf l) T
def covP (J : Job R) (s : R.Secrets) (j : p.Party) (a : Name) (v : View) (m : Last R) (T : Tbl R) : PMF (Last R × Tbl R) :=
  if j = lone C' J then pure (m, T) else lawWith tab (cover C' J.setting s j (.release a v) m) T
/-- The board after the message `m` of `j`. -/
def noted (B : Board R) (j : p.Party) (l : Label) (J : Job R) (m : l.Msg R) : Board R :=
  { B with who := update B.who l (insert j (B.who l)), sent := update B.sent l (update (B.sent l) j m), jobs := update B.jobs l (some J) }
/-- The terms of the corrupt signers. -/
def theirs (J : Job R) (sχ : R.Secrets × R.Weights) (a : Name) (v : View) : Last R :=
  ∑ i ∈ p.signers J.setting.crew ∩ C, term C' J.setting 0 0 sχ i (.release a v) (p.signers J.setting.crew)
/-- The four wires. -/
def wiresOf (J : Job R) (χ : R.Weights) (v : View) : Four R := R.wires χ J.fixed.lead v J.values 1
/-- A message at a label that is no Release. -/
def plainSend (B : Board R) (j : p.Party) (l : Label) (J : Job R) : PMF (l.Msg R) := do
  let u : l.Msg R ← (match l with | .top .. | .stage .. | .release .. => unif _)
  let sχ : R.Secrets × R.Weights := (0, Classical.arbitrary _)
  pure (l.gather J.setting.crew j fun O => if (O \ C).erase j ⊆ B.who l then
    J.total C C' sχ l - ∑ i ∈ O ∩ C, term C' J.setting 0 0 sχ i l O - ∑ i ∈ (O \ C).erase j, B.sent l i else u)

/-! ## The middle boards -/
/-- `early`: the last sender completes the last values. `mid`: it sends uniform ones. `last`: the sums of the keeper apart are drawn first. -/
inductive Mode | early | mid | last
/-- The secrets of a complete Release, and the record of what it shows. -/
def secretsAt (mode : Mode) (S : St R) (J : Job R) (sχ : R.Secrets × R.Weights) (a : Name) (v : View) :
    Code R (R.Secrets × (Lab → Option (Shown R))) :=
  let n := apart (R := R) C' J.setting.crew; let Δ := wiresOf J sχ.2 v
  match mode with
  | .last => (fun σ => (merge n sχ.1 σ 0, update S.shown (a, v)
      (some ⟨lone C' J, σ, Δ, ¬ J.True v ∧ Δ .top = 0 ∧ Δ .low = 0 ∧ Δ .mask = 0⟩))) <$> sample (unif (Four R))
  | _ => do let k ← cell (.keys (a, v)); let β ← cell (.blinds (a, v)); pure (merge n sχ.1 k β, S.shown)
/-- A message of Release. -/
def release (mode : Mode) (S : St R) (j : p.Party) (a : Name) (v : View) (J : Job R) : Code R (Last R × St R) := do
  let l := Label.release a v
  let (sχ, T) ← sample (secP l S.T)
  let u ← sample (unif (Last R))
  if (crowd C J).erase j ⊆ S.B.who l then do
    let (s, shown) ← secretsAt C' mode S J sχ a v
    let rest : Last R := J.total C C' (s, sχ.2) l - theirs C C' J sχ a v
    let h ← if mode = .early ∧ j ≠ lone C' J then
        (fun ι => hid (rest - ∑ i ∈ ((crowd C J).erase j).erase (lone C' J), S.B.sent l i) - ι) <$> cell (.inner (a, v))
      else pure (hid u)
    let m := put (rest - ∑ i ∈ (crowd C J).erase j, S.B.sent l i) h
    let (out, T) ← sample (covP C' J sχ.1 j a v m T)
    let B := noted S.B j l J m
    pure (out, { S with
      B := if J.True v then { B with toNotes := B.toNotes.unlock C C' J.setting (s, sχ.2) a v (J.verdict C v) } else B, T, shown })
  else do
    let (out, T) ← sample (covP C' J sχ.1 j a v u T)
    pure (out, { S with B := noted S.B j l J u, T })
/-- One call of a middle board. -/
def core (mode : Mode) (x : Post R) (S : St R) : Code R (x.Reply × St R) :=
  if S.B.Allows C x then match x with
    | .fix a y => pure ((), { S with B := { S.B with fixed := update S.B.fixed a (some y) } })
    | .hash z => match S.B.set z with
      | some y => pure (some y, S)
      | none => (fun r => (some r.1, { S with T := r.2, log := z :: S.log })) <$> sample (ro Table.law (.hash z) S.T)
    | .send j (.release a v) J => release C C' mode S j a v J
    | .send j l J => (fun m => (m, { S with B := noted S.B j l J m })) <$> sample (plainSend C C' S.B j l J)
  else pure (x.refuse, S)
/-- Reads of cells whose values are ignored: keys and blinds at each Release, the blinds at a complete one, and the last values at the
message of the keeper apart. -/
inductive Touch | secrets | blinds | inner
def touch (w : Touch) (x : Post R) (S : St R) : Code R Unit :=
  if S.B.Allows C x then match x, w with
    | .send _ (.release a v) _, .secrets => do let _ ← cell (.keys (a, v)); let _ ← cell (.blinds (a, v)); pure ()
    | .send j (.release a v) J, .blinds =>
      if (crowd C J).erase j ⊆ S.B.who (.release a v) then (fun _ => ()) <$> cell (.blinds (a, v)) else pure ()
    | .send j (.release a v) J, .inner =>
      if j = lone C' J ∧ ¬ (crowd C J).erase j ⊆ S.B.who (.release a v) then (fun _ => ()) <$> cell (.inner (a, v)) else pure ()
    | _, _ => pure ()
  else pure ()
/-- A middle board with some of these reads in front. -/
def mid (ws : List Touch) (mode : Mode) (x : Post R) (S : St R) : Code R (x.Reply × St R) :=
  ws.foldr (fun w k => touch C C' w x S >>= fun _ => k) (core C C' mode x S)
/-- The same as a host on the state and the cells. -/
abbrev host (ws : List Touch) (mode : Mode) := under (ro (Cell.law R)) (mid C C' ws mode)

/-! ## The test at the end -/
/-- The owner and the keys of the wrap and lock that are treated apart under a label. -/
def keysAt (S : St R) (l : Lab) : Code R (Option (p.Party × Four R)) :=
  match S.shown l, S.B.jobs (.release l.1 l.2) with
  | some w, _ => (fun β => some (w.owner, fun t => w.sum t - β t * w.wire t)) <$> cell (.blinds l)
  | none, some J => (fun k => some (lone C' J, k)) <$> cell (.keys l)
  | none, none => pure none
/-- The point `z` is the wrap or the lock of the owner `o.1` with the keys `o.2`. -/
def Holds (z : Hash R) (l : Lab) (o : p.Party × Four R) : Prop := z = wrapAt l.1 l.2 o.1 o.2 ∨ z = .lock l.1 l.2 o.1 o.2
def labOf : Hash R → Lab | .weights a v | .wrap a v .. | .lock a v .. => (a, v)
def check (S : St R) (z : Hash R) : Code R Prop := (fun o => ∃ y ∈ o, Holds z (labOf z) y) <$> keysAt C' S (labOf z)
def anyOf (S : St R) : List (Hash R) → Code R Prop
  | [] => pure False
  | z :: l => do let a ← check C' S z; let b ← anyOf S l; pure (a ∨ b)
/-- The chance that a call in the log holds the true keys. -/
def risk (s : St R × Cells R) : ℝ≥0∞ := lazy (Cell.law R) (anyOf C' s.1 s.1.log) s.2 True

/-! ## The steps -/
variable (R) in
abbrev Env := Prog (Post R) Post.Reply Prop
def winOn (h : Host R) (D : Env R) : ℝ≥0∞ := mean (lawWith (onTable h) D ({}, fun _ => none)) fun r => ind r.1
def win (ws : List Touch) (mode : Mode) (D : Env R) : ℝ≥0∞ := mean (lawWith (host C C' ws mode) D ({}, fun _ => none)) fun r => ind r.1
def lose (ws : List Touch) (mode : Mode) (D : Env R) : ℝ≥0∞ := mean (lawWith (host C C' ws mode) D ({}, fun _ => none)) fun r => risk C' r.2
/-- The premises of all steps. -/
structure Fine (ε : ℝ) : Prop where (ok : p.Ok) (rings : R.Ok ε) (sub : C ⊆ C') (card : #C' = p.f)

end MoulinCores.Wire.Locks
