import RobustTables.Statement.Claims
import MoulinTables.Proof.Wire.Ends.Kept
import MoulinTables.Proof.Wire.Sums
import MoulinCores.Proof.Cells

/-! # After the message: both games under fixed tables, and the steps of the proof

All oracles beside `H` are fixed functions. The table of the middle game is a function (`turned`) of the tables of the translator, which keeps the law. Under
these tables each move gives the same reply in both games. -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {τ : Type}

/-! ## Hosts -/
/-- A host for one family of calls, beside fixed functions for a second. -/
def beside {Q Z σ : Type} {A : Q → Type} {V : Z → Type} (G : (x : Q) → σ → PMF (A x × σ)) (g : (z : Z) → V z) :
    (x : Q ⊕ Z) → σ → PMF (Two A V x × σ)
  | .inl x, s => G x s
  | .inr z, s => .pure (g z, s)
/-- The code gives the value `v` and leaves the state of the host as it is. -/
def Gives {Q σ α : Type} {A : Q → Type} (H : (x : Q) → σ → PMF (A x × σ)) (c : Prog Q A α) (v : α) : Prop := ∀ t, lawWith H c t = .pure (v, t)
abbrev Hasher (τ : Type) := Bytes → τ → PMF (Out × τ)
abbrev Wires (X : Firm p) := (z : Table X.R) → z.Val
abbrev Lates (X : Firm p) := (z : X.After) → z.Val
abbrev Cells (p : Profile) := Spot p → Tag
abbrev Mail (X : Firm p) := p.Party → (l : Label p) → l.Msg X.R
/-- The host of the code on messages. -/
abbrev wireBy (G : Hasher τ) (γ : Wires X) := beside (A := fun _ => Out) (V := Table.Val) G γ
/-- The host of the code after the message. -/
abbrev rearBy (G : Hasher τ) (γ : Wires X) (α : Lates X) := beside (V := After.Val) (wireBy G γ) α

section
variable (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key)
def midHost : (x : Bytes ⊕ X.Mid) → Spare × X.Held × Vault p → X.Rear (Two (fun _ => Out) Mid.Reply x × Spare × X.Held × Vault p)
  | .inl z, s => (·, s) <$> lift (call (R := Two (fun _ => Out) Table.Val) (.inl z))
  | .inr x, s => midMove C C' Q ν key x s
def lowHost : (x : Bytes ⊕ X.Low) → Spare × X.Core × Vault p → With X.R Bytes (fun _ => Out) (Two (fun _ => Out) Low.Reply x × Spare × X.Core × Vault p)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, s => lowMove C' (moveWith ν C C' Q key) key x s
def afterHost : (x : Bytes ⊕ X.Mid) → X.Held × Mail X → X.AfterCode (Two (fun _ => Out) Mid.Reply x × X.Held × Mail X)
  | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) Low.Reply) (.inl z)))
  | .inr (.late x), s => afterStep C C' x s
  | .inr (.commit j a), s => (·, s) <$> low (.wire (.commit j a))
  | .inr .core, s => (·, s) <$> low .core
  | .inr (.reveal y), s => (·, s) <$> low (.reveal y)
variable (G : Hasher τ) (γ : Wires X) (α : Lates X) (c : Cells p)
abbrev Left (X : Firm p) (τ : Type) := (Spare × X.Held × Vault p) × τ
abbrev Below (X : Firm p) (τ : Type) := (Spare × X.Core × Vault p) × τ
abbrev Right (X : Firm p) (τ : Type) := (X.Held × Mail X) × Below X τ
/-- The middle game. -/
def left : (x : Bytes ⊕ X.Mid) → Left X τ → PMF (Two (fun _ => Out) Mid.Reply x × Left X τ) := under (rearBy G γ α) (midHost C C' Q ν key)
/-- The low game. -/
def lowBy : (x : Bytes ⊕ X.Low) → Below X τ → PMF (Two (fun _ => Out) Low.Reply x × Below X τ) := under (wireBy G γ) (lowHost C C' Q ν key)
/-- The host of the code of the translator. -/
abbrev codeBy := beside (V := fun _ : Spot p => Tag) (beside (V := After.Val) (lowBy C C' Q ν key G γ) α) c
/-- The translator over the low game. -/
def right : (x : Bytes ⊕ X.Mid) → Right X τ → PMF (Two (fun _ => Out) Mid.Reply x × Right X τ) := under (codeBy C C' Q ν key G γ α c) (afterHost C C')

/-! ## Values under fixed tables -/
/-- The hidden keys of a view. -/
def secs (v : View p) : Secrets X.R := (γ (.coinKeys v.list.coin), fun i => γ (.kitKeys (position v i).kit))
def secsOf : Label p → Secrets X.R | .step v => secs γ v | _ => 0
/-- The pad of a pair under a label. -/
def pad (l : Label p) (e : Sym2 p.Party) : l.Msg X.R := if Meets C e then α (.inl (.known l)) e else γ (.pads l) e
/-- The pads of a pair at all places up to a view. -/
def padSum (v : View p) (e : Sym2 p.Party) : X.Opens := gathered e.out.1 v fun l _ => pad C γ α l e
/-- The sketch that both ends of a pair form. -/
def sketchOf (d : X.Dispute) (e : Sym2 p.Party) : X.Both := sketch d (α (.inl (.weights d))) (padSum C γ α d.view e) (α (.inr d) e)
/-- The table of the middle game. The tag on the true key of a party outside `C⁺` is the cell of its place, and the mask of an honest pair is the one under
which the sketch is the drawn value. -/
def turned : Lates X
  | .inl (.tag v i j k) => if j ∉ C' ∧ k.Right C' (({} : Desk X.R).setting []) (secs γ v) v i j then c (v, i, j, k.kind) else α (.inl (.tag v i j k))
  | .inl (.lanes v i s) => α (.inl (.lanes v i s))
  | .inl (.weights d) => α (.inl (.weights d))
  | .inl (.known l) => α (.inl (.known l))
  | .inr d => fun e => if Meets C e then α (.inr d) e else
      sketch d (α (.inl (.weights d))) (gathered e.out.1 d.view fun l _ => γ (.pads l) e) (α (.inr d) e)
section
variable (σ : Setting X.R) (o : Values X.R) (j : p.Party)
/-- The terms under all pads. -/
def padded (l : Label p) : l.Msg X.R := l.gather j fun O => term C' σ o 0 (secsOf γ l) j l O + ∑ i ∈ O.erase j, signed j i (pad C γ α l s(j, i))
/-- The terms under the pads of honest pairs alone. -/
def paddedLow (l : Label p) : l.Msg X.R := l.gather j fun O => term C' σ o 0 (secsOf γ l) j l O + ∑ i ∈ (O \ C).erase j, signed j i (γ (.pads l) s(j, i))
/-- The points of responses under their locks. -/
def lockOf : Label p → Fin 16 → Vec 5 Fq
  | .step v => fun i => if Released v i then σ.response C' v o i j + γ (.hash (.lock v i j ((σ.kit v i).accept C' ((secs γ v).2 i) j))) else 0
  | _ => 0
/-- The stream over the body of a position. -/
def bodyOf (v : View p) (i : Fin 16) : (p.Party → X.R.K) × Vec 5 Fq := if Released v i then γ (.hash (.body v i j (σ.chain C' v (secs γ v) i j))) else 0
def streamOf : (l : Label p) → l.Msg X.R × (Fin 16 → Vec 5 Fq)
  | .step v => (Label.gather j (.step v) fun _ => (0, 0, 0, fun i => (bodyOf C' γ σ j v i).1), fun i => (bodyOf C' γ σ j v i).2)
  | _ => 0
/-- The padded terms as they are sent. -/
def mailOf (l : Label p) : l.Msg X.R := padded C C' γ α σ o j l + (streamOf C' γ σ j l).1
/-- The tags of a Release, from a function that gives a tag. -/
def tagsOf (tag : View p → Fin 16 → X.Keyed → Tag) (s : Secrets X.R) : Label p → Tags
  | .step v => (if sent v < done v then tag v (.ofNat 16 (sent v)) (.chain (σ.chain C' v s (.ofNat 16 (sent v)) j)) else 0,
      fun i => if Released v i then fun b => if b then tag v i (.seed true ((σ.kit v i).accept C' (s.2 i) j))
        else tag v i (.seed false ((σ.kit v i).seeds C' (s.2 i) j).1) else 0)
  | _ => 0
end
/-- The rows of a statement are zero on the true points. -/
def Holds (W : Desk X.R) (V : Vault p) (j : p.Party) : X.Aft → Prop
  | .lanes v i c s y => y = laneSums (α (.inl (.lanes v i s))) (placesAt C' key W V v i c j)
  | .row d mine ψ => rowSum d (α (.inl (.weights d))) j (terms C' W (values key V) (secs γ d.view) d.view d.chals j) mine ψ (α (.inr d)) = 0
/-- The book after Reclaim. -/
def reclaimed (B : Book p) (j : p.Party) (n i : ℕ) (o : Open p) : Book p := if B.key = none then B else
  B.leave j n fun y => B.mark j y = some (.listed n) ∧ ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit
/-- The reply to a showing, and the book after it. -/
def shown (W : Desk X.R) (j : p.Party) (n i : ℕ) (k : X.R.K) : Prop × Book p := match W.book.lists j n with
  | some o => if i < o.sent ∧ k = (W.at' (some (.kit (position o.view i).kit))).accept C' (γ (.kitKeys (position o.view i).kit)) j then
      (True, reclaimed W.book j n i o) else (False, W.book)
  | none => (False, W.book)

/-! ## The outcomes of a step of the book, whatever answers `H` -/
/-- The call has a party send. -/
def Sends : (x : Call p) → x.Reply → Prop | .list .., some _ | .step .., some _ => True | _, _ => False
/-- The list that a party keeps after it has sent. -/
def Sent (B B' : Book p) : (x : Call p) → x.Reply → Prop
  | .list j l, some _ => B.Lists j l ∧ B'.lists j l.coin = some { view := { list := l } }
  | .step j n toss reply more, some _ => ∃ o chals, B.lists j n = some o ∧ Steps o reply more ∧ chals.length = more ∧
      B'.lists j n = some ⟨Book.next o toss reply more, o.chals ++ chals, o.chals.length⟩
  | _, _ => True
structure Went (B : Book p) (V : Vault p) (x : Call p) (r : x.Reply) (B' : Book p) (V' : Vault p) : Prop where
  key : B.key ≠ none → B'.key = B.key
  made : B.made ⊆ B'.made
  nonces : ∀ a, .attempt a ∈ B.made → V'.nonces a = V.nonces a
  kits : ∀ a, .kit a ∈ B.made → V'.kits a = V.kits a
  coins : ∀ a, .coin a ∈ B.made → V'.coins a = V.coins a
  marks : ∀ j y, B.mark j y ≠ none → B'.mark j y ≠ none
  fresh : ∀ j y, B'.mark j y ≠ none → B.mark j y ≠ none ∨ x = .hold j y ∧ j ∉ C ∧ y ∈ B.made ∧ B.key ≠ none
  lists : ∀ j n o, B'.lists j n = some o → B.lists j n = some o ∨ listOf x = some (j, n) ∧ Sends x r
  sent : Sent B B' x r
/-- What stood keeps its value. -/
structure Grows (W : Desk X.R) (V : Vault p) (W' : Desk X.R) (V' : Vault p) : Prop where
  key : W.book.key ≠ none → W'.book.key = W.book.key
  named : ∀ k, W.named k ≠ none → W'.named k = W.named k
  nonces : ∀ a, .attempt a ∈ W.book.made → V'.nonces a = V.nonces a
  kits : ∀ a, .kit a ∈ W.book.made → V'.kits a = V.kits a
  coins : ∀ a, .coin a ∈ W.book.made → V'.coins a = V.coins a
  made : W.book.made ⊆ W'.book.made
  marks : ∀ j y, W.book.mark j y ≠ none → W'.book.mark j y ≠ none

/-! ## Invariants -/
/-- The party signs the list and has marked its coin and items, and the view masks positions of the list alone. -/
structure Stands (W : Desk X.R) (j : p.Party) (v : View p) : Prop where
  signs : j ∈ v.list.signers
  marked : ∀ y, Names v.list y → W.book.mark j y ≠ none
  total : v.total ≤ v.list.positions.length
  short : v.list.positions.length ≤ 16
/-- A marked item is made and named, and its holder is honest. -/
def Marked (W : Desk X.R) : Prop := ∀ j y, W.book.mark j y ≠ none →
  j ∉ C ∧ y ∈ W.book.made ∧ W.named (some y) ≠ none ∧ W.named none ≠ none ∧ W.book.key ≠ none
/-- What holds of the public record. -/
structure Booked (W : X.Core) : Prop where
  marks : Marked C W.desk
  lists : ∀ j n o, W.desk.book.lists j n = some o → W.seen j n = some o
  seen : ∀ j n o, W.seen j n = some o → o.view.list.coin = n ∧ Stands W.desk j o.view ∧ o.chals.length = o.view.total ∧ o.sent = done o.view
/-- The items that a statement reads are marked. -/
def About (W : Desk X.R) (j : p.Party) : X.Aft → Prop
  | .lanes v i .. => W.book.mark j (.attempt (position v i).attempt) ≠ none
  | .row d .. => Stands W j d.view
/-- What holds of the record after the message. -/
structure Sound (W : X.Held) (V : Vault p) : Prop extends Booked C W.toCore where
  answered : ∀ j n d ψ, W.answered j n = some (d, ψ) → ∀ l ∈ d.view.list.signers.erase j, ψ l = sketchOf C γ α d s(j, l)
  signed : ∀ j l d ψ, (j, l, d, ψ) ∈ W.signed → ψ = sketchOf C γ α d s(j, l)
  opened : ∀ e ∈ W.opened, Meets C e
  told : ∀ j, ∀ c ∈ W.told j, About W.desk j c ∧ Holds C' key γ α W.desk V j c
/-- The translator keeps the messages that were sent on each list. -/
def Mailed (W : X.Core) (V : Vault p) (mail : Mail X) : Prop :=
  ∀ j n o, W.seen j n = some o → ∀ l ∈ trail o.view, mail j l = mailOf C C' γ α (W.desk.setting o.chals) (values key V) j l
/-- The two games hold one record. -/
def Same (s : Left X τ) (t : Right X τ) : Prop := t.1.1 = { s.1.2.1 with toCore := {} } ∧ t.2 = ((s.1.1, s.1.2.1.toCore, s.1.2.2), s.2)
/-- One record, and the messages that were sent. -/
def Tied (s : Left X τ) (t : Right X τ) : Prop := Same s t ∧ Mailed C C' key γ α s.1.2.1.toCore s.1.2.2 t.1.2
/-- On this move both games give one reply. -/
def Matches (x : Bytes ⊕ X.Mid) : Prop := ∀ s t, Tied C C' key γ (turned C C' γ α c) s t → Sound C C' key γ (turned C C' γ α c) s.1.2.1 s.1.2.2 →
  Coupled (fun r r' => r.1 = r'.1 ∧ Tied C C' key γ (turned C C' γ α c) r.2 r'.2) 1 0
    (left C C' Q ν key G γ (turned C C' γ α c) x s) (right C C' Q ν key G γ α c x t)
end

/-! ## The steps -/
/-- Each outcome of a step of the book. -/
def Outcomes : Prop := ∀ (p : Profile) (R : Rings p) (C F : Finset p.Party) (Q : ℕ) (key : Key) (τ : Type)
  (H : (z : Bytes ⊕ Table R) → τ → PMF (Two (fun _ => Out) Table.Val z × τ)) (x : Call p) (W : Desk R) (V : Vault p) (t : τ),
  (∀ j n o, W.book.lists j n = some o → ∀ y ∈ o.view.list.items, W.book.mark j y ≠ none) → ∀ o ∈ (lawWith H (booked C Q key F x (W, V)) t).support, Went C W.book V x o.1.1.1 o.1.1.2 o.1.2
/-- Each move after the message keeps the invariant, and so does the change of the desk at Commit. -/
def Keeps : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (key : Key) (τ : Type) (G : Hasher τ) (γ : Wires X) (α : Lates X),
  X.Fine C C' ε → Sound C C' key γ α {} {} ∧ ∀ W V, Sound C C' key γ α W V →
    (∀ x t, ∀ r ∈ (lawWith (rearBy G γ α) (step C C' Q key x (W, V)) t).support, Sound C C' key γ α r.1.2.1 r.1.2.2) ∧
    ∀ a split t S, ∀ o ∈ (lawWith (wireBy G γ) (booked C Q key C' (.commit a split) (W.desk, V)) t).support,
      Sound C C' key γ α { W with desk := { W.desk with book := o.1.1.2, committed := S } } V
/-- Each move gives one reply in both games. -/
def Moves : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key) (τ : Type) (G : Hasher τ)
  (γ : Wires X) (α : Lates X) (c : Cells p) (x : Bytes ⊕ X.Mid), X.Fine C C' ε → Matches C C' Q ν key G γ α c x
/-- From fixed tables to random ones. -/
def Fixes : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key) (β : Type)
  (A : X.MidPlayer β) (test : X.Test β) (E : Hashing),
  (∀ γ α c e, Coupled (fun r r' => r.1 = r'.1 ∧ Same r.2 r'.2) 1 0 (lawWith (left C C' Q ν key E.answer γ (turned C C' γ α c)) A (({}, {}, {}), e))
    (lawWith (right C C' Q ν key E.answer γ α c) A (({}, fun _ _ => 0), ({}, {}, {}), e))) →
  E.Pr (do let r ← midRun C C' Q ν key A; test r.1 r.2.2.1.toCore r.2.2.2) ≤
    E.Pr (do let r ← lowRun C' (moveWith ν C C' Q key) key (after C C' A); test r.1 r.2.2.1 r.2.2.2)
/-- The calls of the translator. -/
def Counts : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (β : Type) (A : X.MidPlayer β) (h h' m : ℕ),
  A.Calls h h' m → (after C C' A).Calls h (h' + 17 * m) (2 * m)

end RobustTables.After
