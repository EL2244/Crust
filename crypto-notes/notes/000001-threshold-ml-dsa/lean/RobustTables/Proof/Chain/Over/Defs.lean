import RobustTables.Statement.Chain.Translator
import RobustTables.Proof.Batches.Over.Basic

/-! # Batches with the run on own points: both games under fixed oracles -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {σ : Type}

/-! ## The oracles and tools of the run -/
/-- A host for the oracles and the tools of the run, with any state. Both games use the same one. -/
abbrev Side (R : Y.firm.Course) (C : Finset p.Party) (σ : Type) := (z : R.Extra C ⊕ R.Tool C) → σ → PMF (Two Extra.Val Tool.Reply z × σ)
section Hosts
variable {Q ρ τ : Type} {A : Q → Type}
/-- A host for further calls, beside this host. -/
def beside (H : (x : Q) → ρ → PMF (A x × ρ)) (sd : Side R C σ) :
    (x : (Q ⊕ R.Extra C) ⊕ R.Tool C) → ρ × σ → PMF (Two (Two A Extra.Val) Tool.Reply x × ρ × σ)
  | .inl (.inl z), s => (H z s.1).map fun r => (r.1, r.2, s.2)
  | .inl (.inr z), s => (sd (.inl z) s.2).map fun r => (r.1, s.1, r.2)
  | .inr z, s => (sd (.inr z) s.2).map fun r => (r.1, s.1, r.2)
/-- A function for further calls, beside this host. -/
def sided (o : (x : Q) → A x) (sd : Side R C σ) : (x : (Q ⊕ R.Extra C) ⊕ R.Tool C) → σ → PMF (Two (Two A Extra.Val) Tool.Reply x × σ)
  | .inl (.inl z), s => .pure (o z, s)
  | .inl (.inr z), s => sd (.inl z) s
  | .inr z, s => sd (.inr z) s
/-- The host of the adversary, from the answers to moves. -/
def hostBy (o : Ora Y) (k : (x : Act E R) → τ → PMF (x.Reply × τ)) : (x : Bytes ⊕ Act E R) → τ → PMF (Two (fun _ => Out) Act.Reply x × τ)
  | .inl z, s => .pure (o.H z, s)
  | .inr x, s => k x s
/-- The last test, where won says that the adversary has won before. -/
def final (o : Ora Y) (key : Key) (won : Prop) (B : Book p) (y : Bytes × Sig) : ℝ≥0∞ := if won then 1 else last o key B y
/-- The chance of a win. -/
def chance (o : Ora Y) (key : Key) (P : Player E R (Bytes × Sig)) (k : (x : Act E R) → τ → PMF (x.Reply × τ)) (book : τ → Book p) (won : τ → Prop)
    (s : τ) : ℝ≥0∞ := mean (lawWith (hostBy o k) P s) fun r => final o key (won r.2) (book r.2) r.1
end Hosts

variable (X : Rules F C C') (N : ℕ) (code : F.Dg → Bytes) (g : Fns Y E) (sd : Side R C σ) (key : Key)
/-! ## The left side -/
variable (E R) in
abbrev HallL (σ : Type) := Hall R × Eng E × σ
def actL (υ : F.Dg → Finset p.Party → F.Rounds) (x : Act E R) (l : HallL E R σ) : PMF (x.Reply × HallL E R σ) :=
  (lawWith (beside (hostL X g) sd) (act X N true ports code key υ x l.1) l.2).map fun r => (r.1.1, r.1.2, r.2)
def startL (t : F.Dg → F.Sources × F.Values) (u : σ) : HallL E R σ := ({}, (firstL (Y := Y) t).2, u)
def chanceL (k : (x : Act E R) → HallL E R σ → PMF (x.Reply × HallL E R σ)) (t : F.Dg → F.Sources × F.Values) (u : σ) (P : Player E R (Bytes × Sig)) : ℝ≥0∞ :=
  chance g.left key P k (·.1.home.held.desk.book) (·.1.split) (startL t u)
variable (C') in
/-- The pieces of the masks for the attempts of a batch, from the hidden pieces. -/
def piecesOf (hid : Name → Fin 256 → Short) (s : Home Y) (b : Name) : Name → Sets p.Party p.f → Fin 256 → Short :=
  fun a => if a ∈ Y.firm.attempts b then update ((s.fixed.getD 0).1 a) C' (hid a) else 0
/-- The reply e is false at an attempt of the batch b that j holds, on the streams of the functionality. -/
def Wrong (s : Home Y) (f : (F.setting C C').Func) (j : p.Party) (b : Name) (e : Name → Fin 256 → Short) : Prop :=
  ∃ rid B i, f.records rid = some B ∧ let a := Y.name rid B.req.prog.preparers i
    a ∈ Y.firm.attempts b ∧ .attempt a ∈ s.has j ∧ e a ≠ (fun c => (product (nonceX (f.streams B.req.prog rid) i) key.2 c : Short)) - ∑ U, update ((s.fixed.getD 0).1 a) C' (g.hidden a) U
/-- The move is a pass on a false reply. -/
def Fails : (x : Act E R) → HallL E R σ → x.Reply → Prop
  | .run (.list j b _), l, r => r = some True ∧ ∃ u ph, l.1.track.runs j b = some (u, ph) ∧ Wrong g key l.1.home l.2.1.2 j b u.first.1
  | _, _, _ => False
/-- The left side, in which a pass on a false reply counts as a win too. -/
def marked (υ : F.Dg → Finset p.Party → F.Rounds) (x : Act E R) (l : HallL E R σ) : PMF (x.Reply × HallL E R σ) :=
  (actL X N code g sd key υ x l).map fun a => (a.1, { a.2.1 with split := a.2.1.split ∨ Fails g key x l a.1 }, a.2.2)

/-! ## The right side -/
variable (R) in
/-- The sets that the translator notes, the views of the runs, whether a run is broken, the state of the tools, and the attempts that are left out. -/
structure Rest (σ : Type) where (K : p.Party → Name → Finset Name) (track : R.Track) (broken : Prop) (side : σ) (cut : Cut)
variable (E R) in
abbrev HallR (σ : Type) := Right Y E × Rest R σ
def hostS : (x : R.Calls C ⊕ Own Y E) → (Y.firm.State × R.Track × Prop × Cut) × σ → PMF (Two Calls.Reply Own.Val x × (Y.firm.State × R.Track × Prop × Cut) × σ)
  | .inl x, s => (lawWith (sided g.right sd) (shownHost C' N key x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
  | .inr (.inl z), s => .pure (g.hash z, s)
  | .inr (.inr z), s => .pure (g.own z, s)
def actR (x : Act E R) (r : HallR E R σ) : PMF (x.Reply × HallR E R σ) :=
  (lawWith (hostS N g sd key) (move X code x (r.1.1, r.2.K)) ((r.1.2, r.2.track, r.2.broken, r.2.cut), r.2.side)).map fun a =>
    (a.1.1, (a.1.2.1, a.2.1.1), ⟨a.1.2.2, a.2.1.2.1, a.2.1.2.2.1, a.2.2, a.2.1.2.2.2⟩)
def startR (u : σ) : HallR E R σ := (firstR, ⟨fun _ _ => ∅, {}, False, u, fun _ => none⟩)
def chanceR (k : (x : Act E R) → HallR E R σ → PMF (x.Reply × HallR E R σ)) (u : σ) (P : Player E R (Bytes × Sig)) : ℝ≥0∞ :=
  chance g.right key P k (·.1.2.2.1.desk.book) (·.2.broken) (startR u)
/-- A move of the run in the game on values and named points. -/
def inGame (x : R.Turn C) (r : HallR E R σ) : PMF (x.Reply × HallR E R σ) := let D := leaving r.2.cut (.inr (.inr x))
  (lawWith (sided g.right sd) (Course.running C' (unnamed r.1.2.1 D) ((trueUnder key r.1.2.2.2).less Y.firm D) r.2.track x) r.2.side).map fun a =>
    (a.1.1, a.1.2.2.elim (r.1, { r.2 with track := a.1.2.1, side := a.2, cut := D }) fun y =>
      ((r.1.1, r.1.2.1.note ∅ (.pass y.1 y.2.1 y.2.2.first.2), r.1.2.2),
        { r.2 with track := a.1.2.1, broken := r.2.broken ∨ BreaksRead r.1.2 D y.2.1 y.2.2, side := a.2, cut := D }))
/-- The offer with the points of the known pieces, and zero on the attempts K. -/
def offerOn (s : Home Y) (K : Finset Name) (o : R.Offer) : R.Offer := { o with r := coverAt R fun a => if a ∈ K then 0 else (s.fixed.getD 0).1 a }
/-- A move of the run, as the translator passes it on. -/
def runBy : (x : R.Turn C) → HallR E R σ → PMF (x.Reply × HallR E R σ)
  | .ask z, r => inGame g sd key (.ask z) r
  | .fix k, r => inGame g sd key (.fix k) r
  | .offer b o, r => if (r.1.1.home.takers b).Nonempty then inGame g sd key (.offer b (offerOn r.1.1.home (spare r.1.1.home b) o))
      (r.1, { r.2 with cut := update r.2.cut b (some ((r.2.cut b).getD (spare r.1.1.home b))) }) else .pure ((), r)
  | .start j b x, r => if Runs r.1.1.home j b ∧ ∃ out, r.1.1.func.stand j (r.1.1.home.under j b) = .passed out ∧ x = code out.digest then
      inGame g sd key (.start j b x) r else .pure (none, r)
  | .reply j b y, r => if Runs r.1.1.home j b then
      (inGame g sd key (.reply j b y) r).map fun a => (a.1, a.2.1, { a.2.2 with K := firsts (C := C) r.2.K (.reply j b y) a.1 }) else .pure (none, r)
  | .root j b ρ, r => if Runs r.1.1.home j b then inGame g sd key (.root j b ρ) r else .pure (none, r)
  | .list j b l, r => if Runs r.1.1.home j b ∧ Made r.1.1.home j (r.2.K j b) then (inGame g sd key (.list j b l) r).map fun a : Option Prop × HallR E R σ =>
      (a.1, (if a.1 = some True then a.2.1.1.note (.pass j b (r.2.K j b)) else a.2.1.1, a.2.1.2), a.2.2) else .pure (none, r)
/-- The right side, where k answers the moves of batches, and an account tells what a party has sent. -/
def formBy (k : (x : Batch.Turn Y E) → Right Y E → PMF (x.Reply × Right Y E)) : (x : Act E R) → HallR E R σ → PMF (x.Reply × HallR E R σ)
  | .batch (.cover _), r => .pure (none, r)
  | .batch (.move (.pass ..)), r => .pure (none, r)
  | .batch x, r => (k x r.1).map fun a => (a.1, a.2, r.2)
  | .run x, r => runBy code g sd key x r
  | .told j c, r => .pure (j ∉ C ∧ c.elim (· ∈ r.1.2.1.told j) (· ∈ r.1.2.2.1.told j), r)

/-! ## The relation -/
/-- The moves of batches that stay. -/
def Rides : Batch.Turn Y E → Prop | .cover _ | .move (.pass ..) => False | _ => True
/-- The run m of j stands on the name rid, and a pass holds the digest of the first pass. -/
def Ends (f : (F.setting C C').Func) (j : p.Party) (m : ℕ) (rid : F.Dg) : Prop :=
  f.stand j m = .joined rid ∨ (∃ r, f.stand j m = .going rid r) ∨ f.stand j m = .over ∨
    ∃ out B y, f.stand j m = .passed out ∧ f.records rid = some B ∧ B.first = some (out.digest, y)
/-- A party that has locked has done so in a run on this batch. -/
def Under (s : Home Y) : Prop := ∀ j b, s.front.stage j b = .locked ∨ s.front.stage j b = .ready →
  ∃ rid o, s.runs j (s.under j b) = some (rid, o) ∧ b = Y.lot rid o.crew
/-- All items of a batch past its lock are named. -/
def Staged (G : Y.firm.Front) : Prop := ∀ j b, G.stage j b = .fresh ∨ G.stage j b = .gone ∨ ∀ y ∈ Y.items b, G.names (some y) ≠ none
/-- The attempts that are left out are those that the recorded request does not make. -/
def Cuts (f : (F.setting C C').Func) (D : Cut) : Prop := ∀ b K, D b = some K →
  ∃ rid o, Recorded X f rid o ∧ b = Y.lot rid o.crew ∧ K = {a ∈ (Y.firm.attempts b).toFinset | ¬ o.Makes Y rid (.attempt a)}
variable (c : Guess F) (υ : F.Dg → Finset p.Party → F.Rounds) (ω : Drawn F)
structure Ties (l : HallL E R σ) (r : HallR E R σ) : Prop where
  base : Rel X g key c υ ω (l.1.home, l.2.1) r.1
  (side : r.2.side = l.2.2) (known : r.2.track.known = l.1.track.known) (runs : r.2.track.runs = l.1.track.runs)
  offers : ∀ b, r.2.track.offers b = (l.1.track.offers b).map fun o => (offerOn l.1.home ((r.2.cut b).getD ∅) o.1, o.2)
  offered : ∀ b, l.1.track.offers b ≠ none → l.1.home.fixed.isSome ∧ r.2.cut b ≠ none
  string : ∀ b x, r.2.track.string b = some x → ∃ rid o B d y, Recorded X l.2.1.2 rid o ∧ b = Y.lot rid o.crew ∧ l.2.1.2.records rid = some B ∧
    B.first = some (d, y) ∧ x = code d
  (under : Under l.1.home) (staged : Staged r.1.2.1)
  named : ∀ b, (l.1.home.takers b).Nonempty → ∀ y ∈ Y.items b, r.1.2.1.names (some y) ≠ none
  ends : ∀ j m rid o, r.1.1.home.runs j m = some (rid, o) → Ends r.1.1.func j m rid
  sets : ∀ j b u ph, l.1.track.runs j b = some (u, ph) → ph ≠ .over → (u.said = [] ∧ ph = .talking) ∨
    (u.said ≠ [] ∧ r.2.K j b = u.first.2 ∧ u.first.2 ⊆ (Y.firm.attempts b).toFinset)
  said : r.1.2.1.told = l.1.said
  (whole : ¬ l.1.split) (unbroken : ¬ r.2.broken)
  cuts : Cuts (Y := Y) X l.2.1.2 r.2.cut
/-- Both sides have won, in states with one true guess. -/
def Won (l : HallL E R σ) (r : HallR E R σ) : Prop := l.1.split ∧ r.2.broken ∧ guessOf r.1.1.func = guessOf l.2.1.2
/-- The two sides agree on the move x, until the guess fails or both have won. -/
def Agrees (x : Act E R) : Prop := ∀ l r, Ties X code g key c υ ω l r →
  Coupled (fun a b => Dead c a.2.2.1.2 ∨ Won a.2 b.2 ∨ (a.1 = b.1 ∧ Ties X code g key c υ ω a.2 b.2)) 1 0
    (marked X N code g sd key υ x l) (formBy code g sd key (ahead X N g key true ω) x r)

end RobustTables.Chain.Onto
