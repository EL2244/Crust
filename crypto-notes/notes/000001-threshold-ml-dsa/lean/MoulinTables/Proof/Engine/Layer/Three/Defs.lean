import MoulinTables.Proof.Engine.Layer.Tools
import MoulinTables.Statement.Engine.Layered

/-! # Pads and noise from keys in three rounds: the oracles, and one program for both games -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Layer Common.Prog
open _root_.MoulinTables.Run.Frame Layers
open MoulinCores.Run.Swap (lift aside_serve)
open MoulinCores (Chal)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} (L : Layers V) (ν : Shares → PMF Pair)
variable {α β : Type}

instance msgFin (l : Label p) : Fintype (l.Msg F.R) := match l with | .commit _ | .list _ | .step _ => inferInstance
instance msgSome (l : Label p) : Nonempty (l.Msg F.R) := ⟨0⟩
/-- The oracles beside the engine. -/
abbrev Cells := (L.Ask ⊕ Bytes) ⊕ Table F.R
abbrev Cells.Ans : Cells L → Type := Two (Two Layers.Ask.Ans fun _ => Out) Table.Val
def laws : (z : Cells L) → PMF (Cells.Ans L z) := both (both L.law fun _ => unif Out) Table.law
/-- Two distinct honest parties. -/
def Hid (C : Finset p.Party) (j i : p.Party) : Prop := j ∉ C ∧ i ∉ C ∧ i ≠ j
def Pairs (C : Finset p.Party) := {a : Sym2 p.Party // ¬ a.IsDiag ∧ ∀ j ∈ a, j ∉ C}
instance : Fintype (Pairs C) := inferInstanceAs (Fintype {_a // _})
theorem Hid.pair {j i : p.Party} (h : Hid C j i) : ¬ s(j, i).IsDiag ∧ ∀ l ∈ s(j, i), l ∉ C :=
  ⟨fun e => h.2.2 (Sym2.mk_isDiag_iff.1 e).symm, fun l e => by rcases Sym2.mem_iff.1 e with rfl | rfl; exacts [h.1, h.2.1]⟩
def Senders : Label p → Type | .commit _ => p.Party | _ => Empty
instance (l : Label p) : Fintype (Senders l) := match l with
  | .commit _ => inferInstanceAs (Fintype p.Party) | .list _ | .step _ => inferInstanceAs (Fintype Empty)
def seedAt (x : L.Fresh) : (Σ l : Label p, Senders l) → L.Ask | ⟨.commit a, j⟩ => .seed x j a
def firstAt (x : L.Fresh) : (j : Σ l : Label p, Senders l) → (seedAt L x j).Ans → L.Seed × Unit | ⟨.commit _, _⟩, w => (w, ())
@[reducible] def scheme : Scheme where
  A := Cells L
  V := Cells.Ans L
  ν := laws L
  I := (F.setting C C').KeyName
  K := L.Secret
  Fresh := L.Fresh
  Short := L.Seed
  Use := Shares
  Out := Pair
  Spare := Unit
  T := Label p
  Co _ := Pairs C
  Cj := Senders
  Msg l := l.1.Msg F.R
  ix l := .inr (.inl l.2.1)
  weight _ := 1
  cell k l := .inl (.inl (.pad k l.1 l.2.1))
  read _ l := L.pad l.1
  seed x j := .inl (.inl (seedAt L x j))
  first := firstAt L
  stream s := .inl (.inl (.stream s))
  out _ := L.noise
  noise := ν
  table l := .inr (.pads l)
  pick _ v c := v c.1
  spare _ _ _ := ()
theorem unif_part {ι γ δ : Type} [Fintype ι] [Fintype γ] [Nonempty γ] [Fintype δ] [Subsingleton δ] (d : δ) (q : ι → Prop) [Fintype {i // q i}]
    {a : Fintype (({i // q i} → γ) × δ)} {b : Nonempty (({i // q i} → γ) × δ)} {a' : Fintype (ι → γ)} :
    (@unif (ι → γ) a' _).map (fun v => ((fun c : {i // q i} => v c.1), d)) = @unif _ a b := by
  haveI : Nonempty δ := ⟨d⟩
  obtain rfl : a = instFintypeProd _ _ := Subsingleton.elim ..
  obtain rfl : a' = Pi.instFintype := Subsingleton.elim ..
  refine ext_mean fun φ => ?_
  have := mean_map (unif (ι → γ)) (Equiv.piEquivPiSubtypeProd q fun _ => γ) fun y => φ (y.1, d)
  rw [unif_map_equiv, mean_unif_prod] at this
  simp only [mean_const] at this
  rw [mean_map, mean_unif_prod]
  refine Eq.trans this.symm ?_
  convert mean_congr (unif ({i // q i} → γ)) fun y _ => ?_
  exact ((mean_congr _ fun e _ => by rw [Subsingleton.elim e d]).trans (mean_const ..)).symm
theorem scheme_ok {δ : ℝ} (h : L.Near ν δ) : (scheme L ν).Ok δ := by
  have pos : 0 ≤ δ := (statDist_nonneg ..).trans (h.1 (.commit 0))
  refine ⟨pos, ?_, fun k l => ?_, ?_, fun s u => h.2 u, fun l => ?_⟩
  · rintro (⟨k, l, a⟩ | ⟨x, (a | a | a), j⟩ | s | l) (⟨k', l', a'⟩ | ⟨x', (a' | a' | a'), j'⟩ | s' | l') e <;>
      first | exact j.elim | exact j'.elim | skip
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, uncurry, seedAt, Sum.inl.injEq, Sum.inr.injEq, Layers.Ask.pad.injEq, Layers.Ask.seed.injEq,
      Layers.Ask.stream.injEq, Table.pads.injEq, reduceCtorEq] at e
    · obtain ⟨rfl, rfl, e⟩ := e; rw [Subtype.ext e]
    · obtain ⟨rfl, rfl, rfl⟩ := e; rfl
    · rw [e]
    · rw [e]
  · have := h.1 l.1
    rw [Nat.cast_one, one_mul]
    obtain ⟨l, a⟩ := l
    cases l <;> exact this
  · rintro x ⟨(a | a | a), j⟩ <;> first | exact j.elim | skip
    have : (unif L.Seed).map (·, ()) = unif (L.Seed × Unit) := unif_map_equiv (Equiv.prodUnique ..).symm
    exact (congrArg (statDist · _) this).trans_le ((statDist_self _).trans_le pos)
  · have e (l : Label p) : Table.law (.pads l : Table F.R) = unif (Sym2 p.Party → l.Msg F.R) := by cases l <;> rfl
    show (Table.law (.pads l : Table F.R)).map _ = _
    rw [e]
    exact unif_part (γ := l.Msg F.R) (δ := Senders l → Unit) (fun _ => ()) fun a : Sym2 p.Party => ¬ a.IsDiag ∧ ∀ j ∈ a, j ∉ C

/-! ## The program -/
/-- The calls of code around the engine, and these with the wants of honest code. -/
abbrev Low := (L.Call ⊕ Bytes) ⊕ Table F.R
abbrev Low.Ans : Low L → Type := Two (Two L.Ans fun _ => Out) Table.Val
abbrev Mid := Prog (Low L ⊕ (scheme L ν).Want) (Two (Low.Ans L) (Scheme.Want.Ans (scheme L ν)))
def up (x : Frame.Code F L.Call L.Ans α) : Mid L ν α := x.via fun c => call (R := Two (Low.Ans L) (Scheme.Want.Ans (scheme L ν))) (.inl c)
def want (w : (scheme L ν).Want) : Mid L ν (Scheme.Want.Ans _ w) := call (R := Two (Low.Ans L) (Scheme.Want.Ans (scheme L ν))) (.inr w)
def padsD (k : Option L.Ring) (j : p.Party) (l : Label p) : Mid L ν (p.Party → l.Msg F.R) := each p.N fun i =>
  if h : Hid C j i ∧ k.isSome then want L ν (.inl ⟨l, ⟨s(j, i), h.1.pair⟩⟩)
  else up L ν ((k.getD (fun _ => none) i).elim (pure 0) fun κ => L.pad l <$> L.ask (.pad κ l s(j, i)))
def sendD (m : Mine F.R) (k : Option L.Ring) (j : p.Party) (chals : List Chal) (A : Mat) (y : Pair) (l : Label p) :
    Mid L ν (l.Msg F.R × (Fin 16 → Vec 5 Fq)) := do
  let pads ← padsD L ν k j l
  pure ((l.gather j fun O => m.term j chals A y l O + ∑ i ∈ O.erase j, signed j i (pads i), 0) + (← up L ν (m.covers j chals l)))
variable (N : ℕ) (key : Key)
/-- A step of the book. -/
def booking (C : Finset p.Party) (C' : Sets p.Party p.f) {Q : Type} {A : Q → Type} (x : MoulinTables.Call p) (s : F.Home) : Frame.Code F Q A ((x.Reply × Book p) × Vault p) :=
  (Book.step C C'.1 N x s.desk.book).serve (σ := Vault p) (fun
    | .inl z, W => (·, W) <$> hashed z
    | .inr z, W => if Stays z then sample (Vault.answer key z W) else pure (blank z, W)) { shifts := s.shifts }
/-- The reads of layer keys. -/
def reading (j : p.Party) : Frame.Code F L.Call L.Ans L.Ring := each p.N fun l => port (L.lift (V.top (.stream j (pair j l) L.label)))
/-- The memory after a Commit. -/
def committing (s : F.Home) (j : p.Party) (a : Name) : F.Home := let B := s.desk.book
  { s with desk := { s.desk with
    book := if a ∈ B.committed then B else { B with committed := insert a B.committed, tries := B.tries + 1 }, committed := insert (j, a) s.desk.committed } }
abbrev Reply (x : F.Turn C C' L.Post) := x.Reply (p.Party → F.Mac) (Post.Ans L)
/-- `Layers.turn`, where hidden keys are not kept, and pads under them and the noise are wanted. -/
def turnD : (x : F.Turn C C' L.Post) → F.Home × L.Rings → Mid L ν (Reply L x × F.Home × L.Rings)
  | .draw j, (s, k) => up L ν (Frame.turn N L.ports key 0 (.draw j) s) >>= fun r =>
    if r.1.isSome ∧ k j = none then (fun y => (r.1, r.2, update k j (some fun l => if Hid C j l then none else y l))) <$> up L ν (reading L j)
    else pure (r.1, r.2, k)
  | .commit j a, (s, k) => if s.desk.Waits j a ∧ (a ∈ s.desk.book.committed ∨ s.desk.book.tries < N) then
      want L ν (.inr (⟨.commit a, j⟩, (s.mine j).shares j a)) >>= fun y =>
        (fun u => (some ⟨.commit a, u⟩, committing s j a, k)) <$> sendD L ν (s.mine j) (k j) j [] key.1.2 y.1 (.commit a)
    else pure (none, s, k)
  | .late x, (s, k) => if Frame.Late x ∧ s.desk.Admits x then up L ν (booking N key C C' x s) >>= fun r =>
      let o := s.desk.note (fun _ => {}) r.1.2 x r.1.1
      match o.2 with
      | some (j, l, chals) => (fun u => ((r.1.1, some ⟨l, u⟩), { s with desk := o.1, shifts := r.2.shifts }, k)) <$> sendD L ν (s.mine j) (k j) j chals key.1.2 0 l
      | none => pure ((r.1.1, none), { s with desk := o.1, shifts := r.2.shifts }, k)
    else pure ((x.refuse, none), s, k)
  | x, (s, k) => (fun r => (r.1, r.2, k)) <$> up L ν (Frame.turn N L.ports key 0 x s)
abbrev Move := Bytes ⊕ {x : F.Turn C C' L.Post // L.Allows x}
abbrev Move.Ans : Move L → Type := Two (fun _ => Out) fun x => x.1.Reply (p.Party → F.Mac) (Post.Ans L)
def hostD : (x : Move L) → F.Home × L.Rings → Mid L ν (Move.Ans L x × F.Home × L.Rings)
  | .inl z, s => (·, s) <$> up L ν (hashed z)
  | .inr x, s => turnD L ν N key x.1 s
/-- The last test. -/
def last {Q : Type} {A : Q → Type} (m : Bytes × Sig) (B : Book p) : Frame.Code F Q A Prop := do
  pure ((← accepts hashed 55 key.pub.pk m.1 m.2) ∧ B.key ≠ none ∧ m.1 ∉ B.signed)

/-! ## The world below -/
variable (W : Env V.Call (Outer.Ans V.O.Ans))
abbrev Keys := (F.setting C C').KeyName → L.Secret
/-- The host with the shield, as code that draws the answers of the host. -/
def base (κ : Keys L) (c : L.Call) (u : Set p.Party × W.σ) : Prog L.Ask Layers.Ask.Ans (L.Ans c × Set p.Party × W.σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lift (shield V L.label (p.preparers \ C) κ) c u.1).serve (drawing W.answer) u.2
def low (κ : Keys L) : (c : Low L) → Set p.Party × W.σ → Prog (Cells L) (Cells.Ans L) (Low.Ans L c × Set p.Party × W.σ) :=
  lift (lift (base L W κ))
/-- One move of the program over the world below. -/
def stepD (x : Move L) (u : (F.Home × L.Rings) × Set p.Party × W.σ) : (scheme L ν).Code (Move.Ans L x × (F.Home × L.Rings) × Set p.Party × W.σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (hostD L ν N key x u.1).serve (lift (low L W (Classical.arbitrary _))) u.2
/-- The last test on the oracles alone. -/
def ending (m : Bytes × Sig) (B : Book p) : (scheme L ν).Code Prop :=
  (last (F := F) key m B).via fun c => call (R := Two (Cells.Ans L) (Scheme.Want.Ans (scheme L ν))) (.inl c)
/-- **The program.** -/
def whole (P : KeyShown → L.Player (Bytes × Sig)) : (scheme L ν).Code Prop :=
  sample W.start >>= fun s => sample (ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun w =>
    (P w).serve (stepD L ν N key W) (({ fixed := True }, fun _ => none), ∅, s) >>= fun r => ending L ν key r.1 r.2.1.1.desk.book

end MoulinTables.Run.Keyed
