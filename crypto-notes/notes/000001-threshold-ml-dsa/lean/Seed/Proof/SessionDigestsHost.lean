import Seed.Proof.SessionDigestsUp
/-! # The simulator, and the game that it plays with the game on objects -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} {Dg : Type} [Fintype Pr]

variable (w Dg) in
/-- The simulator's draws: the digest's table, and tables for runs that nobody has hashed. -/
structure Spare (Y : Type) where
  hash : In w Dg → Dg
  key : Dg → V → F → F → w.τ.Key → K
  pad : Dg → (v : V) → F → F → K → p.Pair v
  stream : Dg → F → F → w.τ.Key → Point p w.τ
  weigh : Dg → F → (F → Option Dg) → G
  seed : Dg → U → p.Head → Y
variable (w Dg) in
/-- The inputs hashed so far, the digests named before they had an input, and the run of each process. -/
structure Dict where
  L : Finset (In w Dg) := {.part none, .slice none}
  J : Finset Dg := ∅
  R : Pr → Option w.τ.Run := fun _ => none

variable (c : Code w Dg) (h : In w Dg → Dg) (st : Dict w Dg)
def Cut (s : S) (hd : F → Option Dg) : Prop := ∀ j, (hd j).isSome ↔ j ∈ p.committee s
def uncut (δ : Dg) (hd : F → Option Dg) : F → Dg := fun j => (hd j).getD δ
/-- The digests that a call names. -/
def named : Call w Dg → Finset Dg
  | .hash (.id δ _ d) => insert δ (((upRun h st.L δ).map fun r => (p.committee r.1).image d.1).getD ∅)
  | .hashKey δ .. | .hashPad δ .. | .hashStream δ .. | .hashSeed δ .. => {δ}
  | .hashWeigh δ _ hd => insert δ (((upRun h st.L δ).map fun r => (p.committee r.1).image (uncut δ hd)).getD ∅)
  | .round π x => (p.committee (w.attempt π)).biUnion fun j => ((x j).map fun y => names (w.attempt π) y.1).getD ∅
  | .fix t => {t.run}
  | _ => ∅
/-- The call to the game on objects. -/
def lift : Call w Dg → Option w.Call
  | .hash _ => none
  | .hashKey δ v j a κ => (upRun h st.L δ).map (.hashKey · v j a κ)
  | .hashPad δ v j a κ => (upRun h st.L δ).map (.hashPad · v j a κ)
  | .hashStream δ i j κ => (upRun h st.L δ).map (.hashStream · i j κ)
  | .hashWeigh δ i hd => ((upRun h st.L δ).filter fun r => Cut (p := p) r.1 hd).map fun r =>
      .hashWeigh r i (upHdr c h st.L r.1 (uncut δ hd))
  | .hashSeed δ u y => (upRun h st.L δ).map (.hashSeed · u y)
  | .corrupt a => some (.corrupt a) | .erase π b => some (.erase π b) | .coins r i => some (.coins r i)
  | .memory π => some (.memory π) | .carry π => some (.carry π)
  | .round π x => some (.round π (upX c h st.L (w.attempt π) x))
  | .fix t => (upRun h st.L t.run).map fun r => .fix { t with run := r }
  | .vote r v j a u => some (.vote r v j a u) | .tail r v => some (.tail r v)
  | .testSeed r u => some (.testSeed r u) | .testTail r v => some (.testTail r v)
  | .tailPoint r j => some (.tailPoint r j) | .standing r j => some (.standing r j) | .bared π => some (.bared π)
/-- The run of a process after its post o. -/
def runAfter (ρ : Option w.τ.Run) (o : Option (Post p w.τ)) : Option w.τ.Run := match o with
  | some (.run r, _) => some r | _ => ρ
/-- The parts that answers among the posts x open in the run r. -/
def opens (r : w.τ.Run) (x : Inbox p (τ w Dg)) : Finset (In w Dg) := (p.committee r.1).biUnion fun i => match x i with
  | some (.answer y, _) => (p.committee r.1).biUnion fun j =>
      ((y j).bind fun a => (r.2 j).map fun κ => In.part (some ((w.base.kem.encaps κ.1 a.1).1, a.2))).toFinset
  | _ => ∅
/-- The runs, parts and slices that a call hashes, with the run ρ of the process and the parts and slices of its post.
      -/
def low (ρ : Option w.τ.Run) (o : Option ((F → Option (Part p w.τ)) × (F → Option (Col → F)))) :
    Call w Dg → Finset (In w Dg)
  | .hash a => {a}
  | .fix t => {.root t}
  | .vote r .. | .testSeed r _ => {.run r}
  | .round π x => ((p.committee (w.attempt π)).biUnion fun j =>
      ((x j).map fun y => {.part y.2.1, .slice y.2.2}).getD ∅ ∪ (o.map fun y => {.part (y.1 j), .slice (y.2 j)}).getD
            ∅) ∪
      (ρ.map fun r => insert (.run r) (opens r x)).getD ∅
  | _ => ∅
/-- The posts and the root that a round hashes. -/
def posts (ρ : Option w.τ.Run) (x : Inbox p w.τ) (o : Option (Post p w.τ)) : Finset (In w Dg) :=
  (ρ.map fun r => (p.committee r.1).biUnion fun i => match x i with
    | some (.deal d, _) => {inId c h r i d} | _ => ∅).getD ∅ ∪
  match o with | some (_, .show t, _) => {.root (dgT h t)} | _ => ∅
/-- The inputs of a post's context, by their depth. -/
def ctxIn (n : ℕ) (o : Option (Post p w.τ)) : Finset (In w Dg) := match n, o with
  | 0, some (.counted x, _) => {inCounted c h x}
  | 0, some (.echoed x, _) => {inCounted c h x.1}
  | 1, some (.echoed x, _) => (p.committee x.1.1.1).biUnion fun j => ((x.2 j).map fun y => inFile c h x.1 j
        y.2.2).toFinset
  | 2, some (.echoed x, _) => {inEchoed c h x}
  | _, _ => ∅
/-- The inputs that a call hashes, in five layers, each read from the digests of the layers before. -/
def layer (x : Call w Dg) (o : Option (Post p w.τ)) (n : ℕ) : Finset (In w Dg) := match x, n with
  | .round π y, 0 => low (runAfter (st.R π) o) (o.map (·.2.2)) (.round π y)
  | .round π y, 1 => posts c h (runAfter (st.R π) o) (upX c h st.L (w.attempt π) y) o
  | .round .., n + 2 => ctxIn c h n o
  | x, 0 => low none none x
  | _, _ => ∅
def below (x : Call w Dg) (o : Option (Post p w.τ)) (n : ℕ) : Finset (In w Dg) :=
  st.L ∪ (range n).biUnion (layer c h st x o)
def note (x : Call w Dg) (o : Option (Post p w.τ)) : Dict w Dg where
  L := below c h st x o 5
  J := st.J ∪ {δ ∈ named h st x | ¬ ∃ a ∈ st.L, h a = δ}
  R := match x with | .round π _ => Function.update st.R π (runAfter (st.R π) o) | _ => st.R

variable (rule : w.Rule) (real : Bool) (z : w.Draws Y) (e : Spare w Dg Y) (σ : w.State)
/-- The post that a call brings. -/
def postOf : Call w Dg → Option (Post p w.τ)
  | .round π x => (Frame.out z σ π (upX c h st.L (w.attempt π) x)).map (·.2) | _ => none
def hstep (x : Call w Dg) (a : w.State × Dict w Dg) : w.State × Dict w Dg :=
  (((lift c e.hash a.2 x).map (Frame.step z a.1 rule)).getD a.1, note c e.hash a.2 x (postOf c e.hash a.2 z a.1 x))
def hreply : (x : Call w Dg) → x.Reply Y
  | .hash a => e.hash a
  | .hashKey δ v j a κ => ((upRun e.hash st.L δ).map fun r => Frame.reply z σ real σ (.hashKey r v j a κ)).getD
      (some (e.key δ v j a κ))
  | .hashPad δ v j a κ => ((upRun e.hash st.L δ).map (z.pad · v j a κ)).getD (e.pad δ v j a κ)
  | .hashStream δ i j κ => ((upRun e.hash st.L δ).map fun r => Frame.reply z σ real σ (.hashStream r i j κ)).getD
      (some (e.stream δ i j κ))
  | .hashWeigh δ i hd => (((upRun e.hash st.L δ).filter fun r => Cut (p := p) r.1 hd).map fun r =>
      z.weigh r i (upHdr c e.hash st.L r.1 (uncut δ hd))).getD (e.weigh δ i hd)
  | .hashSeed δ u y => ((upRun e.hash st.L δ).map (z.seed · u y)).getD (e.seed δ u y)
  | .corrupt _ => () | .erase .. => () | .fix _ => ()
  | .coins r i => Frame.reply z σ real σ (.coins r i)
  | .memory π => Option.map (dgM c e.hash (w.attempt π)) (Frame.reply z σ real σ (.memory π))
  | .carry π => Frame.reply z σ real σ (.carry π)
  | .tailPoint r j => Frame.reply z σ real σ (.tailPoint r j)
  | .standing r j => Frame.reply z σ real σ (.standing r j)
  | .bared π => Frame.reply z σ real σ (.bared π)
  | .round π x => (postOf c e.hash st z σ (.round π x)).map (dgPost c e.hash (w.attempt π))
  | .vote r v j a u => Frame.reply z σ real (Frame.step z σ rule (.vote r v j a u)) (.vote r v j a u)
  | .tail r v => Frame.reply z σ real (Frame.step z σ rule (.tail r v)) (.tail r v)
  | .testSeed r u => Frame.reply z σ real (Frame.step z σ rule (.testSeed r u)) (.testSeed r u)
  | .testTail r v => Frame.reply z σ real (Frame.step z σ rule (.testTail r v)) (.testTail r v)
def hafter (ω : w.Draws Y × Spare w Dg Y) (xs : List (Call w Dg)) : w.State × Dict w Dg :=
  xs.foldr (hstep c rule ω.1 ω.2) ({}, {})
def hrep : Tree.Rep (w.Draws Y × Spare w Dg Y) (Call w Dg) (Call.Reply Y) := fun ω xs x =>
  hreply c (hafter c rule ω xs).2 rule real ω.1 ω.2 (hafter c rule ω xs).1 x

/-- A call to the game on objects. -/
def ask (y : w.Call) : Prog w.Call (Frame.Call.Reply Y) (y.Reply Y) := call y
/-- The simulator's answer to one call. -/
def handle (x : Call w Dg) (st : Dict w Dg) : Prog w.Call (Frame.Call.Reply Y) (x.Reply Y × Dict w Dg) :=
  let keep := note c e.hash st x none
  match x with
  | .hash a => pure (e.hash a, keep)
  | .hashKey δ v j a κ => match upRun e.hash st.L δ with
    | some r => (·, keep) <$> ask (.hashKey r v j a κ) | none => pure (some (e.key δ v j a κ), keep)
  | .hashPad δ v j a κ => match upRun e.hash st.L δ with
    | some r => (·, keep) <$> ask (.hashPad r v j a κ) | none => pure (e.pad δ v j a κ, keep)
  | .hashStream δ i j κ => match upRun e.hash st.L δ with
    | some r => (·, keep) <$> ask (.hashStream r i j κ) | none => pure (some (e.stream δ i j κ), keep)
  | .hashWeigh δ i hd => match (upRun e.hash st.L δ).filter fun r => Cut (p := p) r.1 hd with
    | some r => (·, keep) <$> ask (.hashWeigh r i (upHdr c e.hash st.L r.1 (uncut δ hd)))
    | none => pure (e.weigh δ i hd, keep)
  | .hashSeed δ u y => match upRun e.hash st.L δ with
    | some r => (·, keep) <$> ask (.hashSeed r u y) | none => pure (e.seed δ u y, keep)
  | .corrupt a => (·, keep) <$> ask (.corrupt a)
  | .erase π b => (·, keep) <$> ask (.erase π b)
  | .coins r i => (·, keep) <$> ask (.coins r i)
  | .memory π => (fun o : Option (Member p w.τ) => (o.map (dgM c e.hash (w.attempt π)), keep)) <$> ask (.memory π)
  | .carry π => (·, keep) <$> ask (.carry π)
  | .tailPoint r j => (·, keep) <$> ask (.tailPoint r j)
  | .standing r j => (·, keep) <$> ask (.standing r j)
  | .bared π => (·, keep) <$> ask (.bared π)
  | .round π y => (fun o : Option (Post p w.τ) => (o.map (dgPost c e.hash (w.attempt π)),
      note c e.hash st (.round π y) o)) <$> ask (.round π (upX c e.hash st.L (w.attempt π) y))
  | .fix t => match upRun e.hash st.L t.run with
    | some r => (·, keep) <$> ask (.fix { t with run := r }) | none => pure ((), keep)
  | .vote r v j a u => (·, keep) <$> ask (.vote r v j a u)
  | .tail r v => (·, keep) <$> ask (.tail r v)
  | .testSeed r u => (·, keep) <$> ask (.testSeed r u)
  | .testTail r v => (·, keep) <$> ask (.testTail r v)

variable {c h st rule real z e σ} {ω : w.Draws Y × Spare w Dg Y} {xs ys : List (Call w Dg)} {x : Call w Dg}
theorem hafter_cons : hafter c rule ω (x :: xs) = hstep c rule ω.1 ω.2 x (hafter c rule ω xs) := rfl
/-- The state of the game on objects is reached by calls. -/
theorem hafter_reach : ∃ zs, (hafter c rule ω xs).1 = Frame.after rule ω.1 zs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨zs, e⟩ := ih
    rw [hafter_cons, hstep, e]
    cases lift c ω.2.hash (hafter c rule ω xs).2 x with
    | none => exact ⟨zs, rfl⟩
    | some y => exact ⟨y :: zs, rfl⟩
theorem le_below {o n} : st.L ⊆ below c h st x o n := subset_union_left
theorem layer_sub {o n} (hn : n < 5) : layer c h st x o n ⊆ (note c h st x o).L :=
  (subset_biUnion_of_mem _ (mem_range.2 hn)).trans subset_union_right
theorem dict_mono (hs : ys <:+ xs) : (hafter c rule ω ys).2.L ⊆ (hafter c rule ω xs).2.L ∧
    (hafter c rule ω ys).2.J ⊆ (hafter c rule ω xs).2.J := by
  induction xs with
  | nil => rw [List.suffix_nil.1 hs]; exact ⟨Subset.refl _, Subset.refl _⟩
  | cons x xs ih =>
    rcases List.suffix_cons_iff.1 hs with rfl | hs
    · exact ⟨Subset.refl _, Subset.refl _⟩
    · exact ⟨(ih hs).1.trans le_below, (ih hs).2.trans subset_union_left⟩
theorem known_named {o δ} (hδ : δ ∈ named h st x) : Known h st.L (note c h st x o).J δ := by
  by_cases e : ∃ a ∈ st.L, h a = δ
  · exact .inr e
  · exact .inl (mem_union_right _ (mem_filter.2 ⟨hδ, e⟩))
end Seed.Session.Real
