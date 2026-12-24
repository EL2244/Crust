import Seed.Statement.SessionDigests
import Seed.Proof.SessionInv
/-! # From objects to digests: the maps, and the machine commutes with them -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} {Dg : Type}

variable (w Dg) in
/-- Labels that carry a digest with no known input: at a free place for each member, as a part or as a slice. -/
structure Code where
  free : S → F → F
  free_out : ∀ s, ∀ j ∈ p.committee s, free s j ∉ p.committee s ∧ free s j ≠ 0
  free_inj : ∀ s, Set.InjOn (free s) (p.committee s)
  label : S → Dg → Part p w.τ
  read : Part p w.τ → Dg
  read_label : ∀ s δ, read (label s δ) = δ
  label' : Dg → Col → F
  read' : (Col → F) → Dg
  read_label' : ∀ δ, read' (label' δ) = δ

variable (c : Code w Dg) (h : In w Dg → Dg)
def dgHdr (s : S) (hd : F → w.τ.PartD) : F → Dg := fun j => if j ∈ p.committee s then
  ((hd (c.free s j)).map c.read).getD (h (.part (hd j))) else h (.part none)
def dgD (s : S) (d : Dealing (F := F) w.τ) : Dealing (F := F) (τ w Dg) := (dgHdr c h s d.1, d.2)
def inId (r : w.τ.Run) (i : F) (d : Dealing (F := F) w.τ) : In w Dg := .id (h (.run r)) i (dgD c h r.1 d)
def dgId (x : w.τ.Id) : Dg := ((x.2.2.1 0).map c.read).getD (h (inId c h x.1 x.2.1 x.2.2))
def inCounted (x : w.τ.Counted) : In w Dg :=
  .counted (h (.run x.1)) fun i => if i ∈ p.committee x.1.1 then (x.2 i).map (dgId c h) else none
def inFile (x : w.τ.Counted) (j : F) (y : File p w.τ) : In w Dg := .fileId (h (inCounted c h x)) j y
def inEchoed (x : w.τ.Echoed) : In w Dg := .echoed (h (inCounted c h x.1)) fun j =>
  if j ∈ p.committee x.1.1.1 then (x.2 j).map fun y => h (inFile c h x.1 j y.2.2) else none
def dgEchoed (x : w.τ.Echoed) : Dg := if x.2 = fun _ => none then h (inCounted c h x.1) else h (inEchoed c h x)
def dgT (t : w.τ.Root) : Tab w Dg := { t with run := h (.run t.run) }
def dgCtx : Ctx (S := S) w.τ → Ctx (S := S) (τ w Dg)
  | .sid s => .sid s | .run r => .run (h (.run r)) | .counted x => .counted (h (inCounted c h x))
  | .echoed x => .echoed (dgEchoed c h x)
def dgSl (s : S) (y : F → w.τ.SliceD) : F → Dg := fun j => if j ∈ p.committee s then
  ((y (c.free s j)).map c.read').getD (h (.slice (y j))) else h (.slice none)
def dgB (s : S) : Body p w.τ → Body p (τ w Dg)
  | .join ek vk => .join ek vk | .deal d => .deal (dgD c h s d)
  | .state x => .state fun i => if i ∈ p.committee s then (x i).map fun y => (y.1, dgId c h y.2) else none
  | .answer x => .answer x | .file x => .file x | .echo => .echo | .coin x => .coin x
  | .spread x => .spread (x.map fun y => (dgSl c h s y.1, y.2)) | .gather x => .gather x
  | .show t => .show (h (.root (dgT h t)))
def dgM (s : S) (m : Member p w.τ) : Member p (τ w Dg) where
  last := m.last
  joins := m.joins
  held i := (m.held i).map fun x => (dgD c h s x.1, x.2)
  tally := m.tally
  counted i := (m.counted i).map (dgD c h s)
  files := m.files
  passed := m.passed
  coin := m.coin
  shown := m.shown
  table := m.table.map (dgT h)
def dgX (s : S) (x : Inbox p w.τ) : Inbox p (τ w Dg) := fun j => (x j).map fun y => (dgB c h s y.1, y.2)
def dgPost (s : S) (y : Post p w.τ) : Post p (τ w Dg) := (dgCtx c h y.1, dgB c h s y.2.1, y.2.2)
def dgOut (s : S) (o : Out p w.τ) : Out p (τ w Dg) := o.map fun a => (dgM c h s a.1, dgPost c h s a.2)

variable {c h} [Fintype Pr] {z : w.Draws Y} {z' : Draws w Dg Y} {π : Pr} {m : Member p w.τ} {x : Inbox p w.τ}
  {J : Joins (F := F) w.τ}
/-- The tables of z' under the digest of the run r are those of z under r. -/
structure Tables (z : w.Draws Y) (z' : Draws w Dg Y) (r : w.τ.Run) : Prop where
  key : z'.key (z'.hash (.run r)) = z.key r
  pad : z'.pad (z'.hash (.run r)) = z.pad r
  stream : z'.stream (z'.hash (.run r)) = z.stream r
  part : z'.part = z.part
  blind : z'.blind = z.blind
/-- The weights under the digests of the header hd are those under hd. -/
def Weighs (c : Code w Dg) (z : w.Draws Y) (z' : Draws w Dg Y) (r : w.τ.Run) (i : F) (hd : F → w.τ.PartD) : Prop :=
  z'.weigh (z'.hash (.run r)) i (cut (p := p) r.1 (dgHdr c z'.hash r.1 hd)) = z.weigh r i hd

section Pieces
theorem dom_map {α β : Type} (s : S) (x : F → Option α) (f : F → α → β) :
    dom (p := p) s (fun i => (x i).map (f i)) = dom (p := p) s x := by simp [dom]
theorem dealers_dg : dealers (env z' π J) (dgM c z'.hash (w.attempt π) m) = dealers (w.env z π) m := dom_map _ _ fun _
      => dgD c z'.hash (w.attempt π)
theorem missing_dg : missing (env z' π J) (dgM c z'.hash (w.attempt π) m) = missing (w.env z π) m := by
  rw [missing, dealers_dg (z := z)]; rfl
theorem share_dg : share (dgM c z'.hash (w.attempt π) m) = share m := by
  funext i
  simp only [share, dgM]
  cases m.held i <;> rfl
theorem whole_dg : Whole (env z' π J) (dgM c z'.hash (w.attempt π) m) ↔ Whole (w.env z π) m := by
  rw [Whole, dealers_dg (z := z), share_dg]; rfl
theorem column_dg : Session.column (plan z') (env z' π J) (dgM c z'.hash (w.attempt π) m) = Session.column w.plan
      (w.env z π) m := by
  funext j
  rw [Session.column, dealers_dg (z := z), share_dg]; rfl
theorem entries_dg : entries (plan z') (env z' π J) (dgM c z'.hash (w.attempt π) m) = entries w.plan (w.env z π) m :=
      by
  funext g v j
  rw [entries, dealers_dg (z := z), share_dg, column_dg (z := z)]; rfl
theorem slices_dg : slices (plan z') (env z' π J) (dgM c z'.hash (w.attempt π) m) = slices w.plan (w.env z π) m := by
  funext g j
  rw [slices, dealers_dg (z := z), entries_dg (z := z)]; rfl
theorem shownOf_dg : shownOf (plan z') (env z' π J) (dgM c z'.hash (w.attempt π) m) = shownOf w.plan (w.env z π) m :=
      by
  funext g y
  rw [shownOf, missing_dg (z := z), column_dg (z := z)]; rfl
theorem carry_dg : carry (plan z') (env z' π J) (dgM c z'.hash (w.attempt π) m) = carry w.plan (w.env z π) m := by
  simp only [carry, whole_dg (z := z), column_dg (z := z)]; rfl

variable (ht : Tables z z' (w.attempt π, m.joins))
include ht
theorem pairs_dg : pairs (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) = pairs w.plan (w.env z π) m :=
      by
  funext j a κ v
  exact (congrFun₂ (congrFun₂ ht.pad v j) a _).trans (congrArg _ (congrFun₂ (congrFun₂ ht.key v j) a κ))
theorem streamTo_dg : streamTo (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) = streamTo w.plan (w.env z
      π) m := by
  funext j
  unfold streamTo
  congr 2
  funext a
  exact congrFun (congrFun₂ ht.stream _ j) _
theorem sharing_dg : sharing (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) = sharing w.plan (w.env z π)
      m := by
  funext x
  rw [sharing, pairs_dg ht, streamTo_dg ht]
  simp only [env, ht.part, ht.blind]
  rfl
theorem parts_dg : parts (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) = parts w.plan (w.env z π) m :=
      by
  funext j
  rw [parts, sharing_dg ht, streamTo_dg ht]
  rfl
theorem fileOf_dg : fileOf (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) = fileOf w.plan (w.env z π) m
      := by
  funext j
  simp only [fileOf, missing_dg (z := z), whole_dg (z := z), column_dg (z := z), pairs_dg ht]
  rfl
theorem checked_dg {i j d κ rest} (hw : Weighs c z z' ((w.attempt π), m.joins) i d.1) :
    checked (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) i j (dgD c z'.hash (w.attempt π) d) κ rest =
          checked w.plan (w.env z π) m i j d κ rest := by
  have e1 : (env z' π m.joins).stream (runOf (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m)) = (w.env z
        π).stream (runOf w.plan (w.env z π) m) := ht.stream
  have e2 : (env z' π m.joins).weigh (runOf (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m)) i (dgD c
        z'.hash (w.attempt π) d).1 = (w.env z π).weigh (runOf w.plan (w.env z π) m) i d.1 := hw
  unfold checked
  rw [e1, e2]
  rfl
omit ht in
theorem dgHdr_parts : dgHdr c z'.hash (w.attempt π) (parts w.plan (w.env z π) m) = fun j => z'.hash (.part (parts
      w.plan (w.env z π) m j)) := by
  have out : ∀ j ∉ p.committee (w.attempt π), parts w.plan (w.env z π) m j = none := fun j hj =>
    if_neg fun a => hj (mem_filter.1 (mem_of_mem_erase a)).1
  funext j
  unfold dgHdr
  split_ifs with hj
  · rw [out _ (c.free_out _ _ hj).1]; rfl
  · rw [out _ hj]
theorem dealing_dg (hw : Weighs c z z' ((w.attempt π), m.joins) (w.point π) (parts w.plan (w.env z π) m)) :
    dealing (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) = dgD c z'.hash (w.attempt π) (dealing w.plan
          (w.env z π) m) := by
  have e1 : (fun j => (plan z').part (parts (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m) j)) = dgHdr c
        z'.hash (w.attempt π) (parts w.plan (w.env z π) m) := by
    rw [parts_dg ht, dgHdr_parts]; rfl
  have e2 : (env z' π m.joins).weigh (runOf (plan z') (env z' π m.joins) (dgM c z'.hash (w.attempt π) m)) (env z' π
        m.joins).me (dgHdr c z'.hash (w.attempt π) (parts w.plan (w.env z π) m)) =
    (w.env z π).weigh (runOf w.plan (w.env z π) m) (w.env z π).me (parts w.plan (w.env z π) m) := hw
  unfold dealing
  dsimp only
  rw [e1, e2, sharing_dg ht]
  rfl
end Pieces
end Seed.Session.Real
