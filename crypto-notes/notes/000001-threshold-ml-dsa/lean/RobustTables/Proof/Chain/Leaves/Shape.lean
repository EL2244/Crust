import RobustTables.Proof.Chain.Leaves.Plan
import RobustTables.Proof.Batches.Leaves.SplitBase

/-! # Leaves set late beside the run for `u`: the form of the moves of the run

The code of such a move is one program on all ports. It calls the batches for results alone, and it reads no leaf. -/
noncomputable section
namespace RobustTables.Chain.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores.Wire.Locks (Reads)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Leaves
open scoped ENNReal

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {Q α β : Type} {A : Q → Type}

/-- The tools with their oracles aside are the one host. -/
theorem tooled_eq (ws : (R.words C).Table) (ts : (R.tallying C).Table) (s) (x : Over R C Q A α) :
    tooled (trueTools ws ts) s x = Prod.fst <$> x.serve (base ws ts) (s, fun _ => none) := by
  rw [tooled, aside, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  congr 2
  funext c u
  rcases c with (z | z) | z
  · rfl
  · simp only [base, serve_map, serve_call, Functor.map_map]
  · rfl
theorem base_below (ws : (R.words C).Table) (ts : (R.tallying C).Table) (x : Code Y Q A α) (t : Rest R C) :
    (below x : Over R C Q A α).serve (base ws ts) t = (·, t) <$> x := by
  rw [below, lift, lift, via_via, serve_via, serve_reads (g := call) (reads_all x) fun _ _ => rfl, via_self]

/-- A result of a batch, or an oracle other than that for leaves. -/
def Mild : E.Call ⊕ Inner Y → Prop | .inl c => ∃ j n, c = .inr (.result j n) | .inr z => NoLeaf z
/-- The same among the calls of the code of a move. -/
def Tame : Asks R C E.Call → Prop | .inl (.inl z) => Mild z | _ => True
variable (W : Ports E Q A)
/-- Calls of the batches go through the ports. -/
def port : (x : Asks R C E.Call) → Over R C Q A (x.Val (Extra.Call.Ans E))
  | .inl (.inl (.inl c)) => below (lift (W.ask c))
  | .inl (.inl (.inr z)) => below (own (V := Inner.Val) z)
  | .inl (.inr z) => extra z
  | .inr x => tool x
/-- The code on the ports is the code on plain ports, whose calls are tame. -/
def Shape (c : Over R C Q A α) (c' : Over R C E.Call (Extra.Call.Ans E) α) : Prop := c = c'.via (port W) ∧ Reads Tame c'
variable {W} {c : Over R C Q A α} {c' : Over R C E.Call (Extra.Call.Ans E) α}
theorem shape_pure (a : α) : Shape (R := R) W (pure a) (pure a) := ⟨rfl, trivial⟩
theorem Shape.bind {f : α → Over R C Q A β} {f' : α → Over R C E.Call (Extra.Call.Ans E) β} (h : Shape W c c') (k : ∀ a, Shape W (f a) (f' a)) :
    Shape W (c >>= f) (c' >>= f') := ⟨by rw [via_bind, h.1]; exact congrArg _ (funext fun a => (k a).1), h.2.bind fun a => (k a).2⟩
theorem Shape.map (h : Shape W c c') (f : α → β) : Shape W (f <$> c) (f <$> c') := h.bind fun _ => shape_pure _
theorem shape_ite {P : Prop} {_ : Decidable P} {d d'} (h : Shape W c c') (h' : Shape W d d') : Shape W (if P then c else d) (if P then c' else d') := by
  split_ifs; exacts [h, h']
theorem shape_sample (l : PMF α) : Shape (R := R) W (sample l) (sample l) := ⟨rfl, fun _ => trivial⟩
theorem shape_call (x : Asks R C E.Call) (h : Tame x) : Shape W (port W x) (call x) := ⟨(via_call ..).symm, h, fun _ => trivial⟩
theorem shape_extra (z : R.Extra C) : Shape W (extra z) (extra z) := shape_call (.inl (.inr z)) trivial
theorem shape_tool (x : R.Tool C) : Shape W (tool x) (tool x) := shape_call (.inr x) trivial
theorem shape_result (j n) : Shape (R := R) W (below (lift (W.ask (.inr (.result j n))))) (below (lift ((plain E).ask (.inr (.result j n))))) :=
  shape_call (.inl (.inl (.inl (.inr (.result j n))))) ⟨j, n, rfl⟩
theorem below_map (f : α → β) (x : Code Y Q A α) : (below (f <$> x) : Over R C Q A β) = f <$> below x := by
  simp only [below, lift, via_map]
theorem shape_pieces (s : Home Y) (b : Name) : Shape (R := R) W (below (pieces C' s b)) (below (pieces C' s b)) := by
  unfold pieces
  generalize (0 : Name → Sets p.Party p.f → Fin 256 → Short) = g
  induction Y.firm.attempts b generalizing g with
  | nil => exact shape_pure _
  | cons a l ih =>
    simp only [List.foldlM_cons, below, lift, via_bind, via_map]
    exact ((shape_call (.inl (.inl (.inr (.inr a)))) trivial).map _).bind ih
variable (spell : F.Dg → Bytes) (key : Key) (s : Home Y) (T : R.Track)
theorem shape_onOwn (j b) (no : α) {f : R.Ground → Over R C Q A α} {f' : R.Ground → Over R C E.Call (Extra.Call.Ans E) α} (h : ∀ G, Shape W (f G) (f' G)) :
    Shape W (onOwn (C' := C') key s T j b no f) (onOwn (C' := C') key s T j b no f') := by
  unfold onOwn
  rcases T.known with _ | k
  · exact shape_pure _
  rcases T.offers b with _ | o
  · exact shape_pure _
  exact shape_ite ((shape_pieces s b).bind fun _ => h _) (shape_pure _)
theorem shape_running (x : R.Turn C) : Shape W (running W spell key s T x) (running (plain E) spell key s T x) := by
  cases x with
  | ask z => exact (shape_ite (shape_pure _) ((shape_extra z).map _)).map _
  | fix k => exact shape_pure _
  | offer b o => exact shape_ite ((shape_sample _).map _) (shape_pure _)
  | start j b x =>
    simp only [running]
    exact shape_onOwn key s T j b _ fun G => (shape_result ..).bind fun g =>
      shape_ite ((shape_extra _).bind fun _ => (shape_tool _).bind fun _ => shape_pure _) (shape_pure _)
  | reply j b y =>
    simp only [running]
    refine shape_onOwn key s T j b _ fun G => ?_
    rcases T.runs j b with _ | ⟨u, _ | _ | _⟩
    case some.talking =>
      exact shape_ite ((shape_extra _).bind fun _ => shape_ite (shape_pure _)
        (shape_ite ((shape_tool _).bind fun _ => shape_pure _) ((shape_tool _).bind fun _ => shape_pure _))) (shape_pure _)
    all_goals exact shape_pure _
  | root j b ρ =>
    simp only [running]
    refine shape_onOwn key s T j b _ fun G => ?_
    rcases T.runs j b with _ | ⟨u, _ | _ | _⟩
    case some.committed => exact (shape_tool _).map _
    all_goals exact shape_pure _
  | list j b l =>
    simp only [running]
    refine shape_onOwn key s T j b _ fun G => ?_
    rcases T.runs j b with _ | ⟨u, _ | _ | _⟩
    case some.committed => exact shape_ite ((shape_tool _).map _) (shape_pure _)
    all_goals exact shape_pure _
variable (X : Rules F C C') (N : ℕ) (υ : F.Dg → Finset p.Party → F.Rounds)
theorem shape_act (late late' : Bool) {x : Act E R} (h : Outer x) (s : Hall R) :
    Shape W (act X N late W spell key υ x s) (act X N late' (plain E) spell key υ x s) := by
  rcases x with x | x | ⟨j, c⟩
  · cases x with
    | cover a => exact shape_pure _
    | move y => cases y <;> first | exact h.elim | exact shape_pure _
    | _ => exact h.elim
  · refine (shape_running spell key s.home s.track x).bind fun ⟨r, T, y⟩ => ?_
    rcases y with _ | y
    · exact shape_pure _
    · simp only [Option.elim, passing, below_map]
      exact ((shape_pieces ..).map _).map _
  · exact shape_pure _
/-- All other moves are moves of the game on batches. -/
theorem act_inner (late : Bool) {x : Batch.Turn Y E} (h : ¬ Outer (R := R) (.batch x)) (s : Hall R) : act X N late W spell key υ (.batch x) s =
    (fun r => (r.1, { s with home := r.2, said := telling s.home.front s.said x r.1 })) <$> below (turn X N late W key υ x s.home) := by
  cases x with
  | cover a => exact (h trivial).elim
  | move y => cases y <;> first | exact (h trivial).elim | rfl
  | _ => rfl

end RobustTables.Chain.Leaves
