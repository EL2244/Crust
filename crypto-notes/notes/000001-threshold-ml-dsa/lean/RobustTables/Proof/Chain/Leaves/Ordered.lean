import RobustTables.Proof.Chain.Leaves.Shape
import RobustTables.Proof.Batches.Leaves.Ordered
import RobustTables.Proof.Batches.Leaves.Steady

/-! # Leaves set late beside the run for `u`: the order of acts

A move of the run makes no act and reads results of batches alone. A party passes only if it holds all attempts of its set `K`. -/
noncomputable section
namespace RobustTables.Chain.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores.Wire.Locks (Reads)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Leaves
open RobustTables.Ahead (Ends)
open RobustTables.Ahead.Keeps (ends_then ends_map ends_ite ends_elim ends_serve)
open Common.Prog
open scoped ENNReal

section General
variable {Q Z σ α : Type} {A : Q → Type} {V : Z → Type}
theorem reads_serve {S : Q → Prop} {S' : Z → Prop} {q : Prog Q A α} (r : Reads S q) {k : (c : Q) → σ → Prog Z V (A c × σ)}
    (h : ∀ c s, S c → Reads S' (k c s)) (s : σ) : Reads S' (q.serve k s) := by
  induction q generalizing s with
  | ret a => trivial
  | draw l c ih => exact fun b => ih b (r b) s
  | ask z c ih => exact (h z s r.1).bind fun y => ih y.1 (r.2 _) y.2
theorem reads_keeps (S : Q → Prop) (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) : Reads S (keeps (V := A) ν (.inr z) T) := by
  rcases e : T z with _ | v <;> simp only [keeps, e]
  exacts [fun _ => trivial, trivial]
end General

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {Q α β : Type} {A : Q → Type} {X : Rules F C C'} {ε : ℝ} {Sound : World E → Prop}
theorem mild_base (ws : (R.words C).Table) (ts : (R.tallying C).Table) (x : Asks R C E.Call) (t : Rest R C) (h : Tame x) :
    Reads Mild (base (A := Extra.Call.Ans E) ws ts x t) := by
  rcases x with (z | z) | x | x
  · exact ⟨h, fun _ => trivial⟩
  · exact (reads_keeps ..).map _
  · trivial
  · simp only [base, trueTools, serve_via, own, serve_call]
    refine Reads.map _ (reads_serve (reads_all _) (fun z T _ => ?_) _)
    exact reads_keeps _ (Course.Extra.law (Y := R) (C := C)) (.inr z) T
theorem quiet_feed (q : Code Y E.Call (Extra.Call.Ans E) α) (w : World E) : (q.serve (feed X) w).Calls (inCode fun _ => true) 0 := by
  refine Calls.serve (k := 0) (o := fun _ => false) (m := 0) ?_ (Calls.none q 0) w
  rintro (c | z) w
  exacts [Calls.sample _ _, (calls_own z _).map]
/-- Code that asks for results alone keeps the runs and the count of salts. -/
theorem ends_feed (ask : ∀ a w, Sound w → ∀ r ∈ (engine E X.profile (.inr a) w).support, Sound r.2 ∧ Kept w r.2 ∧ Says a w r.1 r.2) {key : Key} {G : Phases F}
    {s : Home Y} {P : α → Prop} {q : Code Y E.Call (Extra.Call.Ans E) α} (r : Reads Mild q) (e : Ends P q) {w : World E} (S : Sound w) (i : Inv key s w G) :
    Ends (fun r => P r.1 ∧ Sound r.2 ∧ Inv key s r.2 G) (q.serve (feed X) w) := by
  induction q generalizing w with
  | ret a => exact ⟨e, S, i⟩
  | draw l k ih => exact fun b m => ih b (r b) (e b m) S i
  | ask x k ih =>
    rcases x with c | z
    · obtain ⟨j, n, rfl⟩ := r.1
      intro y m
      obtain ⟨a, b, c⟩ := ask _ w S y m
      exact ih y.1 (r.2 _) (e _) a (i.kept b (c.still nofun))
    · exact fun v => ih v (r.2 v) (e v) S i

variable (W : Ports E Q A) (spell : F.Dg → Bytes) (key : Key) (s : Home Y) (T : R.Track)
theorem ends_onOwn {P : α → Prop} {j b} {no : α} {f : R.Ground → Over R C Q A α} (h : P no) (h' : Runs s j b → ∀ G, Ends P (f G)) :
    Ends P (onOwn (C' := C') key s T j b no f) := by
  unfold onOwn
  rcases T.known with _ | k
  · exact h
  rcases T.offers b with _ | o
  · exact h
  exact ends_ite (fun e => ends_then fun _ => h' e _) fun _ => h
/-- A party that passes holds all attempts of its set. -/
theorem ends_running (x : R.Turn C) : Ends (fun r => ∀ y, r.2.2 = some y → Made s y.1 y.2.2.first.2) (running W spell key s T x) := by
  cases x <;> simp only [running]
  case ask => exact ends_map fun _ => nofun
  case fix => exact nofun
  case offer => exact ends_ite (fun _ => ends_map fun _ => nofun) fun _ => nofun
  case start =>
    exact ends_onOwn key s T nofun fun _ _ => ends_then fun _ => ends_ite (fun _ => ends_then fun _ => ends_then fun _ => nofun) fun _ => nofun
  case reply j b y =>
    refine ends_onOwn key s T nofun fun _ _ => ?_
    rcases T.runs j b with _ | ⟨u, _ | _ | _⟩
    case some.talking =>
      exact ends_ite (fun _ => ends_then fun _ => ends_ite (fun _ => nofun) fun _ =>
        ends_ite (fun _ => ends_then fun _ => nofun) fun _ => ends_then fun _ => nofun) fun _ => nofun
    all_goals exact nofun
  case root j b ρ =>
    refine ends_onOwn key s T nofun fun _ _ => ?_
    rcases T.runs j b with _ | ⟨u, _ | _ | _⟩
    case some.committed => exact ends_map fun _ => nofun
    all_goals exact nofun
  case list j b l =>
    refine ends_onOwn key s T nofun fun _ _ => ?_
    rcases T.runs j b with _ | ⟨u, _ | _ | _⟩
    case some.committed =>
      refine ends_ite (fun e => ends_map fun r y h => ?_) fun _ => nofun
      dsimp only at h
      split_ifs at h
      cases h; exact e
    all_goals exact nofun
variable {s} in
/-- The pass of such a party. -/
theorem soft_pass {j b} {K : Finset Name} (h : Made s j K) (m : p.Party → Mine F) : Soft s { s with front := s.front.note ∅ (.pass j b K), mine := m } := by
  simp only [Front.note]
  split_ifs with u
  · refine ⟨rfl, rfl, rfl, rfl, fun l c x => ?_, fun l c x => ?_, fun _ _ x => .inl x, fun l c x => ?_⟩
    · have x : (s.front.move j b .passed).stage l c = .fresh := x
      rw [stage_move] at x; split_ifs at x; exact x
    · have x : (s.front.move j b .passed).stage l c = .locked := x
      rw [stage_move] at x; split_ifs at x; exact x
    · have x : (s.front.move j b .passed).stage l c = .passed := x
      rw [stage_move] at x; split_ifs at x with v
      · obtain ⟨rfl, rfl⟩ := v; exact .inr ⟨K, update_self .., h⟩
      · refine .inl ⟨x, fun K' y => ?_⟩
        show update s.front.chosen b (some K) c = some K'
        by_cases z : c = b
        · subst z; rw [update_self, u.2.2 K' y]
        · rw [update_of_ne z, y]
  · exact Soft.same
variable (X) (N : ℕ) (υ : F.Dg → Finset p.Party → F.Rounds)
theorem ends_act (late : Bool) {x : Act E R} (h : Outer x) (s : Hall R) : Ends (fun r => Soft s.home r.2.home) (act X N late W spell key υ x s) := by
  rcases x with x | x | ⟨j, c⟩
  · cases x with
    | cover a => exact Soft.same
    | move y => cases y <;> first | exact h.elim | exact Soft.same
    | _ => exact h.elim
  · refine (ends_running W spell key s.home s.track x).bind fun ⟨r, T, y⟩ e => ?_
    rcases y with _ | y
    · exact Soft.same
    · simp only [Option.elim, passing, below_map, Functor.map_map]
      exact ends_map fun _ => soft_pass (e y rfl) _
  · exact Soft.same

theorem ordered : Ordered := by
  intro p F Y C C' E R _ _ X spell N ε J P
  obtain ⟨Sound, start, hash, ask⟩ := steady _ E X.profile
  intro w₀ h₀ key _ w _ υ _ ws _ ts _
  refine Orderly.bind (q := (P w).serve (hosting X N spell key υ ws ts) (({}, (.start _, ()), fun _ => none), w₀))
    ((Orderly.serve (Inv := fun (s : (Hall R × Rest R C) × World E) G => Sound s.2 ∧ Inv key s.1.1.home s.2 G) ?_ (P w) ⟨(start w₀ h₀).1, ?_⟩).mono fun r G _ => ?_)
  · rintro (z | x) ⟨⟨s, t⟩, w⟩ G ⟨S, i⟩
    · exact ⟨trivial, fun _ => ⟨S, i⟩⟩
    by_cases h : Outer x
    · have e' : hosting X N spell key υ ws ts (.inr x) ((s, t), w) = outside X N spell key υ ws ts x s t w := by
        rcases x with x | x | ⟨j, c⟩
        exacts [if_pos h, rfl, rfl]
      rw [e']
      refine Orderly.map ((Orderly.quiet (quiet_feed _ w) (ends_feed ask (reads_serve (shape_act (W := plain E) spell key X N υ false false h s).2 (mild_base ws ts) t)
        (ends_serve (ends_act X (plain E) spell key N υ false h s) _ t) S i) G).mono fun r G' u => ?_)
      obtain ⟨⟨a, b, c⟩, rfl⟩ := u
      exact ⟨b, c.soft a⟩
    rcases x with x | x | ⟨j, c⟩
    · rw [show hosting X N spell key υ ws ts (.inr (.batch x)) ((s, t), w) = inside X N key υ x s t w from if_neg h]
      exact Orderly.map (orderly_turning N J.joined hash ask υ x S i)
    all_goals exact (h trivial).elim
  · exact ⟨(start w₀ h₀).2.symm, nofun, fun _ _ _ => rfl, nofun, nofun, fun _ _ e => (e rfl).elim, nofun⟩
  · exact Orderly.map ((Orderly.quiet (calls_via (fun z => calls_hashed z 0) _ 0) (Ends.all _) G).mono fun _ _ _ => trivial)

end RobustTables.Chain.Leaves
