import SeedEngine.Specified.Witness.RealTools
import SeedEngine.Witness.GameBase
/-! # The engine as specified: the written simulator is a use of the functionality -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Setting Streaming SeedEngine.Witness
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type}

variable (G) in
/-- Strings that hold no private reply and need no own list. -/
def realAsIs : Intake G := ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩

/-- An environment of the plain engine as one of the specified engine, which names the keys k and gives z with each salt. -/
def realLift (k : S.short.Named) (z : Y.Beside) : (c : G.Call) → S.Holder (Call.Ans G c)
  | .fix _ => call (R := Act.Ans) (.fix k)
  | .draw i => call (R := Act.Ans) (.draw i z)
  | c => call (R := Act.Ans) (.run c)

/-- The calls of the hash on the side of the adversary, with a table for all calls beside names and pages. -/
def realOwn (τ : Y.Book) : (z : Y.Raw) → Tab (Hashing.Other.Ans (Y := Y)) → G.Acts (Y.Ans z × Tab (Hashing.Other.Ans (Y := Y)))
  | .inl x, T => (·, T) <$> call (Adv.hash (.name x))
  | .inr (.page κ p), T => pure (τ (κ, p), T)
  | .inr z, T => Keyed.fetch (fun z : Y.Other => unif z.Ans) z T

/-- All calls on this side. -/
def realSide (τ : Y.Book) : (c : G.Adv) → Tab (Hashing.Other.Ans (Y := Y)) → G.Acts (Adv.Ans G c × Tab (Hashing.Other.Ans (Y := Y)))
  | .hash z, T => (Y.expand z).serve (realOwn τ) T
  | c, T => (·, T) <$> call c

variable (X : G.Profile) (M : G.Program → G.Matching) (τ : Y.Book)

/-- The simulator with this table as a use of the functionality. -/
@[reducible] def realUse : SeedEngine.Witness.Use G where
  σ := G.Sim × Tab (Hashing.Other.Ans (Y := Y))
  first := ((ownUse X M).first, fun _ => none)
  act c s := (fun r => (r.1.1, r.1.2, r.2)) <$> (Setting.simulator X M c s.1).serve (realSide τ) s.2
  hash z s := (fun r => (r.1, s.1, r.2)) <$> realSide τ (.hash z) s.2

/-- How the simulator hands its calls on. -/
def realOn : (c : G.Both) → Acting Y (Both.Ans G c)
  | .inr (.hash z) => (Y.expand z).via (onward τ)
  | c => call (R := Two (Both.Ans G) Hashing.Other.Ans) (.inl c)

/-- A call on the side of the adversary, in both forms. -/
theorem real_side (c : G.Adv) (T) :
    (realOn τ (.inr c)).serve (keeps fun z : Y.Other => unif z.Ans) T = acts (realSide τ c T) := by
  cases c with
  | hash z =>
    simp only [realOn, realSide, acts, serve_via, via_serve]
    congr 1
    funext w T
    rcases w with x | w
    · rfl
    · have own (w : Y.Other) : keeps (Z := G.Both) (V := Both.Ans G) (fun z : Y.Other => unif z.Ans) (.inr w) T =
          (Keyed.fetch (fun z : Y.Other => unif z.Ans) w T : G.Acts _).via fun c => call (R := Both.Ans G) (.inr c) := by
        simp only [keeps, Keyed.fetch]
        cases T w <;> rfl
      cases w <;> first | exact (serve_call ..).trans (own _) | rfl
  | _ => rfl

/-- A program on this side, in both forms. -/
theorem real_acts {β : Type} (p : G.Acts β) (T) :
    ((acts p).via (realOn τ)).serve (keeps fun z : Y.Other => unif z.Ans) T = acts (p.serve (realSide τ) T) := by
  simp only [acts, via_via, via_call, serve_via, via_serve]
  congr 1
  funext c T
  exact real_side τ c T

/-- A step of the simulator, in both forms. -/
theorem real_front (c : G.Call) (s : G.Sim) (T) :
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((front X M c s).via (realOn τ)).serve (keeps fun z : Y.Other => unif z.Ans) T =
      frontWith (realUse X M τ) c (s, T) := by
  have user (u : G.User) (T) : (realOn τ (.inl u)).serve (keeps fun z : Y.Other => unif z.Ans) T =
      (·, T) <$> call (R := Both.Ans G) (.inl u) := rfl
  cases c with
  | hash z =>
    simp only [front, frontWith, via_map, via_call, serve_map, Functor.map_map, acts]
    exact congrArg _ (real_side τ (.hash z) T)
  | start i x priv =>
    simp only [front, frontWith, via_bind, via_call, serve_seq, user, bind_map_left, map_bind]
    congr 1
    funext a
    rcases a with _ | ⟨rid, n⟩
    · rfl
    · simp only [via_map, serve_map, real_acts, Functor.map_map]
      simp only [acts, via_map, Functor.map_map]
  | join i n y entry =>
    simp only [front, frontWith, via_bind, via_call, serve_seq, user, bind_map_left, map_bind, real_acts, realUse]
    simp only [acts, via_map]
  | reply i n e entry =>
    simp only [front, frontWith, via_bind, via_call, serve_seq, user, bind_map_left, map_bind, real_acts, realUse]
    simp only [acts, via_map]
  | fix k => simp only [front, frontWith, real_acts, realUse]; simp only [acts, via_map]
  | aside i n p y => simp only [front, frontWith, real_acts, realUse]; simp only [acts, via_map]
  | verdict i n y => simp only [front, frontWith, real_acts, realUse]; simp only [acts, via_map]
  | _ => rfl

/-- The layer for such strings hands each call on. -/
theorem real_intake (c : G.Call) (d : G.Desk) :
    ∃ e : Call.Ans G c → G.Desk, intake X (realAsIs G) c d = (fun a => (a, e a)) <$> call c := by
  cases c with
  | reply i n e y =>
    refine ⟨fun a => d.sent i n a, ?_⟩
    simp only [intake, desk, realAsIs]
    cases d.runs i n <;> rfl
  | _ => exact ⟨_, rfl⟩

/-- A step behind this layer. -/
theorem real_inward (c : G.Call) (d : G.Desk) (s : G.Sim) (T) : ∃ e : Call.Ans G c → G.Desk,
    (inward X (realAsIs G) M τ c (d, s)).serve (keeps fun z : Y.Other => unif z.Ans) T =
      (fun r => ((r.1, e r.1, r.2.1), r.2.2)) <$> frontWith (realUse X M τ) c (s, T) := by
  obtain ⟨e, he⟩ := real_intake X c d
  refine ⟨e, ?_⟩
  have : inward X (realAsIs G) M τ c (d, s) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X (realAsIs G) c d).serve (front X M) s).via (realOn τ) := by
    unfold inward
    congr 2
  rw [this, he, ← real_front]
  simp only [serve_map, serve_call, via_map, Functor.map_map]

variable (C : Finset G.Sets) (F : S.short.Fn) (g : S.long.Streams) (k : S.short.Named) (z : Y.Beside)

/-- The tables that the simulator names. -/
def realTables (P : G.Program) : G.Table := Answers.table fun u => S.read P u (given C F τ g k (.inl u))

/-- The run of a lifted environment with the written simulator is its run with the use. -/
theorem real_simulated (B : Prog G.Call (Call.Ans G) α) (d : G.Desk) (s : G.Sim) (o : Option S.short.Named) (T) :
    (fun r => r.1.1) <$> ((B.via (realLift k z)).serve (simulator X (realAsIs G) C F M τ g) ((d, s), o)).serve
        (keeps fun z : Y.Other => unif z.Ans) T =
      Prod.fst <$> (B.via (naming (realTables τ C F g k))).serve (frontWith (realUse X M τ)) (s, T) := by
  induction B using Prog.induction_do generalizing d s o T with
  | hp a => rfl
  | hs β l f ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc c f ih =>
    have step : ∃ (c' : G.Call) (h : Call.Ans G c' = Call.Ans G c) (o' : Option S.short.Named),
        naming (realTables τ C F g k) c = cast h <$> call c' ∧ (realLift k z c).serve (simulator X (realAsIs G) C F M τ g) ((d, s), o) =
          (fun r => (cast h r.1, r.2, o')) <$> inward X (realAsIs G) M τ c' (d, s) := by
      cases c with
      | fix t => exact ⟨.fix (realTables τ C F g k), rfl, _, rfl, serve_call ..⟩
      | draw i => exact ⟨.draw i, rfl, _, rfl, serve_call ..⟩
      | _ => exact ⟨_, rfl, _, rfl, serve_call ..⟩
    obtain ⟨c', h, o', e₁, e₂⟩ := step
    obtain ⟨e, e₃⟩ := real_inward X M τ c' d s T
    simp only [via_bind, via_call, serve_seq, e₁, e₂, serve_call, e₃, bind_map_left, map_bind, ih]

/-- **The ideal world of a lifted environment is a mean over uses of the functionality.** -/
theorem real_ideal_use (B : Prog G.Call (Call.Ans G) α) : ideal X (realAsIs G) C F M (B.via (realLift k z)) =
    (unif Y.Book).bind fun τ => (unif S.long.Streams).bind fun g =>
      (idealWith X M (realUse X M τ)).law (B.via (naming (realTables τ C F g k))) := by
  refine congrArg _ (funext fun τ => congrArg _ (funext fun g => ?_))
  rw [idealWith, ← Env.law_serve, simulated, aside, serve_map, Functor.map_map]
  exact congrArg _ (real_simulated X M τ C F g k z B _ _ _ _)

end SeedEngine.Specified.Witness
