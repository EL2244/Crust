import ExactSeeds.SlotSpecified.Proof.Plan
import ExactSeeds.SlotBatch.Proof.Joined.RelabelTools
import ExactSeeds.SlotBatch.Proof.Joined.GuessTools
/-! # Set-up and layer, between the parties and the plain engine of key generation -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open Joined.Proof.Label
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash desk)
open SeedEngine.Specified (Hashing Streaming Lots Notes gate layer watch intake Top)
open SeedEngine.Keyed (fetch)
open SeedEngine.Setup.Setting (Serves Look Draw)

theorem calls_of_only {Q α : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} (h : Only (fun c => o c = false) p) :
    p.Calls o 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨by simp [h.1], fun r => by simpa using ih r (h.2 r)⟩
theorem only_of_calls {Q α : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} (h : p.Calls o 0) :
    Only (fun c => o c = false) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    have e : o x = false := by have := h.1; cases ox : o x <;> simp_all
    exact ⟨e, fun r => ih r (by simpa using h.2 r)⟩
theorem only_mono {Q α : Type} {R : Q → Type} {A A' : Q → Prop} {p : Prog Q R α} (h : Only A p) (i : ∀ c, A c → A' c) :
    Only A' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨i x h.1, fun r => ih r (h.2 r)⟩
theorem only_fetch {Q Z : Type} {R : Q → Type} {V : Z → Type} {A : Q → Prop} (ν : (z : Z) → PMF (V z)) (z T) :
    Only A (fetch (R := R) ν z T) := by
  unfold fetch
  split
  exacts [trivial, fun _ => trivial]

section Layer
variable {E : SeedEngine.Setting} [E.Chosen] {Y : Hashing E} {K : Streaming Y} (X : E.Profile) (fill : E.Fill)
/-- The calls of the engine that draw a salt, start a run or read a result. -/
def noisy : E.Call → Prop
  | .draw _ | .start .. | .result .. => True
  | _ => False
theorem only_step {c : E.Call} (h : ¬ noisy c) (d w) :
    Only (¬ noisy ·) ((intake X (filling fill) c d).serve (watch X) w) := by
  refine only_serve (S := (¬ noisy ·)) (fun x s hx => ?_) ?_ _
  · cases x
    case reply =>
      refine only_seq (only_call hx) fun a => ?_
      split
      · split
        · exact only_map (only_call id)
        · trivial
      · trivial
    all_goals exact only_map (only_call hx)
  · cases c
    case reply i n e entry =>
      simp only [intake, filling]
      refine only_seq ?_ fun _ => ?_
      · cases d.runs i n <;> trivial
      · exact only_map (only_call id)
    all_goals exact only_map (only_call h)
/-- The calls of the environment that may become such calls. -/
def noisyAct : K.Act → Prop
  | .run c => noisy c
  | .draw .. => True
  | _ => False
theorem only_layer (C F d g) {c : K.Act} (h : ¬ noisyAct c) (s : Notes K) :
    Only (¬ noisy ·) (layer X (filling fill) C F d g c s) := by
  rcases c with c | _ | k | _ | z | ⟨i, n, u⟩
  · cases c
    case fix => trivial
    case draw => exact absurd trivial h
    case hash => exact only_map (only_via (fun _ => only_call id) _)
    all_goals exact only_map (only_step X fill (by exact h) _ _)
  · exact absurd trivial h
  · exact only_map (only_call id)
  · trivial
  · exact only_map (only_via (fun _ => only_call id) _)
  · refine only_map ?_
    unfold SeedEngine.Specified.clocked
    split
    · split <;> trivial
    · trivial
end Layer

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) (V : P.Simulator B RB)

/-- A class of calls of the layer, which holds the call that names keys, is met below the ideal step if the gate hands on calls of this class. -/
theorem only_lower {A : Z.top.Act → Prop} (fix : ∀ k, A (.fix k)) (c : Above Z P B) (t s)
    (run : ∀ x, c = .inr (.run x) → A (.run x)) (draw : ∀ i z x, c = .inr (.draw i z) → (t.runs i).isSome → A (.draw i x))
    (read : ∀ i a x, c = .inr (.stream i a x) → A (.read a x)) (hash : ∀ z, A (.hash z)) (clock : ∀ i n u, A (.clock i n u)) :
    Only (Sum.elim A fun _ => True) ((gate T c t).serve (lower T F opens V) s) := by
  refine only_serve (S := fun
    | .inr (.run x _) => A (.run x) | .inr (.draw i x) => A (.draw i x) | .inr (.stream _ _ a x) => A (.read a x) | _ => True)
    (fun x s hx => ?_) ?_ _
  · rcases x with x | n | ⟨x, _⟩ | ⟨i, x⟩ | ⟨_, _, a, x⟩ | z | ⟨i, n, u, _⟩
    · exact only_map (only_via (fun z => only_call (S := Sum.elim A fun _ => True) (x := Sum.inr z) trivial) _)
    · exact ⟨trivial, fun _ => ⟨fix _, fun _ => trivial⟩⟩
    · exact ⟨hx, fun _ => trivial⟩
    · exact ⟨hx, fun _ => trivial⟩
    · exact ⟨hx, fun _ => trivial⟩
    · exact ⟨hash _, fun _ => trivial⟩
    · exact ⟨clock .., fun _ => trivial⟩
  rcases c with (c | m | ⟨m, l, y⟩) | x | ⟨i, z⟩ | ⟨i, m⟩ | ⟨i, a, x⟩ | z | ⟨i, n, u⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · simp only [gate, SeedEngine.Setup.Setting.gate]
    split
    · refine ⟨trivial, fun r => ?_⟩
      rcases r with _ | a
      · trivial
      · show Only _ (if _ then _ else _)
        split
        · trivial
        · exact ⟨trivial, fun _ => trivial⟩
    · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨run x rfl, fun _ => trivial⟩
  · simp only [gate]
    split
    · exact ⟨draw i z _ rfl ‹_›, fun _ => trivial⟩
    · trivial
  · refine ⟨trivial, fun r => ?_⟩
    rcases r with _ | a
    · trivial
    · show Only _ (if _ then _ else _)
      split
      · exact ⟨trivial, fun _ => trivial⟩
      · trivial
  · simp only [gate]
    split
    · split
      · exact ⟨read i a x rfl, fun _ => trivial⟩
      · trivial
    · trivial
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩

variable (ω : Lots Z.Y₀) (g : Z.top.long.Streams)
theorem through_quiet (c : Above Z P B) (f : Front Z V) (h : Above.loud c = false) :
    Only (¬ noisy ·) (through T F opens V ω g c f) := by
  refine only_map (only_serve (S := Sum.elim (¬ noisyAct ·) fun _ => True) (fun x s hx => ?_)
    (only_lower T F opens V (fun _ => id) c _ _ ?_ ?_ (fun _ _ _ _ => id) (fun _ => id) fun _ _ _ => id) _)
  · rcases x with x | z
    · exact only_map (only_layer _ _ _ _ _ _ hx _)
    · exact only_map (only_fetch ..)
  · rintro x rfl
    cases x <;> first | exact id | cases h
  · rintro i z x rfl
    cases h
theorem through_draw (j z) (f : Front Z V) : through T F opens V ω g (.inr (.draw j z)) f = pure (none, f) ∨
    (f.gate.runs j).isSome ∧ ∃ k : Option S.E.Dg → Front Z V,
      through T F opens V ω g (.inr (.draw j z)) f = (fun a => (a, k a)) <$> call (R := Call.Ans S.E) (.draw j) ∧
      ∀ a, (k a).gate = f.gate ∧ (k a).notes.2.2 = f.notes.2.2 := by
  simp only [through, gate]
  split
  · exact .inr ⟨‹_›, _, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · exact .inl rfl
theorem through_start (j x) (f : Front Z V) : ∃ k : Call.Ans S.E (.start j x ()) → Front Z V,
    through T F opens V ω g (.inr (.run (.start j x ()))) f = (fun a => (a, k a)) <$> call (R := Call.Ans S.E) (.start j x ()) ∧
    ∀ a, (k a).gate = f.gate ∧ (k a).notes.2.2 = f.notes.2.2 :=
  ⟨_, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Set-up and layer as a filter. -/
def filter : Filter Z P RB (Front Z V) where
  go := through T F opens V ω g
  told := Front.told
  quiet c f h := calls_of_only (only_mono (through_quiet T F opens V ω g c f h) fun x hx => by
    cases x <;> first | rfl | exact absurd trivial hx)
  draw j z f := (through_draw T F opens V ω g j z f).imp id fun ⟨_, k, e, _⟩ => ⟨k, e⟩
  start j x f := let ⟨k, e, _⟩ := through_start T F opens V ω g j x f; ⟨k, e⟩
  result _ _ _ := rfl
/-- One such filter for each draw of the layer. -/
def filtered : Filtered T F opens V := ⟨fun x => filter T F opens V x.1 x.2, fun _ => rfl, fun _ => rfl⟩

theorem filters : Filters := fun _ _ _ _ _ _ _ T F opens V ω g => ⟨filter T F opens V ω g, rfl, rfl⟩
end ExactSeeds.SlotBatch.Joined.Specified.Proof
