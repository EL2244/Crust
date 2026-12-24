import MoulinTables.Proof.Engine.Opened.Plan
import MoulinTables.Proof.Engine.Opened.Func

/-! # The calls of the clerk: no call names streams, and starts, values and admissions come in their own moves alone -/
noncomputable section
namespace MoulinTables.Opened.Quiet
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Common.Prog
open Setup.Setting (Serves Gate Look Draw)
open MoulinTables.Run.Local (isFix join_calls reply_calls verdict_calls fails_calls)
open Func (fixes starts)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α β : Type}

theorem zero_bind {Q : Type} {R : Q → Type} {o : Q → Bool} {x : Prog Q R α} {f : α → Prog Q R β} {k : ℕ} (a : x.Calls o 0) (b : ∀ y, (f y).Calls o k) :
    (x >>= f).Calls o k := Calls.bind_le a b (by omega)
theorem zero_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} {x : Prog Q R α}
    (a : x.Calls o 0) (b : ∀ c, o c = false → (g c).Calls o' 0) : (x.via g).Calls o' 0 := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact fun y => ih y (a y)
  | ask c k ih =>
    have e : o c = false := by simpa using a.1
    exact zero_bind (b c e) fun r => ih r (by simpa [e] using a.2 r)
theorem zero_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {x : Prog Q R α} (a : x.Calls o 0) (b : ∀ c s, o c = false → (g c s).Calls o' 0) (s : σ) : (x.serve g s).Calls o' 0 := by
  induction x generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun y => ih y (a y) s
  | ask c k ih =>
    have e : o c = false := by simpa using a.1
    exact zero_bind (b c s e) fun r => ih r.1 (by simpa [e] using a.2 r.1) r.2
theorem zero_forM {Q ι : Type} {R : Q → Type} {o : Q → Bool} {f : ι → Prog Q R Unit} (h : ∀ i, (f i).Calls o 0) (l : List ι) : (l.forM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => exact zero_bind (h a) fun _ => ih

/-- A call of the functionality that names streams or starts a run. -/
def heavy (c : G.Both) : Bool := fixes c || starts c
/-- The same among the calls of the engine. -/
def heavyCall : G.Call → Bool | .fix _ | .start .. => true | _ => false
/-- A call of the clerk that names streams, starts a run, reads values under a name or admits a set-up. -/
def loud : Ask S P ⊕ Own Y P → Bool
  | .inl (.func c) => heavy c
  | .inl (.values ..) | .inl (.admit ..) => true
  | _ => false
/-- The moves of the clerk in which such calls may come. -/
def special {B : Type} : (B ⊕ P.Look) ⊕ Down S P → Bool | .inr (.fix _) | .inr (.run (.start ..) _) => true | _ => false

variable (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)
theorem acts_quiet {x : G.Acts α} (h : x.Calls isFix 0) : (acts x).Calls heavy 0 :=
  zero_via h fun c e => Calls.call_zero (by cases c <;> first | rfl | cases e) 0
theorem front_quiet (c : G.Call) (s : G.Sim) (h : heavyCall c = false) : (front X M c s).Calls heavy 0 := by
  cases c with
  | fix | start => cases h
  | hash | store | draw | result | peek => exact (Calls.call_zero rfl 0).map
  | join => exact zero_bind (Calls.call_zero rfl 0) fun _ => acts_quiet (join_calls ..)
  | reply => exact zero_bind (Calls.call_zero rfl 0) fun _ => acts_quiet (reply_calls ..)
  | verdict => exact acts_quiet (verdict_calls ..)
  | aside =>
    refine acts_quiet ?_
    simp only [Setting.simulator]
    split
    · exact Calls.ite trivial (fails_calls ..).map
    · trivial
theorem intake_quiet (c : G.Call) (d : G.Desk) (h : heavyCall c = false) : (intake X I c d).Calls heavyCall 0 := by
  cases c with
  | fix | start => cases h
  | reply => exact zero_bind (zero_forM (fun _ => Calls.call_zero rfl 0) _) fun _ => (Calls.call_zero rfl 0).map
  | _ => exact (Calls.call_zero rfl 0).map
theorem raw_quiet (z : Y.Raw) : (raw (S := S) (P := P) z).Calls loud 0 := by
  rcases z with z | z
  · exact Calls.call_zero rfl 0
  · cases z <;> exact Calls.call_zero rfl 0
theorem via_raw_quiet (x : Y.Code α) : (x.via (raw (S := S) (P := P))).Calls loud 0 := zero_via (Calls.none x 0) fun c _ => raw_quiet c
/-- The way from calls of the functionality to calls of the clerk. -/
def onward : (c : G.Both) → Code S P (Both.Ans G c)
  | .inr (.hash z) => (Y.expand z).via raw
  | c => ask (.func c)
theorem inner_eq (c : G.Call) (s : G.Desk × G.Sim) : inner (S := S) (P := P) X I M c s =
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c s.1).serve (front X M) s.2).via onward := rfl
theorem onward_quiet (c : G.Both) (h : heavy c = false) : (onward (S := S) (P := P) c).Calls loud 0 := by
  rcases c with c | c
  · exact Calls.call_zero (o := loud) (x := .inl (.func (.inl c))) h 0
  · cases c <;> first | exact via_raw_quiet _ | exact Calls.call_zero (o := loud) (x := .inl (.func (.inr _))) h 0
/-- **A call of the engine that is no start and names nothing is quiet.** -/
theorem inner_quiet (c : G.Call) (s : G.Desk × G.Sim) (h : heavyCall c = false) : (inner (S := S) (P := P) X I M c s).Calls loud 0 :=
  (zero_via (zero_serve (intake_quiet X I c s.1 h) (fun c s => front_quiet X M c s) s.2) onward_quiet).map
/-- What follows a start that the party takes. It makes no call. -/
def started (i : G.H) (x : G.Name) (b : G.Dg × ℕ) (s : G.Desk × G.Sim) : Code S P (Option (G.Dg × (G.H → G.Mac)) × G.Desk × G.Sim) :=
  (fun o => (some (b.1, o.1), { s.1 with runs := put s.1.runs i (s.1.count i) ((X.parse x).map fun y => (y.prog, 0, 0)) }, o.2)) <$>
    (acts (Setting.simulator X M (.started i b.2 x b.1) s.2)).via onward
theorem started_silent (i x b s) (o : Ask S P ⊕ Own Y P → Bool) : (started X M i x b s).Calls o 0 :=
  (zero_via (o := fun _ => true) (zero_via (o := fun _ => true) (MoulinCores.Run.Enters.started_calls ..) nofun) nofun).map
theorem started_shows (i x b s) : Leaves (fun o => o.1.map (·.1) = some b.1) (started (S := S) (P := P) X M i x b s) :=
  Run.Local.leaves_map _ fun _ => rfl
/-- **A start, written out.** -/
theorem inner_start (i x priv) (s : G.Desk × G.Sim) : inner (S := S) (P := P) X I M (.start i x priv) s =
    ask (.func (.inl (.start i x priv))) >>= fun a : Option (G.Dg × ℕ) => a.elim (pure (none, s)) fun b => started X M i x b s := by
  rw [inner_eq]
  simp only [intake, desk, serve_map, serve_call, front, via_map, via_bind, via_call, map_bind, Functor.map_map]
  refine congrArg _ (funext fun a => ?_)
  obtain _ | ⟨rid, n⟩ := a
  · rfl
  · simp only [Option.elim, started, via_map, Functor.map_map]; rfl

variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (F : P.Dg → S.short.Fn) (g : S.long.Streams)
theorem timed_quiet (k : S.short.Named) (u : G.Use) : (timed (S := S) (P := P) g k u).Calls loud 0 := by
  cases u with
  | seed => exact Calls.ite (Calls.pure _ 0) (zero_bind (Calls.call_zero rfl 0) fun _ => zero_bind (Calls.call_zero rfl 0) fun _ => via_raw_quiet _)
  | _ => trivial
theorem clocked_quiet {Q : Type} {R : Q → Type} {o : Q → Bool} (t : Option (Stage G)) (i : G.H) (u : G.Use) {x : Prog Q R (S.long.Raw u)} (h : x.Calls o 0) :
    (clocked S t i u x).Calls o 0 := by
  cases t with
  | none => trivial
  | some t => exact Calls.ite h.map (Calls.pure _ 0)
/-- **All other moves of the clerk are quiet.** -/
theorem clerk_quiet (c : (B ⊕ P.Look) ⊕ Down S P) (s : Clerk S Z) (h : special c = false) : (clerk T X I M opens Z F g c s).Calls loud 0 := by
  rcases c with c | c
  · exact (zero_via (Calls.none _ 0) fun _ _ => Calls.call_zero rfl 0).map
  · cases c with
    | fix => cases h
    | run c _ => cases c <;> first | exact (inner_quiet X I M _ _ rfl).map | trivial
    | draw => exact (inner_quiet X I M _ _ rfl).map
    | stream => exact (Calls.ite (Calls.pure _ 0) (via_raw_quiet _)).map
    | hash => exact (raw_quiet _).map
    | clock i n u =>
      refine (clocked_quiet _ _ _ ?_).map
      cases s.2.2
      exacts [trivial, timed_quiet g _ u]
/-- These moves keep the named keys. -/
theorem clerk_named (c : (B ⊕ P.Look) ⊕ Down S P) (s : Clerk S Z) (h : ∀ x, c ≠ .inr (.fix x)) :
    Leaves (fun r => r.2.2.2 = s.2.2) (clerk T X I M opens Z F g c s) := by
  rcases c with c | c
  · exact Run.Local.leaves_map _ fun _ => rfl
  · cases c with
    | fix => exact absurd rfl (h _)
    | run c _ => cases c <;> first | exact Run.Local.leaves_map _ fun _ => rfl | rfl
    | _ => exact Run.Local.leaves_map _ fun _ => rfl
theorem clerk_start (i x priv runs) (s : Clerk S Z) : clerk T X I M opens Z F g (.inr (.run (.start i x priv) runs)) s =
    (fun o => (o.1, s.1, o.2, s.2.2)) <$> begins X I M i x priv s.2.1 := rfl

end MoulinTables.Opened.Quiet
