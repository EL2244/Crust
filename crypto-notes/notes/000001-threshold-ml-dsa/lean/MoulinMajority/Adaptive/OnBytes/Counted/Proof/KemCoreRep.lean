import MoulinMajority.Adaptive.Counted.Proof.Code.GameLate
import MoulinMajority.Adaptive.Counted.Proof.Code.GameWReply
import MoulinMajority.Adaptive.Counted.Proof.Code.GameWStart
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ActsReply
/-! # The state of the real steps, and their moves in plain form -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Bare
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Adaptive.Code.Game MoulinMajority.Adaptive.Code.Safe MoulinMajority.Safe
variable {G : Setup} {β n : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {m m' m'' : ℕ}

/-! ## The representation. No streams are drawn here, so a stream that is not named is 0. -/
abbrev Named (G : Setup) := Party G → Option (PairStreams × PairStreams)
abbrev renamed (a : PrepRun G) (f : Named G) : PrepRun G := { a with own := ({ a.own.1 with named := f }, a.own.2) }
def fixed (a : PrepRun G) : PrepRun G := renamed a fun i => some ((a.own.1.named i).getD 0)
def Agree (a : PrepRun G) (f : Named G) : Prop := ∀ i, (f i).getD 0 = (a.own.1.named i).getD 0
variable (β) in
def loose : Rep (PrepRun G) := fun a w => ∃ f, Agree a f ∧ earlyRun β (renamed a f) w
def strip (l : List (SessionId G × (Party G → OutputShares))) : World G := ⟨[], [], [], l⟩
variable (β n) in
def ground : Rep (World G) := fun z w => (∃ l, l.map fixed = z.runs.map fixed ∧ earlies β l w.fst) ∧ passes z.committed w.snd ∧
  z.runs.length ≤ n ∧ z.committed.length ≤ n
variable (β n) in
def bared : Rep (Stand G) := fun z w => ground β n z.w (place 0 w) ∧ @state G β (Bad.of z.fallen) n z.s (place 1 w) ∧
  table (upto 64) (fun ρ : ℕ => #(G.members ρ ∩ z.fallen)) (place 2 w)
theorem fixed_renamed {a : PrepRun G} {f} (h : Agree a f) : fixed (renamed a f) = fixed a := by simp only [fixed, renamed, h _]
theorem loose_of {a b : PrepRun G} (e : fixed b = fixed a) (h : earlyRun β b w) : loose β a w := by
  obtain ⟨_, _, ⟨⟨f, _, _⟩, _⟩, _, _, _⟩ := b
  obtain ⟨_, _, ⟨⟨_, _, _⟩, _⟩, _, _, _⟩ := a
  simp only [fixed, renamed, Run.mk.injEq, Prod.mk.injEq, Private.mk.injEq] at e
  obtain ⟨rfl, rfl, ⟨⟨e, rfl, rfl⟩, rfl⟩, rfl, rfl, rfl⟩ := e
  exact ⟨f, fun i => Option.some.inj (congrFun e i), h⟩
theorem ground.mono {n' : ℕ} {z : World G} (h : ground β n z w) (e : n ≤ n') : ground β n' z w := ⟨h.1, h.2.1, h.2.2.1.trans e, h.2.2.2.trans e⟩
section
variable {z : World G} {i : ℕ} {a : PrepRun G} (h : Ev E v z (ground β n) c m)
include h
theorem ev_passes : Ev E v z.committed passes (.comp .snd c) (m + 2) := h.comp fun _ u => ⟨_, 1, rfl, u.2.1, le_rfl⟩
theorem ev_runs : Ev E v z.runs.length (upto n) (.comp (placeCode 0) (.comp .fst c)) (m + 4) :=
  (h.comp (c' := .fst) (e' := ()) (r' := fun _ u => place 0 u = num z.runs.length) fun _ ⟨⟨l, e, u⟩, _⟩ =>
    ⟨_, 1, rfl, by rw [u.1, ← List.length_map fixed, e, List.length_map], le_rfl⟩).place 0 fun _ u => ⟨u, h.fact fun _ u => u.2.2.1⟩
theorem ev_runAt (h' : Ev E v i cnt c' m') : Ev E v z.runs[i]? (maybe (loose β)) (ap .get (.comp (placeCode 1) (.comp .fst c)) c') (m + m' + 610) := by
  obtain ⟨u, _, e, p, _⟩ := h.out
  obtain ⟨l, q, p⟩ := p.1
  refine ((ev_earlyAt (l := l) (c := .comp .fst c) (m := m + 2) ⟨u.fst, _, by rw [run, e]; rfl, p, by omega⟩ h').as fun _ g => ?_).le (by omega)
  have := congrArg (·[i]?) q
  simp only [List.getElem?_map] at this
  cases e : l[i]? <;> cases e' : z.runs[i]? <;> simp only [e, e', Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at this g
  exacts [g, ⟨g.1, loose_of this g.2⟩]
theorem ev_placed {t} (h' : Ev E v i cnt c' m') (h'' : Ev E v a (loose β) c'' m'') (e : ∃ a₀ ∈ z.runs[i]?, a.party = a₀.party) :
    Ev E v ({ z with runs := z.runs.set i a, tags := t } : World G) (ground β n)
      (.pair (.comp (earlySet_made G).code (three (.comp .fst c) c' c'')) (.comp .snd c)) (2 * m + m' + m'' + 2 ^ 13) := by
  obtain ⟨u, _, e₀, p, _⟩ := h.out
  obtain ⟨y, q, p'⟩ := p.1
  obtain ⟨a₀, e₁, e₂⟩ := e
  have := congrArg (·[i]?) q
  simp only [List.getElem?_map, show z.runs[i]? = _ from e₁, Option.map_some, Option.map_eq_some_iff] at this
  obtain ⟨b, e₃, e₄⟩ := this
  refine (((use3 (s := fun _ u => ∃ y, y.map fixed = (z.runs.set i a).map fixed ∧ earlies β y u) (e := ())
    (⟨u.fst, _, by rw [run, e₀]; rfl, p', by omega⟩ : Ev E v y (earlies β) (.comp .fst c) (m + 2)) h' h'' fun _ _ _ g g' ⟨f, o, g''⟩ =>
      ((earlySet_made G).spec E β y i _ _ _ _ g g' g'' ⟨b, e₃, e₂.trans (congrArg Run.party e₄).symm⟩).as fun _ g =>
        ⟨_, by rw [List.map_set, List.map_set, q, fixed_renamed o], g⟩).two (ev_passes h)).as ?_).le (by omega)
  rintro _ ⟨_, _, rfl, g, g'⟩
  exact ⟨g, g', by simpa using p.2.2.1, p.2.2.2⟩
theorem ev_noted {l} (h' : Ev E v l passes c' m') (e : l.length ≤ n + 1) :
    Ev E v ({ z with committed := l } : World G) (ground β (n + 1)) (.pair (.comp .fst c) c') (m + m' + 3) :=
  (((h.comp (c' := .fst) (e' := ()) (r' := fun _ u => (∃ y, y.map fixed = z.runs.map fixed ∧ earlies β y u) ∧ z.runs.length ≤ n)
    fun _ u => ⟨_, 1, rfl, ⟨u.1, u.2.2.1⟩, le_rfl⟩).two h').as (by rintro _ ⟨_, _, rfl, p, q⟩; exact ⟨p.1, q, p.2.trans n.le_succ, e⟩)).le (by omega)
end
section
variable {a : PrepRun G} (h : Ev E v a (loose β) c m)
include h
theorem ev_party : Ev E v a.party cnt (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ ⟨_, _, u⟩ => u.2.1
theorem ev_past : Ev E v a.transcript (digest β) (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ ⟨_, _, u⟩ => u.2.2.1
theorem ev_head : Ev E v a.log.head? (maybe (flown a.transcript.task)) (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ ⟨_, _, u⟩ => u.2.2.2.2.1
theorem ev_waiting : Ev E v (waiting a) (maybe (going β (earlyKind G) a.transcript a.party 3)) (.comp (placeCode 4) c) (m + 10) :=
  h.place 4 fun _ ⟨_, _, u⟩ => u.2.2.2.2.2.1
theorem ev_result : Ev E v a.result (fun o w => w = code o.isSome) (.comp (placeCode 5) c) (m + 12) := h.place 5 fun _ ⟨_, _, u⟩ => u.2.2.2.2.2.2
/-- The run with a new log, a new wait and a new result. -/
theorem ev_moved {y u κ c₃ c₄ c₅ m₃ m₄ m₅} (e : u.isSome → y ≠ []) (h₃ : Ev E v y.head? (maybe (flown a.transcript.task)) c₃ m₃)
    (h₄ : Ev E v (waiting { a with wait := u, log := y }) (maybe (going β (earlyKind G) a.transcript a.party 3)) c₄ m₄)
    (h₅ : Ev E v κ (fun o w => w = code o.isSome) c₅ m₅) : Ev E v { a with wait := u, log := y, result := κ } (loose β)
      (six (.comp (placeCode 0) c) (.comp (placeCode 1) c) (.comp (placeCode 2) c) c₃ c₄ c₅) (3 * m + m₃ + m₄ + m₅ + 19) := by
  obtain ⟨w, _, e₀, ⟨f, o, p⟩, _⟩ := h.out
  have g : Ev E v (renamed a f).own (holding a.transcript.task) _ _ :=
    (⟨w, _, e₀, rfl, ‹_›⟩ : Ev E v () (same w) c m).place 2 fun _ q => q ▸ p.2.2.2.1
  refine ((ev_running (x := renamed { a with wait := u, log := y, result := κ } f) (K := earlyKind G) (rH := holding)
    (rK := fun _ o w => w = code o.isSome) p.1.1 (fun q => ⟨e q, trivial⟩) (ev_party h :) (ev_past h :) g h₃ h₄ h₅).as fun _ q => ⟨f, o, q⟩).le ?_
  omega
end
theorem ev_strip [Bad] {l : List (SessionId G × (Party G → OutputShares))} (h : Ev E v l passes c m) (h' : Ev E v G.corrupt flags c' m') (e : l.length ≤ n) :
    Ev E v (strip l) (world β n) (five (.num 0) (.num 0) (.num 0) c c') (m + m' + 10) :=
  have z := (init_held (G := G) β).1
  (ev_world (z := strip l) z.1.1 (Nat.zero_le _) e (evEnd.as fun _ q => q ▸ z.2.1) (evEnd.as fun _ q => q ▸ z.2.2.1)
    (evEnd.as fun _ q => q ▸ z.2.2.2.1) h h').le (by omega)
theorem ev_bared {z : Stand G} {c₀ c₁ c₂ m₀ m₁ m₂} (h₀ : Ev E v z.w (ground β n) c₀ m₀) (h₁ : Ev E v z.s (@state G β (Bad.of z.fallen) n) c₁ m₁)
    (h₂ : Ev E v (fun ρ : ℕ => #(G.members ρ ∩ z.fallen)) (table (upto 64)) c₂ m₂) : Ev E v z (bared β n) (three c₀ c₁ c₂) (m₀ + m₁ + m₂ + 4) :=
  (ev_three h₀ h₁ h₂).as (by rintro _ ⟨_, _, _, rfl, p⟩; exact p)

/-! ## The moves in plain form -/
/-- Oracles answer, the wide masks come from W, and nothing is added before a step. -/
def hooks (W : Bool → X Vals := fun _ => pure 0) : Hooks G X := ⟨id, W, fun _ _ => pure⟩
def aids : Aids G Ora Ora.Ans := ⟨hooks, fun _ => pure 0, fun _ _ => pure 0, fun _ _ _ _ => pure 0, fun _ => pure⟩
theorem heard_eq [Fair G] [Bad] {H O Q γ : Type} {R : Q → Type} (x : Run G H O Q R γ) (r p) : x.heard r p = takeBy x (fun _ _ => False) r p := by
  rw [Run.heard, take_eq, takeBy, takeBy]
  congr; funext f; congr; funext y
  have : ∀ j, ¬ untagged x (univ.toList.flatMap fun j => [(j, x.transcript, fun _ => r.list j), (j, x.transcript, fun _ => p.received false j)])
      (listOf y r p) j := fun j => not_not.2 <| by
    unfold listOf; split_ifs
    · exact ⟨(j, x.transcript, fun _ => p.received false j), List.mem_flatMap.2 ⟨j, by simp, by simp⟩, rfl, rfl, rfl⟩
    · exact ⟨(j, x.transcript, fun _ => r.list j), List.mem_flatMap.2 ⟨j, by simp, by simp⟩, rfl, rfl, rfl⟩
  simp only [this, or_self, and_false]
theorem settle_hooks (W) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : State.settle (hooks W) c p s = State.settle hooks c p s := by
  induction p generalizing s with
  | ask x k ih => simp only [State.settle, ih]; rfl
  | _ => rfl
variable [Bad]
theorem own_eq {z : World G} (e : z.tables = []) {a : PrepRun G} {f} (h : Agree a f) (l) : z.own a = (strip l).own (renamed a f) := by
  have (o : Option (SessionId G)) : (o.bind fun I => ([] : List (SessionId G × Table G)).lookup I) = none := by cases o <;> rfl
  simp only [World.own, e, strip, this, Option.getD_none, Pi.zero_apply, Prod.mk_zero_zero, ite_self, h _]
def noted (l : List (SessionId G × (Party G → OutputShares))) (I : SessionId G) := if (l.lookup I).isSome then l else l ++ [(I, 0)]
/-- The entry with the wide masks x. -/
def widened (x : Vals) (e : Entry G) : Entry G := { e with out := e.out + if e.transcript.task.cap.1 = 0 then Pi.single .wideMask x else 0 }
theorem enter_eq (x : Vals) (e : Entry G) (s) : State.enter (hooks fun _ => pure x) e s = State.enter hooks (widened x e) s := by
  obtain ⟨j, ⟨t, l⟩, _, _, _, _⟩ := e
  cases t <;> simp only [State.enter, widened, Task.cap, hooks, map_pure, pure_bind, if_true, Pi.single_zero, add_zero, one_ne_zero, if_false,
    OfNat.ofNat_ne_zero] <;> exact settle_hooks ..
abbrev real (x : Vals) : Mode G (StateT (State G) X) := mode (hooks fun _ => pure x) fun _ _ _ => pure 0
theorem commit_eq (x : Vals) (z : World G) (a κ s) : (z.commit (real x) a κ).run s = a.transcript.sid.elim (pure ((.quiet, z), s)) fun I =>
    (fun y => ((y.1, { z with committed := noted z.committed I }), y.2)) <$>
      State.enter hooks (widened x (entryOf (strip (noted z.committed I)) a κ (z.own a) I)) s := by
  unfold World.commit noted
  cases a.transcript.sid with
  | none => rfl
  | some I => simp only [Option.elim, ← enter_eq]; split_ifs <;> rfl
end MoulinMajority.Adaptive.Code.Bare
