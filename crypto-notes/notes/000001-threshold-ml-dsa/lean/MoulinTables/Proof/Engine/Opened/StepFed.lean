import MoulinTables.Proof.Engine.Opened.StepLay
import MoulinCores.Proof.Engine.Runs.Entries

/-! # Behind the layer each entry is handed in before the call that reads it -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Opened.Step
open Finset Function Classical Common Common.Prog SeedEngine SeedEngine.Setting SeedEngine.Specified
open Setup.Setting (Serves Gate Look Draw)
open MoulinCores.Run
open MoulinCores.Run.Enters (isEnter elsewhere star wipe refill passing touches only_enter only_elsewhere)
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α β σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

/-- The run whose entry a call hands in (`true`) or reads. -/
def kindB : G.Both → Option (Bool × G.H × ℕ) | .inl (.give i n _) => some (true, i, n) | .inr (.enter i n ..) => some (false, i, n) | _ => none
section Fed
variable (κ : Q → Option (Bool × G.H × ℕ)) (κ' : Q' → Option (Bool × G.H × ℕ))
def okF (c : Q) (o : Option (G.H × ℕ)) : Prop := ∀ i, κ c = some (false, i) → o = some i
def updF (c : Q) (_ : R c) (o : Option (G.H × ℕ)) : Option (G.H × ℕ) := match κ c with | none => o | some (true, i) => some i | some (false, _) => none
/-- Each entry is handed in before it is read. -/
def Fed (x : Prog Q R α) : Prop := ∀ o, Runs (okF κ) (updF κ) x o fun _ _ => True
variable {κ κ'}
theorem fed_none {x : Prog Q R α} (h : x.Calls (fun c => (κ c).isSome) 0) (o) : Runs (okF κ) (updF κ) x o fun _ o' => o' = o :=
  (Runs.quiet h (leaves_true _) fun z e => by
    have : κ z = none := by simpa using e
    exact ⟨fun i a => (by rw [this] at a; cases a), fun _ => by simp only [updF, this]⟩).mono fun _ _ e => e.1
theorem Fed.quiet {x : Prog Q R α} (h : x.Calls (fun c => (κ c).isSome) 0) : Fed κ x := fun o => (fed_none h o).mono fun _ _ _ => trivial
theorem Fed.bind {x : Prog Q R α} {f : α → Prog Q R β} (a : Fed κ x) (b : ∀ v, Fed κ (f v)) : Fed κ (x >>= f) := fun o => (a o).bind fun v o' _ => b v o'
theorem Fed.map {x : Prog Q R α} {f : α → β} (a : Fed κ x) : Fed κ (f <$> x) := fun o => (a o).map fun _ _ _ => trivial
theorem Fed.steps {k : (c : Q') → σ → Prog Q R (R' c × σ)} (e : ∀ c s, Fed κ (k c s)) (x : Prog Q' R' α) (s : σ) : Fed κ (x.serve k s) :=
  fun _ => Runs.steps (fun _ _ => True) (fun c s o _ => e c s o) x trivial
/-- One call of the same kind, or no call of any kind. -/
def Faithful (κ : Q → Option (Bool × G.H × ℕ)) (κ' : Q' → Option (Bool × G.H × ℕ)) (c : Q) (y : Prog Q' R' β) : Prop :=
  (κ c = none ∧ y.Calls (fun c => (κ' c).isSome) 0) ∨ ∃ c' f, κ' c' = κ c ∧ y = f <$> call c'
theorem Faithful.runs {c : Q} {y : Prog Q' R' β} (a : Faithful κ κ' c y) (r : β → R c) (o) (k : okF κ c o) :
    Runs (okF κ') (updF κ') y o fun v o' => o' = updF κ c (r v) o := by
  obtain ⟨a, b⟩ | ⟨c', f, a, rfl⟩ := a
  · exact (fed_none b o).mono fun _ _ e => by simp only [updF, a, e]
  · exact ⟨fun i e => k i (a ▸ e), fun _ => by simp only [updF, a]; rfl⟩
theorem Fed.via {g : (c : Q) → Prog Q' R' (R c)} (e : ∀ c, Faithful κ κ' c (g c)) {x : Prog Q R α} (a : Fed κ x) : Fed κ' (x.via g) :=
  fun o => Runs.via (fun c o k => (e c).runs id o k) (a o)
theorem Fed.serve {k : (c : Q) → σ → Prog Q' R' (R c × σ)} (e : ∀ c s, Faithful κ κ' c (k c s)) {x : Prog Q R α} (a : Fed κ x) (s : σ) :
    Fed κ' (x.serve k s) := fun o => (Runs.serve (fun _ _ => True) (fun c s o _ k => ((e c s).runs Prod.fst o k).mono fun _ _ e => ⟨e, trivial⟩) (a o)
      trivial).mono fun _ _ _ => trivial
end Fed

variable (X : G.Profile) (M : G.Program → G.Matching)
theorem acts_fed {x : G.Acts α} (h : x.Calls isEnter 0) : Fed kindB (acts x) :=
  .quiet (zero_via (fun z e => Calls.call_zero (by cases z <;> first | rfl | cases e) 0) h)
theorem acts_once {x : G.Acts α} {i n} (h₁ : x.Calls isEnter 1) (h₂ : x.Calls (elsewhere i n) 0) :
    Runs (okF kindB) (updF kindB) (acts x) (some (i, n)) fun _ _ => True := by
  induction x with
  | ret a => trivial
  | draw _ _ ih => exact fun b => ih b (h₁ b) (h₂ b)
  | ask z k ih =>
    by_cases e : isEnter z = false
    · have t : kindB (.inr z : G.Both) = none := by cases z <;> first | rfl | cases e
      refine ⟨fun _ a => (by rw [t] at a; cases a), fun r => ?_⟩
      simp only [updF, t]
      exact ih r (by simpa [e] using h₁.2 r) (by simpa using h₂.2 r)
    · obtain ⟨j, m, a, b, rfl⟩ : ∃ j m a b, z = .enter j m a b := by cases z <;> first | exact ⟨_, _, _, _, rfl⟩ | simp [isEnter] at e
      obtain ⟨rfl, rfl⟩ : j = i ∧ m = n := by simpa [elsewhere] using h₂.1
      exact ⟨fun _ a => (by cases a; rfl), fun r => acts_fed (h₁.2 r) _⟩
theorem front_fed (c : G.Call) (s : G.Sim) : Fed kindB (front X M c s) := by
  cases c with
  | hash | store | draw | result | peek => exact .quiet (Calls.call_zero rfl 0).map
  | fix k => exact acts_fed (Enters.fix_calls only_enter ..)
  | aside i n => exact acts_fed (Enters.aside_calls only_enter ..)
  | verdict i n => exact acts_fed (Enters.verdict_calls only_enter ..)
  | join i n => exact fun o => ⟨nofun, fun _ => acts_once (Enters.join_calls only_enter (fun _ _ => le_rfl) ..)
      (Enters.join_calls (only_elsewhere i n) (by simp [elsewhere]) ..)⟩
  | reply i n => exact fun o => ⟨nofun, fun _ => acts_once (Enters.reply_calls only_enter (fun _ _ => le_rfl) ..)
      (Enters.reply_calls (only_elsewhere i n) (by simp [elsewhere]) ..)⟩
  | start i x priv =>
    refine Fed.bind (.quiet (Calls.call_zero rfl 0)) fun a => ?_
    obtain _ | ⟨rid, n⟩ := a
    · exact .quiet trivial
    · exact (acts_fed (Enters.started_calls ..)).map

def kindA : Ask S P ⊕ Own Y P → Option (Bool × G.H × ℕ) | .inl (.func c) => kindB c | _ => none
def kindL : Late G → Option (Bool × G.H × ℕ) | .inl c => kindB c | _ => none
theorem code_none (x : Y.Code α) : (x.via raw : Code S P _).Calls (fun c => (kindA c).isSome) 0 :=
  zero_via (o := fun _ => false) (fun z _ => by rcases z with _ | _ | _ | _ | _ | _ | _ <;> exact Calls.call_zero rfl 0) (Calls.none _ 0)
theorem raw_fed (z : Y.Raw) : Fed kindA (raw z : Code S P _) := .quiet (by have := code_none (S := S) (P := P) (call z); rwa [via_call] at this)
variable (I : Intake G)
theorem inner_fed (c : G.Call) (s) : Fed kindA (inner X I M c s : Code S P _) := by
  rw [inner_eq]
  refine (Fed.via (fun c => ?_) (Fed.steps (front_fed X M) _ _)).map
  have a : Faithful kindB kindA c (ask (.func c) : Code S P _) := .inr ⟨.inl (.func c), id, rfl, (id_map _).symm⟩
  rcases c with c | c
  · exact a
  · cases c <;> first | exact .inl ⟨rfl, code_none _⟩ | exact a
variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (F : P.Dg → S.short.Fn) (g : S.long.Streams)
theorem clerk_fed (c s) : Fed kindA (clerk T X I M opens Z F g c s) := by
  rcases c with c | x | ⟨c, runs⟩ | ⟨j, z⟩ | _ | z | _
  · exact .quiet (zero_via (o := fun _ => false) (fun _ _ => Calls.call_zero rfl 0) (Calls.none _ 0)).map
  · exact .quiet (Calls.ite trivial (zero_bind (Calls.call_zero rfl 0) fun _ => (Calls.call_zero rfl 0).map))
  · cases c with
    | fix | draw => exact .quiet trivial
    | start j x priv =>
      refine Fed.map ?_
      unfold begins; split
      · exact .quiet trivial
      · refine (raw_fed _).bind fun _ => (inner_fed X M I _ _).bind fun o => .quiet ?_
        split
        exacts [(Calls.call_zero rfl 0).map, trivial]
    | _ => exact (inner_fed X M I _ _).map
  · exact (inner_fed X M I _ _).map
  · exact .quiet (Calls.ite (Calls.pure _ 0) (code_none _)).map
  · exact (raw_fed _).map
  · exact .quiet (clock_quiet g code_none rfl (fun _ => rfl) ..).map
theorem low_faithful (c : Ask S P ⊕ Own Y P) (n) : Faithful kindA kindL c (low X c n) := by
  rcases c with (c | _ | c | y | ⟨p, rid⟩ | _) | z
  · rcases c with (_ | j | _ | _ | _ | _) | (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> exact .inr ⟨.inl _, _, rfl, Functor.map_map ..⟩
  · exact .inl ⟨rfl, (Calls.call_zero rfl 0).map.map⟩
  · exact .inl ⟨rfl, (Calls.ite (zero_bind (Calls.call_zero rfl 0) fun _ => zero_bind (lay_calls ..) fun _ => cell_calls ..) (cell_calls ..)).map⟩
  · exact .inl ⟨rfl, (leaf_calls ..).map⟩
  · exact .inl ⟨rfl, (Calls.ite (zero_bind (Calls.call_zero rfl 0) fun _ => gather_calls ..) (Calls.pure _ 0)).map⟩
  · exact .inl ⟨rfl, trivial⟩
  · refine .inl ⟨rfl, Calls.map ?_⟩
    simp only [keeps]; split
    exacts [trivial, (Calls.sample _ _).map]
theorem lay_fed (c s) : Fed kindL (lay T X I M opens Z F g c s) := by
  refine (Fed.serve (low_faithful X) ?_ _).map
  rcases c with c | ⟨x, κ, (_ | _ | _ | _ | _) | l⟩
  · exact (Fed.steps (clerk_fed X M I T opens Z F g) _ _).map
  · exact .quiet (Calls.call_zero rfl 0).map
  all_goals exact .quiet trivial

/-! ## The functionality with entries handed in at the call -/
variable (y₀ : G.Read → G.Entry)
theorem fed_star [Subsingleton (G.Read → G.Entry)] {x : Prog G.Both (Both.Ans G) α} {o} (a : Runs (okF kindB) (updF kindB) x o fun _ _ => True)
    (u : G.Func × G.oracle.σ) (h : ∀ i n, o = some (i, n) → u.1.entry i n = some y₀) :
    (lawWith (Enters.host X M) x u).map (fun r => (r.1, wipe r.2)) = lawWith (star X M y₀) x (wipe u) := by
  induction x generalizing u o with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih =>
    show PMF.map _ (l.bind _) = l.bind _
    rw [PMF.map_bind]
    exact congrArg l.bind (funext fun b => ih b (a b) u h)
  | ask z k ih =>
    show PMF.map _ (((Enters.host X M) z u).bind fun r => lawWith _ (k r.1) r.2) = (star X M y₀ z (wipe u)).bind fun r => lawWith _ (k r.1) r.2
    rw [PMF.map_bind]
    by_cases t : touches z = false
    · have n : kindB z = none := by rcases z with (_ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | rfl | cases t
      rw [← Enters.star_quiet X M y₀ t, PMF.bind_map]
      refine bind_congr_support _ fun r hr => ih r.1 (a.2 r.1) r.2 fun i m e => ?_
      rw [Enters.answer_quiet X M t] at hr
      obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact h i m (by simpa only [updF, n] using e)
    · rcases z with (_ | _ | _ | ⟨i, n, y⟩ | _ | _) | (_ | _ | _ | _ | _ | _ | ⟨i, n, e, v⟩ | _ | _) <;> simp only [touches, not_true] at t
      · rw [Enters.give_eq, Enters.star_give, PMF.pure_bind, PMF.pure_bind]
        exact ih _ (a.2 ()) _ fun j m e => by cases e; simp [refill, put, Subsingleton.elim y y₀]
      · rw [← Enters.answer_enter X M y₀ (h i n (a.1 _ rfl)), PMF.bind_map]
        exact congrArg _ (funext fun r => ih r.1 (a.2 r.1) r.2 nofun)
/-- Entries are not handed in. -/
def ungiven : (c : G.Both) → Prog G.Both (Both.Ans G) (Both.Ans G c) | .inl (.give ..) => pure () | c => call c
theorem star_ungiven (x : Prog G.Both (Both.Ans G) α) (u : G.Func × G.oracle.σ) :
    lawWith (star X M y₀) x (wipe u) = lawWith (star X M y₀) (x.via ungiven) (wipe u) := by
  induction x using Prog.induction_do generalizing u with
  | hp a => rfl
  | hs β l f ih => rw [via_bind, via_sample, lawWith_sample_seq, lawWith_sample_seq]; exact congrArg _ (funext fun b => ih b u)
  | hc z f ih =>
    have e : lawWith (star X M y₀) (ungiven z) (wipe u) = star X M y₀ z (wipe u) := by
      rcases z with (_ | _ | _ | ⟨i, n, y⟩ | _ | _) | _
      case inl.give => exact (Enters.star_give X M y₀ i n y (wipe u)).symm
      all_goals exact lawWith_call ..
    rw [via_bind, via_call, lawWith_seq, lawWith_seq, lawWith_call, e]
    refine bind_congr_support _ fun r hr => ?_
    obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ih _ _
/-- The answers of the late world with no entry handed in. -/
def plain (k : G.Dg → G.Sets → G.Stream) (c : Late G) : Prog G.Both (Both.Ans G) c.Ans := (showing k c).via ungiven
/-- **Behind the layer, entries may be handed in at the call.** -/
theorem law_passing [Subsingleton (G.Read → G.Entry)] {Z : P.Simulator B RB} (A : Caller S P B RB α) (s : Full S Z) (k) :
    (func X M).law ((Prod.fst <$> A.serve (lay T X I M opens Z F g) s).via (showing k)) =
      (func X M).law ((Prod.fst <$> A.serve (fun c s => (lay T X I M opens Z F g c s).via (plain k)) s).via (passing y₀)) := by
  have f : Fed kindB ((Prod.fst <$> A.serve (lay T X I M opens Z F g) s).via (showing k)) := by
    refine Fed.via (fun c => ?_) (Fed.steps (lay_fed X M I T opens Z F g) _ _).map
    rcases c with c | _ | _
    exacts [.inr ⟨c, id, rfl, (id_map _).symm⟩, .inl ⟨rfl, Calls.call_zero rfl 0⟩, .inl ⟨rfl, trivial⟩]
  rw [Enters.passing_law, Env.law, Enters.answer_eq]
  refine congrArg _ (funext fun u : G.Func × G.oracle.σ => ?_)
  have := fed_star X M y₀ (f none) u nofun
  rw [star_ungiven, via_via] at this
  rw [← via_serve, ← via_map]
  exact ((congrArg (PMF.map Prod.fst) this).symm.trans (PMF.map_comp ..)).symm

end MoulinTables.Opened.Step
