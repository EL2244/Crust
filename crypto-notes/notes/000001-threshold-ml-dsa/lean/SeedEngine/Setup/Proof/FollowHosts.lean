import SeedEngine.Setup.Proof.Goals
/-! The game with moved keys and the ideal world as flat hosts, with their answers in closed form. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Follow
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil)
open SeedEngine.Keyed (fetch)
open scoped ENNReal

section Tools
variable {Q Z σ α β : Type} {R : Q → Type} {V : Z → Type}

/-- A fact on the support of the first distribution joins the relation. -/
theorem coupled_left {Rel : α → β → Prop} {P : α → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p')
    (h : ∀ a ∈ p.support, P a) : Coupled (fun a b => Rel a b ∧ P a) 1 0 p p' := fun F F' h1 hF => by
  rw [mean_congr p (g' := fun a => if P a then F a else 0) fun a ha => (if_pos (h a ha)).symm]
  refine c _ F' (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b r => ?_
  split_ifs with k
  exacts [hF a b ⟨r, k⟩, zero_le]

theorem lawWith_serve_fetch (h : (x : Q) → σ → PMF (R x × σ)) (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) (s : σ) :
    lawWith h (p.serve (fetch ν) T) s = (lawWith (ro ν) p T).map (·, s) := by
  induction p generalizing T with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw μ k ih => simp only [Prog.serve, lawWith, ih, PMF.map_bind]
  | ask x k ih => simp only [Prog.serve, lawWith_bind, lawWith_fetch, lawWith, PMF.map_bind, PMF.bind_map, comp_def, ih]

/-- A program that asks points of `P` alone runs alike on two tables that agree on `P`, and leaves the other points. -/
theorem frame (ν : (z : Z) → PMF (V z)) (P : Z → Prop) {p : Prog Z V α} (hp : p.Calls (fun z => decide (¬ P z)) 0) {T T' : Tab V}
    (e : ∀ z, P z → T z = T' z) : Coupled (fun r r' => r.1 = r'.1 ∧ (∀ z, P z → r.2 z = r'.2 z) ∧ ∀ z, ¬ P z → r.2 z = T z) 1 0
      (lawWith (ro ν) p T) (lawWith (ro ν) p T') := by
  induction p generalizing T T' with
  | ret a => exact .pure ⟨rfl, e, fun _ _ => rfl⟩
  | draw μ k ih =>
    simpa [lawWith] using (Coupled.refl μ).bind (f := fun b => lawWith (ro ν) (k b) T) (f' := fun b => lawWith (ro ν) (k b) T')
      fun b b' c => by subst c; exact ih b (hp b) e
  | ask x k ih =>
    have px : P x := by_contra fun c => by simpa [c] using hp.1
    have one : Coupled (fun r r' => r.1 = r'.1 ∧ (∀ z, P z → r.2 z = r'.2 z) ∧ ∀ z, ¬ P z → r.2 z = T z) 1 0 (ro ν x T) (ro ν x T') := by
      cases c : T x with
      | some v => rw [ro_some ν c, ro_some ν ((e x px).symm.trans c)]; exact .pure ⟨rfl, e, fun _ _ => rfl⟩
      | none =>
        rw [ro_none ν c, ro_none ν ((e x px).symm.trans c)]
        refine .map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
        rintro v _ rfl
        refine ⟨rfl, fun z hz => ?_, fun z hz => update_of_ne (fun d : z = x => hz (d ▸ px)) _ _⟩
        by_cases d : z = x
        · subst d; simp
        · simp [update_of_ne d, e z hz]
    simpa [lawWith] using one.bind (f := fun r => lawWith (ro ν) (k r.1) r.2) (f' := fun r => lawWith (ro ν) (k r.1) r.2)
      (Rel₂ := fun r r' => r.1 = r'.1 ∧ (∀ z, P z → r.2 z = r'.2 z) ∧ ∀ z, ¬ P z → r.2 z = T z)
      fun r r' ⟨a, b, c⟩ => by
        rw [← a]
        exact (ih r.1 (by simpa using hp.2 r.1) b).mono (fun _ _ ⟨x, y, w⟩ => ⟨x, y, fun z hz => (w z hz).trans (c z hz)⟩) le_rfl le_rfl

theorem calls_eachOf {ι : Type} [Fintype ι] {o : Q → Bool} {f : ι → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (eachOf f).Calls o 0 :=
  .map (by simpa using Prog.Calls.each (a := 0) fun k => h ((Fintype.equivFin ι).symm k))
end Tools

variable {G : Setting} {L O α : Type}

/-- The steps ask for uses in the set-up alone. -/
theorem steps_own (c : G.Step L) (s : G.State L) : (steps c s).Calls (fun y => y.2.2.2.isRight) 0 := by
  have ask (r : G.Live L) (l w) : (r.ask l w).Calls (fun y => y.2.2.2.isRight) 0 := ⟨le_rfl, fun _ => trivial⟩
  have bind {β γ : Type} {p : G.Code L β} {f : β → G.Code L γ} (a : p.Calls (fun y => y.2.2.2.isRight) 0)
    (b : ∀ x, (f x).Calls (fun y => y.2.2.2.isRight) 0) : (p >>= f).Calls (fun y => y.2.2.2.isRight) 0 := a.bind b
  cases c <;> simp only [steps] <;> split
  all_goals first
    | trivial
    | exact .ite (.map (.sample _ _)) trivial
    | exact bind (calls_eachOf fun _ => .ite (ask ..) trivial) fun _ =>
        bind (calls_eachOf fun _ => calls_eachOf fun _ => .ite (.map (ask ..)) trivial) fun _ => trivial
    | exact bind (calls_eachOf fun _ => .ite (.map (ask ..)) trivial) fun _ =>
        bind (calls_eachOf fun _ => .ite (ask ..) trivial) fun _ => trivial
    | exact bind (calls_eachOf fun _ => .ite (ask ..) trivial) fun _ => trivial

/-- The input is for a use in the set-up. -/
def IsOwn (z : O × G.Plain) : Prop := z.2.2.2.isRight = false

theorem plain_own (c : G.Step (G.Link O)) (s) : ((steps c s).via plain).Calls (fun z => decide (¬ IsOwn z)) 0 := by
  refine Prog.Calls.via (k := 1) (fun y => ?_) (steps_own c s)
  unfold plain reach
  split_ifs
  · refine (Prog.Calls.call _).mono ?_
    cases h : y.2.2.2.isRight <;> simp [IsOwn, h]
  · trivial

theorem mid_step (c : G.Step (G.Link O)) (s) (T : Plains G O) : mid (.inl c) (s, T) =
    (lawWith (ro fun y : O × G.Plain => unif y.2.Ans) ((steps c s).via plain) T).map fun r => (r.1.1, r.1.2, r.2) := rfl

theorem mid_frame (c : G.Step (G.Link O)) (s) {T T' : Plains G O} (e : ∀ z, IsOwn z → T z = T' z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ (∀ z, IsOwn z → r.2.2 z = r'.2.2 z) ∧ ∀ z, ¬ IsOwn z → r.2.2 z = T z) 1 0
      (mid (.inl c) (s, T)) (mid (.inl c) (s, T')) := by
  rw [mid_step, mid_step]
  exact .map ((frame _ IsOwn (plain_own c s) e).mono
    (fun x y ⟨a, b⟩ => ⟨show x.1.1 = y.1.1 by rw [a], show x.1.2 = y.1.2 by rw [a], b⟩) le_rfl le_rfl)

/-! ## The game with moved keys -/

variable (G) in
/-- The moves that are drawn, by name. -/
abbrev Moves := Tab fun _ : G.Dg => G.S → G.K

/-- The host of the game with moved keys. -/
def left : (c : G.Call (G.Link O)) → Moves G × (G.State (G.Link O) × Plains G O) × Prop →
    PMF (c.Ans × Moves G × (G.State (G.Link O) × Plains G O) × Prop) :=
  under (flag mid Forges) fun c D => (moving c).serve (keeps fun _ => unif (G.S → G.K)) D

theorem mean_left (A : Player G O α) (u) (φ : α → (G.State (G.Link O) × Plains G O) × Prop → ℝ≥0∞) :
    mean (lawWith (flag mid Forges) (movedAll A) u) (fun r => φ r.1 r.2) =
      mean (lawWith left A (fun _ => none, u)) fun r => φ r.1 r.2.2 := by
  rw [movedAll, aside, mean_lawWith_map, serve_via, mean_lawWith_serve]; rfl

theorem left_pass {c : G.Call (G.Link O)} (h : moving c = .ask (.inl c) .ret) (D u b) : left c (D, u, b) =
    (mid c u).map fun r => (r.1, D, r.2, b ∨ Forges c u r.1) := by
  have : (moving c).serve (keeps fun _ => unif (G.S → G.K)) D = .ask c fun a => .ret (a, D) := by rw [h]; rfl
  simp only [left, under, this, lawWith, flag, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map]; rfl

theorem mid_idle {c : G.Call (G.Link O)} {s} (h : ¬ Acts s c) (T) : mid c (s, T) = .pure (refusal c, s, T) := by
  simp only [mid, under, honest_idle h, via_pure, lawWith_pure, PMF.pure_map]

/-- What follows the look at a result. -/
def after : Option G.Result → Prog (G.Call (G.Link O) ⊕ G.Dg) (Two Call.Ans fun _ => G.S → G.K) (Option G.Result)
  | none => pure none
  | some a => .ask (.inr a.name) fun δ => pure (some (moved δ a))
theorem serve_result (m) (D : Moves G) : (moving (.inr (.result m) : G.Call (G.Link O))).serve (keeps fun _ => unif (G.S → G.K)) D =
    .ask (.inr (.result m)) fun a => (after a).serve (keeps fun _ => unif (G.S → G.K)) D := by
  have : moving (.inr (.result m) : G.Call (G.Link O)) = .ask (.inl (.inr (.result m))) after := by
    rw [moving]; congr; funext a; cases a <;> rfl
  rw [this]; rfl

theorem left_none {m} {s : G.State (G.Link O)} (h : ¬ ∃ r, s m = .stored r) (D T b) :
    left (.inr (.result m)) (D, (s, T), b) = .pure (none, D, (s, T), b ∨ False) := by
  have := serve_result (O := O) m D
  simp only [left, under, this, lawWith, flag, mid_idle (c := .inr (.result m)) h, PMF.pure_map, PMF.pure_bind, refusal]
  exact PMF.pure_map _ _

theorem left_result {m} {s : G.State (G.Link O)} {r} (h : s m = .stored r) (D T b) :
    left (.inr (.result m)) (D, (s, T), b) = (ro (fun _ => unif (G.S → G.K)) r.head.name D).map fun d =>
      (some (moved d.1 r.result), d.2, (s, T), b ∨ False) := by
  have := serve_result (O := O) m D
  have e : mid (.inr (.result m)) (s, T) = .pure (some r.result, s, T) := by
    simp only [mid, under, honest, looks, h, map_pure, via_pure, lawWith_pure, PMF.pure_map]
  simp only [left, under, this, lawWith, flag, e, PMF.pure_map, PMF.pure_bind]
  have k : (after (O := O) (some r.result)).serve (keeps fun _ => unif (G.S → G.K)) D =
      (fun d => (some (moved d.1 r.result), d.2)) <$> fetch (fun _ => unif (G.S → G.K)) r.head.name D := rfl
  rw [k, lawWith_map, lawWith_fetch, PMF.map_comp, PMF.map_comp]; rfl

theorem mid_read {m l y} {s : G.State (G.Link O)} {r} (h : s m = .stored r) (hl : l ∈ r.peers) (T : Plains G O) :
    mid (.inr (.read m l y)) (s, T) = if Quiet s(r.party, l) then
      (ro (fun y : O × G.Plain => unif y.2.Ans) ((r.links l).1, r.named, s(r.party, l), .inr y) T).map fun d => (some d.1, s, d.2)
      else .pure (some ((r.links l).2 (r.head.name, s(r.party, l), .inr y)), s, T) := by
  have : (honest (.inr (.read m l y)) s).via plain = (fun a => (some a, s)) <$> plain (r.input l (.inr y)) := by
    simp only [honest, looks, h, if_pos hl]; rfl
  simp only [mid, under, this]
  split_ifs with q
  · rw [show plain (r.input l (.inr y)) = call ((r.links l).1, (r.input l (.inr y)).2) from if_pos q]
    exact (congrArg (PMF.map _) ((lawWith_map _ _ _).trans (congrArg (PMF.map _) (lawWith_call _ _ _)))).trans (PMF.map_comp _ _ _)
  · rw [show plain (r.input l (.inr y)) = pure ((r.links l).2 (r.head.name, s(r.party, l), .inr y)) from if_neg q]
    exact PMF.pure_map _ _

/-! ## The ideal world -/

/-- The state of the ideal step after a call with no answer. -/
def startF (m : G.Id) (i : G.H) (τ : G.Terms) (s : G.Func) : G.Func :=
  if s.opened m = none ∧ i ∉ G.corrupt ∧ i ∈ G.holders τ then { s with opened := update s.opened m (some (i, τ)) } else s
def joinF (m : G.Id) (n : G.Dg) (s : G.Func) : G.Func :=
  if s.name m = none ∧ ∃ i τ, s.opened m = some (i, τ) ∧
      ∀ m' i' τ', s.name m' = some n → s.opened m' = some (i', τ') → τ' = τ ∧ i' ≠ i then
    { s with name := update s.name m (some n) } else s
def storeF (m : G.Id) (keys : G.S → G.K) (streams : G.Streams) (s : G.Func) : G.Func :=
  match s.opened m, s.name m with
  | some (_, τ), some n =>
    if ∀ j ∈ G.holders τ, j ∉ G.corrupt → ∃ m', s.opened m' = some (j, τ) ∧ s.name m' = some n then
      { s with stored := update s.stored m True, named := update s.named n (some ((s.named n).getD (keys, streams))) }
    else s
  | _, _ => s
def advF : G.Adv → G.Func → G.Func
  | .join m n => joinF m n
  | .store m k t => storeF m k t
/-- The keys and answers that the simulator names. -/
def namedKeys (s : G.State (G.Link O)) (x : G.Named) : G.S → G.K := fun U =>
  ((s.find x (· ∈ G.members x.1 U)).map (·.keys U)).getD 0
def namedStreams (s : G.State (G.Link O)) (x : G.Named) : G.Streams := fun j l y =>
  ((s.find x (· = j)).map fun u => (u.links l).2 (G.hashName x, s(j, l), .inr y)).getD (Classical.arbitrary _)
/-- The state of the ideal step after a message, given the answer and the new state of the runs. -/
def told : (c : G.Step (G.Link O)) → c.Ans → G.State (G.Link O) → G.Func → G.Func
  | .start m i τ, _, _, F => startF m i τ F
  | .name m _, some h, _, F => joinF m h.name F
  | .finish m _, ok, s, F =>
    match s m with
    | .stored r => if ok then storeF m (namedKeys s r.named) (namedStreams s r.named) F else F
    | _ => F
  | _, _, _, F => F

variable (G) in
abbrev Draws := Tab (Draw.Ans G)

/-- The host of the ideal world. -/
def right : (c : G.Call (G.Link O)) → (G.State (G.Link O) × Plains G O) × G.Func × Draws G →
    PMF (c.Ans × (G.State (G.Link O) × Plains G O) × G.Func × Draws G) := (G.ideal O).answer

theorem mean_right (A : Player G O α) (φ : α → ℝ≥0∞) : mean ((G.ideal O).law A) φ =
    mean (lawWith right A ((blank G _, fun _ => none), ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩, fun _ => none))
      fun r => φ r.1 := by
  rw [Env.mean_law]
  simp only [ideal, idealWith, simulator, func, Env.served, Env.random, PMF.pure_bind, PMF.pure_map, mean_pure]
  rfl

/-- The host of the ideal step. -/
def fh : (c : G.Both) → G.Func × Draws G → PMF (c.Ans × G.Func × Draws G) := under (ro (Draw.law G)) step
/-- The act of the simulator. -/
def act (c : G.Step (G.Link O)) (s : G.State (G.Link O)) (T : Plains G O) :
    Prog G.Adv (fun _ => Unit) (c.Ans × G.State (G.Link O) × Plains G O) := do
  let r ← onTable (steps c s) T
  tells c r.1.1 r.1.2
  pure (r.1.1, r.1.2, r.2)

theorem func_adv (a : G.Adv) (F : G.Func) (U : Draws G) : fh (.inr a) (F, U) = .pure ((), advF a F, U) := by
  cases a <;> exact PMF.pure_map _ _
theorem func_start (m i τ) (F : G.Func) (U : Draws G) : fh (.inl (.start m i τ)) (F, U) = .pure ((), startF m i τ F, U) :=
  PMF.pure_map _ _

theorem right_act (c : G.Step (G.Link O)) (s T) (F : G.Func) (U : Draws G) :
    lawWith fh ((act c s T).via fun a => .ask (.inr a) .ret) (F, U) =
      (mid (.inl c) (s, T)).map fun r => ((r.1, r.2), (match c.opens with | none => told c r.1 r.2.1 F | some _ => F), U) := by
  have H : (fun (a : G.Adv) t => lawWith fh (.ask (.inr a) .ret) t) = fun a t => .pure ((), advF a t.1, t.2) := by
    funext a ⟨F, U⟩; exact (PMF.bind_pure _).trans (func_adv a F U)
  rw [lawWith_via, H, mid_step, PMF.map_comp]
  simp only [act, onTable, lawWith_seq, lawWith_serve_fetch, PMF.bind_map]
  refine congrArg _ (funext fun ⟨⟨a, s'⟩, T'⟩ => ?_)
  dsimp only [comp]
  cases c with
  | name m salts => cases a <;> simp [tells, told, Step.opens, lawWith_call, advF]
  | finish m macs =>
    simp only [tells, told, Step.opens]
    cases s' m with
    | stored r => by_cases h : a <;> simp [h, lawWith_call, advF]; rfl
    | _ => simp
  | _ => simp [tells, told, Step.opens]

theorem right_step (c : G.Step (G.Link O)) (s T) (F : G.Func) (U : Draws G) : right (.inl c) ((s, T), F, U) =
    (mid (.inl c) (s, T)).map fun r => (r.1, r.2, told c r.1 r.2.1 F, U) := by
  have plainly (c : G.Step (G.Link O)) (h : c.opens = none) : (lawWith fh ((act c s T).via fun a => .ask (.inr a) .ret) (F, U)).map
      (fun r => (r.1.1, r.1.2, r.2)) = (mid (.inl c) (s, T)).map fun r => (r.1, r.2, told c r.1 r.2.1 F, U) := by
    rw [right_act, PMF.map_comp, h]; rfl
  cases c with
  | start m i τ =>
    have : right (.inl (.start m i τ)) ((s, T), F, U) = (lawWith fh (.ask (.inl (.start m i τ)) fun _ =>
      (act (.start m i τ) s T).via fun a => .ask (.inr a) .ret) (F, U)).map fun r => (r.1.1, r.1.2, r.2) := rfl
    rw [this, lawWith, func_start, PMF.pure_bind, right_act, PMF.map_comp]; rfl
  | name m x => exact plainly (.name m x) rfl
  | deal m x => exact plainly (.deal m x) rfl
  | echo m x => exact plainly (.echo m x) rfl
  | finish m x => exact plainly (.finish m x) rfl

theorem right_look (c : G.Look) (u : G.State (G.Link O) × Plains G O) (F : G.Func) (U : Draws G) : right (.inr c) (u, F, U) =
    (lawWith (ro (Draw.law G)) (step (.inl (.look c)) F) U).map fun r => (r.1.1, u, r.1.2, r.2) := by
  have : right (.inr c) (u, F, U) = (lawWith fh (.ask (.inl (.look c)) fun a => pure (a, u)) (F, U)).map
    fun r => (r.1.1, r.1.2, r.2) := rfl
  rw [this, lawWith]
  simp only [fh, under, PMF.bind_map, PMF.map_bind, lawWith_pure, PMF.pure_map, comp_def]
  rfl

end SeedEngine.Setup.Proof.Follow
