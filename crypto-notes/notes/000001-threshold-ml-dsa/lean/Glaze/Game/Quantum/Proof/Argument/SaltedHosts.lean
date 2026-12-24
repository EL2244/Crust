import Glaze.Game.Quantum.Proof.Argument.SaltedLayer
import Glaze.Game.Quantum.Proof.Argument.Blinded
/-! # Salts as hidden names: the games under fixed oracles, with the cells of the box drawn as they are read -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Cells
open Common hiding Vec under
open Polynomial Function Classical
open _root_.Quantum.Extract (Call)
open Game.Argument hiding runOne one zero Costs
open Game.Argument.Salted (resalt entryOf poolTree Raw halfOf halfRaw madeOf Pays)
open scoped ENNReal
variable {Γ : Setting} {α β σ τ : Type}

/-! ## One family of oracles for all games -/
abbrev Locked (Γ : Setting) := Hop.Keyed.Cell B24 (Place Γ) (Filled Γ)
abbrev Locked.Ans : Locked Γ → Type := Hop.Keyed.Cell.Ans fun _ => Dig
def Locked.law : (c : Locked Γ) → PMF c.Ans := Hop.Keyed.Cell.law fun _ => Common.unif Dig
abbrev Joint (Γ : Setting) := Prog (All Γ ⊕ Locked Γ) (Two All.Ans Locked.Ans)
def joint (y : All Γ ⊕ Locked Γ) : Joint Γ (Two All.Ans Locked.Ans y) := call y
/-- The oracles of the layer and its box. Calls at an open name go to the salted cells. -/
def scatter : (y : Inner Γ ⊕ Locked Γ) → Joint Γ (Two Inner.Ans Locked.Ans y)
  | .inl (.inl a) => joint (.inl (.inl a))
  | .inl (.inr c) => joint (.inl (.inr (.inr (.inr c))))
  | .inr (.base s x) => joint (.inl (.inr (cellAt x (some s))))
  | .inr (.own h x) => joint (.inr (.own h x))
  | .inr (.name h) => joint (.inr (.name h))
def gather : All Γ ⊕ Locked Γ → Option (Inner Γ ⊕ Locked Γ)
  | .inl (.inl a) => some (.inl (.inl a))
  | .inl (.inr (.inl (a, p, v, s))) => s.map fun s => .inr (.base s (.inl (a, p, v)))
  | .inl (.inr (.inr (.inl (a, k, v, s)))) => s.map fun s => .inr (.base s (.inr (a, k, v)))
  | .inl (.inr (.inr (.inr c))) => some (.inl (.inr c))
  | .inr c => some (.inr c)
theorem lazy_scatter (p : Prog (Inner Γ ⊕ Locked Γ) (Two Inner.Ans Locked.Ans) α) :
    lazy All.law (aside Locked.law (p.via scatter)) (fun _ => none) = lazy (laws Inner.law Locked.law) p fun _ => none := by
  rw [ExpandA.Swap.lazy_aside]
  refine lazy_route _ _ _ gather ?_ p
  rintro ((a | c) | (⟨s, x | x⟩ | ⟨h, x⟩ | h))
  exacts [⟨.inl (.inl a), id, rfl, PMF.map_id _, rfl⟩, ⟨.inl (.inr (.inr (.inr c))), id, rfl, PMF.map_id _, rfl⟩,
    ⟨.inl (.inr (cellAt (.inl x) (some s))), id, rfl, PMF.map_id _, rfl⟩, ⟨.inl (.inr (cellAt (.inr x) (some s))), id, rfl, PMF.map_id _, rfl⟩,
    ⟨.inr (.own h x), id, rfl, PMF.map_id _, rfl⟩, ⟨.inr (.name h), id, rfl, PMF.map_id _, rfl⟩]
/-- The oracles of a world. The cells with no salt are the private cells of the box. -/
def part : (z : All Γ) → Joint Γ z.Ans
  | .inr (.inl (a, p, v, none)) => joint (.inr (.own (a, .inl p) (.inl (a, p, v))))
  | .inr (.inr (.inl (a, k, v, none))) => joint (.inr (.own (a, .inr k) (.inr (a, k, v))))
  | z => joint (.inl z)
def unpart : All Γ ⊕ Locked Γ → Option (All Γ) | .inl z => some z | .inr (.own _ x) => some (.inr (cellAt x none)) | _ => none
theorem lazy_part (p : Prog (All Γ) All.Ans α) :
    lazy All.law (aside Locked.law (p.via part)) (fun _ => none) = lazy All.law p fun _ => none := by
  rw [ExpandA.Swap.lazy_aside]
  refine lazy_route _ _ _ unpart ?_ p
  have far (z : All Γ) (h : part z = joint (.inl z)) : ∃ y, ∃ m : Two All.Ans Locked.Ans y → z.Ans,
      part z = m <$> call y ∧ (laws All.law Locked.law y).map m = z.law ∧ unpart y = some z := ⟨.inl z, id, h, PMF.map_id _, rfl⟩
  rintro (a | ⟨a, p, v, _ | s⟩ | ⟨a, k, v, _ | s⟩ | c)
  exacts [far _ rfl, ⟨.inr (.own (a, .inl p) (.inl (a, p, v))), id, rfl, PMF.map_id _, rfl⟩, far _ rfl,
    ⟨.inr (.own (a, .inr k) (.inr (a, k, v))), id, rfl, PMF.map_id _, rfl⟩, far _ rfl, far _ rfl]

/-! ## Hosts -/
abbrev Kept (Γ : Setting) := Tab (Locked.Ans (Γ := Γ))
variable (G : (z : All Γ) → z.Ans)
def mix (y : All Γ ⊕ Locked Γ) (T : Kept Γ) : PMF (Two All.Ans Locked.Ans y × Kept Γ) := fixed G (keeps Locked.law y T)
theorem mix_left (z : All Γ) (T) : lawWith (mix G) (joint (.inl z)) T = .pure (G z, T) := lawWith_call ..
theorem mix_right (c : Locked Γ) (T) : lawWith (mix G) (joint (.inr c)) T = ro Locked.law c T := by
  refine (lawWith_call ..).trans ?_
  rcases h : T c with _ | v
  · rw [ro_none _ h]; simp only [mix, keeps, h, fixed_map, fixed_sample]
  · rw [ro_some _ h]; simp only [mix, keeps, h, fixed_pure]
theorem mean_aside (p : Joint Γ α) (φ : α → ℝ≥0∞) :
    mean (fixed G (aside Locked.law p)) φ = mean (lawWith (mix G) p fun _ => none) fun r => φ r.1 := by
  rw [aside, fixed_map, mean_map, Common.fixed_serve]; rfl
/-- The host of a world's code. -/
def deep (c : Call (Cell Γ) (Tag Γ) (Apart Γ)) (T : Kept Γ) : PMF (c.Reply Dig Apart.Ans × Kept Γ) := lawWith (mix G) ((sink c).via part) T
def worldHost (C : Finset (Party Γ.ρ)) (cap : ℕ) (run : Uses' Γ σ) :=
  Common.under (deep G) (serving C cap (fun z (s : Bench Γ × σ) => (·, s) <$> s.1.read z) run)
theorem mean_part (C : Finset (Party Γ.ρ)) (cap : ℕ) (run : Uses' Γ σ) (s : σ) (D : Plays Γ) (φ : Prop → ℝ≥0∞) :
    mean (fixed G (aside Locked.law ((sunk ((world₄ C cap run s fun a _ => a).run D)).via part))) φ =
      mean (lawWith (worldHost G C cap run) D (({}, {}, s), fun _ => none)) fun r => φ r.1 := by
  rw [mean_aside, sunk, via_via, lawWith_via, run_world, mean_lawWith_map, mean_lawWith_serve]; rfl
/-- The value of a private point of the layer. -/
def within : (y : Inner Γ) → y.Ans | .inl a => G (.inl a) | .inr c => G (.inr (.inr (.inr c)))
theorem deep_inner (y : Inner Γ) (T) : lawWith (deep G) (inner y) T = .pure (within G y, T) := by
  cases y <;> exact (lawWith_call ..).trans ((congrArg (lawWith _ · T) (via_call ..)).trans (mix_left ..))
theorem deep_salted (x : Filled Γ) (s T) : lawWith (deep G) (stored (cellAt x (some s))) T = .pure (G (.inr (cellAt x (some s))), T) := by
  cases x <;> exact (lawWith_call ..).trans ((congrArg (lawWith _ · T) (via_call ..)).trans (mix_left ..))
theorem deep_bare (x : Filled Γ) (T) : lawWith (deep G) (stored (cellAt x none)) T = ro Locked.law (.own (place x) x) T := by
  cases x <;> exact (lawWith_call ..).trans ((congrArg (lawWith _ · T) (via_call ..)).trans (mix_right ..))
abbrev Lock (Γ : Setting) (τ : Type) := (x : Key Γ) → τ → Prog (Locked Γ) Locked.Ans (x.Ans × τ)
/-- The host of the layer's code, over the box `b`. -/
def boxed (b : Lock Γ τ) := Common.under (fun y T => lawWith (mix G) (scatter y) T) (Hop.under Inner.Ans b)
def locked : (c : Locked Γ) → Kept Γ → PMF (c.Ans × Kept Γ)
  | .base s x, T => .pure (G (.inr (cellAt x (some s))), T)
  | c, T => ro Locked.law c T
theorem boxed_key (b : Lock Γ τ) (x : Key Γ) (t T) :
    lawWith (boxed G b) (key x) (t, T) = (lawWith (locked G) (b x t) T).map fun r => (r.1.1, r.1.2, r.2) := by
  refine (lawWith_call ..).trans (congrArg (PMF.map _) ?_)
  show lawWith _ ((b x t).via _) T = _
  rw [lawWith_via]
  refine congrArg (lawWith · _ T) (funext fun c => funext fun T => (lawWith_call ..).trans ?_)
  cases c
  exacts [mix_left .., mix_right .., mix_right ..]
theorem boxed_near (hG : ∀ z, G z ∈ z.law.support) (b : Lock Γ τ) (y : Inner Γ) (s) : lawWith (boxed G b) (near y) s = .pure (within G y, s) := by
  have : boxed G b (.inr y) s = .pure (within G y, s) := by
    have : lawWith (mix G) (scatter (.inl y)) s.2 = .pure (within G y, s.2) := by cases y <;> exact mix_left ..
    exact (congrArg (fun l => PMF.map _ (PMF.bind l _)) this).trans ((congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..))
  have mem : within G y ∈ y.law.support := by
    rcases y with a | c
    exacts [hG (.inl a), hG (.inr (.inr (.inr c)))]
  rw [near, lawWith_map, lawWith_call, this, PMF.pure_map, clip, if_pos mem]
def keyedRun (C : Finset (Party Γ.ρ)) (cap : ℕ) (t : τ) (b : Lock Γ τ) (D : Plays Γ) : Joint Γ Prop :=
  ((·.1.1) <$> (D.serve (keyedHost C cap) ({}, fun _ => none)).serve (Hop.under Inner.Ans b) t).via scatter
theorem chance_box (C : Finset (Party Γ.ρ)) (cap : ℕ) (t : τ) (b : Lock Γ τ) (D : Plays Γ) :
    (Hop.box Locked.law t b fun _ => True).chance ((saltLayer C cap).run fun _ => D) =
      (mean (lazy All.law (aside Locked.law (keyedRun C cap t b D)) fun _ => none) ind).toReal := by
  rw [Hop.box, Hop.comp_on, Hop.chance_on, keyedRun, lazy_scatter, serve_serve_pair, Functor.map_map, lazy_map, mean_map, ← mean_ind_eq]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg (fun l => mean l fun a => ind (a = true)) (lazy_map (ν := laws Inner.law Locked.law)
    (fun r : Prop × _ => decide r.1 && @decide True (propDecidable _)) (D.serve (Law.nest (keyedHost C cap) (Hop.under Inner.Ans b)) (({}, fun _ => none), t)) _)) ?_)
  rw [mean_map]
  exact mean_congr _ fun r _ => ind_congr (by simp)
theorem mean_keyed (C : Finset (Party Γ.ρ)) (cap : ℕ) (t : τ) (b : Lock Γ τ) (D : Plays Γ) (φ : Prop → ℝ≥0∞) :
    mean (fixed G (aside Locked.law (keyedRun C cap t b D))) φ =
      mean (lawWith (Common.under (boxed G b) (keyedHost C cap)) D (({}, fun _ => none), t, fun _ => none)) fun r => φ r.1 := by
  rw [mean_aside, keyedRun, lawWith_via, mean_lawWith_map, mean_lawWith_serve, ← boxed, mean_lawWith_serve]

/-! ## The two boxes -/
section Boxes
open Hop.Keyed
variable {N H X : Type} {may : H → X → Prop} [Fintype N] [Nonempty N]
def earlyLock : (x : Hop.Keyed.Call N may) → Unit → Prog (Hop.Keyed.Cell N H X) (Cell.Ans fun _ => Dig) (x.Reply (fun _ => Dig) may × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
def lateLock : (x : Hop.Keyed.Call N may) → List (H × N) →
    Prog (Hop.Keyed.Cell N H X) (Cell.Ans fun _ => Dig) (x.Reply (fun _ => Dig) may × List (H × N))
  | .ask n x, s => match s.find? fun p => p.2 = n ∧ may p.1 x with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => match s.find? (·.1 = h) with
    | some p => .ret (p.2, s)
    | none => .draw (Common.unif N) fun n => .ret (n, s ++ [(h, n)])
theorem early_eq : early (N := N) may (fun _ => Common.unif Dig) = Hop.box (Cell.law fun _ => Common.unif Dig) () earlyLock fun _ => True :=
  congrArg (Hop.box _ () · _) (funext fun x => funext fun _ => by cases x <;> rfl)
theorem late_eq : late (N := N) may (fun _ => Common.unif Dig) = Hop.box (Cell.law fun _ => Common.unif Dig) [] lateLock fun _ => True :=
  congrArg (Hop.box _ [] · _) (funext fun x => funext fun _ => by cases x <;> rfl)
theorem lateLock_shut {n : N} {x l} (h : ∀ h, may h x → (h, n) ∉ l) : lateLock (.ask (may := may) n x) l = .ask (.base n x) fun y => .ret (y, l) := by
  rw [lateLock, List.find?_eq_none.2 fun p hp c => h p.1 (of_decide_eq_true c).2 ((of_decide_eq_true c).1 ▸ hp)]
theorem lateLock_open {n : N} {x l h} (ok : may h x) (mem : (h, n) ∈ l) :
    ∃ h, may h x ∧ lateLock (.ask (may := may) n x) l = .ask (.own h x) fun y => .ret (y, l) := by
  rcases e : l.find? (fun p => p.2 = n ∧ may p.1 x) with _ | p
  · exact absurd (decide_eq_true ⟨rfl, ok⟩) (List.find?_eq_none.1 e _ mem)
  · have := List.find?_some e
    exact ⟨p.1, (of_decide_eq_true this).2, by rw [lateLock, e]⟩
theorem lateLock_show {h l} (e : ∀ n, (h, n) ∉ l) :
    lateLock (.show (may := may) h) l = .draw (Common.unif N) fun n => .ret (n, l ++ [(h, n)]) := by
  rw [lateLock, List.find?_eq_none.2 fun p hp c => e p.2 (of_decide_eq_true c ▸ hp)]
end Boxes
theorem early_ask (s x T) : lawWith (boxed G earlyLock) (key (.ask s x)) ((), T) = .pure (G (.inr (cellAt x (some s))), (), T) :=
  (boxed_key ..).trans ((congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..))
theorem early_new (x) {T : Kept Γ} (h : T (.name (place x)) = none) : lawWith (boxed G earlyLock) (hide x) ((), T) =
    (Common.unif B24).map fun s => (narrow (G (.inr (cellAt x (some s)))), (), update T (.name (place x)) (some s)) := by
  refine (lawWith_map ..).trans ((congrArg (PMF.map _) ((boxed_key ..).trans (congrArg (fun l => PMF.map _ (PMF.bind l _)) (ro_none _ h)))).trans ?_)
  rw [PMF.bind_map, PMF.map_comp, PMF.map_bind]
  exact congrArg _ (funext fun s => (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..))
theorem early_show {h s} {T : Kept Γ} (e : T (.name h) = some s) : lawWith (boxed G earlyLock) (key (.show h)) ((), T) = .pure (s, (), T) :=
  (boxed_key ..).trans ((congrArg (fun l => PMF.map _ (PMF.bind l _)) (ro_some _ e)).trans
    ((congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..)))
theorem late_shut {s x l} (T) (h : (place x, s) ∉ l) :
    lawWith (boxed G lateLock) (key (.ask s x)) (l, T) = .pure (G (.inr (cellAt x (some s))), l, T) := by
  rw [boxed_key, lateLock_shut fun h' (e : place x = h') => e ▸ h]
  exact (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..)
theorem late_open {s x l} (T) (h : (place x, s) ∈ l) : lawWith (boxed G lateLock) (key (.ask s x)) (l, T) =
    (ro Locked.law (.own (place x) x) T).map fun r => (r.1, l, r.2) := by
  obtain ⟨h', rfl, e⟩ := lateLock_open (may := lies) rfl h
  rw [boxed_key, e]
  exact PMF.map_comp (fun r : Dig × Kept Γ => ((r.1, l), r.2)) ..
theorem late_new (x l) {T : Kept Γ} (h : T (.own (place x) x) = none) : lawWith (boxed G lateLock) (hide x) (l, T) =
    (Common.unif Dig).map fun d => (narrow d, l, update T (.own (place x) x) (some d)) := by
  refine (lawWith_map ..).trans ((congrArg (PMF.map _) ((boxed_key ..).trans (congrArg (fun l => PMF.map _ (PMF.bind l _)) (ro_none _ h)))).trans ?_)
  rw [PMF.bind_map, PMF.map_comp, PMF.map_bind]
  exact congrArg _ (funext fun s => PMF.pure_map ..)
theorem late_show {h l} (T) (e : ∀ s, (h, s) ∉ l) :
    lawWith (boxed G lateLock) (key (.show h)) (l, T) = (Common.unif B24).map fun s => (s, l ++ [(h, s)], T) := by
  rw [boxed_key, lateLock_show e]
  exact PMF.map_comp (fun s : B24 => ((s, l ++ [(h, s)]), T)) ..

/-! ## Loops -/
/-- Two loops, pass by pass. A ghost value moves with the passes of the first loop. -/
theorem tied_each {Q Q' X : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)}
    {Inv : X → σ → τ → Prop} {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' β}
    {Rel : Fin n → α → β → Prop} {Pre : Fin n → X → Prop} {u : Fin n → α → X → X}
    (keep : ∀ i j a g, i ≠ j → Pre j g → Pre j (u i a g))
    (pass : ∀ j g s t, Pre j g → Inv g s t →
      Tied (fun r r' => Rel j r.1 r'.1 ∧ Inv (u j r.1 g) r.2 r'.2) (lawWith h (f j) s) (lawWith h' (f' j) t))
    {g s t} (pre : ∀ j, Pre j g) (hs : Inv g s t) :
    Tied (fun r r' => (∀ j, Rel j (r.1 j) (r'.1 j)) ∧ Inv (fold n (fun j => u j (r.1 j)) g) r.2 r'.2)
      (lawWith h (each n f) s) (lawWith h' (each n f') t) := by
  induction n generalizing g s t with
  | zero => exact Tied.ret ⟨fun j => j.elim0, hs⟩
  | succ n ih =>
    rw [each_succ, each_succ]
    refine (pass 0 g s t (pre 0) hs).seq fun a b c => ?_
    refine (ih (Rel := fun j => Rel j.succ) (Pre := fun j => Pre j.succ) (u := fun j => u j.succ)
      (fun i j b g ne => keep _ _ b g fun e => ne (Fin.succ_injective _ e)) (fun j => pass j.succ)
      (fun j => keep 0 _ _ _ (Fin.succ_ne_zero j).symm (pre _)) c.2).seq fun v v' d => Tied.ret ⟨fun j => ?_, d.2⟩
    refine Fin.cases c.1 (fun j => d.1 j) j

end Glaze.Game.Quantum.Argument.Cells
