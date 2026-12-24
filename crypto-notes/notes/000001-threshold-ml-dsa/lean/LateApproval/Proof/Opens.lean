import LateApproval.Proof.Plan
import MoulinTables.Proof.Detach
import MoulinTables.Proof.Counts

/-! # Opening a position: its fit, its calls and its law on fresh values -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical MoulinTables
open MoulinCores (Chal bits Costs costs_iff costs_read)
open scoped ENNReal
variable {p : Profile}

/-- A simulator whose steps open positions. -/
abbrev sparingOf (S : Signer) {Sim : Type} (start : Sim) (step : Public → (x : S.Call) → Sim → Opens (S.Reply x × Sim)) : Sparing S :=
  { Sim := Sim, Side := Side, start := start, step := step, fix := fun s o => pure (writes s o) }
theorem caps_eq (Q m : ℕ) : caps m = Counts.caps ⟨Q, 32 * m + 1⟩ := by
  simp only [caps, Counts.caps]; congr 1; ring

namespace Opens
/-! ## Fit -/
/-- The draw of the candidates at one position meets the caps. -/
theorem allow (ok : ∀ A w, Injective (p.rank A w)) {A : Mat} (hA : Spread A) (w : Moulin.Digits) (v : Option (Fin 16 → Out)) {n Q : ℕ} (hn : n < Q) :
    Caps.Allow ⟨Q, 16, bits 500⟩ n ((fun y : Plus => (List.ofFn (p.candidate A w y), y, v)) <$> unif Plus) := by
  refine ⟨hn, fun z hz => ?_, fun w₁ => ?_⟩
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact ⟨List.nodup_ofFn.2 ((hA _).2.comp (ok _ _)), (List.length_ofFn ..).le⟩
  · rw [← mean_ind_true, mean_map, Common.mean_map']
    refine le_trans (mean_mono _ fun y _ => ind_mono fun h => ?_) ((mean_ind _ _).le.trans ((hA w).1 w₁))
    obtain ⟨j, e⟩ := (List.mem_ofFn ..).1 h
    exact ⟨_, e⟩
theorem only_picked (C : Caps) (o : Fin 16 → Out) : Only C.Fit (picked o) :=
  Fresh.only_map (Fresh.only_each fun _ => Fresh.only_map (And.intro trivial fun _ => trivial))
theorem only_opens (ok : ∀ A w, Injective (p.rank A w)) {A : Mat} (hA : Spread A) (l : Listing p) (x : Position) (v) (Q : ℕ) :
    Only (Caps.Fit ⟨Q, 16, bits 500⟩) (opens A l x v) := by
  refine ⟨fun n hn => allow ok hA _ v hn, fun r => ?_⟩
  rcases r with _ | ⟨o, y, w⟩
  · trivial
  · exact Fresh.only_map (only_picked _ _)

/-! ## Calls -/
theorem calls_picked (o : Fin 16 → Out) : (picked o).Calls (fun _ => true) 16 :=
  (Prog.Calls.each (a := 1) fun _ => (Prog.Calls.call_one _).map).map
theorem calls_opens (A : Mat) (l : Listing p) (x : Position) (v) : (opens A l x v).Calls (fun _ => true) 17 := by
  refine Prog.Calls.bind_le (a := 1) (b := 16) (Prog.Calls.call_one _) (fun r => ?_) le_rfl
  rcases r with _ | ⟨o, y, w⟩
  · trivial
  · exact (calls_picked _).map
/-- The calls of the hash that the forger makes for one call of the simulator. -/
def toll : KeyOnly.Ask Side → ℕ | .ball _ => 1 | .attempt .. => 18
theorem costs_picked (o : Fin 16 → Out) : Costs toll (picked o) 16 :=
  Costs.map (Counted.costs_each (n := 16) (a := 1) fun _ => Costs.map (Costs.call le_rfl))
theorem costs_opens (A : Mat) (l : Listing p) (x : Position) (v) : Costs toll (opens A l x v) 34 := by
  refine Costs.bind (a := 18) (b := 16) (Costs.call le_rfl) (fun r => ?_) le_rfl
  rcases r with _ | ⟨o, y, w⟩
  · trivial
  · exact (costs_picked _).map
variable {S : Signer} {Sim : Type} {start : Sim} {step : Public → (x : S.Call) → Sim → Opens (S.Reply x × Sim)}
theorem costs_sparse (C : Caps) (hm : C.m = 16) (pk : PK) (y : KeyOnly.Ask Side) (s) :
    Costs (fun _ => 1) (sparse C (sparingOf S start step) pk y s) (toll y) := by
  cases y with
  | ball ct => exact (Costs.call le_rfl).map
  | attempt msg q =>
    refine Costs.ite (Costs.bind (a := 2) (b := 16) (Costs.of_calls (Prog.Calls.digest (calls_read s.2.2) pk msg)) (fun mu => ?_) le_rfl) trivial
    intro z _
    refine Costs.bind (p := (z.1.take C.m).mapM fun w => (w, ·) <$> (call (mu ++ w1Encode w) : P Out)) (b := 0)
      (Counted.costs_mapM (c := fun _ => 1) (a := 1) (fun _ => Costs.map (Costs.call (c := fun _ => 1) le_rfl)) _) (fun _ => trivial) ?_
    rw [hm, mul_one]; exact List.length_take_le ..
/-- The calls of the hash that the forger makes for one call of the adversary. -/
theorem costs_host (C : Caps) (hm : C.m = 16) (k : Public) {c : S.Call → ℕ} (h : ∀ x s, Costs toll (step k x s) (c x)) (x s) :
    Costs (fun _ => 1) (sparseHost C (sparingOf S start step) k x s) (Sum.elim (fun _ => 1) c x) := by
  rcases x with x | x
  · exact (costs_read _ _).map
  · exact (Costs.serve (costs_sparse C hm k.pk) (h x s.1) _).map

/-! ## The law on fresh values -/
theorem lookup_ofFn {α β : Type} [BEq α] [LawfulBEq α] {n : ℕ} {v : Fin n → α} (hv : Injective v) (w : Fin n → β) (i : Fin n) :
    (List.ofFn fun j => (v j, w j)).lookup (v i) = some (w i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.lookup_cons]
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [show (v i.succ == v 0) = false from beq_eq_false_iff_ne.2 fun e => Fin.succ_ne_zero i (hv e)]
      exact ih (v := fun j => v j.succ) (hv.comp (Fin.succ_injective n)) (fun j => w j.succ) i
theorem writes_some (y : Plus) (v : Fin 16 → High) (o w : Fin 16 → Out) :
    writes (y, some w) (List.ofFn fun j => (v j, o j)) = List.ofFn fun j => (v j, w j) :=
  List.ext_getElem (by simp [writes]) fun i _ _ => by simp [writes]
theorem patch_nil (o : Opened) : patch o [] = o := by simp [patch]
/-- Distinct candidates take the values that are written. -/
theorem patch_ofFn {v : Fin 16 → High} (hv : Injective v) (o w : Fin 16 → Out) :
    patch (List.ofFn fun j => (v j, o j)) (List.ofFn fun j => (v j, w j)) = List.ofFn fun j => (v j, w j) := by
  simp only [patch, List.map_ofFn, comp_def, lookup_ofFn hv, Option.getD_some]
variable (C : Caps) (ball : Seed → Out)
/-- The answers to such a simulator, on fresh values. -/
def fresh : (y : KeyOnly.Ask Side) → ℕ × Writes × Armed → PMF (y.Ans × ℕ × Writes × Armed)
  | .ball ct, s => .pure (ball ct, s)
  | .attempt msg q, s => if C.Allow s.1 q then q.bind fun z => (unif (Fin z.1.length → Out)).map fun y =>
      let o := List.ofFn fun i => (z.1[i], y i); let f := writes z.2 o
      (some (patch o f, z.2), s.1 + 1, s.2.1 ++ [(msg, patch o f)], s.2.2 ++ f.map fun e => (msg, e.1))
    else .pure (none, s)
theorem spared_eq (k : Public) (x : S.Call) (s : Sim × ℕ × Armed) : spared C (sparingOf S start step) ball k x s =
    (lawWith (fresh C ball) (step k x s.1) (s.2.1, [], s.2.2)).map fun r => ((r.1.1, r.2.2.1), r.1.2, r.2.1, r.2.2.2) := by
  have e : KeyOnly.spare C (sparingOf S start step) ball = fresh C ball := by
    funext y s
    cases y with
    | ball => rfl
    | attempt => simp only [KeyOnly.spare, fresh, fixed_pure, Fresh.seq_eq, Fresh.pure_eq, PMF.pure_bind]; rfl
  rw [spared, e]
theorem law_picked (o : Fin 16 → Out) (s) : lawWith (fresh C ball) (picked o) s = .pure (pickOf ball o, s) := by
  have gen {β : Type} (f : Out → β) {n : ℕ} (z : Fin n → Seed) : lawWith (fresh C ball)
      (each n fun j => f <$> call (R := KeyOnly.Ask.Ans) (KeyOnly.Ask.ball (S := Side) (z j))) s = .pure (fun j => f (ball (z j)), s) := by
    induction n with
    | zero => exact congrArg (fun v => PMF.pure (v, s)) (funext fun j => j.elim0)
    | succ n ih =>
      simp only [each, lawWith_seq, lawWith_map, lawWith_call, fresh, pure, PMF.pure_map, PMF.pure_bind, ih]
      exact congrArg (fun v => PMF.pure (v, s)) (funext fun j => by cases j using Fin.cases <;> rfl)
  rw [picked, lawWith_map, gen, PMF.pure_map, pickOf]
/-- An opening shows a fresh shift with fresh values, or with the values to write, and notes the points that it wrote. -/
theorem law_opens (ok : ∀ A w, Injective (p.rank A w)) {A : Mat} (hA : Spread A) (l : Listing p) (x : Position) (v) {n Q : ℕ} (hn : n < Q) (W ar) :
    lawWith (fresh ⟨Q, 16, bits 500⟩ ball) (opens A l x v) (n, W, ar) =
      (unif Plus).bind fun y => (v.elim (unif (Fin 16 → Out)) .pure).map fun o => (some (y, pickOf ball o), n + 1, W ++ [opened A l x y o],
        ar ++ if v.isSome then List.ofFn fun j => (l.msg, p.candidate A x.commit y j) else []) := by
  rw [opens, lawWith_call_seq, fresh, if_pos (allow ok hA x.commit v hn)]
  simp only [PMF.monad_map_eq_map, PMF.bind_bind, PMF.bind_map, comp_def]
  refine congrArg _ (funext fun y => ?_)
  refine (Detach.unif_cast (p.candidate A x.commit y) fun o => lawWith (fresh ⟨Q, 16, bits 500⟩ ball)
    ((fun c => some (y, c)) <$> picked fun j => ((patch o (writes (y, v) o))[j.val]?.map Prod.snd).getD 0)
    (n + 1, W ++ [(l.msg, patch o (writes (y, v) o))], ar ++ (writes (y, v) o).map fun e => (l.msg, e.1))).trans ?_
  have inj : Injective (p.candidate A x.commit y) := (hA _).2.comp (ok _ _)
  simp only [lawWith_map, law_picked, PMF.pure_map]
  cases v with
  | none =>
    simp only [writes, Option.elim_none, patch_nil, List.getElem?_ofFn, Fin.is_lt, dite_true, Option.map_some, Option.getD_some, Fin.eta,
      List.map_nil, Option.isSome_none, Bool.false_eq_true, if_false, opened, PMF.map, comp_def]
  | some w =>
    simp only [writes_some, patch_ofFn inj, List.getElem?_ofFn, Fin.is_lt, dite_true, Option.map_some, Option.getD_some, Fin.eta,
      Option.elim_some, PMF.pure_map, PMF.bind_const, List.map_ofFn, comp_def, Option.isSome_some, if_true, opened]
end Opens

/-! ## A host that can lose, beside one that goes on -/
/-- While the first host is kept, its answers are those of the second on related states. -/
theorem odds_le_of_steps {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → Option σ → PMF (R x × Option σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (Rel : σ → τ → Prop) (lost : ∀ x, ∀ r ∈ (h x none).support, r.2 = none)
    (step : ∀ x s t, Rel s t → ∀ (φ : R x × Option σ → ℝ≥0∞) (ψ : R x × τ → ℝ≥0∞), (∀ r, φ (r, none) = 0) →
      (∀ r s' t', Rel s' t' → φ (r, some s') ≤ ψ (r, t')) → mean (h x (some s)) φ ≤ mean (h' x t) ψ)
    {E : α × Option σ → Prop} {E' : α × τ → Prop} (none : ∀ a, ¬ E (a, none)) (some : ∀ a s t, Rel s t → E (a, some s) → E' (a, t))
    (D : Prog Q R α) {s t} (i : Rel s t) : Run.odds ⟨_, h, .some s, E⟩ D ≤ Run.odds ⟨_, h', t, E'⟩ D := by
  have stop (D : Prog Q R α) : mean (lawWith h D .none) (fun r => ind (E r)) = 0 :=
    (mean_ind_eq_zero ..).2 fun r hr e => none r.1 (lawWith_inv (Inv := (· = .none)) (fun x s hs => hs ▸ lost x) D rfl r hr ▸ e)
  simp only [Run.odds, ← mean_ind]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
  induction D generalizing s t with
  | ret a => simp only [lawWith, mean_pure]; exact ind_mono (some a s t i)
  | draw q k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b i
  | ask x k ih => simp only [lawWith, mean_bind]; exact step x s t i _ _ (fun r => stop _) fun r s' t' j => ih r j

end LateApproval
