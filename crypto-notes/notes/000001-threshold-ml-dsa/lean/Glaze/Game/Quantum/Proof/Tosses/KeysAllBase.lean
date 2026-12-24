import Glaze.Game.Quantum.Proof.Tosses.Plan
import Common.Hops.Proof.HiddenApart
/-! # Hidden names, one for each rest, on any set of rests

The names lie in cells of the host of Hide, so no function of names is drawn whole. -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
namespace Names
open Common Common.Hop Common.Hop.Key Common.Hop.Keyed Classical Function
open scoped ENNReal

section
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} (μ : (z : Z) → PMF (V z))
  (h : (x : Q) → σ → Prog Z V (R x × σ)) (fin : α → σ → ℝ≥0∞)
/-- The mean of fin when q answers the next call. -/
def onward {γ : Type} (k : γ → Prog Q R α) (q : Prog Z V (γ × σ)) (T : Tab V) : ℝ≥0∞ :=
  Common.avg (lazy μ (q.bind fun r => (k r.1).serve h r.2) T) fun r => fin r.1 r.2
variable {μ h fin} {γ : Type} {k : γ → Prog Q R α} {T : Tab V}
theorem onward_some {c : Z} {f : V c → Prog Z V (γ × σ)} {v} (e : T c = some v) : onward μ h fin k (.ask c f) T = onward μ h fin k (f v) T :=
  congrArg (Common.avg · _) (lazy_ask_some _ e)
theorem onward_none {c : Z} {f : V c → Prog Z V (γ × σ)} (e : T c = none) :
    onward μ h fin k (.ask c f) T = Common.avg (μ c) fun v => onward μ h fin k (f v) (update T c (some v)) :=
  (congrArg (Common.avg · _) (lazy_ask_none _ e)).trans (Key.avg_bind' _ _ _)
theorem lv_on {x : Q} (k : R x → Prog Q R α) (s : σ) {q} (e : h x s = q) : lv μ h fin (.ask x k) s T = onward μ h fin k q T := e ▸ rfl
theorem onward_ret (a : γ) (s : σ) : onward μ h fin k (.ret (a, s)) T = lv μ h fin (k a) s T := rfl
theorem lv_fill {c : Z} (e : T c = none) (p : Prog Q R α) (s : σ) : lv μ h fin p s T = Common.avg (μ c) fun v => lv μ h fin p s (update T c (some v)) := by
  unfold lv; rw [← Common.fill _ e, Key.avg_bind']
theorem ask_le {c : Z} {f : V c → Prog Z V Bool} {b : ℝ≥0∞} (old : ∀ v, T c = some v → lazy μ (f v) T true ≤ b)
    (new : ∀ v, lazy μ (f v) (update T c (some v)) true ≤ b) : lazy μ (.ask c f) T true ≤ b := by
  cases e : T c with
  | some v => rw [lazy_ask_some _ e]; exact old v e
  | none => rw [lazy_ask_none _ e]; exact (Key.avg_mono (μ c) new).trans_eq (Key.avg_const _ _)
end

variable {N X α σ : Type} {Y : X → Type}
def pick (m n : N) (x : X) : Option X := if m = n then some x else none
/-- The answer at the name n and the rest x. The name of x counts if it is shown, or in world true. -/
def look (b : Bool) (s : Set X) (n : N) (x : X) (t : σ) : Key.Code N X Y (Y x × σ) :=
  if b ∨ x ∈ s then .ask (.name x) fun m => rd n x t (pick m n x) else rd n x t none
def sendAll : (c : Keyed.Call N (Eq (α := X))) → Set X → Key.Code N X Y (c.Reply Y Eq × Set X)
  | .ask n x, s => look false s n x s
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, insert h s)
def worldAll (b : Bool) : (c : Hide.Call (Keyed.Call N (Eq (α := X))) (N × X)) → Set X → Key.Code N X Y (Up Eq N Y c × Set X)
  | .send c, s => sendAll c s
  | .ask p, s | .look p, s => look b s p.1 p.2 s
def callAll (b : Bool) : (c : Keyed.Call N (Eq (α := X))) → Set X → Key.Code N X Y (c.Reply Y Eq × Set X)
  | .ask n x, s => look b s n x s
  | c, s => sendAll c s
def hitAll (s : Set X) (p : N × X) : Key.Code N X Y Bool := if p.2 ∈ s then .ret false else .ask (.name p.2) fun m => .ret (decide (m = p.1))
/-- The table after a read of the cell that o names. -/
def put (T : Tab (Cell.Ans (N := N) (H := X) Y)) (n : N) (x : X) (y : Y x) : Option X → Tab (Cell.Ans (N := N) (H := X) Y)
  | some h => update T (.own h x) (some y)
  | none => update T (.base n x) (some y)
theorem put_name (T : Tab (Cell.Ans (N := N) (H := X) Y)) (n x y o h) : put T n x y o (.name h) = T (.name h) := by
  cases o <;> simp [put]
variable [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x))
def hostAll : Hide.Host (Keyed.Call.Reply (N := N) Y (Eq (α := X))) (At N Y) (Cell.Ans (N := N) (H := X) Y) where
  σ := Set X
  ν := Cell.law ν
  start := .ret ∅
  send := sendAll
  read b s p := Prod.fst <$> look b s p.1 p.2 ()
  hit := hitAll
theorem hostAll_ok : (hostAll (N := N) ν).Ok := by
  refine ⟨fun b s p => ?_, fun s p => ?_, fun g (s : Set X) p e => ?_⟩
  · show NoDraw (Prod.fst <$> look b s p.1 p.2 ())
    unfold look; split_ifs
    · intro m; beta_reduce; cases pick m p.1 p.2 <;> exact fun _ => trivial
    · exact fun _ => trivial
  · show NoDraw (hitAll s p)
    unfold hitAll; split_ifs; exacts [trivial, fun _ => trivial]
  · show fixed g (Prod.fst <$> look true s p.1 p.2 ()) = fixed g (Prod.fst <$> look false s p.1 p.2 ())
    change Set X at s
    by_cases u : p.2 ∈ s
    · simp only [look, u, or_true]
    · have ne : g (.name p.2) ≠ p.1 := fun c => by
        have := congrArg (· true) e
        simp [hostAll, hitAll, fixed, u, c] at this
      simp only [look, u, or_false, if_true, Bool.false_eq_true, if_false]
      show fixed g (Prod.fst <$> rd p.1 p.2 () (pick (g (.name p.2)) p.1 p.2)) = _
      rw [pick, if_neg ne]
theorem answerAll (b : Bool) : (hostAll (N := N) ν).answer b = worldAll b := by
  have (s : Set X) (p : N × X) : (·, s) <$> Prod.fst <$> (look b s p.1 p.2 () : Key.Code N X Y _) = look b s p.1 p.2 s := by
    unfold look; split_ifs
    · refine congrArg (Prog.ask _) (funext fun m => ?_); beta_reduce; cases pick m p.1 p.2 <;> rfl
    · rfl
  funext c s
  rcases c with c | p | p
  exacts [rfl, this s p, this s p]
theorem chanceAll (b : Bool) (B : Caller (Keyed.Call.Reply (N := N) Y (Eq (α := X)))) :
    Hide.chance (hostAll ν) b ((B ()).via (pass Eq)) (fun a _ => .ret a) =
      (lv (Cell.law ν) (callAll b) (fun a _ => indB a) (B ()) ∅ fun _ => none).toReal := by
  unfold Hide.chance
  rw [answerAll]
  refine congrArg ENNReal.toReal ((lazy_end (h := worldAll b) _ fun a _ => a).trans ?_)
  rw [lv, serve_pass Eq (h' := callAll b) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl]; rfl
section
variable {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Key.Code N X Y (R x × σ)} {fin : α → σ → ℝ≥0∞}
theorem onward_rd {n : N} {x : X} (k : Y x → Prog Q R α) (t : σ) (o : Option X) (T) : onward (Cell.law ν) h fin k (rd n x t o) T =
    (Key.held T n x o).elim (Common.avg (ν x) fun y => lv (Cell.law ν) h fin (k y) t (put T n x y o)) fun y => lv (Cell.law ν) h fin (k y) t T := by
  cases o with
  | none => cases e : T (.base n x) <;> rw [Key.held, e]; exacts [onward_none e, onward_some e]
  | some g => cases e : T (.own g x) <;> rw [Key.held, e]; exacts [onward_none e, onward_some e]
end

/-! ## The set is hidden -/
theorem hidden_le (P : Prog _ (Up Eq N Y) (Option (N × X))) : ∀ (s : Set X) T, (∀ x ∉ s, T (.name x) = none) →
    lazy (Cell.law ν) ((P.serve (worldAll false) s).bind fun r => r.1.elim (pure false) (hitAll r.2)) T true ≤ (Fintype.card N : ℝ≥0∞)⁻¹ := by
  induction P with
  | ret o =>
    intro s T inv
    rcases o with _ | p
    · show PMF.pure false true ≤ _; simp
    show lazy _ (hitAll s p) T true ≤ _
    unfold hitAll; split_ifs with u
    · show PMF.pure false true ≤ _; simp
    · rw [lazy_ask_none _ (inv _ u), ← Key.avg_point p.1]
      refine le_of_eq (congrArg (Common.avg (Common.unif N)) (funext fun m => ?_))
      show PMF.pure (decide (m = p.1)) true = _
      by_cases e : m = p.1 <;> simp [indB, e]
  | draw q k ih => exact fun s T inv => (Key.avg_mono q fun b => ih b s T inv).trans_eq (Key.avg_const _ _)
  | ask c k ih =>
    intro s T inv
    have cell (n : N) (x : X) (o : Option X) (K : Y x × Set X → Key.Code N X Y Bool) (T) (inv : ∀ x ∉ s, T (.name x) = none)
        (u : ∀ y T, (∀ x ∉ s, T (.name x) = none) → lazy (Cell.law ν) (K (y, s)) T true ≤ (Fintype.card N : ℝ≥0∞)⁻¹) :
        lazy (Cell.law ν) ((rd n x s o).bind K) T true ≤ (Fintype.card N : ℝ≥0∞)⁻¹ := by
      cases o <;> exact ask_le (fun y _ => u y T inv) fun y => u y _ fun x' m => by simpa using inv x' m
    have seen (n : N) (x : X) (K : Y x × Set X → Key.Code N X Y Bool)
        (u : ∀ y T, (∀ x ∉ s, T (.name x) = none) → lazy (Cell.law ν) (K (y, s)) T true ≤ (Fintype.card N : ℝ≥0∞)⁻¹) :
        lazy (Cell.law ν) ((look false s n x s).bind K) T true ≤ (Fintype.card N : ℝ≥0∞)⁻¹ := by
      by_cases a : x ∈ s
      · rw [look, if_pos (.inr a)]
        exact ask_le (fun m _ => cell n x _ K T inv u) fun m => cell n x _ K _ (fun x' b =>
          (update_of_ne (fun e => b (by cases e; exact a)) ..).trans (inv x' b)) u
      · rw [look, if_neg (by simpa using a)]
        exact cell n x _ K T inv u
    refine le_of_eq_of_le (congrArg (lazy _ · T true) (Law.bind_assoc ..)) ?_
    rcases c with (⟨n, x⟩ | ⟨h, x, ok⟩ | h) | p | p
    · exact seen n x _ fun y T i => ih y s T i
    · exact cell (Classical.arbitrary N) x (some h) _ T inv fun y T i => ih y s T i
    · exact ask_le (fun m _ => ih m _ T fun x b => inv x fun c => b (.inr c)) fun m => ih m _ _ fun x b =>
        (update_of_ne (fun e => b (by cases e; exact .inl rfl)) ..).trans (inv x fun c => b (.inr c))
    · exact seen p.1 p.2 _ fun y T i => ih y s T i
    · exact seen p.1 p.2 _ fun y T i => ih y s T i
theorem hiddenAll : Hide.Hidden (hostAll (N := N) ν) (1 / Fintype.card N) := fun P => by
  unfold Hide.names Hide.chance
  rw [answerAll]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hidden_le ν P ∅ _ fun _ _ => rfl).trans_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]

end Names
end Glaze.Game.Quantum.Tossing
