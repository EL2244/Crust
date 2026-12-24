import Common.Hops.Proof.On
import Common.Tools.Prog
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shown
open Classical Function Common
open scoped ENNReal
variable {Z Z' N H X α β σ τ Q : Type} {V : Z → Type} {V' : Z' → Type} {Y : X → Type}

def Tame (ok : Z → Prop) (P : α → Prop) : Prog Z V α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Tame ok P (k b)
  | .ask z k => ok z ∧ ∀ v, Tame ok P (k v)
theorem tame_bind {ok : Z → Prop} {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : Tame ok P p)
    (h' : ∀ a, P a → Tame ok P' (f a)) : Tame ok P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem tame_mono {ok ok' : Z → Prop} {P P' : α → Prop} {p : Prog Z V α} (h : Tame ok P p) (u : ∀ z, ok z → ok' z)
    (u' : ∀ a, P a → P' a) : Tame ok' P' p := by
  induction p with
  | ret a => exact u' a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨u z h.1, fun v => ih v (h.2 v)⟩
theorem tame_support {ok : Z → Prop} {P : α → Prop} {p : Prog Z V α} (h : Tame ok P p) (g : (z : Z) → V z) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h.2 _)
theorem tame_fixed {ok : Z → Prop} {P : α → Prop} {p : Prog Z V α} (h : Tame ok P p) {g g' : (z : Z) → V z}
    (u : ∀ z, ok z → g z = g' z) : fixed g p = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih => show fixed g (k (g z)) = fixed g' (k (g' z)); rw [← u z h.1]; exact ih _ (h.2 _)
theorem tame_calls {c : Z → Bool} {P : α → Prop} {p : Prog Z V α} (h : Tame (fun z => c z = false) P p) (n : ℕ) : Law.Calls c p n := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b (h b)
  | ask z k ih => refine ⟨by simp [h.1], fun v => ?_⟩; simpa [h.1] using ih v (h.2 v)

def walk (st : (z : Z) → τ → V z × τ) : Prog Z V α → τ → PMF (α × τ)
  | .ret a, t => .pure (a, t)
  | .draw p k, t => p.bind fun b => walk st (k b) t
  | .ask z k, t => walk st (k (st z t).1) (st z t).2
theorem walk_bind (st : (z : Z) → τ → V z × τ) (p : Prog Z V α) (f : α → Prog Z V β) (t : τ) :
    walk st (p >>= f) t = (walk st p t).bind fun r => walk st (f r.1) r.2 := by
  show walk st (p.bind f) t = _
  induction p generalizing t with
  | ret a => simp [Prog.bind, walk]
  | draw p k ih => simp only [Prog.bind, walk, PMF.bind_bind, ih]
  | ask z k ih => simp only [Prog.bind, walk, ih]
theorem walk_map (st : (z : Z) → τ → V z × τ) (p : Prog Z V α) (f : α → β) (t : τ) :
    walk st (f <$> p) t = (walk st p t).map fun r => (f r.1, r.2) := walk_bind st p _ t
theorem walk_tame {ok : Z → Prop} {P : α → Prop} {p : Prog Z V α} (h : Tame ok P p) {st : (z : Z) → τ → V z × τ} {t : τ}
    {g : (z : Z) → V z} (u : ∀ z, ok z → st z t = (g z, t)) : walk st p t = (fixed g p).map (·, t) := by
  induction p with
  | ret a => simp [walk, fixed, PMF.pure_map]
  | draw p k ih => simp only [walk, fixed, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih => simp only [walk, fixed, u z h.1]; exact ih _ (h.2 _)
theorem fixed_served {Q' : Type} {R' : Q' → Type} (g : (z : Z') → V' z) (r : (z : Z) → Prog Q' R' (V z))
    (h : (x : Q') → τ → Prog Z' V' (R' x × τ)) (st : (z : Z) → τ → V z × τ)
    (u : ∀ z t, fixed g ((r z).serve h t) = .pure (st z t)) (p : Prog Z V α) (t : τ) :
    fixed g ((p.via r).serve h t) = walk st p t := by
  induction p generalizing t with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b t)
  | ask z k ih =>
    show fixed g (((r z) >>= fun v => (k v).via r).serve h t) = _
    rw [show ((r z) >>= fun v => (k v).via r).serve h t = (r z).serve h t >>= fun y => ((k y.1).via r).serve h y.2 from
      Law.serve_bind .., fixed_bind, u, PMF.pure_bind, ih]; rfl
theorem fixed_via (g : (z : Z') → V' z) (r : (z : Z) → Prog Z' V' (V z)) (g' : (z : Z) → V z)
    (u : ∀ z, fixed g (r z) = .pure (g' z)) (p : Prog Z V α) : fixed g (p.via r) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    show fixed g ((r z) >>= fun v => (k v).via r) = _
    rw [fixed_bind, u, PMF.pure_bind, ih]; rfl

abbrev any : H → X → Prop := fun _ _ => True
abbrev KCall (N H X : Type) := Keyed.Call N (any (H := H) (X := X))
def tableHost : (c : KCall N H X) → List (H × N) → Prog (Keyed.Cell N H X) (Keyed.Cell.Ans Y) (Keyed.Call.Reply Y any c × List (H × N))
  | .ask n x, s => match s.find? fun p => p.2 = n with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, if h ∈ s.map (·.1) then s else s ++ [(h, n)])
variable [Fintype N] [Nonempty N] (νY : (x : X) → PMF (Y x))
def tabled : Game Unit (Keyed.Call.Reply (N := N) Y (any (H := H))) Bool :=
  Hop.box (V := Keyed.Cell.Ans Y) (Keyed.Cell.law νY) [] tableHost fun _ => True
def Names (s t : List (H × N) × Tab (Keyed.Cell.Ans (N := N) (H := H) Y)) : Prop := s.1 = t.1 ∧
  (∀ n x, s.2 (.base n x) = t.2 (.base n x)) ∧ (∀ h x, s.2 (.own h x) = t.2 (.own h x)) ∧
  ∀ h, t.2 (.name h) = (s.1.find? (·.1 = h)).map (·.2)
theorem names_cell {s t : List (H × N) × Tab (Keyed.Cell.Ans (N := N) (H := H) Y)} (r : Names s t) (c : Keyed.Cell N H X)
    (hc : ∀ h, c ≠ .name h) (F F' : c.Ans Y × _ → ℝ≥0∞) (u : ∀ y s' t', Names s' t' → F (y, s') ≤ F' (y, t')) :
    avg ((lazyT (Keyed.Cell.law νY) (.ask c fun y => .ret (y, s.1)) s.2).map fun r => (r.1.1, r.1.2, r.2)) F ≤
    avg ((lazyT (Keyed.Cell.law νY) (.ask c fun y => .ret (y, t.1)) t.2).map fun r => (r.1.1, r.1.2, r.2)) F' := by
  have e : s.2 c = t.2 c := by
    cases c with
    | base n x => exact r.2.1 n x
    | own h x => exact r.2.2.1 h x
    | name h => exact (hc h rfl).elim
  cases h : s.2 c with
  | some y =>
    rw [lazyT_ask_some _ h, lazyT_ask_some _ (e ▸ h), lazyT_ret, lazyT_ret, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
    exact u _ _ _ r
  | none =>
    rw [lazyT_ask_none _ h, lazyT_ask_none _ (e ▸ h)]
    simp only [lazyT_ret, PMF.map_bind, PMF.pure_map, avg_bind, avg_pure]
    refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right (u y (s.1, update s.2 c (some y)) (t.1, update t.2 c (some y)) ⟨r.1, fun n x => ?_, fun h x => ?_, fun h => ?_⟩) _
    · by_cases e : Keyed.Cell.base n x = c
      · subst e; simp
      · simp only [update_of_ne e]; exact r.2.1 n x
    · by_cases e : Keyed.Cell.own h x = c
      · subst e; simp
      · simp only [update_of_ne e]; exact r.2.2.1 h x
    · simp only [update_of_ne (hc h).symm]; exact r.2.2.2 h
theorem names_show {l : List (H × N)} {T T' : Tab (Keyed.Cell.Ans (N := N) (H := H) Y)} (r : Names (l, T) (l, T')) (h : H)
    (F F' : N × _ → ℝ≥0∞) (u : ∀ y s' t', Names s' t' → F (y, s') ≤ F' (y, t')) :
    avg ((lazyT (Keyed.Cell.law νY) (match l.find? (·.1 = h) with
      | some p => .ret (p.2, l)
      | none => .draw (unif N) fun n => .ret (n, l ++ [(h, n)])) T).map fun r => (r.1.1, r.1.2, r.2)) F ≤
    avg ((lazyT (Keyed.Cell.law νY) (tableHost (.show h) l) T').map fun r => (r.1.1, r.1.2, r.2)) F' := by
  have e : T' (.name h) = _ := r.2.2.2 h
  simp only [tableHost]
  cases hf : l.find? (·.1 = h) with
  | some p =>
    have hm : h ∈ l.map (·.1) := List.mem_map.2 ⟨p, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
    rw [hf] at e
    rw [lazyT_ask_some _ e, if_pos hm, lazyT_ret, lazyT_ret, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
    exact u _ _ _ r
  | none =>
    have hm : h ∉ l.map (·.1) := by
      intro hm; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; simpa using List.find?_eq_none.1 hf p hp
    rw [hf] at e
    rw [lazyT_ask_none _ e, lazyT_draw]
    simp only [if_neg hm, lazyT_ret, PMF.map_bind, PMF.pure_map, avg_bind, avg_pure]
    refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right (u y (l ++ [(h, y)], T) (l ++ [(h, y)], update T' (.name h) (some y))
      ⟨rfl, fun n x => ?_, fun h x => ?_, fun h' => ?_⟩) _
    · exact (r.2.1 n x).trans (update_of_ne (by simp) _ _).symm
    · exact (r.2.2.1 h x).trans (update_of_ne (by simp) _ _).symm
    · by_cases e' : h' = h
      · subst e'; simp [List.find?_append, hf]
      · refine (update_of_ne (by simpa using e') _ _).trans ((r.2.2.2 h').trans ?_)
        simp [List.find?_append, Ne.symm e']
theorem late_le (B : Caller (Keyed.Call.Reply (N := N) Y (any (H := H)))) :
    (Keyed.late any νY).chance B ≤ (tabled νY).chance B := by
  refine chance_le _ _ Names (fun F F' u => ?_) (fun x s t F F' r u => ?_) (fun a s t r => le_rfl) B
  · show avg (PMF.pure _) _ ≤ avg (PMF.pure _) _
    rw [avg_pure, avg_pure]; exact u _ _ _ ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · obtain ⟨l, T⟩ := s; obtain ⟨l', T'⟩ := t; obtain rfl : l = l' := r.1
    simp only [Game.law, Keyed.late, tabled, Hop.box, Game.on, raise_lower]
    cases x with
    | ask n x =>
      simp only [tableHost, and_true]
      cases l.find? fun p => p.2 = n with
      | some p => exact names_cell νY r (.own p.1 x) (by simp) F F' u
      | none => exact names_cell νY r (.base n x) (by simp) F F' u
    | eval h x ok => exact names_cell νY r (.own h x) (by simp) F F' u
    | «show» h => exact names_show νY r h F F' u
end Rime.Estimates.Repair.Still.Keygen.Shown
