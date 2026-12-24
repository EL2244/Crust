import Adaptive.Tables.Statement.Static
import Adaptive.Tables.Proof.Top
import Common.Tools.Law
/-! # Runs under related boxes, until one of them is lost -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Function Box
open scoped ENNReal
variable {K G G' Q X Z α β σ σ' τ : Type} {RG : G → Type} {R' : G' → Type} {R : Q → Type} {RX : X → Type} {M : Box K}

theorem until_le {h : (x : Q) → σ → Prog X RX (R x × σ)} {h' : (x : Q) → σ' → Prog X RX (R x × σ')} {Rel : σ → σ' → Prop}
    {Dead : σ → Prop} {F : α → σ → ℝ≥0∞} {F' : α → σ' → ℝ≥0∞} (keep : ∀ x s, Dead s → Leaves (Dead ·.2) (h x s))
    (lost : ∀ a s, Dead s → F a s = 0) (last : ∀ a s s', Rel s s' → F a s ≤ F' a s')
    (step : ∀ x s s', Rel s s' → (∃ p : Prog X RX (R x × σ × σ'), Leaves (fun y => Rel y.2.1 y.2.2 ∨ Dead y.2.1) p ∧
      h x s = (fun y => (y.1, y.2.1)) <$> p ∧ h' x s' = (fun y => (y.1, y.2.2)) <$> p) ∨ Leaves (Dead ·.2) (h x s))
    (g : (x : X) → τ → PMF (RX x × τ)) (p : Prog Q R α) {s s'} (t : τ) (r : Rel s s') :
    mean (lawWith g (p.serve h s) t) (fun y => F y.1.1 y.1.2) ≤ mean (lawWith g (p.serve h' s') t) fun y => F' y.1.1 y.1.2 := by
  have zero (p : Prog Q R α) (s t) (d : Dead s) : mean (lawWith g (p.serve h s) t) (fun y => F y.1.1 y.1.2) = 0 := by
    induction p using Prog.induction_do generalizing s t with
    | hp a => rw [serve_pure, mean_lawWith_pure]; exact lost a s d
    | hs β l k ih =>
      simp only [serve_seq, serve_sample, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample]
      exact (mean_congr _ fun b _ => ih b s t d).trans (mean_const ..)
    | hc x k ih =>
      simp only [serve_seq, serve_call, mean_lawWith_seq]
      exact (mean_congr _ fun y m => ih _ _ _ (lawWith_leaves (keep x s d) t y m)).trans (mean_const ..)
  induction p using Prog.induction_do generalizing s s' t with
  | hp a => simp only [serve_pure, mean_lawWith_pure]; exact last a s s' r
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample]
    exact mean_mono _ fun b _ => ih b t r
  | hc x k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    rcases step x s s' r with ⟨j, l, e, e'⟩ | l
    · rw [e, e', mean_lawWith_map, mean_lawWith_map]
      exact mean_mono _ fun y m => (lawWith_leaves l t y m).elim (ih _ _) fun d => (zero _ _ _ d).trans_le zero_le
    · exact ((mean_congr _ fun y m => zero _ _ _ (lawWith_leaves l t y m)).trans (mean_const ..)).trans_le zero_le
theorem joint {pt pt' : M.State → (Fin M.ν → M.Place) → M.X → Z}
    {dc dc' : M.B → M.CT → M.State → Prog (G' ⊕ Z) (Two R' fun _ => M.Y) K} {up : (y : G) → Prog (G' ⊕ Z) (Two R' fun _ => M.Y) (RG y)}
    {W : M.State → M.State → Prop} {u s : M.State} (r : W u s) (pub : u.pub = s.pub)
    (hpt : ∀ p x, s.Allows p x → pt u p x = pt' s p x) (hdc : ∀ b c, (∀ e, ¬ (M.dest e = b ∧ s.pub.2 e = c)) → dc b c u = dc' b c s)
    (c : M.Call G) (hs : ∀ e, c = .sender e → u.coins.2 e = s.coins.2 e ∧ W { u with seen := insert e u.seen } { s with seen := insert e s.seen })
    (hr : ∀ b, c = .receiver b → u.coins.1 b = s.coins.1 b ∧
      W { u with seen := u.seen ∪ {e | M.dest e = b} } { s with seen := s.seen ∪ {e | M.dest e = b} }) :
    ∃ p : Prog (G' ⊕ Z) (Two R' fun _ => M.Y) (c.Reply M RG × M.State × M.State), Leaves (fun y => W y.2.1 y.2.2) p ∧
      host pt dc up c u = (fun y => (y.1, y.2.1)) <$> p ∧ host pt' dc' up c s = (fun y => (y.1, y.2.2)) <$> p := by
  cases c with
  | hash p x =>
    have al : u.Allows p x ↔ s.Allows p x := by simp only [State.Allows, pub]
    by_cases a : s.Allows p x
    · exact ⟨.ask (.inr (pt' s p x)) fun y => .ret (some y, u, s), fun _ => r, by simp only [host, al, if_pos a]; rw [hpt p x a]; rfl,
        by simp only [host, if_pos a]; rfl⟩
    · exact ⟨.ret (none, u, s), r, by simp only [host, al, if_neg a]; rfl, by simp only [host, if_neg a]; rfl⟩
  | «open» b c =>
    simp only [host, pub]
    cases hp : pickOne fun e => M.dest e = b ∧ s.pub.2 e = c with
    | some e => exact ⟨.ret (.inl e, u, s), r, rfl, rfl⟩
    | none => exact ⟨(fun k => (.inr k, u, s)) <$> dc' b c s, all_leaves _ (fun _ => by exact r) _,
        by simp only [Option.elim, hdc b c (pick_none hp), Functor.map_map], by simp only [Option.elim, Functor.map_map]⟩
  | sender e => exact ⟨.ret (s.coins.2 e, _, _), (hs e rfl).2, by simp only [host, (hs e rfl).1]; rfl, rfl⟩
  | receiver b => exact ⟨.ret (s.coins.1 b, _, _), (hr b rfl).2, by simp only [host, (hr b rfl).1]; rfl, rfl⟩
  | other y => exact ⟨(·, u, s) <$> up y, all_leaves _ (fun _ => by exact r) _, by simp only [host, Functor.map_map], by simp only [host, Functor.map_map]⟩

/-- The chance of φ at the end of p under the box h, from the state s. -/
def endOf (E : Env G RG) (h : (c : M.Call G) → M.State → Prog (G ⊕ Z) (Two RG fun _ => M.Y) (c.Reply M RG × M.State))
    (p : Prog (M.Call G) (Call.Reply M RG) α) (s : M.State) (φ : α → M.State → Prop) : ℝ≥0∞ :=
  E.law (aside (fun _ => unif M.Y) (p.serve h s >>= fun r => pure (φ r.1 r.2))) True
variable {E : Env G RG}
theorem endOf_eq (h : (c : M.Call G) → M.State → Prog (G ⊕ Z) (Two RG fun _ => M.Y) (c.Reply M RG × M.State)) (p s)
    (φ : α → M.State → Prop) : endOf E h p s φ = mean E.start fun e =>
      mean (lawWith (under E.answer (keeps fun _ => unif M.Y)) (p.serve h s) (fun _ => none, e)) fun y => ind (φ y.1.1 y.1.2) := by
  rw [endOf, Env.law_true]
  refine mean_congr _ fun e _ => ?_
  rw [aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_seq]
  simp only [mean_lawWith_pure]
theorem endOf_le_one {h : (c : M.Call G) → M.State → Prog (G ⊕ Z) (Two RG fun _ => M.Y) (c.Reply M RG × M.State)} {p s}
    {φ : α → M.State → Prop} : endOf E h p s φ ≤ 1 := PMF.coe_le_one _ _
theorem law_drawn {V : Z → Type} (ν : (z : Z) → PMF (V z)) (l : PMF β) (k : β → Prog (G ⊕ Z) (Two RG V) Prop) :
    E.law (aside ν (.draw l k)) True = mean l fun b => E.law (aside ν (k b)) True :=
  (congrArg (· True) (E.law_sample_seq l fun b => aside ν (k b))).trans (PMF.bind_apply ..)
/-- The run is lost once an encapsulation of H is exposed. -/
theorem endOf_le {pt pt' : M.State → (Fin M.ν → M.Place) → M.X → Z}
    {dc dc' : M.B → M.CT → M.State → Prog (G ⊕ Z) (Two RG fun _ => M.Y) K} {up : (y : G) → Prog (G ⊕ Z) (Two RG fun _ => M.Y) (RG y)}
    {H : Finset M.E} {W : M.State → M.State → Prop} {P : α → Prop} {φ : α → M.State → Prop}
    (pub : ∀ u s, W u s → u.pub = s.pub) (last : ∀ a u s, W u s → P a → u.Intact H → φ a s)
    (hpt : ∀ u s, W u s → ∀ p x, s.Allows p x → pt u p x = pt' s p x)
    (hdc : ∀ u s, W u s → ∀ b c, (∀ e, ¬ (M.dest e = b ∧ s.pub.2 e = c)) → dc b c u = dc' b c s)
    (hs : ∀ u s, W u s → ∀ e ∉ H, u.coins.2 e = s.coins.2 e ∧ W { u with seen := insert e u.seen } { s with seen := insert e s.seen })
    (hr : ∀ u s, W u s → ∀ b, (∀ e ∈ H, M.dest e ≠ b) → u.coins.1 b = s.coins.1 b ∧
      W { u with seen := u.seen ∪ {e | M.dest e = b} } { s with seen := s.seen ∪ {e | M.dest e = b} })
    (p) {u s} (r : W u s) : endOf E (host pt dc up) p u (fun a s => P a ∧ s.Intact H) ≤ endOf E (host pt' dc' up) p s φ := by
  rw [endOf_eq, endOf_eq]
  refine mean_mono _ fun e _ => until_le (Rel := W) (Dead := fun s => ¬ s.Intact H) (F := fun a s => ind (P a ∧ s.Intact H))
    (F' := fun a s => ind (φ a s))
    (fun c s d => leaves_mono (host_keeps _ _ _ c s) fun _ v i => d fun e m x => i e m (v.2.2.2 x))
    (fun _ _ d => ind_neg fun a => d a.2) (fun a u s r => ind_mono fun x => last a u s r x.1 x.2) (fun c u s r => ?_) _ p _ r
  by_cases bad : (∃ e ∈ H, c = .sender e) ∨ ∃ e ∈ H, c = .receiver (M.dest e)
  · rcases bad with ⟨e, m, rfl⟩ | ⟨e, m, rfl⟩
    exacts [.inr fun i => i e m (Set.mem_insert ..), .inr fun i => i e m (.inr rfl)]
  · obtain ⟨j, l, x⟩ := joint (RG := RG) (up := up) r (pub u s r) (hpt u s r) (hdc u s r) c
      (fun e q => hs u s r e fun m => bad (.inl ⟨e, m, q⟩)) fun b q => hr u s r b fun e m x => bad (.inr ⟨e, m, x ▸ q⟩)
    exact .inl ⟨j, leaves_mono l fun _ => .inl, x⟩
end Adaptive.Tables
