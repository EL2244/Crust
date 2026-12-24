import LargeTables.Proof.Engine.Facts.Later
import Common.Tools.Same

/-! Tools for the two ends: runs that agree until a bad state, calls of the hash in the public program, and the tests of a reply. -/
noncomputable section
namespace LargeTables.Engine.Ends
open Finset Function Classical Common SeedEngine Setting
open scoped ENNReal

theorem run_le {Q σ τ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv Bad : σ → Prop}
    {Rel : σ → τ → Prop} (inv : ∀ c s, Inv s → ∀ r ∈ (h c s).support, Inv r.2) (stay : ∀ c s, Inv s → Bad s → ∀ r ∈ (h c s).support, Bad r.2)
    (step : ∀ c s t, Inv s → ¬ Bad s → Rel s t → ∀ (F : R c × σ → ℝ≥0∞) (F' : R c × τ → ℝ≥0∞),
      (∀ a s' t', Rel s' t' → F (a, s') ≤ F' (a, t')) → (∀ a s', ¬ Inv s' ∨ Bad s' → F (a, s') = 0) → mean (h c s) F ≤ mean (h' c t) F')
    (g : α → ℝ≥0∞) (A : Prog Q R α) {s : σ} {t : τ} (hs : Inv s) (hr : Rel s t) :
    mean (lawWith h A s) (fun r => ind (¬ Bad r.2) * g r.1) ≤ mean (lawWith h' A t) fun r => g r.1 := by
  have dead (A : Prog Q R α) (s : σ) (hs : Inv s) (hb : Bad s) : mean (lawWith h A s) (fun r => ind (¬ Bad r.2) * g r.1) = 0 :=
    le_zero_iff.1 (mean_le _ fun r hr => by
      rw [ind_neg (not_not.2 (lawWith_inv (Inv := fun s => Inv s ∧ Bad s) (fun c s k r hr => ⟨inv c s k.1 r hr, stay c s k.1 k.2 r hr⟩) A ⟨hs, hb⟩ r hr).2), zero_mul])
  induction A generalizing s t with
  | ret a => simp only [lawWith, mean_pure]; exact mul_le_of_le_one_left' (ind_le_one _)
  | draw p k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b hs hr
  | ask c k ih =>
    by_cases hb : Bad s
    · rw [dead _ s hs hb]; exact zero_le
    simp only [lawWith, mean_bind]
    refine le_trans (mean_mono _ fun r hr' => ?_) (step c s t hs hb hr
      (fun r => ind (Inv r.2) * mean (lawWith h (k r.1) r.2) fun r => ind (¬ Bad r.2) * g r.1) _ (fun a s' t' e => ?_) fun a s' e => ?_)
    · rw [ind_pos (inv c s hs r hr'), one_mul]
    · by_cases i : Inv s'
      · rw [ind_pos i, one_mul]; exact ih a i e
      · rw [ind_neg i, zero_mul]; exact zero_le
    · by_cases i : Inv s'
      · rw [dead _ s' i (e.resolve_left (not_not.2 i)), mul_zero]
      · rw [ind_neg i, zero_mul]

theorem ends_support {Q α Ω : Type} {R : Q → Type} (W : Peeks.World R Ω) (ω : Ω) {I : α → Peeks.Log R → Prop} {D : Prog Q R α} {τ : Peeks.Log R}
    (h : Peeks.Ends I D τ) : ∀ r ∈ (lawWith (W.host ω) D τ).support, I r.1 r.2 := by
  induction D generalizing τ with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw p k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b hb) r hr
  | ask q k ih =>
    intro r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact ih a (h a) r hr

variable {G : Setting} {C C' : Finset G.H} {X : G.Profile}
theorem reach_step {Ω : Type} (W : Peeks.World (Peek.Ans (G := G)) Ω) (ω : Ω) (c : G.Call) {z : Pub G} {τ : Log G} (h : Reach C C' X z τ) :
    ∀ r ∈ (lawWith (W.host ω) (whole C C' X c z) τ).support, Reach C C' X r.1.2 r.2 := fun r hr =>
  .step c h fun e => ends_support W ω e r hr ⟨rfl, rfl⟩

theorem take_eq (L : G.Live) (t : G.Table) (j : G.H) (e : G.Reply) :
    L.take t j e = if Due L j e ∧ Tests L t j e then takeAs L e else pure none := by
  cases e with
  | slices sum y => exact if_congr Iff.rfl rfl rfl
  | notes n => exact if_congr (by simp [Due, Tests]) rfl rfl
  | level e => exact if_congr (by simp [Due, Tests]) rfl rfl
  | echo sum => exact if_congr Iff.rfl rfl rfl
  | form sum y o => exact if_congr Iff.rfl rfl rfl
  | blind e => exact if_congr (by simp [Due, Tests]) rfl rfl
  | last sum y =>
    by_cases h : Due L j (.last sum y) ∧ Tests L t j (.last sum y)
    · rw [if_pos h]; exact congrArg pure (if_pos ⟨h.1.1, h.2, h.1.2⟩)
    · rw [if_neg h]; exact congrArg pure (if_neg fun k => h ⟨⟨k.1, k.2.2⟩, k.2.1⟩)

/-- The table T' holds all entries of T. -/
def Grows (T T' : Tab (Hash.Ans G)) : Prop := ∀ z a, T z = some a → T' z = some a
/-- Off a clash, a digest has one call that gives it. -/
def Inj (T : Tab (Hash.Ans G)) (b : Prop) : Prop := ¬ b → ∀ z a z' a' g, T z = some a → T z' = some a' → gives z a = some g → gives z' a' = some g → z = z'

theorem ask_step (z : G.Hash) {T : Tab (Hash.Ans G)} {b : Prop} {r} (hr : r ∈ (ro (Hash.law G) z T).support) :
    Grows T r.2 ∧ r.2 z = some r.1 ∧ (Inj T b → Inj r.2 (b ∨ Clash X T z r.1)) := by
  cases e : T z with
  | some v =>
    rw [ro_some _ e] at hr
    obtain rfl : r = (v, T) := by simpa using hr
    exact ⟨fun _ _ h => h, e, fun i n => i fun h => n (.inl h)⟩
  | none =>
    rw [ro_none _ e] at hr
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨fun y a h => ?_, by simp, fun i n y a y' a' g h h' k k' => ?_⟩
    · have q : y ≠ z := fun q => by subst q; simp [e] at h
      simp only [update_of_ne q, h]
    · dsimp only at h h' n
      by_cases q : y = z <;> by_cases q' : y' = z
      · exact q.trans q'.symm
      · subst q; simp only [update_self, Option.some.injEq] at h; subst h; rw [update_of_ne q'] at h'
        exact absurd (.inr ⟨e, g, k, .inl ⟨_, _, h', k'⟩⟩) n
      · subst q'; simp only [update_self, Option.some.injEq] at h'; subst h'; rw [update_of_ne q] at h
        exact absurd (.inr ⟨e, g, k', .inl ⟨_, _, h, k⟩⟩) n
      · rw [update_of_ne q] at h; rw [update_of_ne q'] at h'; exact i (fun h => n (.inl h)) _ _ _ _ _ h h' k k'

variable {Ω : Type} (W : Peeks.World (Peek.Ans (G := G)) Ω) (ω : Ω)
theorem mean_ask (z : G.Hash) (s : Pub G) (τ : Log G) (F : (Hash.Ans G z × Pub G) × Log G → ℝ≥0∞) :
    mean (lawWith (W.host ω) (ask X z s) τ) F =
      mean (ro (Hash.law G) z s.tab) fun r => F ((r.1, { s with tab := r.2, clash := s.clash ∨ Clash X s.tab z r.1 }), τ) := by
  rw [ask, mean_lawWith_map, mean_lawWith_sample]

/-- A program over the hash runs in the public program as on the oracle. -/
theorem serve_le {α : Type} (p : G.Code α) (s : Pub G) (τ : Log G) (F : (α × Pub G) × Log G → ℝ≥0∞) (F' : α × Tab (Hash.Ans G) → ℝ≥0∞)
    (h : ∀ a s', Peeks.Path (p.serve (ask X) s) τ (a, s') τ → F ((a, s'), τ) ≤ F' (a, s'.tab)) :
    mean (lawWith (W.host ω) (p.serve (ask X) s) τ) F ≤ mean (lawWith (ro (Hash.law G)) p s.tab) F' := by
  induction p generalizing s with
  | ret a => simp only [Prog.serve, lawWith, mean_pure]; exact h a s (Peeks.path_ret.2 ⟨rfl, rfl⟩)
  | draw l k ih =>
    simp only [Prog.serve, lawWith, mean_bind]
    exact mean_mono _ fun b hb => ih b s fun a s' e => h a s' (Peeks.path_draw.2 ⟨b, hb, e⟩)
  | ask z k ih =>
    show mean (lawWith _ (ask X z s >>= fun r => (k r.1).serve (ask X) r.2) τ) F ≤ _
    rw [mean_lawWith_seq, mean_ask]
    simp only [lawWith, mean_bind]
    refine mean_mono _ fun r hr => ih r.1 _ fun a s' e => h a s' (Peeks.path_serve_ask.2 ⟨(r.1, _), τ, ?_, e⟩)
    exact Peeks.path_map.2 ⟨r, Peeks.path_sample.2 ⟨hr, rfl⟩, rfl⟩

theorem ite_map {β : Type} (f : β → β) {c c' : Prop} [Decidable c] [Decidable c'] {a b : β} (h : c ↔ c') (e : a = f b) :
    (if c then none else some a) = Option.map f (if c' then none else some b) := by
  by_cases k : c
  · rw [if_pos k, if_pos (h.1 k)]; rfl
  · rw [if_neg k, if_neg (mt h.2 k), e]; rfl
theorem due_as (p : Past G) (fake : Bool) (j : G.H) (e : G.Reply) : Due (p.as C' fake j) j e ↔ Due p.L j e := by
  cases fake <;> cases e <;> exact Iff.rfl
theorem takeAs_as (p : Past G) (fake : Bool) (j : G.H) (e : G.Reply) :
    (takeAs (p.as C' fake j) e).Same (Option.map (fun L => (p.next L).as C' fake j) <$> takeAs p.L e) := by
  intro σ h s
  cases fake
  · rw [lawWith_map]; exact (PMF.map_id _).symm.trans (congrArg (PMF.map · _) (funext fun ⟨o, _⟩ => by cases o <;> rfl))
  cases e with
  | slices sum y =>
    by_cases d : p.L.taken + 1 = p.L.prog.depth
    · have d' : (p.as C' true j).taken + 1 = (p.as C' true j).prog.depth := d
      simp only [takeAs, if_pos d, if_pos d']; rfl
    · have d' : ¬ (p.as C' true j).taken + 1 = (p.as C' true j).prog.depth := d
      simp only [takeAs, if_neg d, if_neg d']; rfl
  | level e =>
    refine congrArg (fun k => lawWith h (Prog.ask _ k) s) (funext fun a => congrArg Prog.ret ?_)
    exact ite_map (fun L => (p.next L).as C' true j) Iff.rfl rfl
  | _ => rfl

theorem mean_peek (q : Peek G) (τ : Log G) (F : q.Ans × Log G → ℝ≥0∞) :
    mean (lawWith (W.host ω) (call (R := Peek.Ans) q) τ) F = mean (W.f ω q) fun a => F (a, τ ++ [⟨q, a⟩]) := by
  rw [lawWith_call, Peeks.World.host, mean_map]

end LargeTables.Engine.Ends
