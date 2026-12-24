import HelpedWhiteout.Proof.VeilLayer
/-! # The sessions are the layer over the box that draws openings early -/
noncomputable section
namespace HelpedWhiteout.Sessions.Veil
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w : ℕ}

abbrev Wide (G : Setting) := (Bytes ⊕ Cell G) ⊕ Label G × Seed
abbrev Wide.Ans : Wide G → Type := Two Priv.Ans fun _ => Dig × Pad G.b
instance (z : Wide G) : Countable z.Ans := by rcases z with (_ | _) | _ <;> infer_instance
def wide : Point G → Wide G | .h y => .inl (.inl y) | .com x sd => .inr (x, sd) | .cell x => .inl (.inr x)
def narrow : (z : Point G) → (wide z).Ans → z.Ans | .h _ => id | .com .. => id | .cell _ => id
abbrev EarlyState (G : Setting) := List (Label G) × (Label G → Option (Seed × Pair))
/-- The box holds the opening and the nonce of a token that is not bound, and the layer holds the nonce of one that is. -/
def Early (T : Tokens G) (s : Label G → Share G × Seed) (t : (Label G → Pair) × EarlyState G) : Prop :=
  (∀ x ∈ t.2.1, T x ≠ none) ∧ ∀ x u, T x = some u → (u.bound = none → ∃ y, t.2.2 x = some ((s x).2, y) ∧ (s x).1 = modp y.1) ∧
    ∀ rq, u.bound = some rq → x = (rq.rid, rq.k, x.2.2) ∧ (s x).1 = modp (t.1 x).1
variable (g : (z : Wide G) → z.Ans)
abbrev pulled (z : Point G) : z.Ans := narrow z (g (wide z))
abbrev earlyUnder := under (Priv.Ans (G := G)) (Sealed.earlyHost (St := Label G) (Sd := Seed) (D := Dig) (W := Pair) (P := Pad G.b))

theorem early_step (i₀ : Given G) (F : Party G → Share G) (L : Log G) (s t) (r : Early L.token s t) (x : Call G) :
    Twin (pulled g) g (step (real i₀.a.2 F) x (L, s)) (step (atop (boxed i₀ F) earlyUnder) x (L, t))
      fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Early a.2.1.token a.2.2 b.2.2 := by
  obtain ⟨Y, U, S⟩ := t
  have cell (x : Cell G) : NoDraw (call (R := Point.Ans) (Point.cell x)) := noDraw_call _
  refine step_twin Early r (fun y => ?_) (fun x sd => ?_) (fun j β k => ?_) (fun x e => ?_) (fun i β rq u e n => ?_)
    (fun i β k rq sd u e n => ?_) x
  · exact .eval (fun _ => trivial) (fun _ => trivial) rfl
  · exact .eval (fun _ => trivial) (fun _ => trivial) rfl
  · rw [over_lend]
    refine .map (.eval (noDraw_lent _ cell _ _) (noDraw_down (noDraw_lent _ noDraw_privCell _ _)) ⟨?_, r⟩)
    rw [eval_down, eval_lent, eval_lent]; rfl
  · rw [over_commit, Sealed.earlyHost, if_neg fun m => r.1 x m e]
    refine .draw _ fun y => .draw _ fun sd => .eval (fun _ => trivial) (fun _ => trivial) ⟨rfl, ?_⟩
    show Early _ (update s x (modp y.1, sd)) (Y, x :: U, @update _ _ (fun a b => propDecidable (a = b)) S x (some (sd, y)))
    refine ⟨fun x' m => ?_, fun x' u e' => ?_⟩ <;> by_cases c : x' = x
    · simp [c]
    · rw [update_of_ne c]; exact r.1 x' ((List.mem_cons.1 m).resolve_left c)
    · subst c; rw [update_self] at e'; cases e'; simp
    · rw [update_of_ne c] at e'; simpa [c] using r.2 x' u e'
  · obtain ⟨y, e₁, e₂⟩ := (r.2 _ u e).1 n
    rw [over_bind, Sealed.earlyHost, e₁]
    refine .pure ⟨rfl, ?_⟩
    show Early _ s (update Y _ y, U, @update _ _ (fun a b => propDecidable (a = b)) S _ none)
    refine ⟨fun x' m => ?_, fun x' u' e' => ?_⟩ <;> by_cases c : x' = (rq.rid, rq.k, i)
    · simp [c]
    · rw [update_of_ne c]; exact r.1 x' m
    · subst c; rw [update_self] at e'; cases e'; simp [e₂]
    · rw [update_of_ne c] at e'; simpa [c] using r.2 x' u' e'
  · obtain ⟨e₁, e₂⟩ := (r.2 _ u e).2 rq n
    have keep : Early (update L.token (β.rid, k, i) (some { u with spent := true })) s (Y, U, S) := by
      refine ⟨fun x' m => ?_, fun x' u' e' => ?_⟩ <;> by_cases c : x' = (β.rid, k, i)
      · simp [c]
      · rw [update_of_ne c]; exact r.1 x' m
      · subst c; rw [update_self] at e'; cases e'; exact r.2 _ u e
      · rw [update_of_ne c] at e'; exact r.2 x' u' e'
    rw [over_answer]
    refine .mapL (.bind (Mid := fun a b => b = (a, U, S)) ?_ ?_)
    · refine rel_challenged (M := Prog (Point G) Point.Ans) (M' := Up G)
        (fun p p' => ∀ t, Twin (pulled g) g p (p'.serve earlyUnder t) fun a b => b = (a, t)) (fun a t => .pure rfl)
        (fun h h' t => by rw [serve_seq]; exact (h t).bind fun a b e => e ▸ h' a t) _
        (fun y t => ?_) (fun x o t => ?_) _ _ _ _ <;> exact .eval (fun _ => trivial) (fun _ => trivial) rfl
    rintro (_ | ⟨ct, c⟩) _ rfl
    · exact .pure ⟨rfl, keep⟩
    simp only [finish]; split_ifs
    · refine .eval (noDraw_bind (noDraw_handsIn cell _ _ _ _ _) fun _ => trivial)
        (noDraw_map _ (noDraw_down (noDraw_map _ (noDraw_handsIn noDraw_privCell _ _ _ _ _)))) ?_
      simp only [eval_bind, eval_map, eval_down, eval_handsIn, eval_pure]
      rw [e₁] at e₂; exact ⟨by rw [e₂]; rfl, keep⟩
    · exact .pure ⟨rfl, keep⟩

section Start
variable {Z Z' α β γ δ : Type} {V : Z → Type} {V' : Z' → Type}
  {g : (z : Z) → V z} {g' : (z : Z') → V' z} {Rel : α → β → Prop} {f : γ → β}
theorem draws (l : PMF δ) {k : δ → Prog Z V α} {k' : δ → PMF γ} (h : ∀ a, Twin g g' (k a) (f <$> sample (k' a)) Rel) :
    Twin g g' (.draw l k) (f <$> sample (l >>= k')) Rel := fun F F' d =>
  (Twin.draw l h F F' d).trans_eq (congrArg (avg · F') (PMF.bind_bind l k' _).symm)
theorem drawn {a : α} {c : γ} (h : Rel a (f c)) : Twin g g' (pure a) (f <$> sample (pure c)) Rel := fun F F' d =>
  (Twin.pure (g' := g') h F F' d).trans_eq (congrArg (avg · F') (PMF.pure_bind c fun c => .pure (f c)).symm)
end Start
theorem game_le_early (B : Caller G w) : (game G w).chance B ≤ (Sealed.early (Label G) Seed Dig Pair (Pad G.b)).chance ((veil G w).run B) := by
  rw [Sealed.early, box_veil _ _ _ _ fun _ _ _ => ⟨_, rfl⟩]
  refine on_le_read wide narrow (by rintro (_ | _ | _) (_ | _ | _) e <;> cases e <;> rfl)
    (by rintro (_ | _ | _) <;> exact PMF.map_id _)
    (fun s t => s.1 = (t.1.1.1.a, t.1.1.1.t, t.1.1.2) ∧ s.2.1 = t.1.2.1 ∧ Early s.2.1.token s.2.2 (t.1.2.2, t.2))
    (fun g => ?_) ?_ ?_ B
  · exact draws _ fun a => draws _ fun s => draws _ fun v => drawn ⟨rfl, rfl, rfl, by simp [Early, Log.empty]⟩
  · rintro g x ⟨_, L, s⟩ ⟨⟨a, _, Y⟩, t⟩ ⟨e, e', r⟩
    dsimp only at e e'; subst e e'
    exact .map ((early_step g a.1 a.2 L s (Y, t) r x).mono fun a b e => ⟨e.1, rfl, e.2⟩)
  · rintro g f ⟨_, L, s⟩ ⟨⟨a, _, Y⟩, t⟩ ⟨e, e', r⟩
    dsimp only at e e'; subst e e'
    refine .map (.eval (noDraw_verified (fun y => noDraw_call (Point.h y)) _ _) (noDraw_down (noDraw_verified noDraw_privH _ _)) ?_)
    rw [eval_down, eval_verified, eval_verified]
    simp only [decide_eq_true_eq]
    exact fun h => ⟨h, trivial⟩
end HelpedWhiteout.Sessions.Veil
