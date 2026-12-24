import Ml87.Glaze.Groups.Proof.Session.Runs
-- A copy of `Ml87.Glaze.Joined.Proof.Session.HiddenOnce` for keys on small groups.
/-! # Sessions: a block is opened once, and is not committed again -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

section General
variable {Q Q' G α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : Q → G → Prop} {next : Q → G → G}
/-- On each path each call meets `ok` at a state that the calls move by `next`, and the result meets `post`. -/
def Abides (ok : Q → G → Prop) (next : Q → G → G) (post : α → G → Prop) : Prog Q R α → G → Prop
  | .ret a, γ => post a γ
  | .draw _ k, γ => ∀ b, Abides ok next post (k b) γ
  | .ask x k, γ => ok x γ ∧ ∀ r, Abides ok next post (k r) (next x γ)
theorem Abides.bind {post : α → G → Prop} {post' : β → G → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {γ} (h : Abides ok next post p γ)
    (hf : ∀ a γ, post a γ → Abides ok next post' (f a) γ) : Abides ok next post' (p >>= f) γ := by
  induction p generalizing γ with
  | ret a => exact hf a γ h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Abides.of_runs {ok' : Q → Prop} {P : α → Prop} {post : α → G → Prop} {p : Prog Q R α} (h : Runs ok' P p) {γ}
    (e : ∀ x, ok' x → ok x γ ∧ next x γ = γ) (e' : ∀ a, P a → post a γ) : Abides ok next post p γ := by
  induction p with
  | ret a => exact e' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨(e x h.1).1, fun r => (e x h.1).2.symm ▸ ih r (h.2 r)⟩
theorem Abides.via {f : Q' → Q} {e : ∀ y, R (f y) → R' y} {post : α → G → Prop} {p : Prog Q' R' α} {γ}
    (h : Abides (fun y => ok (f y)) (fun y => next (f y)) post p γ) :
    Abides ok next post (p.via fun y => Prog.ask (R := R) (f y) fun r => .ret (e y r)) γ := by
  induction p generalizing γ with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih _ (h.2 _)⟩
theorem Abides.serve {h : (x : Q') → σ → Prog Q R (R' x × σ)} {J : σ → G → Prop}
    (hh : ∀ x s γ, J s γ → Abides ok next (fun r γ => J r.2 γ) (h x s) γ) (p : Prog Q' R' α) {s γ} (hs : J s γ) :
    Abides ok next (fun _ _ => True) (p.serve h s) γ := by
  induction p generalizing s γ with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact (hh x s γ hs).bind fun r _ hr => ih r.1 hr
/-- A potential that may read the state of the calls, and that rises by at most `δ` for each unit of cost. -/
theorem mean_le_abides {h : (x : Q) → σ → PMF (R x × σ)} {c : Q → ℕ} {Inv : G → σ → Prop} {Ψ : G → σ → ℝ≥0∞} {δ : ℝ≥0∞}
    {φ : α × σ → ℝ≥0∞} (keep : ∀ x γ s, ok x γ → Inv γ s → ∀ r ∈ (h x s).support, Inv (next x γ) r.2)
    (step : ∀ x γ s, ok x γ → Inv γ s → mean (h x s) (fun r => Ψ (next x γ) r.2) ≤ Ψ γ s + c x * δ)
    (last : ∀ a γ s, Inv γ s → φ (a, s) ≤ Ψ γ s) {p : Prog Q R α} {γ n s} (hp : Abides ok next (fun _ _ => True) p γ)
    (hc : Costs c p n) (hs : Inv γ s) : mean (lawWith h p s) φ ≤ Ψ γ s + n * δ := by
  induction p generalizing γ n s with
  | ret a => exact (mean_pure _ _).le.trans ((last a γ s hs).trans le_self_add)
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hp b) (hc b hb) hs)
  | ask x k ih =>
    calc _ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) φ := mean_bind _ _ _
      _ ≤ mean (h x s) fun r => Ψ (next x γ) r.2 + (n - c x : ℕ) * δ :=
        mean_mono _ fun r hr => ih r.1 (hp.2 _) (hc.2 _) (keep x γ s hp.1 hs r hr)
      _ ≤ Ψ γ s + c x * δ + (n - c x : ℕ) * δ := by rw [mean_add_const]; gcongr; exact step x γ s hp.1 hs
      _ = Ψ γ s + n * δ := by rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hc.1]
end General

variable {Γ : Setting}
/-- Commit and Reveal act on a block that was not opened. -/
def OpensNew : Inner Γ → Set (Place Γ) → Prop
  | .act i (.commit id _ _ b), O | .act i (.open id b ..), O => (id, b, i) ∉ O
  | _, _ => True
/-- The blocks that were opened. -/
def opened : Inner Γ → Set (Place Γ) → Set (Place Γ)
  | .act i (.open id b ..), O => insert (id, b, i) O
  | _, O => O
/-- The stages after Reveal. -/
def Past : Stage Γ → Prop | .fresh | .committed => False | _ => True
def PastIn (l : Ledger Γ) (id : Sid) (b : ℕ) : Prop := ∃ p ∈ l.pools id, Past (p.stage b)
/-- The operations other than Commit and the opening. -/
def Calm : Op Γ → Prop | .commit .. | .open .. => False | _ => True
theorem past_staged {l : Ledger Γ} {id p b st} (hp : l.pools id = some p) (h : Past (p.stage b) → Past st) {id' b'} (e : PastIn l id' b') :
    PastIn (l.staged id p b st) id' b' := by
  obtain ⟨q, hq, e⟩ := e
  by_cases c : id' = id
  · subst c; obtain rfl := Option.mem_unique hq hp
    refine ⟨_, update_on, ?_⟩
    by_cases c : b' = b
    · subst c; show Past (update q.stage b' st b'); rw [update_on]; exact h e
    · show Past (update q.stage b st b'); rwa [update_off c]
  · exact ⟨q, (update_off c).trans hq, e⟩
theorem calm_members {α : Type} (S : Finset (Party Γ.ρ)) (d : α) {f : Party Γ.ρ → Code Γ α} (h : ∀ l, Runs Calm (fun _ => True) (f l)) :
    Runs Calm (fun _ => True) (forMembers S d f) :=
  (Runs.each (P := fun _ _ => True) fun l => Runs.ite (fun _ => h l) fun _ => Runs.pure trivial).mono (fun _ h => h) fun _ _ => trivial
theorem calm_steer (t k mu x) : Runs Calm (fun _ => True) (steer (Γ := Γ) t k mu x) := by
  unfold steer challenges
  refine (Runs.each (P := fun _ _ => True) fun _ => ?_).bind fun _ _ => Runs.bind (Runs.each (P := fun _ _ => True) fun _ => ?_) fun _ _ => ?_
  exacts [⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, trivial]
theorem calm_climb (d p x s) : Runs Calm (fun _ => True) (HashTree.climb (fun l r => op (Γ := Γ) (.ora (.sumTree l r))) d p x s) := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    cases s with
    | nil => trivial
    | cons y s => exact (ih _ _).bind fun _ _ => Runs.elim (fun _ => trivial) fun _ _ => Runs.map (Runs.ite (fun _ => Runs.call trivial) fun _ => Runs.call trivial)
theorem calm_rebound (id p b n sum path seeds) : Runs Calm (fun _ => True) (rebound (Γ := Γ) id p b n sum path seeds) := by
  unfold rebound
  refine Runs.bind (calm_members _ _ fun _ => ⟨trivial, fun _ => trivial⟩) fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ => (calm_climb ..).bind fun r _ => ?_⟩⟩
  cases r
  exacts [trivial, ⟨trivial, fun _ => trivial⟩]
theorem abides_control (k : Public) (i : Party Γ.ρ) (run x) (l : Ledger Γ) (O : Set (Place Γ)) (h : ∀ id b, (id, b, i) ∈ O → PastIn l id b) :
    Abides (fun y => OpensNew (.act i y)) (fun y => opened (.act i y))
      (fun r O' => (∀ id b, (id, b, i) ∈ O' → PastIn r.2 id b) ∧ ∀ y ∈ O', y.2.2 ≠ i → y ∈ O) (control k i run x l) O := by
  have quiet {p : Code Γ (Said Γ × Ledger Γ)} (hp : Runs Calm (fun r => ∀ id b, PastIn l id b → PastIn r.2 id b) p) :
      Abides (fun y => OpensNew (.act i y)) (fun y => opened (.act i y))
        (fun r O' => (∀ id b, (id, b, i) ∈ O' → PastIn r.2 id b) ∧ ∀ y ∈ O', y.2.2 ≠ i → y ∈ O) p O :=
    .of_runs hp (fun y hy => by cases y <;> first | exact ⟨trivial, rfl⟩ | exact hy.elim)
      fun r hr => ⟨fun id b e => hr id b (h id b e), fun _ e _ => e⟩
  have same (o : Said Γ) := quiet (p := pure (o, l)) fun _ _ e => e
  rcases x with c | ⟨id, S, B⟩ | id | ⟨id, b⟩ | ⟨id, b, e⟩ | ⟨id, b, picks⟩ | ⟨id, b, n, sum, path, seeds, os⟩ | ⟨id, b, ls⟩
  · cases c <;> simp only [control] <;> first | exact same .done | (split_ifs <;> exact same .done)
  · refine quiet (Runs.ite (fun c => ⟨trivial, fun r => Runs.ite (fun _ => fun id' b ⟨q, hq, e⟩ => ⟨q, (update_off fun e' => ?_).trans hq, e⟩)
      fun _ _ _ e => e⟩) fun _ _ _ e => e)
    rw [e', c.1] at hq; cases hq
  · simp only [control]
    split
    · rename_i p hp
      refine quiet ⟨trivial, fun t => Runs.pure fun id' b ⟨q, hq, e⟩ => ?_⟩
      split_ifs
      · by_cases c : id' = id
        · subst c; obtain rfl := Option.mem_unique hq hp; exact ⟨_, update_on, e⟩
        · exact ⟨q, (update_off c).trans hq, e⟩
      · exact ⟨q, hq, e⟩
    · exact same .done
  · simp only [control]
    split
    · rename_i p hp
      split_ifs with c
      · have no : ¬ Past (p.stage b) := by rw [c.2.2]; exact not_false
        exact ⟨fun e => let ⟨q, hq, e⟩ := h id b e; no (Option.mem_unique hq hp ▸ e), fun r =>
          ⟨fun id' b' e => past_staged hp (fun e => absurd e no) (h id' b' e), fun _ e _ => e⟩⟩
      · exact same .done
    · exact same .done
  · simp only [control]
    split
    · rename_i p M hp _
      split_ifs with c
      · have no : ¬ Past (p.stage b) := by rw [c]; exact not_false
        refine ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun ct => ⟨fun e => let ⟨q, hq, e⟩ := h id b e; no (Option.mem_unique hq hp ▸ e),
          fun sd => ⟨fun id' b' e => ?_, fun y e ne => e.resolve_left fun e => ne (by rw [e])⟩⟩⟩⟩⟩
        rcases e with e | e
        · cases e; exact ⟨_, update_on, by show Past (update p.stage b _ b); rw [update_on]; trivial⟩
        · exact past_staged hp (fun _ => by trivial) (h id' b' e)
      · exact same .done
    · exact same .done
  · simp only [control]
    split
    · rename_i p hp
      split
      · apply quiet
        refine Runs.bind (Runs.each (P := fun _ _ => True) fun n => ?_) fun _ _ => ?_
        · exact Runs.call_bind trivial fun _ => Runs.ite (fun _ => Runs.map (Runs.call trivial)) fun _ => trivial
        · exact fun _ _ => past_staged hp fun _ => by trivial
      · exact same .done
    · exact same .done
  · simp only [control]
    split
    · rename_i p hp
      have next (o st) (h : Past st) : Runs Calm (fun r => ∀ id b, PastIn l id b → PastIn r.2 id b)
        (pure (o, l.staged id p b st) : Code Γ (Said Γ × Ledger Γ)) := fun _ _ => past_staged hp fun _ => h
      split
      · apply quiet
        refine Runs.ite (fun _ => ?_) fun _ _ _ e => e
        refine (calm_rebound ..).bind fun _ _ => Runs.bind (calm_members _ _ fun _ => ⟨trivial, fun _ => trivial⟩) fun _ _ => (calm_steer ..).bind fun _ _ => ?_
        refine Runs.elim (fun _ => next _ .used trivial) fun x _ => Runs.ite (fun _ => ⟨trivial, fun r => ?_⟩) fun _ => next _ .used trivial
        cases r <;> exact next _ _ trivial
      · exact same .done
    · exact same .done
  · simp only [control]
    split
    · rename_i p hp
      split
      · apply quiet
        refine Runs.call_bind trivial fun _ => Runs.bind (calm_members _ _ fun _ => ⟨trivial, fun _ => trivial⟩) fun _ _ =>
          Runs.ite (fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ?_⟩⟩) fun _ => ?_
        all_goals exact fun _ _ => past_staged hp fun _ => by trivial
      · exact same .done
    · exact same .done
/-- **The control layer opens each block once.** -/
theorem abides_outer {α : Type} (U : PieceSet Γ.ρ) (Qa Qs : ℕ) (k : Public) (B : Adversary (scheme Γ) α) (d K) :
    Abides OpensNew opened (fun _ _ => True) (outer U Qa Qs k B d K) ∅ := by
  refine Abides.serve (J := fun (t : Top Γ) (O : Set (Place Γ)) => ∀ y ∈ O, PastIn (t.2 y.2.2) y.1 y.2.1) (fun x t O h => ?_) _ fun _ e => False.elim e
  rcases x with (x | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact ⟨trivial, fun _ => h⟩
  · exact ⟨trivial, fun _ => h⟩
  · simp only [ruling]
    split_ifs
    · refine Abides.bind (Abides.via (f := Inner.act i) (e := fun _ r => r)
        (abides_control k i run x (t.2 i) O fun id b e => h _ e)) fun r O' e y hy => ?_
      by_cases c : y.2.2 = i
      · subst c; show PastIn (update t.2 _ r.2 _) _ _; rw [update_on]; exact e.1 y.1 y.2.1 hy
      · show PastIn (update t.2 _ r.2 _) _ _; rw [update_off c]; exact h y (e.2 y hy c)
    · exact h
  · exact h
  · simp only [ruling]
    split_ifs
    · exact ⟨trivial, fun _ => h⟩
    · exact h

end Glaze.Game.Joined.Sess
