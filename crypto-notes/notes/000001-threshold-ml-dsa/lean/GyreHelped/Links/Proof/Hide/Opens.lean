import GyreHelped.Links.Proof.Hide.OpensStep
/-! # The real links on the ideal KEM are the symbolic service at the real inputs -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key} {z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)} {ρ : Ix N → Key} {b : Ends N κ × List N.R} {u : SBook N κ} {v : Val N}

theorem step_use (h : Rel z ρ b u v) (r me p out y) : Steps z ρ (.use r me p out y) b u v := by
  obtain ⟨bk, l⟩ := u
  simp only [Steps, real, sym]
  rcases h.key r me p (.inl y) with ⟨e, e'⟩ | ⟨k, e', e⟩
  · rw [e, e']; exact Twin.pure ⟨rfl, h⟩
  by_cases hh : p ∈ N.honest <;> simp only [hh, ↓reduceIte] at e <;> rw [e, e'] <;> cases out <;> simp only [Option.elim, hh, ↓reduceIte, Bool.false_eq_true]
  · exact (Twin.use _ r p me y).map fun _ _ _ q => ⟨q.1, q.2 ▸ h.same rfl⟩
  · exact (Twin.use _ r me p y).map fun _ _ _ q => ⟨q.1, q.2 ▸ h.same rfl⟩
  · exact (Twin.pub _ _).map fun _ _ _ q => ⟨q.1, q.2 ▸ h⟩
  · exact (Twin.pub _ _).map fun _ _ _ q => ⟨q.1, q.2 ▸ h⟩
theorem step_tag (h : Rel z ρ b u v) (r me p t) : Steps z ρ (.tag r me p t) b u v := by
  obtain ⟨bk, l⟩ := u
  simp only [Steps, real, sym]
  rcases h.key r me p (.inr t) with ⟨e, e'⟩ | ⟨k, e', e⟩
  · rw [e, e']; exact Twin.pure ⟨rfl, h⟩
  by_cases hh : p ∈ N.honest <;> simp only [hh, ↓reduceIte] at e <;> rw [e, e'] <;> simp only [Option.elim, hh, ↓reduceIte]
  · exact (Twin.tag _ r me p t).map fun _ _ _ q => ⟨q.1, q.2 ▸ h.same rfl⟩
  · exact (Twin.pub _ _).map fun _ _ _ q => ⟨q.1, q.2 ▸ h⟩
theorem step_test (h : Rel z ρ b u v) (r me S t τ) : Steps z ρ (.test r me S t τ) b u v := by
  obtain ⟨bk, l⟩ := u
  simp only [Steps, real, sym]
  refine Twin.ite' ?_ ?_ (Twin.pure ⟨rfl, h⟩)
  · have := h.2 r me
    revert this; dsimp only; generalize b.1 r me = e; generalize bk.ends r me = e'
    cases e <;> cases e' <;> simp [EndRel]
  refine Twin.bind (Twin.eachOf_still (Q := fun _ (y y' : Key) => y = y') fun p => ?_) fun y y' v' q => ?_
  · refine Twin.ite (fun _ => ?_) fun _ => Twin.pure ⟨rfl, rfl⟩
    rcases h.key r me p (.inr (t p)) with ⟨e, e'⟩ | ⟨k, e', e⟩
    · rw [e, e']; exact Twin.pure ⟨rfl, rfl⟩
    by_cases hh : p ∈ N.honest <;> simp only [hh, ↓reduceIte] at e <;> rw [e, e'] <;> simp only [Option.elim, hh, ↓reduceIte]
    · rw [tested, if_pos (Or.inr rfl)]
      exact (Twin.tag _ r p me (t p)).mapR fun _ _ _ q => q
    · exact Twin.pub _ _
  · obtain ⟨q, rfl⟩ := q
    obtain rfl : y = y' := funext q
    exact Twin.pure ⟨by simp, h.same rfl⟩
theorem step_nonce (hm : N.honest ⊆ N.members) (h : Rel z ρ b u v) (r me x) : Steps z ρ (.nonce r me x) b u v := by
  obtain ⟨bk, l⟩ := u
  have hr := h.2 r me
  simp only [Steps, real, sym]
  generalize b.1 r me = e at hr ⊢; generalize bk.ends r me = e' at hr ⊢
  cases e <;> cases e' <;> first | exact hr.elim | exact Twin.pure ⟨rfl, h⟩ | skip
  rename_i la k la' k'
  have e : la me = ρ (seedIx r false me) := by rw [(hr.2 me (hm hr.1)).1, keyVal, if_pos hr.1, if_pos rfl]
  simp only [↓reduceIte]
  rw [e]
  refine (Twin.sample _).bind fun s s' v' q => ?_
  obtain ⟨rfl, rfl⟩ := q
  exact (Twin.nonce (.var (seedIx r false me)) me s _ x).map fun _ _ _ q => ⟨q.1, q.2 ▸ h.same rfl⟩
theorem steps (hm : N.honest ⊆ N.members) (hρ : ∀ x, ρ (.inl x) = z.uniform x) (x) (h : Rel z ρ b u v) : Steps z ρ x b u v := by
  cases x with
  | first => exact step_first h _ _ _
  | second => exact step_second hρ h _ _ _ _
  | third => exact step_third hρ h _ _ _ _
  | raw x => exact (Twin.pub x true).map fun _ _ _ q => ⟨q.1, q.2 ▸ h⟩
  | use => exact step_use h _ _ _ _ _
  | tag => exact step_tag h _ _ _ _
  | test => exact step_test h _ _ _ _ _
  | nonce => exact step_nonce hm h _ _ _

/-- A program over the KEM and the oracle, with the oracle aside and the ideal KEM below. -/
theorem aside_ideal {α σ : Type} (g : (x : Empty) → σ → PMF (Nil x × σ)) (s : σ) (c : Code N κ Slots.n α) (T : RawTab N κ) (F : α → ℝ≥0∞) :
    mean (lawWith g ((c.serve (keeps Raw.law) T).via (Kem.ideal N.host z)) s) (fun r => F r.1.1) =
      mean (lawWith (hostR z) c T) fun r => F r.1 := by
  induction c using Prog.induction_do generalizing T with
  | hp a => simp [mean_lawWith_pure]
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, via_bind, via_sample, mean_lawWith_sample_seq, ih]
  | hc x k ih =>
    rw [serve_seq, serve_call, via_bind, mean_lawWith_call_seq]
    cases x with
    | inl q => simp only [keeps, via_map, via_call, ideal_eq, map_pure, pure_bind, hostR, mean_pure, ih]
    | inr x =>
      simp only [keeps, hostR]
      cases e : T x with
      | some w => simp only [via_pure, pure_bind, ro_some _ e, mean_pure, ih]
      | none => simp only [via_map, via_sample, bind_map_left, mean_lawWith_sample_seq, ro_none _ e, mean_map, ih]
/-- The private seeds by run, kind and party. -/
def ownEquiv (N : Net) : (N.R × Bool × N.P → Key) ≃ (N.R → N.P → Key × Key) where
  toFun o r a := (o (r, false, a), o (r, true, a))
  invFun w x := if x.2.1 then (w x.1 x.2.2).2 else (w x.1 x.2.2).1
  left_inv o := by funext ⟨r, f, a⟩; cases f <;> rfl
  right_inv w := rfl

theorem opens : Opens := fun N κ B hm => by
  rw [Kem.chance, Env.pr_eq_mean]
  refine congrArg _ ?_
  simp only [Env.closed, Env.fixed, mean_pure, mean_lawWith_sample_seq, if_true]
  refine mean_congr _ fun z _ => ?_
  simp only [onKem, via_bind, via_sample, mean_lawWith_sample_seq]
  rw [← mean_unif_congr (ownEquiv N)]
  refine mean_congr _ fun o _ => ?_
  rw [aside, via_map, mean_lawWith_map]
  refine (aside_ideal _ _ _ _ ind).trans ?_
  rw [mean_lawWith_map, run₁, ← mean_lawWith_serve (ψ := fun r => ind r.1.1)]
  exact Twin.serve (z := z) (ρ := Sum.elim z.uniform o) (Rel := Rel z (Sum.elim z.uniform o))
    (fun x s t v h => steps hm (fun _ => rfl) x h) _ (s := (fun _ _ => .idle, [])) (t := (.empty, [])) (v := 0) ⟨rfl, fun _ _ => trivial⟩ _ _ _ fun a b v' T' q => by rw [q]
end GyreHelped.Links.Hide
