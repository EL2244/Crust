import Common.Ladder.Proof.Each
import Common.Ladder.Statement.Loss
/-! # Many keys -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q Q' α β σ ι : Type} {R : Q → Type} {R' : Q' → Type}

theorem pr_le_sum [Fintype ι] (E : Env Q R) {p : Prog Q R Prop} {p' : ι → Prog Q R Prop}
    (e : ∀ s, win E.answer p s ≤ ∑ i, win E.answer (p' i) s) : E.Pr p ≤ ∑ i, E.Pr (p' i) := by
  unfold Env.Pr
  rw [← ENNReal.toReal_sum fun i _ => law_ne_top E (p' i)]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => law_ne_top E (p' i)) ?_
  simp only [law_true]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact ENNReal.tsum_le_tsum fun s => by rw [← mul_sum]; gcongr; exact e s
theorem win_bind_le_sum [Fintype ι] (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) {f : α → Prog Q R Prop}
    {f' : ι → α → Prog Q R Prop} (s : σ) (e : ∀ a s, win h (f a) s ≤ ∑ i, win h (f' i a) s) :
    win h (p >>= f) s ≤ ∑ i, win h (p >>= f' i) s := by
  simp only [win_bind]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact ENNReal.tsum_le_tsum fun r => by rw [← mul_sum]; gcongr; exact e _ _
theorem win_same {h : (x : Q) → σ → PMF (R x × σ)} {p p' : Prog Q R Prop} (e : Same p p') (s : σ) : win h p s = win h p' s := by
  rw [win, win, e]
theorem serve_bind' (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve k s = p.serve k s >>= fun r => (f r.1).serve k r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p g ih => simp only [bind_def, Prog.bind, Prog.serve] at *; simp only [ih]
  | ask x g ih => simp only [bind_def, Prog.bind, Prog.serve, bind_bind] at *; simp only [ih]

variable (Γ : SigScheme Q R) {G : ℕ}
/-- Calls that are passed on leave the log of the signing oracle as it is. -/
theorem serve_pass (sk : Γ.SK) (p : Prog Q R α) (log) :
    (p.via (Q' := Q ⊕ Bytes) (R' := Two R fun _ => Option Γ.Sig) fun y => call (Sum.inl y)).serve (Γ.oracle sk) log =
      (·, log) <$> p := by
  induction p with
  | ret a => rfl
  | draw p g ih => simp only [Prog.via, Prog.serve, ih]; rfl
  | ask x g ih =>
    show Prog.ask x (fun r => ((g r).via _).serve (Γ.oracle sk) log) = _
    simp only [ih]; rfl

/-- The draw of all keys, with key `g` drawn first. -/
theorem keys_at {κ : PMF β} (g : Fin G) (f : (Fin G → β) → Prog Q R α) :
    Same (sample (each G fun _ => κ) >>= f)
      (sample κ >>= fun x => sample (each G fun _ => κ) >>= fun v => f (update v g x)) := by
  conv_lhs => rw [each_resample _ g]
  exact (Same.sample_bind κ _ f).trans (Same.right _ fun x => Same.sample_map _ _ f)
theorem pub_update (v : Fin G → Γ.PK × Γ.SK) (g : Fin G) (x : Γ.PK × Γ.SK) :
    (fun i => (update v g x i).1) = update (fun i => (v i).1) g x.1 := by
  funext i; by_cases h : i = g
  · subst h; simp
  · simp [update_of_ne h]

theorem nma_many (E : Env Q R) (hk : Γ.keygen.Calls (fun _ => true) 0) (B) :
    nmaMany Γ E B ≤ ∑ g : Fin G, Γ.nma E (atKey Γ g B) := by
  obtain ⟨κ, hκ⟩ := exists_sample hk
  have all : Same (each G fun _ => Γ.keygen) (sample (each G fun _ => κ)) := each_same fun _ => hκ
  let part (g : Fin G) : Prog Q R Prop := sample (each G fun _ => κ) >>= fun k => B (fun i => (k i).1) >>= fun r =>
    if r.1 = g then Γ.verify (k g).1 r.2.1 r.2.2 else pure False
  calc nmaMany Γ E B ≤ ∑ g, E.Pr (part g) := by
        unfold nmaMany
        rw [(all.left _).pr]
        refine pr_le_sum E fun s => win_bind_le_sum _ _ _ fun k s => win_bind_le_sum _ _ _ fun r s => ?_
        refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => zero_le) (mem_univ r.1))
        rw [if_pos rfl]
    _ ≤ _ := sum_le_sum fun g _ => by
        unfold SigScheme.nma atKey
        rw [(keys_at g _).pr, (hκ.left _).pr]
        refine pr_mono E fun s => win_bind_mono _ _ _ fun x _ => ?_
        rw [bind_assoc, win_same (all.left _)]
        refine win_bind_mono _ _ _ fun v _ => ?_
        rw [pub_update, update_self, map_eq_pure_bind, bind_assoc]
        refine win_bind_mono _ _ _ fun r _ => ?_
        split_ifs
        · rw [pure_bind]
        · rw [win_pure]; simp

/-- The signing oracle for many keys, with its list of requests. -/
def manyHost (k : Fin G → Γ.PK × Γ.SK) : (c : Q ⊕ Fin G × Bytes) → List (Fin G × Bytes) →
    Prog Q R (Two R (fun _ => Option Γ.Sig) c × List (Fin G × Bytes))
  | .inl y, l => (·, l) <$> call y
  | .inr x, l => (·, x :: l) <$> Γ.sign (k x.1).2 x.2
/-- Requests for key `g` go to the oracle, and the others are signed here. -/
def route (k : Fin G → Γ.PK × Γ.SK) (g : Fin G) : (c : Q ⊕ Fin G × Bytes) →
    Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (Two R (fun _ => Option Γ.Sig) c)
  | .inl y => call (Sum.inl y)
  | .inr x => if x.1 = g then call (Sum.inr x.2) else (Γ.sign (k x.1).2 x.2).via fun y => call (Sum.inl y)
theorem routed (h : (x : Q) → σ → PMF (R x × σ)) (v : Fin G → Γ.PK × Γ.SK) (g : Fin G) (x : Γ.PK × Γ.SK)
    (p : Prog (Q ⊕ Fin G × Bytes) (Two R fun _ => Option Γ.Sig) α)
    (F : α × List (Fin G × Bytes) → Prog Q R Prop) (F' : α × List (Bytes × Option Γ.Sig) → Prog Q R Prop)
    (hF : ∀ a l log s, (∀ m ∈ log.map Prod.fst, (g, m) ∈ l) → win h (F (a, l)) s ≤ win h (F' (a, log)) s)
    (l log s) (inv : ∀ m ∈ log.map Prod.fst, (g, m) ∈ l) :
    win h (p.serve (manyHost Γ (update v g x)) l >>= F) s ≤ win h ((p.via (route Γ v g)).serve (Γ.oracle x.2) log >>= F') s := by
  induction p generalizing l log s with
  | ret a => exact hF a l log s inv
  | draw p k ih => exact win_bind_mono h (sample p) s fun r _ => ih _ _ _ _ inv
  | ask c k ih =>
    rw [Prog.serve, Prog.via, ← bind_def, ← bind_def, serve_bind', bind_assoc, bind_assoc]
    rcases c with y | ⟨i, m⟩
    · exact win_bind_mono h (call y) s fun r _ => ih _ _ _ _ inv
    · by_cases e : i = g
      · subst e
        have : (route Γ v i (.inr (i, m))).serve (Γ.oracle x.2) log = (fun s => (s, (m, s) :: log)) <$> Γ.sign x.2 m := by
          rw [route, if_pos rfl]; exact bind_ret _
        rw [this, manyHost, update_self, map_eq_pure_bind, map_eq_pure_bind, bind_assoc, bind_assoc]
        refine win_bind_mono h _ s fun r _ => ih _ _ _ _ fun m' hm => ?_
        rcases List.mem_cons.1 hm with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (inv _ hm)
      · rw [route, if_neg e, serve_pass, manyHost, update_of_ne e, map_eq_pure_bind, map_eq_pure_bind, bind_assoc, bind_assoc]
        exact win_bind_mono h _ s fun r _ => ih _ _ _ _ fun m' hm => List.mem_cons_of_mem _ (inv _ hm)

theorem euf_many (E : Env Q R) (hk : Γ.keygen.Calls (fun _ => true) 0) (B : ManyForger Γ G) :
    eufMany Γ E B ≤ ∑ g : Fin G, Γ.euf E (atKeyCma Γ g B) := by
  obtain ⟨κ, hκ⟩ := exists_sample hk
  have all : Same (each G fun _ => Γ.keygen) (sample (each G fun _ => κ)) := each_same fun _ => hκ
  let part (g : Fin G) : Prog Q R Prop := sample (each G fun _ => κ) >>= fun k =>
    (B fun i => (k i).1).serve (manyHost Γ k) [] >>= fun r =>
    if r.1.1 = g then Γ.verify (k g).1 r.1.2.1 r.1.2.2 >>= fun v => pure (v ∧ (g, r.1.2.1) ∉ r.2) else pure False
  calc eufMany Γ E B = E.Pr ((each G fun _ => Γ.keygen) >>= fun k => (B fun i => (k i).1).serve (manyHost Γ k) [] >>= fun r =>
        Γ.verify (k r.1.1).1 r.1.2.1 r.1.2.2 >>= fun v => pure (v ∧ (r.1.1, r.1.2.1) ∉ r.2)) := by
        rfl
    _ ≤ ∑ g, E.Pr (part g) := by
        rw [(all.left _).pr]
        refine pr_le_sum E fun s => win_bind_le_sum _ _ _ fun k s => win_bind_le_sum _ _ _ fun r s => ?_
        refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => zero_le) (mem_univ r.1.1))
        rw [if_pos rfl]
    _ ≤ _ := sum_le_sum fun g _ => by
        have e : ∀ pk, atKeyCma Γ g B pk = ((each G fun _ => Γ.keygen).via fun y => call (Sum.inl y)) >>= fun k =>
            Prod.snd <$> (B (update (fun i => (k i).1) g pk)).via (route Γ k g) := fun pk => rfl
        unfold SigScheme.euf
        rw [(keys_at g _).pr, (hκ.left _).pr]
        refine pr_mono E fun s => win_bind_mono _ _ _ fun x _ => ?_
        rw [e, serve_bind', serve_pass, bind_assoc, map_eq_pure_bind, bind_assoc, win_same (all.left _)]
        refine win_bind_mono _ _ _ fun v _ => ?_
        rw [pure_bind, pub_update, update_self, map_eq_pure_bind, serve_bind', bind_assoc]
        refine routed Γ _ _ _ _ _ _ _ (fun a l log s inv => ?_) _ _ _ (by simp)
        dsimp only
        split_ifs
        · refine win_bind_mono _ (Γ.verify _ _ _) _ fun r _ => ?_
          rw [win_pure, win_pure]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd ⟨h1.1, fun hm => h1.2 (inv _ hm)⟩ h2
          · exact zero_le
          · exact le_rfl
        · rw [win_pure]; simp
theorem manyKeys : ManyKeys := fun _ _ Γ E _ hk => ⟨nma_many Γ E hk, euf_many Γ E hk⟩
end Common.Ladder
