import Common.Ladder.Proof.ManyKeys
/-! # Many keys with adaptive corruption -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
variable {Q α σ : Type} {R : Q → Type} (Γ : SigScheme Q R) {G : ℕ}

/-- The log of the game. -/
abbrev OpenLog (G : ℕ) := List (Fin G × Bytes × Option Γ.Sig) × List (Fin G)
/-- Requests for key `g` go to the oracle, and the others are answered here. -/
def routeOpen (k : Fin G → Γ.PK × Γ.SK) (g : Fin G) : (c : (Q ⊕ Fin G × Bytes) ⊕ Fin G) →
    Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (Two (Two R fun _ => Option Γ.Sig) (fun _ => Γ.SK) c)
  | .inl (.inl y) => call (Sum.inl y)
  | .inl (.inr x) => if x.1 = g then call (Sum.inr x.2) else (Γ.sign (k x.1).2 x.2).via fun y => call (Sum.inl y)
  | .inr i => pure (k i).2
variable (h : (x : Q) → σ → PMF (R x × σ)) (g : Fin G)
  (p : Prog ((Q ⊕ Fin G × Bytes) ⊕ Fin G) (Two (Two R fun _ => Option Γ.Sig) fun _ => Γ.SK) α)
theorem win_bind_zero {β : Type} (x : Prog Q R β) {f : β → Prog Q R Prop} (s : σ) (e : ∀ b s, win h (f b) s = 0) :
    win h (x >>= f) s = 0 := by simp only [win_bind, e, mul_zero, tsum_zero]
/-- Once the place is opened, the run is lost. -/
theorem opened_lost (k : Fin G → Γ.PK × Γ.SK) (F : α × OpenLog Γ G → Prog Q R Prop)
    (hF : ∀ a l s, g ∈ l.2 → win h (F (a, l)) s = 0) (l s) (hl : g ∈ l.2) :
    win h (p.serve (openHost Γ k) l >>= F) s = 0 := by
  induction p generalizing l s with
  | ret a => exact hF a l s hl
  | draw p k ih => exact win_bind_zero h (sample p) s fun b s => ih b l s hl
  | ask c f ih =>
    rw [Prog.serve, ← bind_def, bind_assoc]
    rcases c with (y | x) | i
    · exact win_bind_zero h (call y) s fun r s => ih r l s hl
    · rw [openHost, map_eq_pure_bind, bind_assoc]
      exact win_bind_zero h _ s fun r s => ih r _ s hl
    · exact ih _ _ s (List.mem_cons_of_mem _ hl)
theorem routed_open (v : Fin G → Γ.PK × Γ.SK) (x : Γ.PK × Γ.SK)
    (F : α × OpenLog Γ G → Prog Q R Prop) (F' : α × List (Bytes × Option Γ.Sig) → Prog Q R Prop)
    (h0 : ∀ a l s, g ∈ l.2 → win h (F (a, l)) s = 0)
    (hF : ∀ a l log s, (∀ e ∈ log, (g, e) ∈ l.1) → win h (F (a, l)) s ≤ win h (F' (a, log)) s)
    (l log s) (inv : ∀ e ∈ log, (g, e) ∈ l.1) :
    win h (p.serve (openHost Γ (update v g x)) l >>= F) s ≤
      win h ((p.via (routeOpen Γ v g)).serve (Γ.oracle x.2) log >>= F') s := by
  induction p generalizing l log s with
  | ret a => exact hF a l log s inv
  | draw p k ih => exact win_bind_mono h (sample p) s fun r _ => ih _ _ _ _ inv
  | ask c k ih =>
    rw [Prog.serve, Prog.via, ← bind_def, ← bind_def, serve_bind', bind_assoc, bind_assoc]
    rcases c with (y | ⟨i, m⟩) | i
    · exact win_bind_mono h (call y) s fun r _ => ih _ _ _ _ inv
    · by_cases e : i = g
      · subst e
        have : (routeOpen Γ v i (.inl (.inr (i, m)))).serve (Γ.oracle x.2) log =
            (fun s => (s, (m, s) :: log)) <$> Γ.sign x.2 m := by
          rw [routeOpen, if_pos rfl]; exact bind_ret _
        rw [this, openHost, update_self, map_eq_pure_bind, map_eq_pure_bind, bind_assoc, bind_assoc]
        refine win_bind_mono h _ s fun r _ => ih _ _ _ _ fun m' hm => ?_
        rcases List.mem_cons.1 hm with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (inv _ hm)
      · rw [routeOpen, if_neg e, serve_pass, openHost, update_of_ne e, map_eq_pure_bind, map_eq_pure_bind, bind_assoc, bind_assoc]
        exact win_bind_mono h _ s fun r _ => ih _ _ _ _ fun m' hm => List.mem_cons_of_mem _ (inv _ hm)
    · by_cases e : i = g
      · subst e
        exact (opened_lost Γ h i (k _) _ F h0 (l.1, i :: l.2) s List.mem_cons_self).le.trans zero_le
      · rw [openHost, update_of_ne e]
        exact ih _ (l.1, i :: l.2) log s inv
theorem open_many (E : Env Q R) (hk : Γ.keygen.Calls (fun _ => true) 0) (B : OpenForger Γ G)
    (new : Fin G → Bytes → Γ.Sig → List (Fin G × Bytes × Option Γ.Sig) → Prop)
    (new' : Bytes → Γ.Sig → List (Bytes × Option Γ.Sig) → Prop)
    (hn : ∀ g m s l log, (∀ e ∈ log, (g, e) ∈ l) → new g m s l → new' m s log) :
    E.Pr ((each G fun _ => Γ.keygen) >>= fun k => (B fun i => (k i).1).serve (openHost Γ k) ([], []) >>= fun r =>
      Γ.verify (k r.1.1).1 r.1.2.1 r.1.2.2 >>= fun v => pure (v ∧ r.1.1 ∉ r.2.2 ∧ new r.1.1 r.1.2.1 r.1.2.2 r.2.1)) ≤
    ∑ g, E.Pr (Γ.keygen >>= fun k => (atKeyOpen Γ g B k.1).serve (Γ.oracle k.2) [] >>= fun r =>
      Γ.verify k.1 r.1.1 r.1.2 >>= fun v => pure (v ∧ new' r.1.1 r.1.2 r.2)) := by
  obtain ⟨κ, hκ⟩ := exists_sample hk
  have all : Same (each G fun _ => Γ.keygen) (sample (each G fun _ => κ)) := each_same fun _ => hκ
  let part (g : Fin G) : Prog Q R Prop := sample (each G fun _ => κ) >>= fun k =>
    (B fun i => (k i).1).serve (openHost Γ k) ([], []) >>= fun r =>
    if r.1.1 = g then Γ.verify (k g).1 r.1.2.1 r.1.2.2 >>= fun v => pure (v ∧ g ∉ r.2.2 ∧ new g r.1.2.1 r.1.2.2 r.2.1)
    else pure False
  calc _ ≤ ∑ g, E.Pr (part g) := by
        rw [(all.left _).pr]
        refine pr_le_sum E fun s => win_bind_le_sum _ _ _ fun k s => win_bind_le_sum _ _ _ fun r s => ?_
        refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => zero_le) (mem_univ r.1.1))
        rw [if_pos rfl]
    _ ≤ _ := sum_le_sum fun g _ => by
        have e : ∀ pk, atKeyOpen Γ g B pk = ((each G fun _ => Γ.keygen).via fun y => call (Sum.inl y)) >>= fun k =>
            Prod.snd <$> (B (update (fun i => (k i).1) g pk)).via (routeOpen Γ k g) := fun pk => rfl
        rw [(keys_at g _).pr, (hκ.left _).pr]
        refine pr_mono E fun s => win_bind_mono _ _ _ fun x _ => ?_
        rw [e, serve_bind', serve_pass, bind_assoc, map_eq_pure_bind, bind_assoc, win_same (all.left _)]
        refine win_bind_mono _ _ _ fun v _ => ?_
        rw [pure_bind, pub_update, update_self, map_eq_pure_bind, serve_bind', bind_assoc]
        refine routed_open Γ _ _ _ _ _ _ _ (fun a l s hl => ?_) (fun a l log s inv => ?_) _ _ _ (by simp)
        · dsimp only
          split_ifs
          · exact win_bind_zero _ _ _ fun b s => by rw [win_pure, if_neg fun h => h.2.1 hl]
          · rw [win_pure, if_neg id]
        · dsimp only
          split_ifs
          · refine win_bind_mono _ (Γ.verify _ _ _) _ fun r _ => ?_
            rw [win_pure, win_pure]
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd ⟨h1.1, hn _ _ _ _ _ inv h1.2.2⟩ h2
            · exact zero_le
            · exact le_rfl
          · rw [win_pure]; simp
theorem manyKeysOpen : ManyKeysOpen := fun _ _ Γ E _ B hk =>
  ⟨open_many Γ E hk B (fun g m _ l => ∀ a, (g, m, a) ∉ l) (fun m _ log => m ∉ log.map Prod.fst) fun g m s l log inv h hm => by
      obtain ⟨⟨m', a⟩, he, rfl⟩ := List.mem_map.1 hm; exact h a (inv _ he),
    open_many Γ E hk B (fun g m s l => (g, m, some s) ∉ l) (fun m s log => (m, some s) ∉ log) fun g m s l log inv h hm =>
      h (inv _ hm)⟩
end Common.Ladder
