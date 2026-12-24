import Gyre.Engine.Proof.ProgressSets
/-! # The whole trail of each task -/
noncomputable section
namespace Gyre.Engine.Progress
open Common Gyre.Circuit Classical Finset Witness Strong
variable {p : Setup} {α β : Type} {H : Bytes → Out} {E : Rho → Mat} (r : View p → Ext Fq) (m : Bytes)

theorem sums_prefix (τ) (c : Circ Fq α) (k) (n) (hn : c.run.1.length ≤ n) (U : View p) :
    U ++ c.run.1.map .sums <+: (trail r m n (batch τ c k) U).1 := by
  unfold batch
  generalize ([] : List (Claim Fq)) = cs
  induction c generalizing n U cs with
  | ret a => simpa [Circ.run] using trail_prefix r m n _ U
  | ask x c ih =>
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp [Circ.run] at hn; omega⟩
    rw [bySums, trail_some r m rfl, value_eq, Plan.after_eq]
    have e (c' : Circ Fq α) (cs) : (bySums (fun a cs => check τ cs (k a)) c' cs).settle.1 = bySums (fun a cs => check τ cs (k a)) c' cs := by
      cases c' with
      | ret a => unfold bySums check; split <;> rfl
      | ask => rfl
    simp only [Plan.pre, e]
    refine List.IsPrefix.trans (by simp [Circ.run]) (ih x.value n (by simpa [Circ.run] using hn) (U ++ [.sums x.value]) _)
theorem fed_more (φ : Fq → PUnit) (ψ : α → β) (c : Circ Fq α) (l) : fed (c.image φ ψ) (c.run.1 ++ l) = .ret (ψ c.run.2) := by
  induction c with
  | ret a => cases l <;> rfl
  | ask x k ih => exact ih _
theorem to_lock' (τ) (c : Circ Fq α) (k : α → Plan Fq) {d} (hd : Deep (batch τ c k) d) (hc : (c.run.1.map List.length).sum ≤ 16 ^ 6)
    (n : ℕ) (hn : d ≤ n) : .coin 0 ∈ (trail r m n (batch τ c k) []).1 ∨ ∃ V V₀ o j, n - d ≤ j ∧ V = V₀ ++ [.echoed, .shown o] ∧
      trail r m n (batch τ c k) [] = trail r m j (k c.run.2) V ∧ ((batch τ c k).run V).2 = true ∧ ∀ W : View p, ((batch τ c k).run (V ++ W)).1 = ((k c.run.2).run W).1 ∧
        notesBefore (batch τ c k) (V ++ W) = notesBefore (k c.run.2) W := by
  obtain ⟨V, h1, h2, h3⟩ := trail_leads r m (complete τ c k hc) hd (batch_ne_lock _ _ _) []
  have e := h2 (n - V.length)
  rw [Nat.add_sub_cancel' (by omega), List.nil_append] at e
  rcases h3 with h3 | ⟨h3, h4⟩
  · exact .inl (e ▸ (trail_prefix r m _ _ V).subset h3)
  obtain ⟨a, V₀, o, -, e1, e2, -⟩ := (hole_batch τ c).locks k V h3
  obtain ⟨a', -, e3⟩ := batch_after h3
  have e4 : k a' = k c.run.2 := by have := congrArg Prod.fst (e3 []).1; rw [List.append_nil, h4] at this; exact this.symm
  exact .inr ⟨V, V₀, o, n - V.length, by omega, e2, by rw [e, h4], h3.1, fun W => by rw [(e3 W).1, (e3 W).2, e4]; exact ⟨rfl, rfl⟩⟩
theorem trail_key (τ) {k : Material Fq} (hk : (keyPrepare fun i => τ (2944 + i)).run.2 = some k) (n : ℕ) (hn : 23 ≤ n) :
    let c := keygen E τ; let z := trail r m n c []
    .coin 0 ∈ z.1 ∨ ∃ W, z.1 = W ++ [.shown (tVec E k (rhoVec k))] ∧ notesBefore c z.1 = 0 ∧
      (c.run W).1 = .show (tVec E k (rhoVec k)) [] fun o => .store (rhoOf (rhoVec k)) (tOf o) k.s1 := by
  intro c z
  refine (to_lock' r m τ _ (keyRest E) (deep_batch τ (slim_key _) _) ((slim_key _).total.trans (by norm_num)) n (by omega)).imp_right ?_
  rintro ⟨V, -, -, j, hj, -, h1, -, h2⟩
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 + 1 + 1 + 1 := ⟨j - 4, by omega⟩
  rw [hk, keyRest_eq] at h1 h2
  have e : z.1 = V ++ [.echoed, .shown (rhoVec k)] ++ [.shown (tVec E k (rhoVec k))] := by
    rw [show z = _ from h1]; simp [trail, nextEvent, Plan.after]
  refine ⟨_, e, ?_, (h2 _).1⟩
  rw [e, List.append_assoc]; exact (h2 _).2
theorem trail_sign (a : Rho × Mat) (t) (s1 : Vec 5 Fq) (w B : ℕ) (τ) (hB : B ≤ 121) (n : ℕ) (hn : 40 + 4 * B ≤ n) :
    let c := sign gyre H a t s1 w B τ; let z := trail r m n c []; let rs := readyIn (prepareAll gyre a.2 B τ).run.2
    .coin 0 ∈ z.1 ∨ ((prepareAll gyre a.2 B τ).run.1.map .sums <+: z.1 ∧ (c.run z.1).2 = true) ∧
      ((rs = [] ∧ notesBefore c z.1 = 0 ∧ ∃ V₀ o, z.1 = V₀ ++ [.echoed, .shown o]) ∨ ∃ W n' rs', rs' ≠ [] ∧ rs' <:+ rs ∧
        (c.run W).1 = spend gyre H (.of a t) t s1 w (n' + 1) (some m) rs' ∧
        let os := setRuns gyre H (.of a t) t s1 w m rs'
        z.1 = W ++ joined os 2 ∧ z.2 = ((os.find? (2 < ·.length)).map (·.getD 2 [])).getD [] ∧
        (os.find? (2 < ·.length) = none → notesBefore c z.1 = rs.length)) := by
  intro c z rs
  have ec : c = batch τ (prepareAll gyre a.2 B τ) fun left => spend gyre H (.of a t) t s1 w (2 * B) none (readyIn left) := sign_eq ..
  have tot : ((prepareAll gyre a.2 B τ).run.1.map List.length).sum ≤ 16 ^ 6 := by
    refine (together_total _ _).trans ((List.sum_le_card_nsmul _ 138613 fun x hx => ?_).trans ?_)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc
      exact (slim_prepare _ _).total
    · simp only [List.length_map, List.length_range, smul_eq_mul]; omega
  have len : rs.length ≤ B := (List.length_filterMap_le _ _).trans (by
    have := congrArg List.length (together_run_snd gyre.rounds ((List.range B).map fun b => gyre.prepare a.2 fun i => τ (2944 + gyre.len * b + i)))
    simp only [List.length_map, List.length_range] at this
    exact this.le)
  have dp : ∀ (j : ℕ) (cs : List (Circ Fq (Option (gyre.Ready Fq)))), (together true j cs).run.1.length ≤ j := fun j => by
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih =>
      intro cs
      by_cases hc : ∀ c ∈ cs, Ended c
      · rw [together_ended _ _ hc]; exact Nat.zero_le _
      · rw [together_succ _ _ hc]; exact Nat.succ_le_succ (ih _)
  have pre := sums_prefix r m τ (prepareAll gyre a.2 B τ) (fun left => spend gyre H (.of a t) t s1 w (2 * B) none (readyIn left)) n
    ((dp _ _).trans (show 10 ≤ n by omega)) []
  have lk := to_lock' r m τ (prepareAll gyre a.2 B τ) (fun left => spend gyre H (.of a t) t s1 w (2 * B) none (readyIn left))
    (d := 27) (deep_together τ 10 _ _ _) tot n (by omega)
  rw [← ec] at pre lk
  refine lk.imp_right fun ⟨V, V₀, o, j, hj, hV, h1, hl, h2⟩ => ⟨⟨pre, c.locked_mono (by rw [show z = _ from h1]; exact trail_prefix r m j _ V) hl⟩, ?_⟩
  change z = trail r m j (spend gyre H (.of a t) t s1 w (2 * B) none rs) V at h1
  change ∀ W : View p, (c.run (V ++ W)).1 = ((spend gyre H (.of a t) t s1 w (2 * B) none rs).run W).1 ∧
    notesBefore c (V ++ W) = notesBefore (spend gyre H (.of a t) t s1 w (2 * B) none rs) W at h2
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 + 1 := ⟨j - 2, by omega⟩
  by_cases h : rs = []
  · rw [h, spend_nil] at h1 h2
    have e : z.1 = V := by rw [h1]; rfl
    exact .inl ⟨h, by simpa [e, notesBefore] using (h2 []).2, V₀, o, e.trans hV⟩
  have hl := List.length_pos_iff.2 h
  obtain ⟨N, hN⟩ : ∃ i, 2 * B = i + 1 := ⟨2 * B - 1, by omega⟩
  rw [hN, spend_none _ _ _ _ _ _ _ h] at h1 h2
  have st := spend_settle (Γ := gyre) H (.of a t) t s1 w N (some m) rs
  generalize hc' : spend gyre H (.of a t) t s1 w N (some m) rs = c' at st
  have e1 : z = trail r m j c' (V ++ [.message m, .echoed]) := by
    rw [h1, trail_some r m rfl, trail_some r m (e := .echoed) rfl]
    simp only [Plan.after_eq, Plan.pre, Plan.settle, hc', List.append_assoc]
    exact congrArg (trail r m j · _) (congrArg Prod.fst st)
  have e2 (W : View p) : (c.run (V ++ [.message m, .echoed] ++ W)).1 = (c'.run W).1 ∧
      notesBefore c (V ++ [.message m, .echoed] ++ W) = notesBefore c' W := by
    rw [List.append_assoc, (h2 _).1, (h2 _).2]
    have : ((Plan.echo c').after (.echoed : Event p)) = (c', false) := st
    simp [Plan.run_cons, notesBefore, Plan.front, show (Plan.ask fun m => Plan.echo (spend gyre H (.of a t) t s1 w N (some m) rs)).after
      (.message m : Event p) = (.echo c', false) by rw [← hc']; rfl, this]
  rcases trail_spend (H := H) gyreGood rfl r m (.of a t) t s1 w N rs (by omega) j (by omega) (V ++ [.message m, .echoed]) with
    ⟨x, -⟩ | ⟨W, n', rs', x1, x2, x3, x4, x5, x6⟩
  · exact (h x).elim
  rw [hc'] at x3 x4 x5 x6
  refine .inr ⟨V ++ [.message m, .echoed] ++ W, n', rs', x1, x2, (e2 W).1.trans x3, e1 ▸ x4, e1 ▸ x5, fun y => ?_⟩
  rw [e1, x4, List.append_assoc, (e2 _).2]; exact x6 y
end Gyre.Engine.Progress
