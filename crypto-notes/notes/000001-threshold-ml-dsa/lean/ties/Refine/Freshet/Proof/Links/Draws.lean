import Refine.Freshet.Proof.Links.Sim
import Refine.Freshet.Proof.Carry.Public
/-! # From the seeds of G to uniform draws -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Common Rust Spec Prepare Classical Function
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono leaves_serve_inv)
open scoped ENNReal
variable [Lock] {Y : Setting} {Q σ α : Type} {R : Q → Type} (E : Env Q R) (B : User Y Q R Unit)

def expanded (rest : Bytes) : Prog Q R (Val Y) := (expand Y · rest) <$> sample (unif _)
/-- The chance of a break if draw c comes from get c. -/
def under' (get : ℕ → Bytes → Prog Q R (Val Y)) : ℝ≥0∞ := mean E.start fun e => ends E.answer B (onto (drawn get)) (.start, []) e (·.1.Broken)
def mix (k : ℕ) : ℕ → Bytes → Prog Q R (Val Y) := fun c rest => if c < k then ideal c rest else expanded rest
variable {get get' : ℕ → Bytes → Prog Q R (Val Y)}
theorem drawn_len (x : Q ⊕ Call Y) (u : Drawing Y) : Leaves (fun r => u.2.length ≤ r.2.2.length ∧ r.2.2.length ≤ u.2.length + (Call.draws x).toNat) (onto (drawn get) x u) := by
  obtain ⟨v, L⟩ := u
  rcases x with z | x
  · exact leaves_map _ fun _ => ⟨le_rfl, le_rfl⟩
  cases x <;> try exact leaves_map _ fun _ => ⟨le_rfl, le_rfl⟩
  · exact leaves_map _ fun _ => by simp [Call.draws]
  · simp only [onto, drawn]; split
    · exact ⟨le_rfl, Nat.le_add_right ..⟩
    · exact leaves_map _ fun _ => by simp [Call.draws]
theorem drawn_congr (x : Q ⊕ Call Y) (u : Drawing Y) (h : Call.draws x = true → get u.2.length = get' u.2.length) : onto (drawn get) x u = onto (drawn get') x u := by
  obtain ⟨v, L⟩ := u
  rcases x with z | x
  · rfl
  cases x <;> first | rfl | simp only [onto, drawn, h rfl]
omit [Lock] in
theorem budget {X : Type} {V : X → Type} {h h' : (x : X) → σ → Prog Q R (V x × σ)} {len : σ → ℕ} {o : X → Bool} {D : ℕ}
    (e : ∀ x s, len s + (o x).toNat ≤ D → h x s = h' x s) (up : ∀ x s, Leaves (fun r => len r.2 ≤ len s + (o x).toNat) (h' x s))
    (p : Prog X V α) {n} (hp : p.Calls o n) {s} (hs : len s + n ≤ D) : p.serve h s = p.serve h' s ∧ Leaves (fun r => len r.2 ≤ D) (p.serve h' s) := by
  induction p generalizing n s with
  | ret a => exact ⟨rfl, show len s ≤ D by omega⟩
  | draw l k ih => exact ⟨congrArg _ (funext fun b => (ih b (hp b) hs).1), fun b => (ih b (hp b) hs).2⟩
  | ask x k ih =>
    have := hp.1
    refine ⟨?_, leaves_bind (up x s) fun r c => (ih r.1 (hp.2 _) (by omega)).2⟩
    show (h x s).bind _ = (h' x s).bind _
    rw [e x s (by omega)]
    exact Whole.bind_congr' _ (up x s) fun r c => (ih r.1 (hp.2 _) (by omega)).1
theorem breaks_le : ENNReal.ofReal (breaks E B) ≤ under' E B (mix 0) := by
  rw [breaks, pr_ends]
  refine mean_mono _ fun e _ => ends_run (s := Vault.start) (t := (Vault.start, [])) (I := fun v (u : Drawing Y) => u.1 = v) (Won := fun _ => False) (fun _ _ => False.elim) (fun _ => False.elim) ?_
    (fun _ _ e => e ▸ id) B rfl e
  rintro (z | x) _ ⟨v, L⟩ rfl
  · exact Sim.both _ fun _ => .inr ⟨rfl, rfl⟩
  rcases x.kinds with o | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · rw [opened, onto, drawn_plain o, ← id_map (vault x _)]
    conv => enter [3]; rw [id_map]
    exact Sim.both _ fun _ => .inr ⟨rfl, rfl⟩
  · simp only [opened, vault, onto, drawn, mix, Nat.not_lt_zero, if_false, expanded, Functor.map_map]
    exact Sim.both _ fun _ => .inr ⟨rfl, rfl⟩
  · simp only [opened, vault, onto, drawn, mix, Nat.not_lt_zero, if_false, expanded, Functor.map_map, expand, fun s x => ofFn_fix 64 (bytesG Y.O s x 64) List.length_ofFn]
    split
    · exact Sim.pure (.inr ⟨rfl, rfl⟩)
    · exact Sim.both _ fun _ => .inr ⟨rfl, rfl⟩
theorem drawn_serve {Q' τ : Type} {R' : Q' → Type} (get : ℕ → Bytes → Prog Q' R' (Val Y)) (k : (z : Q') → τ → Prog Q R (R' z × τ)) (x u t)
    (h : ∀ rest, (get u.2.length rest).serve k t = (·, t) <$> get' u.2.length rest) : (drawn get x u).serve k t = (·, t) <$> drawn get' x u := by
  obtain ⟨v, L⟩ := u
  rcases x.kinds with o | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · rw [drawn_plain o, drawn_plain o, serve_map, vault_serve, Functor.map_map, Functor.map_map]
  · simp only [drawn, serve_map, h, Functor.map_map]
  · simp only [drawn]; split
    · rfl
    · simp only [serve_map, h, Functor.map_map]
omit [Lock] in
theorem gap (a b : ℝ) (h : 0 ≤ b) : ENNReal.ofReal a ≤ .ofReal b + .ofReal |a - b| := by
  rw [← ENNReal.ofReal_add h (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 (le_abs_self _))
theorem hop (k : ℕ) : under' E B (mix k) ≤ under' E B (mix (k + 1)) + .ofReal |prf E (fun d x => pure (expand Y d x)) (toDraw B k)| := by
  let at' (d : Dig) : ℕ → Bytes → Prog Q R (Val Y) := fun c rest => if c < k then ideal c rest else if c = k then pure (expand Y d rest) else expanded rest
  have real (w : Dig → (x : Q ⊕ Bytes) → Prog Q R (Two R (fun _ => Val Y) x)) (h1 : ∀ d y, w d (.inl y) = call y) (h2 : ∀ d x, w d (.inr x) = pure (expand Y d x)) :
      under' E B (mix k) ≤ .ofReal (E.Pr (sample (unif Dig) >>= fun d => (toDraw B k).via (w d))) := by
    have e (d : Dig) : (toDraw B k).via (w d) =
        (fun r => r.2.1.Broken) <$> B.serve (onto (drawn (at' d))) (.start, []) := by
      rw [toDraw, Common.via_map, via_serve]
      refine congrArg (fun h => _ <$> B.serve h _) (funext₂ fun x ⟨v, L⟩ => ?_)
      rcases x with z | x
      · simp only [beside, onto, Common.via_map, via_call, h1]
      have vv (x) : (vault x v : Prog (Q ⊕ Bytes) (Two R fun _ => Val Y) _).via (w d) = (vault x v : Prog Q R _) := by
        cases x <;> simp only [vault] <;> first | rfl | (split <;> rfl)
      rcases x.kinds with o | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
      · rw [beside, onto, drawn_plain o, drawn_plain o, Common.via_map, vv]
      all_goals simp only [beside, onto, drawn, Common.via_map, at', via_ite, via_call, via_pure, via_sample, ideal, expanded, h2]
    simp only [e, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind, Env.mean_law, mean_lawWith_map]
    rw [mean_comm, under']
    refine mean_mono _ fun e _ => ends_early (μ := unif Dig) (h' := fun d => onto (drawn (at' d))) (A' := fun _ u => u.1.Broken) (Pre := fun s t => s = t ∧ s.2.length ≤ k) (Post := fun _ s t => s = t ∧ k < s.2.length) (Won := fun _ _ => False)
      (fun _ _ _ => False.elim) (fun _ _ => False.elim) ?_ (fun _ _ _ e => e.1 ▸ id) ?_ (fun _ _ e c _ => e.1 ▸ c) B ⟨rfl, Nat.zero_le _⟩ e
    · rintro d x u _ ⟨rfl, lt⟩
      rw [drawn_congr (get' := at' d) x u fun _ => by funext r; simp only [mix, at', if_neg lt.not_gt, if_neg lt.ne']]
      exact fun ε g e => (Top.coupled_self _).mono (fun r _ ⟨c, hr⟩ => c ▸ ⟨.inr ⟨rfl, rfl, lt.trans_le (mem_leaves (drawn_len x u) g e r hr).1⟩, rfl⟩) le_rfl le_rfl
    · rintro x u _ ⟨rfl, le⟩
      by_cases c : Call.draws x = true ∧ u.2.length = k
      swap
      · refine .inl ⟨_, fun d => drawn_congr (get' := mix k) x u fun o => ?_, fun ε g e => (Top.coupled_self _).mono (fun r _ ⟨d, hr⟩ => d ▸ ⟨⟨rfl, rfl, ?_⟩, rfl⟩) le_rfl le_rfl⟩
        · funext r; simp only [mix, at', if_pos (le.lt_of_ne fun d => c ⟨o, d⟩)]
        · have := (mem_leaves (drawn_len x u) g e r hr).2
          cases o : Call.draws x <;> simp only [o, Bool.toNat_false, Bool.toNat_true, true_and] at this c <;> omega
      obtain ⟨v, L⟩ := u
      obtain ⟨o, rfl⟩ := c
      rcases x with z | x
      · cases o
      cases x <;> try cases o
      · refine .inr ?_
        simp only [onto, drawn, mix, at', lt_irrefl, if_false, if_true, expanded, Functor.map_map, map_pure]
        exact Sim.both _ fun _ => .inr ⟨rfl, rfl, by simp⟩
      · simp only [onto, drawn, mix, at', lt_irrefl, if_false, if_true, expanded, Functor.map_map]
        split
        · exact .inl ⟨_, fun _ => rfl, Sim.pure ⟨rfl, rfl, le_rfl⟩⟩
        · exact .inr (Sim.both _ fun _ => .inr ⟨rfl, rfl, by simp⟩)
  have idl : ENNReal.ofReal (E.Pr (aside (fun _ => unif (Val Y)) (toDraw B k))) ≤ under' E B (mix (k + 1)) := by
    rw [aside, toDraw, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
    refine (pr_ends E B _ _ fun u : Drawing Y × (Bytes → Option (Val Y)) => u.1.1.Broken).trans_le (mean_mono _ fun e _ =>
      ends_run (I := fun s t => s.1 = t ∧ (t.2.length ≤ k → s.2 = fun _ => none)) (Won := fun _ => False) (fun _ _ => False.elim) (fun _ => False.elim) ?_
        (fun _ _ e => e.1 ▸ id) B ⟨rfl, fun _ => rfl⟩ e)
    rintro (z | x) ⟨u, T⟩ _ ⟨rfl, hT⟩
    · simp only [beside, onto, serve_map, serve_call, keeps, Functor.map_map]
      exact Sim.both _ fun _ => .inr ⟨rfl, rfl, hT⟩
    by_cases c : u.2.length = k
    swap
    · rw [beside, drawn_serve (get' := mix (k + 1)) _ _ _ _ _ fun rest => by
        simp only [mix, if_neg c]
        by_cases d : u.2.length < k
        · rw [if_pos d, if_pos (by omega)]; rfl
        · rw [if_neg d, if_neg (by omega)]; rfl, Functor.map_map, ← id_map (onto _ _ _)]
      exact fun ε g e => by
        rw [lawWith_map, lawWith_map]
        exact ((Top.coupled_self _).mono (fun r _ ⟨d, hr⟩ => d ▸ ⟨.inr ⟨rfl, rfl, fun le => hT ((mem_leaves (drawn_len (.inr x) u) g e r hr).1.trans le)⟩, rfl⟩) le_rfl le_rfl).map
    obtain ⟨v, L⟩ := u
    cases hT c.le
    subst c
    rcases x.kinds with o | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
    · rw [beside, onto, drawn_plain o, drawn_plain o, serve_map, vault_serve, Functor.map_map, Functor.map_map]
      exact Sim.both _ fun _ => .inr ⟨rfl, rfl, fun _ => rfl⟩
    · simp only [beside, onto, drawn, mix, lt_irrefl, if_false, if_true, serve_map, serve_call, keeps, Functor.map_map, Nat.lt_succ_self, ideal]
      exact Sim.both _ fun _ => .inr ⟨rfl, rfl, by simp⟩
    · simp only [beside, onto, drawn, mix, lt_irrefl, if_false, if_true, Nat.lt_succ_self, ideal]
      split
      · exact Sim.pure (.inr ⟨rfl, rfl, fun _ => rfl⟩)
      · simp only [serve_map, serve_call, keeps, Functor.map_map]
        exact Sim.both _ fun _ => .inr ⟨rfl, rfl, by simp⟩
  rw [prf]
  exact le_trans (real _ (fun _ _ => rfl) fun _ _ => rfl) (le_trans (gap _ _ (Env.pr_nonneg _ _)) (add_le_add idl le_rfl))
theorem draws_le {D : ℕ} (h : B.Calls Call.draws D) : ENNReal.ofReal (breaks E B) ≤
    under' E B ideal + ∑ j ∈ Finset.range D, .ofReal |prf E (fun d x => pure (expand Y d x)) (toDraw B j)| := by
  have all (k) : under' E B (mix 0) ≤ under' E B (mix k) + ∑ j ∈ Finset.range k, .ofReal |prf E (fun d x => pure (expand Y d x)) (toDraw B j)| := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_comm _ (ENNReal.ofReal _), ← add_assoc]; exact ih.trans (add_le_add (hop E B k) le_rfl)
  refine (breaks_le E B).trans ((all D).trans_eq (congrArg (· + _) ?_))
  simp only [under', ends]
  rw [(budget (len := fun u : Drawing Y => u.2.length) (D := D) (fun x u c => drawn_congr (get' := ideal) x u fun o => by
    funext r; rw [o] at c; exact if_pos c) (fun x u => leaves_mono (drawn_len x u) fun _ c => c.2) B h (by simp)).1]

end Refine.Freshet.Whole.Links
