import Ml87.Nilas.Proof.UDefersStep
import Ml87.ShortLived.Proof.Until
-- A copy of `Nilas.Proof.UDefersEnd` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step C: `Nilas.U.Defers` -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal

/-! ## A simulation with the left state drawn from a law -/
section
variable {Q α σ ω : Type} {R : Q → Type}
/-- The left game's value averaged over a family of states is at most the right game's, if each move keeps that, the
left game is lost from bad states, and the states in which the right game is settled are handled whole. -/
theorem val_mix {hL hR : (x : Q) → σ → PMF (R x × σ)} {finL finR : α → σ → ℝ≥0∞}
    (Rel : (ω → σ) → PMF ω → σ → Prop) (settled : σ → Prop) (bad : σ → Prop)
    (stay : ∀ x s, bad s → ∀ r ∈ (hL x s).support, bad r.2) (lost : ∀ a s, bad s → finL a s = 0)
    (settle : ∀ (p : Prog Q R α) sf μ t, Rel sf μ t → settled t → mean μ (fun o => val hL finL p (sf o)) ≤ val hR finR p t)
    (step : ∀ x sf μ t (F F' : R x × σ → ℝ≥0∞), Rel sf μ t → ¬ settled t → (∀ r s', bad s' → F (r, s') = 0) →
      (∀ r sf' μ' t', Rel sf' μ' t' → mean μ' (fun o => F (r, sf' o)) ≤ F' (r, t')) →
      mean μ (fun o => avg (hL x (sf o)) F) ≤ avg (hR x t) F')
    (last : ∀ a sf μ t, Rel sf μ t → ¬ settled t → mean μ (fun o => finL a (sf o)) ≤ finR a t) (p : Prog Q R α) :
    ∀ sf μ t, Rel sf μ t → mean μ (fun o => val hL finL p (sf o)) ≤ val hR finR p t := by
  induction p with
  | ret a =>
    intro sf μ t e
    by_cases st : settled t
    · exact settle _ sf μ t e st
    · simp only [val_ret]; exact last a sf μ t e st
  | draw q k ih =>
    intro sf μ t e
    by_cases st : settled t
    · exact settle _ sf μ t e st
    · simp only [val_draw, Common.avg_eq_mean]
      rw [mean_comm]
      exact mean_mono _ fun b _ => ih b sf μ t e
  | ask x k ih =>
    intro sf μ t e
    by_cases st : settled t
    · exact settle _ sf μ t e st
    · simp only [val_ask]
      exact step x sf μ t _ _ e st (fun r s' b => val_zero bad stay lost _ s' b) fun r sf' μ' t' e' => ih r sf' μ' t' e'
end

/-! ## Once the flag is not fair the verdict is fixed -/
section
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} (W : Widths) (γ : (z : All P I) → All.Ans P I z) (s : ℕ)
/-- A move keeps a clash and the group. -/
theorem keeps_clash (J) (pick start : ℕ) (x : Move P I) (d : Desk P I U) (hc : d.flag = .clash) (ok : d.ClashOk) :
    Leaves (fun y => y.2.flag = .clash ∧ y.2.grp = d.grp ∧ y.2.ClashOk) (host P I J pick start x d) := by
  have nf : d.flag ≠ .fair := by rw [hc]; exact nofun
  by_cases c : Move.isOffer' x
  · cases x with
    | offer p L i =>
      refine ((made_host J pick start p L i d).and (clashOk_host J pick start _ d ok)).mono fun y ⟨⟨f, h⟩, k⟩ => ?_
      refine ⟨(f nf).trans hc, ?_, k⟩
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (ok hc)
      split_ifs at h with o o'
      · rw [hg] at o'; cases o'.1
      · exact h.2
      · exact h.2.2
    | _ => exact c.elim
  · exact ((calm_host J pick start x c d).and (clashOk_host J pick start x d ok)).mono fun y hk =>
      ⟨(hk.1.2.2 nf).trans hc, hk.1.2.1, hk.2⟩
/-- The verdict's chance once the flag is a clash. -/
def fixedVerdict (n : ℕ) (d : Desk P I U) : ℝ≥0∞ := if ∃ g ∈ groups n, d.grp = some g then 1 else 0
theorem verdict_clash (n : ℕ) (o : Output I) (e : Desk P I U × Signers P) (hc : e.1.flag = .clash) :
    fixed γ (endAt P I U W n s o e) true = fixedVerdict n e.1 := by
  have hl : Leaves (fun r => (r.1.1 ↔ ∃ g ∈ groups n, e.1.grp = some g)) (below P I U W s (last P I n o e.1) e.2) := by
    unfold below
    refine leaves_out (E := fun r : Prop × ℕ × Bytes × List Sig => (r.1 ↔ ∃ g ∈ groups n, e.1.grp = some g)) ?_ _ e.2
    unfold last
    exact leaves_seq _ fun _ => leaves_seq _ fun _ => by
      show ((∃ g ∈ groups n, e.1.grp = some g) ∧ (e.1.flag = .clash ∨ _)) ↔ _
      rw [hc]; simp
  unfold endAt
  rw [← bind_pure_comp, fixed_bind, bind_true]
  have ev : ∀ r ∈ (fixed γ (below P I U W s (last P I n o e.1) e.2)).support,
      (fixed γ (pure (decide r.1.1) : Prog (All P I) (All.Ans P I) Bool)) true = fixedVerdict n e.1 := fun r hr => by
    have := fixed_leaves γ hl r hr
    show (PMF.pure (decide r.1.1)) true = _
    unfold fixedVerdict
    by_cases c : ∃ g ∈ groups n, e.1.grp = some g
    · rw [if_pos c, decide_eq_true (this.2 c)]; simp
    · rw [if_neg c, decide_eq_false (fun h => c (this.1 h))]; simp
  rw [Common.avg_eq_mean, mean_congr_on ev]
  exact avg_const _ _
theorem val_clash (J : Set (Handle P U)) (pick start n : ℕ) (p : Prog (Move P I) Move.Reply (Output I)) :
    ∀ e : Desk P I U × Signers P, e.1.flag = .clash → e.1.ClashOk →
      val (fun x e => fixed γ (stepAt P I U W J pick start s x e)) (fun o e => fixed γ (endAt P I U W n s o e) true) p e =
        fixedVerdict n e.1 := by
  induction p with
  | ret o => intro e hc _; rw [val_ret]; exact verdict_clash W γ s n o e hc
  | draw q k ih => intro e hc ok; rw [val_draw]; simp only [ih _ e hc ok]; exact avg_const _ _
  | ask x k ih =>
    intro e hc ok
    rw [val_ask, Common.avg_eq_mean]
    have hl : Leaves (fun y : x.Reply × Desk P I U × Signers P => y.2.1.flag = .clash ∧ y.2.1.grp = e.1.grp ∧ y.2.1.ClashOk)
        (stepAt P I U W J pick start s x e) := by
      unfold stepAt below
      exact Leaves.map _ (leaves_out (E := fun y : x.Reply × Desk P I U => y.2.flag = .clash ∧ y.2.grp = e.1.grp ∧ y.2.ClashOk)
        (keeps_clash J pick start x e.1 hc ok) _ e.2)
    rw [mean_congr_on (g := fun _ => fixedVerdict n e.1) fun r hr => by
      obtain ⟨h1, h2, h3⟩ := fixed_leaves γ hl r hr
      rw [ih r.1 r.2 h1 h3]; unfold fixedVerdict; rw [h2]]
    exact avg_const _ _
theorem verdict_lost (n : ℕ) (o : Output I) (e : Desk P I U × Signers P) (hc : e.1.flag = .lost) :
    fixed γ (endAt P I U W n s o e) true = 0 := by
  have hl : Leaves (fun r => ¬ r.1.1) (below P I U W s (last P I n o e.1) e.2) := by
    unfold below
    refine leaves_out (E := fun r : Prop × ℕ × Bytes × List Sig => ¬ r.1) ?_ _ e.2
    unfold last
    exact leaves_seq _ fun _ => leaves_seq _ fun _ => by
      show ¬ ((∃ g ∈ groups n, e.1.grp = some g) ∧ (e.1.flag = .clash ∨ e.1.flag = .fair ∧ _))
      rw [hc]; simp
  unfold endAt
  rw [← bind_pure_comp, fixed_bind, bind_true]
  have ev : ∀ r ∈ (fixed γ (below P I U W s (last P I n o e.1) e.2)).support,
      (fixed γ (pure (decide r.1.1) : Prog (All P I) (All.Ans P I) Bool)) true = 0 := fun r hr => by
    show (PMF.pure (decide r.1.1)) true = _
    rw [decide_eq_false (fixed_leaves γ hl r hr)]; simp
  rw [Common.avg_eq_mean, mean_congr_on ev]
  exact avg_const _ _
/-- A move keeps a lost flag. -/
theorem keeps_lost (J : Set (Handle P U)) (pick start : ℕ) (x : Move P I) (e : Desk P I U × Signers P) (hc : e.1.flag = .lost) :
    ∀ r ∈ (fixed γ (stepAt P I U W J pick start s x e)).support, r.2.1.flag = .lost := by
  have nf : e.1.flag ≠ .fair := by rw [hc]; exact nofun
  have hk : Leaves (fun y => y.2.flag = .lost) (host P I J pick start x e.1) := by
    by_cases c : Move.isOffer' x
    · cases x with
      | offer p L i => exact (made_host J pick start p L i e.1).mono fun y h => (h.1 nf).trans hc
      | _ => exact c.elim
    · exact (calm_host J pick start x c e.1).mono fun y h => (h.2.2 nf).trans hc
  refine fixed_leaves γ (Q := fun y : x.Reply × Desk P I U × Signers P => y.2.1.flag = .lost) ?_
  unfold stepAt below
  exact Leaves.map _ (leaves_out (E := fun y : x.Reply × Desk P I U => y.2.flag = .lost) hk _ e.2)
theorem inv_host {u : ℕ} (J : Set (Handle P U)) (start : ℕ) (x : Move P I) (d : Desk P I U) (iv : InvC u d) :
    Leaves (fun y => InvC u y.2) (host P I J u start x d) :=
  ((((((good_host J u start x d iv.1).and (ok_host J u start x d iv.1 iv.2.1)).and (grpOk_host J u start x d iv.1 iv.2.2.1)).and
    (keyOk_host J u start x d iv.1 iv.2.2.2.1)).and (fairOk_host J u start x d iv.2.2.2.2.1)).and
      (clashOk_host J u start x d iv.2.2.2.2.2)).mono fun _ h => ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
/-- The early world's desks: the late world's, with the secret of `a` drawn. -/
def Drawn (u : ℕ) (a : Handle P U) (sf : Option Pair → Desk P I U × Signers P) (μ : PMF (Option Pair))
    (t : Desk P I U × Signers P) : Prop :=
  ∃ K L, μ = t.1.b.secret a ∧ Veiled.Backs Set.univ a t.1.b K L ∧ InvC u t.1 ∧
    ∀ o, sf o = ({ t.1 with b := t.1.b.back a o (K o) (L o) }, t.2)
theorem avg_stepAt (J : Set (Handle P U)) (pick start : ℕ) (x : Move P I) (e : Desk P I U × Signers P)
    (F : x.Reply × Desk P I U × Signers P → ℝ≥0∞) : avg (fixed γ (stepAt P I U W J pick start s x e)) F =
      mean (ran U W γ s (host P I J pick start x e.1) e.2) fun z => F (z.1.1, z.1.2, z.2) := by
  unfold stepAt ran
  rw [← bind_pure_comp, fixed_bind, Common.avg_eq_mean, mean_bind]
  exact congrArg _ (funext fun z => mean_pure _ _)
/-- **One handle of run `u` drawn late**, at a fixed table. -/
theorem val_defer {u : ℕ} {a : Handle P U} (ha : a.1.val = u) {J : Set (Handle P U)} (haJ : a ∉ J) (n : ℕ)
    (p : Prog (Move P I) Move.Reply (Output I)) : ∀ sf μ t, Drawn u a sf μ t →
      mean μ (fun o => val (fun x e => fixed γ (stepAt P I U W J u (u + 1) s x e))
        (fun o e => fixed γ (endAt P I U W n s o e) true) p (sf o)) ≤
      val (fun x e => fixed γ (stepAt P I U W (insert a J) u (u + 1) s x e)) (fun o e => fixed γ (endAt P I U W n s o e) true) p t := by
  refine val_mix (Drawn u a) (fun t => t.1.flag ≠ .fair) (fun e => e.1.flag = .lost) (keeps_lost W γ s J u (u + 1))
    (verdict_lost W γ s n) ?_ ?_ ?_ p
  · rintro p sf μ t ⟨K, L, rfl, hb, iv, hs⟩ st
    simp only [hs]
    have tri : t.1.flag = .fair ∨ t.1.flag = .lost ∨ t.1.flag = .clash := by cases t.1.flag <;> simp
    rcases tri with hf | hf | hf
    · exact absurd hf st
    · refine le_of_eq_of_le (mean_congr_on (g := fun _ => 0) fun o _ => ?_) (le_of_eq_of_le (avg_const _ 0) zero_le)
      exact val_zero (fun e => e.1.flag = .lost) (keeps_lost W γ s J u (u + 1)) (verdict_lost W γ s n) p _ hf
    · rw [val_clash W γ s (insert a J) u (u + 1) n p t hf iv.2.2.2.2.2]
      refine le_of_eq ((mean_congr_on (g := fun _ => fixedVerdict n t.1) fun o _ => ?_).trans (avg_const _ _))
      exact val_clash W γ s J u (u + 1) n p _ hf iv.2.2.2.2.2
  · rintro x sf μ t F F' ⟨K, L, rfl, hb, iv, hs⟩ st zero cont
    have fair : t.1.flag = .fair := not_not.1 st
    simp only [hs, avg_stepAt]
    refine (step_fair ha haJ x t.1 iv fair t.2 (fun z => F (z.1.1, z.1.2, z.2))
      (fun z => if InvC u z.1.2 then F' (z.1.1, z.1.2, z.2) else ⊤) (fun y l => zero _ _ l) hb fun rep d' m' K' L' hb' => ?_).trans
      (le_of_eq (mean_congr_on fun z hz => if_pos (ran_gives W γ s (inv_host (insert a J) (u + 1) x t.1 iv) t.2 z hz)))
    dsimp only
    split_ifs with iv'
    · exact cont rep _ _ (d', m') ⟨K', L', rfl, hb', iv', fun _ => rfl⟩
    · exact le_top
  · rintro o sf μ t ⟨K, L, rfl, hb, iv, hs⟩ -
    simp only [hs]
    exact le_of_eq (avg_const _ (fixed γ (endAt P I U W n s o t) true))
end

/-! ## The step -/
section
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} (W : Widths)
theorem back_none (t : Box P U) (a : Handle P U) (h : t.made a = none) (o : Option Pair) : t.back a o t.known t.lost = t := by
  unfold Veiled.Late.back
  rw [h]
  congr 1
  funext z
  by_cases c : z = a
  · subst c; simp [h]
  · simp [Function.update, c]
theorem drawn_none {u : ℕ} {a : Handle P U} (d : Desk P I U) (m : Signers P) (h : d.b.made a = none) (iv : InvC u d) :
    Drawn u a (fun _ => (d, m)) (d.b.secret a) (d, m) := by
  refine ⟨fun _ => d.b.known, fun _ => d.b.lost, rfl, ⟨fun _ _ k => k, fun _ _ k => .inl k, fun _ k => k, fun k => ?_,
    fun _ _ => trivial⟩, iv, fun o => ?_⟩
  · rw [h] at k; cases k
  · dsimp only; rw [back_none d.b a h o]
theorem start_drawn (n s u : ℕ) (a : Handle P U) : Leaves (fun y => Drawn u a (fun _ => y.2) (y.2.1.b.secret a) y.2)
    (startAt P I U W n none s) := by
  unfold startAt below
  refine leaves_seq _ fun y => Leaves.map _ (leaves_out (E := fun r : ((Rho × Mat) × List I.PK) × Desk P I U =>
    r.2.b.made a = none ∧ InvC u r.2) ?_ _ y.2 |>.mono fun z h => drawn_none z.1.2 z.2 h.1 h.2)
  unfold first
  refine leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨rfl, fun _ _ h => ?_, ⟨fun _ h => ?_, fun _ _ h => ?_⟩, rfl,
    fun _ _ h => ?_, fun _ t => ?_, fun h => ?_⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · obtain ⟨_, _, _, _, h, -⟩ := t; cases h
  · cases h
theorem defer_one {u : ℕ} {a : Handle P U} (ha : a.1.val = u) {J : Set (Handle P U)} (haJ : a ∉ J) (n s : ℕ) (𝒜 : Adversary P I) :
    worth P I U W n J none u (u + 1) s 𝒜 ≤ worth P I U W n (insert a J) none u (u + 1) s 𝒜 := by
  rw [worth_on, worth_on, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le (laws (Local.law P I) fun _ => unif Out)
    (play (startAt P I U W n none s) (stepAt P I U W J u (u + 1) s) (endAt P I U W n s) 𝒜)
    (play (startAt P I U W n none s) (stepAt P I U W (insert a J) u (u + 1) s) (endAt P I U W n s) 𝒜) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    refine (avg_le_avg fun y hy => ?_).trans le_self_add
    exact le_of_eq_of_le (avg_const _ _).symm (val_defer W g s ha haJ n (𝒜 y.1) _ _ _ (fixed_leaves g (start_drawn W n s u a) y hy))
  simpa [lazy_pure] using this
/-- **Step C.** -/
theorem defers : Defers := fun P I U W n 𝒜 u _ => by
  have all (J : Finset (Handle P U)) (hJ : ∀ h ∈ J, h.1.val = u) :
      worth P I U W n ∅ none u (u + 1) (u + 1) 𝒜 ≤ worth P I U W n J none u (u + 1) (u + 1) 𝒜 := by
    induction J using Finset.induction_on with
    | empty => rw [Finset.coe_empty]
    | insert a J ha ih =>
      rw [Finset.coe_insert]
      exact (ih fun h m => hJ h (Finset.mem_insert_of_mem m)).trans
        (defer_one W (hJ a (Finset.mem_insert_self ..)) (fun m => ha (Finset.mem_coe.1 m)) n (u + 1) 𝒜)
  have e : ((Finset.univ.filter fun h : Handle P U => h.1.val = u : Finset (Handle P U)) : Set (Handle P U)) = ofRun P U u := by
    ext h; simp [ofRun]
  exact e ▸ all _ fun h m => (Finset.mem_filter.1 m).2
end
end Nilas.U
