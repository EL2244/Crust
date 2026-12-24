import Gyre.Engine.Proof.StrongCarry
import Gyre.Engine.Proof.Core
import Gyre.Engine.Proof.Luck
import Gyre.Online.Released.Main
/-! # The late reduction on draws made ahead is the game on released signatures -/
noncomputable section
namespace Gyre.Engine.Strong
open Common Gyre.Circuit Classical Finset Function
open Gyre.Online.Released (Entry openAt isStart)
variable {p : Setup} {Q Z σ α : Type} {R : Q → Type} {V : Z → Type}

theorem within_up {o : Q → Bool} {c : Prog Q R α} {m P} (h : Within o c m P) :
    Within (Sum.elim o fun _ => false) (c.via fun a => call (R := Two R V) (.inl a)) m P := by
  induction c generalizing m with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem same_within {o : Q → Bool} {hook : Hook p Q R σ} {I : σ → ℕ → Prop} {z m} (hz : I z m)
    (hh : ∀ s sid j V note v, Within o (hook s sid j V note v z) m fun y n => I y.2 n) {a a'}
    (h : Same hook hook z z a a') : Within (Sum.elim o fun _ => false) a m fun y n => I y.2.2 n := by
  induction h with
  | ret v s => exact hz
  | ask x _ ih => exact ⟨Nat.zero_le _, ih⟩
  | give s sid j V note v post => exact (within_up (hh s sid j V note v)).bind fun _ _ h => h
theorem game_calls' (Γ : Suite) (H E) (ω : Coins p) {o : Q → Bool} {hook : Hook p Q R σ} {I : σ → ℕ → Prop}
    (hh : ∀ s sid j V note v z m, I z m → Within o (hook s sid j V note v z) m fun y n => I y.2 n)
    (𝒜 : Prog (Move p) (fun _ => List Fq) α) (s) {z m} (hz : I z m) :
    (aside Ask.law (𝒜.serve (answer Γ H E hook ω) (s, z))).Calls o m := by
  have h := (Within.serve (o := Sum.elim o fun _ => false) (h := answer Γ H E hook ω) (I := fun u n => I u.2 n)
    (fun x u m hu => same_within hu (fun _ _ _ _ _ _ => hh _ _ _ _ _ _ _ _ hu) (answer_same Γ H E ω x u.1)) 𝒜 (s := (s, z)) hz).calls
  refine Prog.Calls.map ?_
  rw [← one_mul m]
  refine Prog.Calls.serve (o' := o) (k := 1) (fun x T => ?_) h _
  rcases x with x | a
  · rw [one_mul]; exact (Prog.Calls.call _).map
  · simp only [keeps]
    cases T a
    · exact (Prog.Calls.sample _ _).map
    · trivial
theorem within_views (l : Note) {m : ℕ} (h : l.length ≤ m) :
    Within isStart (l.mapM askView) m fun _ n => n + l.length = m := by
  induction l generalizing m with
  | nil => exact rfl
  | cons x l ih =>
    simp only [List.mapM_cons, List.length_cons] at h ⊢
    refine ⟨show 1 ≤ m by omega, fun r => (ih (m := m - 1) (by omega)).bind fun a n hn => ?_⟩
    show n + (l.length + 1) = m
    omega
variable (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ)
def lateCore (𝒜 : Adversary p) (pk : Online.Key) (ω : Coins p) :
    Prog (Empty ⊕ Late) Two' ((Name p × Bytes × Sig) × State p × Memory p) :=
  aside Ask.law (𝒜.serve (answer gyre H E (late H E g N pk ω) ω) (⟨[], [], [], [], []⟩, ([], 0), []))
theorem lateCore_calls (𝒜 : Adversary p) (pk) (ω : Coins p) : (lateCore H E g N 𝒜 pk ω).Calls isStart N := by
  refine game_calls' gyre H E ω (I := fun z m => N ≤ z.1.2 + m) (fun s sid j V note v z m hz => ?_) 𝒜 _ (by simp)
  unfold late
  split
  · exact ⟨Nat.zero_le _, fun _ => hz⟩
  refine Within.bind (P := fun y n => N ≤ y.2.2 + n) ?_ fun _ _ h => h
  obtain ⟨task, M⟩ := sid
  cases task
  · exact hz
  · simp only [planted]
    split
    · exact hz
    · split
      · exact hz
      · rename_i h
        have h' : note.length ≤ m := by have := not_lt.1 fun x => h (.inr (.inr x)); omega
        rw [bind_map_left]
        refine (within_views note h').bind fun a n hn => ?_
        show N ≤ z.1.2 + note.length + n
        omega
theorem toReleased_eq (𝒜 : Adversary p) (pk : Online.Key) : toReleased H E g N 𝒜 pk =
    sample (unif (Coins p)) >>= fun ω => (·.1.2) <$> lateCore H E g N 𝒜 pk ω := rfl
theorem starts (𝒜 : Adversary p) : Online.Released.Starts (.plain H E) (toReleased H E g N 𝒜) N := fun pk => by
  rw [toReleased_eq]
  exact fun ω => (lateCore_calls H E g N 𝒜 pk ω).map
theorem lateGame_eq (𝒜 : Adversary p) (ω : Coins p) (k : KeyDraw) (δ : Fin N → Draw) :
    lateGame H E g N 𝒜 ω k δ = (fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2)) <$>
      (lateCore H E g N 𝒜 (keyOf E k) ω).serve (lateHost H E k (padded gyreGood.inh.some δ)) [] :=
  (game_serve _ Prod.mk gyre H E ω (fun _ _ _ _ _ _ _ _ => rfl) 𝒜 _ _ _).symm
/-- The host of the game on released signatures. -/
def host (a : Rho × Mat) (s : Pair) : (x : Empty ⊕ Late) → List Entry → Prog Empty (fun _ => Unit) (Two' x × List Entry)
  | .inl y, es => (·, es) <$> call y
  | .inr (.inl (d, m)), es => do
    let r ← Online.attempt (LowerBounds.Exact.fixedHash H) a.2 s d (← digest (LowerBounds.Exact.fixedHash H) (.of a (image a.2 s)) m)
    pure (r.1.1, es ++ [⟨m, r.1, r.2, false⟩])
  | .inr (.inr i), es => pure (openAt i es)
def last (a : Rho × Mat) (t : Vec 6 Fq) (r : (Bytes × Sig) × List Entry) : Prog Empty (fun _ => Unit) Prop := do
  pure ((← accepts (LowerBounds.Exact.fixedHash H) 55 (.of a t) r.1.1 r.1.2) ∧ ¬ ∃ e ∈ r.2, e.opened ∧ e.msg = r.1.1 ∧ e.sig = some r.1.2)
theorem released_eq (B : Online.Released.Forger (.plain H E)) : Online.Released.game (.plain H E) B =
    (sample (unif Rho) >>= fun rho => sample Stock.key >>= fun s =>
      (B ((rho, E rho), image (E rho) s)).serve (host H (rho, E rho) s) [] >>= last H (rho, E rho) (image (E rho) s) :
      Prog Empty (fun _ => Unit) Prop) := by
  refine congrArg (Prog.draw (unif Rho)) (funext fun rho => congrArg (Prog.draw Stock.key) (funext fun s => ?_))
  refine congrArg₂ (fun h k => (Prog.serve h (B ((rho, E rho), image (E rho) s)) [] >>= k : Prog Empty (fun _ => Unit) Prop))
    (funext fun x => funext fun log => ?_) rfl
  rcases x with y | ⟨d, m⟩ | i <;> rfl
attribute [local irreducible] outcome in
theorem lateHost_congr (k : KeyDraw) (c : Prog (Empty ⊕ Late) Two' α) {δ δ' : ℕ → Draw} (es : List Entry)
    (h : ∀ i, es.length ≤ i → δ i = δ' i) : c.serve (lateHost H E k δ) es = c.serve (lateHost H E k δ') es := by
  induction c generalizing es with
  | ret a => exact (serve_pure _ a es).trans (serve_pure _ a es).symm
  | draw u f ih => exact congrArg (Prog.draw u) (funext fun b => ih b es h)
  | ask x f ih =>
    rcases x with y | x | i
    · exact y.elim
    · have e : lateHost H E k δ (.inr (.inl x)) es = lateHost H E k δ' (.inr (.inl x)) es := by
        simp only [lateHost, h _ le_rfl]
      show lateHost H E k δ _ es >>= _ = lateHost H E k δ' _ es >>= _
      rw [e]
      exact ih _ _ fun i hi => h i (by rw [List.length_append] at hi; omega)
    · exact ih _ _ fun i hi => h i (by rwa [openAt_length] at hi)
theorem late_law (k : KeyDraw) (d₀ : Draw) (c : Prog (Empty ⊕ Late) Two' α) {n : ℕ} (es : List Entry)
    (hc : c.Calls isStart n) (hj : es.length + n ≤ N) :
    ((unif (Fin N → Draw)).bind fun δ => run (c.serve (lateHost H E k (padded d₀ δ)) es)) =
      run (c.serve (host H (k.2.2, E k.2.2) k.key) es) := by
  induction c using Prog.induction_do generalizing n es with
  | hp a => simp only [serve_pure, run_pure, PMF.bind_const]
  | hs γ u f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, run_bind, run_sample]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun b => ih b es (hc b) hj)
  | hc x f ih =>
    rcases x with y | ⟨d, m⟩ | i
    · exact y.elim
    · have h1 : 1 ≤ n := hc.1
      have hN : es.length < N := by omega
      let out (δ : Draw) := outcome H (E k.2.2) k.key d (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m) δ
      let next (δ : Draw) : List Entry := es ++ [⟨m, (out δ).1, (out δ).2, false⟩]
      have l (δ : ℕ → Draw) : (call (R := Two') (.inr (.inl (d, m))) >>= f).serve (lateHost H E k δ) es =
          (f (out (δ es.length)).1.1).serve (lateHost H E k δ) (next (δ es.length)) := rfl
      have r : run ((call (R := Two') (.inr (.inl (d, m))) >>= f).serve (host H (k.2.2, E k.2.2) k.key) es) =
          (unif Draw).bind fun δ => run ((f (out δ).1.1).serve (host H (k.2.2, E k.2.2) k.key) (next δ)) := by
        have e : (call (R := Two') (.inr (.inl (d, m))) >>= f).serve (host H (k.2.2, E k.2.2) k.key) es =
            (Online.attempt (LowerBounds.Exact.fixedHash H) (E k.2.2) k.key d (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m)
              >>= fun y => pure (y.1.1, es ++ [⟨m, y.1, y.2, false⟩])) >>= fun y =>
                (f y.1).serve (host H (k.2.2, E k.2.2) k.key) y.2 := rfl
        rw [e, LawfulMonad.bind_assoc, run_bind, show run (Online.attempt _ _ _ _ _) = _ from attempt_law .., PMF.bind_map]
        rfl
      simp only [l]
      rw [r]
      refine ext_mean fun φ => ?_
      rw [mean_bind, unif_pi, mean_each_update _ ⟨es.length, hN⟩, mean_bind]
      refine congrArg _ (funext fun δ₁ => ?_)
      have len : (next δ₁).length = es.length + 1 := by simp [next]
      rw [← ih _ (next δ₁) (hc.2 _) (by rw [len]; show es.length + 1 + (n - 1) ≤ N; omega), mean_bind, unif_pi]
      refine congrArg _ (funext fun δ => ?_)
      have e : padded d₀ (update δ ⟨es.length, hN⟩ δ₁) es.length = δ₁ := by simp [padded, hN]
      rw [e, lateHost_congr H E k _ _ (δ' := padded d₀ δ) fun i hi => ?_]
      unfold padded
      split
      · exact update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) ..
      · rfl
    · exact ih _ (openAt i es).2 (hc.2 _) (by rw [openAt_length]; exact hj)
theorem keyed (𝒜 : Adversary p) (k : KeyDraw) (ω : Coins p) :
    ((unif (Fin N → Draw)).bind fun δ => run (lateGame H E g N 𝒜 ω k δ >>= fun y =>
      pure (LateWin H E k y.1.2.1 y.1.2.2 y.2.2.2))) =
    run (((·.1.2) <$> lateCore H E g N 𝒜 (keyOf E k) ω).serve (host H (k.2.2, E k.2.2) k.key) [] >>=
      last H (k.2.2, E k.2.2) (image (E k.2.2) k.key)) := by
  have h1 := late_law H E N k gyreGood.inh.some (lateCore H E g N 𝒜 (keyOf E k) ω) [] (lateCore_calls H E g N ..) (by simp)
  have h3 := congrArg (PMF.bind · fun y => PMF.pure (LateWin H E k y.1.1.2.1 y.1.1.2.2 y.2)) h1
  simp only [PMF.bind_bind] at h3
  simp only [lateGame_eq, serve_map, run_bind, run_map, run_pure, PMF.bind_map, Function.comp_def, last, accepts_eq, PMF.pure_bind]
  exact h3
theorem late_released (𝒜 : Adversary p) :
    lateWins H E g N 𝒜 = (World.plain H E).Pr (Online.Released.game _ (toReleased H E g N 𝒜)) := by
  refine congrArg (fun l : PMF Prop => (l True).toReal) (?_ : run _ = run _)
  have hk {α : Type} (rho) (f : Pair → PMF α) : Stock.key.bind f = (unif (Vec 5 (Fin 9))).bind fun a =>
      (unif (Vec 6 (Fin 9))).bind fun b => f (KeyDraw.key (a, b, rho)) := by
    simp only [Stock.key, boxInt, Ladder.pmf_bind, Ladder.pmf_pure, Ladder.pmf_map, PMF.bind_bind, PMF.bind_map,
      PMF.pure_bind, Function.comp_def]
    rfl
  rw [released_eq, run_bind, run_sample, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [Reduce.unif_key, run_bind, run_sample]
  refine congrArg _ (funext fun rho => ?_)
  rw [run_bind, run_sample, hk rho]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  rw [toReleased_eq, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, run_bind, run_sample, PMF.bind_comm]
  exact congrArg _ (funext fun ω => keyed H E g N 𝒜 (a, b, rho) ω)
theorem realizes_of (hT : ThetaExists) (hP : StepParts) (hR : StepRelease) (hO : StepOther) : Realizes :=
  fun _ H E 𝒜 NG N _ _ ok hb => ⟨(toLate hT hP hR hO 𝒜 NG N ok).trans (add_le_add
    (le_of_eq (by simp only [late_released])) (luckChance_le luckBound 𝒜 ok hb)), fun g => starts H E g N 𝒜⟩
theorem sum_shift (n : ℕ) (A : ℕ → ℝ) (a b c d : ℝ) :
    ∑ g ∈ range n, (A g + a + b + c + d) = ∑ g ∈ range n, A g + n * (a + b + c + d) := by
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring
theorem unforgeable_of (h : Realizes) : Unforgeable := fun p H E 𝒜 NG N qG a L ok hb hL => by
  obtain ⟨h1, h2⟩ := h p H E 𝒜 NG N qG a ok hb
  refine h1.trans (add_le_add_left ?_ _)
  refine (sum_le_sum fun g _ => Online.Released.unforgeable H E N L _ (h2 g) hL).trans_eq ?_
  exact sum_shift _ _ _ _ _ _
end Gyre.Engine.Strong
