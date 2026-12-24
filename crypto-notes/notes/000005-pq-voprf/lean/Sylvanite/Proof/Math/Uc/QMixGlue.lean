import Sylvanite.Proof.Math.Uc.QMixLeftDefs
import Sylvanite.Proof.Math.Quantum.Partial
/-! From fixed functions to random oracles. -/
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open ENNReal
namespace Sylvanite
open Quantum
open Sylvanite.Comp hiding pure

section Sum
variable {A B α : Type} {RA : A → Type} {RB : B → Type}

/-- Answers the right queries from `H`. -/
def fixRight (H : ∀ q, RB q) : ∀ q : A ⊕ B, Comp A RA (SumR RA RB q)
  | .inl q => ask q
  | .inr q => .pure (H q)

theorem eval_fixRight (F : ∀ q, RA q) (H : ∀ q, RB q) (c : Comp (A ⊕ B) (SumR RA RB) α) :
    (c.subst (fixRight H)).eval F = c.eval (joinH F H) :=
  eval_subst_of _ _ _ (by rintro (q | q) <;> rfl) c

variable [DecidableEq A] [DecidableEq B] [∀ q, Fintype (RA q)] [∀ q, Nonempty (RA q)] [∀ q, Fintype (RB q)]
  [∀ q, Nonempty (RB q)] [∀ q, Fintype (SumR RA RB q)] [∀ q, Nonempty (SumR RA RB q)]

theorem mean_right (c : Comp (A ⊕ B) (SumR RA RB) α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    Mean (fun H => Ex (out (unif RA) (c.subst (fixRight H)) []) g) (Ex (out (unif (SumR RA RB)) c []) g) := by
  have e₁ : (fun q => unif (SumR RA RB) (.inl q)) = unif RA := funext fun q => by unfold unif; congr!
  have e₂ : (fun q => unif (SumR RA RB) (.inr q)) = unif RB := funext fun q => by unfold unif; congr!
  have m := mean_out (Prod.fst <$> c.sim (keepR (ro (unif RA))) []) hg []
  have v : out (unif RB) (Prod.fst <$> c.sim (keepR (ro (unif RA))) []) [] = out (unif (SumR RA RB)) c [] := by
    have := run_ro_split (unif (SumR RA RB)) c []
    rw [e₁, e₂] at this
    rw [out, run_map, run_keepR]
    erw [← this]
    simp only [PMF.map_comp]; rfl
  rw [v] at m
  refine m.congr fun H => ?_
  rw [Log.overlay_nil, eval_map, eval_sim, out, run_subst]
  congr 3
  funext q L
  rcases q with q | q <;> simp [keepR, fixRight, PMF.pure_map]
end Sum

namespace Final.Uc.Left
open Model Inside Swap Mix Wrap
variable {Q O Leak α β : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {M : Reg Q} {Q' C N σ : Type} {R' : Q' → Type} {RC : C → Type} [DecidableEq Q']
  [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)] [∀ c, Nonempty (RC c)] [Fintype O] [Nonempty O] (K : Kit S O)
  (v : Bool)

local instance : ∀ q, Fintype (Uc.XR R O q) := by rintro (q | q) <;> infer_instance
local instance : ∀ q, Nonempty (Uc.XR R O q) := by rintro (q | q) <;> infer_instance

theorem run_outside (Y : Simulator (qrom R M) (W₁ K) Leak) (ω) (Z : Env (qrom R M) (No Q) Leak α) (t) :
    (Z.run (outside K v Y ω) t).map Prod.fst =
      ((Prod.fst <$> Z.sim (idealStep S Y v ⊤) t).run (at₁ K ω) ()).map Prod.fst := by
  have := run_map_state' (h := compose (idealStep S Y v ⊤) (at₁ K ω))
    (h' := outside K v Y ω) Prod.fst (fun q s => by simp only [compose, outside, PMF.map_comp]; rfl) Z (t, ())
  refine (congrArg _ this.symm).trans ?_
  rw [run_map, run_sim]
  simp only [PMF.map_comp]; rfl

theorem mean_ideal (Y : Simulator (qrom R M) (W₁ K) Leak) (Z : Env (qrom R M) (No Q) Leak α)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    Mean (fun ω => Ex ((Z.run (outside K v Y ω) (Y.init, {})).map Prod.fst) g) (Ex (ideal S Y v ⊤ Z) g) := by
  rw [ideal_eq]
  erw [rom_run (Q := Q ⊕ Point) (R := Uc.XR R O)]
  refine (mean_out _ hg []).congr fun ω => ?_
  rw [run_outside, Log.overlay_nil]
  refine congrArg (Ex · g) (Eq.symm ((congrArg _ (run_plain ..)).trans ?_))
  exact (congrArg _ (eval_eq_run ω _ ())).trans ((PMF.map_comp ..).trans (PMF.map_id _))

theorem mean_wrap {τ} (I : Inside S) (h) (u lim) (Z : Env (qrom R M) (No Q) Leak α)
    (j : List (Ask S) → Comp Q R β) (t : τ) {g} (hg : ∀ a, g a ≤ 1) :
    Mean (fun F => Ex (wrapAt I h F u lim Z j t) g)
      (Ex ((Comp.run (Q := XQ (R := R) M (No Q)) (R := Swap.XR M (No Q)) h (judged lim I u Z j) t).map Prod.fst) g) := by
  rw [judged]
  erw [run_bind]
  simp only [wrapAt, PMF.map_bind, ex_bind]
  refine Mean.ex _ (fun _ _ => ex_le_of_le _ fun _ _ => hg _) fun ⟨made, t⟩ => ?_
  have e := run_inner h I made rfl (judge made lim Z j) t
  have m := mean_out (Prod.fst <$> (judge made lim Z j).sim (innerT h (I.foreign (refs made)) I) ([], [], t)) hg []
  rw [← e] at m
  convert m using 1
  · funext F; rw [Log.overlay_nil, eval_map, eval_sim]; rfl
  · have := Swap.sim_eq made lim I Z ({}, fun _ => none, [], [])
    erw [this, bind_map_left]
    simp only [judge, skel, sim_bind, sim_map, sim_hashed, run_bind, run_map, ex_bind, ex_map, PMF.map_bind]
    congr 1; funext o
    erw [run_eq made I _ (o.1.1.2, o.1.2), run_map, ex_map]; rfl

/-! ### The outer oracle of `lifted` -/

section Engines
variable {W W' : World Q R O} {M : Model Q R} {ι ι' τ τ' : Type}
  {A : ∀ x : (W.M.E ⊕ (Q ⊕ Point)) ⊕ Triple, τ → PMF (SumR (SumR W.M.RE (Uc.XR R O)) (fun _ => Option O) x × τ)}
  {A' : ∀ x : (W'.M.E ⊕ (Q ⊕ Point)) ⊕ Triple, τ' → PMF (SumR (SumR W'.M.RE (Uc.XR R O)) (fun _ => Option O) x × τ')}
  {eng : ∀ q : (M.E ⊕ Q) ⊕ Final.SimQ, ι × Purse O →
    SimProg W (SumR (SumR M.RE R) (Final.SimQ.Ans Leak) q × (ι × Purse O))}
  {eng' : ∀ q : (M.E ⊕ Q) ⊕ Final.SimQ, ι' × Purse O →
    SimProg W' (SumR (SumR M.RE R) (Final.SimQ.Ans Leak) q × (ι' × Purse O))}
  {Ψ : ι → ι' → τ → τ' → Prop}

/-- Equal purses and related engines. -/
abbrev Pair (Ψ : ι → ι' → τ → τ' → Prop) (s : ι × Purse O) (s' : ι' × Purse O) (u : τ) (u' : τ') : Prop :=
  s.2 = s'.2 ∧ Ψ s.1 s'.1 u u'

theorem callOn_pair (hb : W.bytes = W'.bytes)
    (he : ∀ q s s', Joint A A' (Pair Ψ s s') (eng q s) (eng' q s') fun o o' u u' => o.1 = o'.1 ∧ Pair Ψ o.2 o'.2 u u')
    (hr : ∀ p i i', Joint A A' (Ψ i i') (alone (read p)) (alone (read p)) fun a b u u' => a = b ∧ Ψ i i' u u')
    (q : SimQ) (c : Core S) (t t') : Joint A A' (Pair Ψ t t') (callOn K eng q (c, t)) (callOn K eng' q (c, t'))
      fun o o' u u' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ Pair Ψ o.2.2 o'.2.2 u u' := by
  have lo : ∀ q s s', Joint A A' (Pair Ψ s s') (lowOn (S := S) eng q s) (lowOn (S := S) eng' q s')
      fun o o' u u' => o.1 = o'.1 ∧ Pair Ψ o.2 o'.2 u u' := by
    rintro q ⟨i, b⟩ ⟨i', _⟩
    refine .of_pre ?_
    rintro (rfl : b = _)
    have e := fun q b => (he q (i, b) (i', b)).mono (P' := Ψ i i') (fun _ _ r => ⟨rfl, r⟩) fun _ _ _ _ p => p
    cases q with
    | key src => exact (e _ _).map fun _ _ _ _ p => ⟨p.1, by simp only [withBook, p.1, p.2.1], p.2.2⟩
    | test p y =>
      refine (e (.inr (.permit p.1 p.2.1 p.2.2.length)) b).bind ?_
      rintro ⟨a, j, b⟩ ⟨_, j', _⟩
      refine .of_pre ?_
      rintro (rfl : a = _)
      refine .of_pre ?_
      rintro (rfl : b = _)
      refine (hr _ j j').bind fun y y' => .of_pre ?_
      rintro rfl
      rw [hb]
      exact ((he _ (j, b) (j', b)).mono (fun _ _ r => ⟨rfl, r⟩) fun _ _ _ _ p => p).map
        fun _ _ _ _ p => ⟨rfl, p.2⟩
    | hide p => exact .pure fun _ _ r => ⟨rfl, rfl, r⟩
    | _ => exact e _ _
  have co : ∀ q, Joint A A' (Pair Ψ t t') (coreOn K eng q (c, t)) (coreOn K eng' q (c, t'))
      fun o o' u u' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ Pair Ψ o.2.2 o'.2.2 u u' := fun q =>
    (Joint.sim (Φ := Pair Ψ) (by
      rintro (q | q) s s'
      exacts [he (.inl q) s s', lo q s s']) (core K q c) t t').map
      fun _ _ _ _ p => ⟨by rw [p.1], by rw [p.1], p.2⟩
  have pe : ∀ i tag l t t', Joint A A' (Pair Ψ t t') (permitsOn eng i tag l t) (permitsOn eng' i tag l t')
      (Pair Ψ) := by
    intro i tag l
    induction l with
    | nil => exact fun _ _ => .pure fun _ _ p => p
    | cons n l ih => exact fun t t' => (he (.inr (.permit i tag n)) t t').bind fun _ _ => Joint.of_pre fun _ => ih _ _
  cases q
  any_goals exact co _
  · exact (he (.inr (.permit ..)) t t').map fun _ _ _ _ p => ⟨p.1, rfl, p.2⟩
  · exact (he (.inr (.verdict ..)) t t').map fun _ _ _ _ p => ⟨p.1, rfl, p.2⟩
  refine (co _).bind ?_
  rintro ⟨a, c, s⟩ ⟨_, _, s'⟩
  refine .of_pre ?_
  rintro (rfl : a = _)
  refine .of_pre ?_
  rintro (rfl : c = _)
  dsimp only
  split
  · exact (pe _ _ _ s s').map fun _ _ _ _ p => ⟨rfl, rfl, p⟩
  · exact .pure fun _ _ p => ⟨rfl, rfl, p⟩
end Engines

variable (R') in
/-- The world in which the outer oracle is an effect. Only its programs are used. -/
@[reducible] noncomputable def WX : World Q R O where
  M := { E := Q', RE := R', σ := Unit, init := PMF.pure (), cost := fun _ => 0
         step := fun _ u => PMF.pure (Classical.choice (by rename_i x; rcases x with x | x <;> infer_instance), u) }
  gate _ e := ask (Q := Q' ⊕ _) (R := SumR R' (Uc.XR R O)) (.inl e)
  bytes := K.bytes
  blank := Classical.arbitrary O

section Bake
variable {M : Model Q R} (X : Final.Simulator M (rom Q' R') Leak) (ω : ∀ x, Uc.XR R O x)

noncomputable def innerX : ∀ x : ((rom Q' R').E ⊕ Q') ⊕ Triple, Purse O →
    SimProg (WX R' K) (SumR (SumR (rom Q' R').RE R') (fun _ => Option Bytes) x × Purse O)
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), b => (·, b) <$> alone (ask (Q := Q' ⊕ _) (R := SumR R' (Uc.XR R O)) (.inl q))
  | .inr p, b => purchase (S := S) p b

noncomputable def engX (q : (M.E ⊕ Q) ⊕ Final.SimQ) (s : X.σ × Purse O) :
    SimProg (WX R' K) (SumR (SumR M.RE R) (Final.SimQ.Ans Leak) q × (X.σ × Purse O)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (X.step q s.1).sim (innerX K) s.2

noncomputable def liftedX : Simulator M (WX R' K) Leak where
  σ := Core S × X.σ × Purse O
  init := ({}, X.init, {})
  step
    | .inl q, s => (fun o => (o.1, s.1, o.2)) <$> engX K X (.inl q) s.2
    | .inr q, s => callOn K (engX K X) q s

variable {τ : Type} (k : ∀ q, τ → PMF (R' q × τ))

noncomputable def atX : ∀ x : Q' ⊕ (Q ⊕ Point), τ → PMF (SumR R' (Uc.XR R O) x × τ)
  | .inl q, t => k q t
  | .inr x, t => PMF.pure (ω x, t)

/-- The ideal world with `lifted` of `X` stepping by `st` equals the one with `liftedX K X` and the oracle `k`, when `T`
ties the log of `st` to the state of `k`. -/
theorem lifted_eq (st : ∀ q, X.σ → (rom Q' R').Adv Triple (fun _ => Option Bytes)
      (SumR (SumR M.RE R) (Final.SimQ.Ans Leak) q × X.σ))
    (T : Log Q' R' → τ → Prop) {t₀} (h₀ : T [] t₀)
    (he : ∀ q s L b, Joint (A₁ K ω) (compose (access (W := WX R' K)) (atX ω k))
      (fun u u' => u.1 = u'.1 ∧ T L u'.2) ((st q s).sim (innerH (S := S)) (L, b)) ((X.step q s).sim (innerX K) b)
      fun o o' u u' => o.1 = o'.1 ∧ o.2.2 = o'.2 ∧ u.1 = u'.1 ∧ T o.2.1 u'.2)
    (Z : Env M (No Q) Leak α) :
    ((Prod.fst <$> Z.sim (idealStep S (lifted (W := W₁ K) K { X with step := st }) v ⊤)
        (({}, (X.init, []), {}), {})).run (at₁ K ω) ()).map Prod.fst =
      ((Prod.fst <$> Z.sim (idealStep S (liftedX K X) v ⊤) ((liftedX K X).init, {})).run (atX ω k) t₀).map
        Prod.fst := by
  let X' : Final.Simulator M (rom Q' R') Leak := { X with step := st }
  let Ψ : X.σ × Log Q' R' → X.σ → Fn × Unit → Fn × τ → Prop := fun i i' u u' => i.1 = i' ∧ u.1 = u'.1 ∧ T i.2 u'.2
  have en : ∀ q s s', Joint (A₁ K ω) (compose (access (W := WX R' K)) (atX ω k)) (Pair Ψ s s')
      (Wrap.inner (S := S) X' q s) (engX K X q s') fun o o' u u' => o.1 = o'.1 ∧ Pair Ψ o.2 o'.2 u u' := by
    rintro q ⟨⟨s, L⟩, b⟩ ⟨_, _⟩
    refine .of_pre ?_
    rintro (rfl : b = _)
    refine .of_pre ?_
    rintro (rfl : s = _)
    have e : Wrap.inner (S := S) (W := W₁ K) X' q ((s, L), b) = (fun o => (o.1.1, (o.1.2, o.2.1), o.2.2)) <$>
        (st q s).sim (innerH (S := S)) (L, b) := by
      rfl
    rw [e]
    exact (he q s L b).map fun _ _ _ _ p => ⟨by rw [p.1], p.2.1, by rw [p.1], p.2.2⟩
  have rd : ∀ p i i', Joint (A₁ K ω) (compose (access (W := WX R' K)) (atX ω k)) (Ψ i i')
      (alone (read p)) (alone (read p)) fun a b u u' => a = b ∧ Ψ i i' u u' := fun p i i' u u' r => by
    rw [read₁, read_at (W := WX R' K) (ω := ω) fun _ _ => rfl]
    exact .pure ⟨by rw [r.2.1], r⟩
  let Φ : List ℕ → (lifted (W := W₁ K) K X').σ → (liftedX K X).σ → Unit → τ → Prop :=
    fun _ t t' u u' => t.1 = t'.1 ∧ Pair Ψ t.2 t'.2 ({}, u) ({}, u')
  have up : ∀ {β} {c : SimProg (W₁ K) (β × _)} {c' : SimProg (WX R' K) (β × _)} {t t'} (f : Fn),
      (t.1 = t'.1 → Joint (A₁ K ω) (compose (access (W := WX R' K)) (atX ω k)) (Pair Ψ t.2 t'.2) c c'
        fun o o' u u' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ Pair Ψ o.2.2 o'.2.2 u u') →
      Joint (at₁ K ω) (atX ω k) (Φ f.corrupt t t') ((fun o => (o.1.1, o.1.2, o.2)) <$> c.sim access f)
        ((fun o => (o.1.1, o.1.2, o.2)) <$> c'.sim access f) (Post Φ) := fun f h u u' r => by
    rw [run_map, run_map, run_sim, run_sim, PMF.map_comp, PMF.map_comp]
    obtain ⟨r1, r2, r3, -, r5⟩ := r
    exact .map_iff ((h r1 (f, u) (f, u') ⟨r2, r3, rfl, r5⟩).mono (fun o o' p =>
      ⟨p.1, p.2.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.1, rfl, p.2.2.2.2.2⟩) le_rfl)
  have cl : ∀ q s, (liftedX K X).step (.inr q) s = callOn K (engX K X) q s := fun _ _ => rfl
  have tw : Twin (lifted (W := W₁ K) K X') (liftedX K X) (at₁ K ω) (atX ω k) Φ := by
    refine ⟨rfl, fun _ _ _ _ _ _ h => h, fun q t t' f => up f fun e => ?_, fun p cor t t' u u' r => ?_⟩
    · rw [lifted_call, cl]
      obtain ⟨c, t⟩ := t; obtain ⟨_, t'⟩ := t'; cases e
      exact callOn_pair K (W := W₁ K) (W' := WX R' K) (Ψ := Ψ) rfl en rd q c t t'
    · have e₁ : (read (W := W₁ K) p).run (at₁ K ω) u = PMF.pure (ω (.inr p), u) := PMF.bind_pure _
      have e₂ : (read (W := WX R' K) p).run (atX ω k) u' = PMF.pure (ω (.inr p), u') := PMF.bind_pure _
      rw [e₁, e₂]; exact .pure ⟨rfl, r⟩
  exact tw.run S (free := No Q) (fun q t t' f => up f fun e =>
    (en (.inl q) t.2 t'.2).map fun _ _ _ _ p => ⟨p.1, e, p.2⟩) (fun _ h => h.elim) v ⊤ Z ⟨rfl, rfl, rfl, rfl, h₀⟩

theorem joint_purchaseX (T : τ → Prop) (p b) : Joint (A₁ K ω) (compose (access (W := WX R' K)) (atX ω k))
    (fun u u' => u.1 = u'.1 ∧ T u'.2) (purchase (S := S) p b) (purchase (S := S) p b)
    fun a a' u u' => a = a' ∧ u.1 = u'.1 ∧ T u'.2 := by
  have rd : ∀ p, Joint (A₁ K ω) (compose (access (W := WX R' K)) (atX ω k)) (fun u u' => u.1 = u'.1 ∧ T u'.2)
      (alone (read p)) (alone (read p)) fun a a' u u' => a = a' ∧ u.1 = u'.1 ∧ T u'.2 := fun p u u' r => by
    rw [read₁, read_at (W := WX R' K) (ω := ω) fun _ _ => rfl]
    exact .pure ⟨by rw [r.1], r⟩
  have by' : ∀ p, Joint (A₁ K ω) (compose (access (W := WX R' K)) (atX ω k)) (fun u u' => u.1 = u'.1 ∧ T u'.2)
      (call (M := (W₁ K).M) (RG := fun _ => Option O) p) (call (M := (WX R' K).M) (RG := fun _ => Option O) p)
      fun a a' u u' => a = a' ∧ u.1 = u'.1 ∧ T u'.2 := by
    rintro p ⟨f, u⟩ ⟨_, u'⟩ ⟨rfl : f = _, h⟩
    rw [buy_at (ω := ω) (fun _ _ => rfl), buy_at (W := WX R' K) (ω := ω) fun _ _ => rfl]
    refine .pure ?_
    cases f.spend p.1 p.2.1 1 <;> exact ⟨rfl, rfl, h⟩
  unfold purchase; dsimp only
  repeat' first
    | exact (rd _).map fun _ _ _ _ h => ⟨by rw [h.1]; rfl, h.2⟩
    | exact (by' _).map fun _ _ _ _ h => ⟨by rw [h.1]; rfl, h.2⟩
    | exact .pure fun _ _ h => ⟨rfl, h⟩
    | split

theorem run_effect (q : Q') (b : Purse O) (u : Fn × τ) :
    (innerX (S := S) K (.inl (.inr q)) b).run (compose (access (W := WX R' K)) (atX ω k)) u =
      (k q u.2).map fun o => ((o.1, b), u.1, o.2) := by
  simp [innerX, alone, compose, access, atX, PMF.map_comp, Function.comp_def]
end Bake

theorem bakes_lifted (X : Final.Simulator (qrom R M) (rom Q' R') Leak) :
    Bakes K v (lifted (W := W₁ K) K X) fun H => lifted (W := W₁ K) K (bake X H) := by
  intro α Z g hg ω
  let p := Prod.fst <$> Z.sim (idealStep S (liftedX K X) v ⊤) ((liftedX K X).init, {})
  have e : ∀ {τ} (k : ∀ q, τ → PMF (R' q × τ)) t, (p.subst (fixRight ω)).run k t = p.run (atX ω k) t :=
    fun k t => by
      rw [run_subst]; congr 1; funext x t; rcases x with x | x <;> simp [fixRight, atX]
  have m := mean_out (p.subst (fixRight ω)) hg []
  rw [run_outside]
  convert m using 1
  · funext H
    rw [run_outside, Log.overlay_nil]
    refine congrArg (Ex · g) ((lifted_eq K v X ω (fun q u => PMF.pure (H q, u)) _ (fun L _ => True) (t₀ := ())
      trivial (fun q s L b => ?_) Z).trans ?_)
    · rw [sim_subst]
      refine (Joint.sim (Φ := fun (t : Log Q' R' × Purse O) b u u' => t.2 = b ∧ u.1 = u'.1 ∧ True) ?_ _ (L, b) b).mono
        (fun _ _ r => ⟨rfl, r⟩) fun _ _ _ _ r => r
      rintro ((e | q) | p) ⟨L, b⟩ _
      · exact e.elim
      · rintro u u' ⟨rfl, r⟩
        rw [run_effect, PMF.pure_map]
        exact .pure ⟨rfl, rfl, r⟩
      · refine .of_pre ?_
        rintro (rfl : b = _)
        have := (joint_purchaseX (S := S) K ω (fun q (u : Unit) => PMF.pure (H q, u)) (fun _ => True) p b).map
          (k := fun o => (o.1, L, o.2)) (k' := id)
          (Θ := fun o o' u u' => o.1 = o'.1 ∧ o.2.2 = o'.2 ∧ u.1 = u'.1 ∧ True)
          fun _ _ _ _ r => ⟨by rw [r.1]; rfl, by rw [r.1]; rfl, r.2⟩
        rw [id_map] at this
        refine Eq.subst (motive := fun x => Joint _ _ _ x _ _) (Eq.symm (sim_ask ..)) this
    · rw [← e, eval_eq_run, PMF.map_comp]; exact PMF.map_id _
  · refine congrArg (Ex · g) ((lifted_eq K v X ω (ro (unif R')) X.step Eq rfl (fun q s L b => ?_) Z).trans
      (by rw [← e]; rfl))
    refine (Joint.sim (Φ := fun (t : Log Q' R' × Purse O) b u u' => t.2 = b ∧ u.1 = u'.1 ∧ t.1 = u'.2) ?_ _
      (L, b) b).mono (fun _ _ r => ⟨rfl, r⟩) fun _ _ _ _ r => r
    rintro ((e | q) | p) ⟨L, b⟩ _
    · exact e.elim
    · rintro u ⟨f, _⟩ ⟨rfl, r, rfl⟩
      rw [run_effect, innerH, run_map, run_coin, PMF.map_comp]
      exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, r, rfl⟩
    · refine .of_pre ?_
      rintro (rfl : b = _)
      have := (joint_purchaseX (S := S) K ω (ro (unif R')) (L = ·) p b).map
        (k := fun o => (o.1, L, o.2)) (k' := id)
        (Θ := fun o o' u u' => o.1 = o'.1 ∧ o.2.2 = o'.2 ∧ u.1 = u'.1 ∧ o.2.1 = u'.2)
        fun _ _ _ _ r => ⟨by rw [r.1]; rfl, by rw [r.1]; rfl, r.2⟩
      rwa [id_map] at this

/-! ### The two sides -/

variable (one : ∀ x : ((Q ⊕ Q') ⊕ C) ⊕ N, σ → Comp (Q ⊕ Q') (RT R R') (ROut (RE R R' RC) N O x × σ))

theorem evalAt_world {γ M'} (p : (WE (R' := R') (RC := RC) (N := N) K M').M.Prog γ) (s₀ : σ) (F H ω) :
    evalAt (Prod.fst <$> (toProg p).sim (onCalls (oneP one)) s₀) (joinH (joinH F H) ω) =
      (p.run (worldAt K one M' F H ω) (M'.init, s₀)).map Prod.fst := by
  rw [evalAt, run_map, run_sim, toProg, run_subst, ← run_map_state' (h' := worldAt K one M' F H ω)
    (fun s : σ × Ket M'.W × Unit => (s.2.1, s.1)) _ p (s₀, M'.init, ())]
  · simp only [PMF.map_comp]; rfl
  rintro ((o | c) | x) ⟨s, ψ, u⟩
  · simp [compose, onCalls, stepAt, worldAt, PMF.map_comp, Function.comp_def]
  · simp only [run_ask, compose, onCalls, oneP, worldAt, run_stepAt_liftR, PMF.map_comp]
    erw [eval_eq_run]
    rw [PMF.map_comp, liftL, eval_subst_of (H := joinH F H) _ _ fun _ => rfl]; rfl
  · simp [compose, onCalls, oneP, worldAt, run_stepAt_liftR, PMF.pure_map, joinH]

attribute [local instance] sumFin sumNe in
theorem glue {Y₀} {Y : (∀ q, R' q) → Simulator (qrom R M) (W₁ K) Leak} (hY : Bakes K v Y₀ Y)
    (I : Inside S) (u lim) (Z : Env (qrom R M) (No Q) Leak α) (j : List (Ask S) → Comp Q R β)
    {γ M'} (p : (WE (R' := R') (RC := RC) (N := N) K M').M.Prog γ) (s₀ : σ) {E E'}
    (hp : ∀ F H ω, Pr (wrapAt I (outside K v (Y H) ω) F u lim Z j ((Y H).init, {})) E ≤
      Pr ((p.run (worldAt K one M' F H ω) (M'.init, s₀)).map Prod.fst) E') :
    Pr (ideal S Y₀ v ⊤ (judged lim I u Z j)) E ≤ Pr (wOneP one s₀ (toProg p)) E' := by
  classical
  simp only [pr_eq_ex] at hp ⊢
  have ind : ∀ {δ} (P : δ → Prop) a, (if P a then 1 else 0 : ℝ≥0∞) ≤ 1 := fun _ _ => by split_ifs <;> simp
  rw [wOneP]
  erw [qrom_run]
  rw [← add_zero (Ex (out _ _ _) _)]
  refine (mean_ideal K v Y₀ _ (ind E)).le_add (mean_right _ (ind E')) fun ω => ?_
  refine (hY _ _ _ (ind E) ω).le_add (mean_right _ (ind E')) fun H => ?_
  refine (mean_wrap I _ u lim Z j _ (ind E)).le_add (mean_out _ (ind E') []) fun F => ?_
  rw [Log.overlay_nil, eval_fixRight, eval_fixRight, eval_den, evalAt_world, add_zero]
  exact hp F H ω

end Final.Uc.Left
end Sylvanite
