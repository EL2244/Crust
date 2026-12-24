import Sylvanite.Proof.Math.Quantum.OpenOps
import Sylvanite.Proof.Math.Quantum.Equiv
/-! Opening inputs lazily: measuring at each reveal disturbs the game little. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum.Points
open Open
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {G P α : Type} (X : Points R G P)

abbrev GX (R : Q → Type) (M : Reg Q) (G P : Type) := (Op R M ⊕ Q) ⊕ Gate M G P
abbrev GR : GX R M G P → Type := SumR (SumR OpR R) GateR

/-- Revealed points, open inputs, the sign accumulated so far, and the table. -/
structure St (R : Q → Type) (G P : Type) where
  rev : List (G × P)
  op : List (Q × P)
  μ : Part R → Bool
  L : Log Q R

abbrev Hd (R : Q → Type) (M : Reg Q) (G P : Type) :=
  ∀ x : GX R M G P, St R G P → KProg (Bas R M) (GR x × St R G P)

/-- What a gate shows on a view: nothing where the view has no entry. -/
noncomputable def vis (rev : List (G × P)) (p : Part R) (c : Q) : Option P :=
  (p c).bind (X.shown rev c)

noncomputable def gate (rev : List (G × P)) (L : Log Q R) (q : Query (fun _ : Q => Option P) M) :
    Lin (Bas R M) := swapAt L (base q) ∘ₗ gctrl L q (X.vis rev) ∘ₗ swapAt L (base q)

/-- The real calls on the table, reveals left out. -/
noncomputable def core (rev : List (G × P)) :
    ∀ x : GX R M G P, Log Q R → KProg (Bas R M) (GR x × Log Q R)
  | .inl (.inl o), L => co (.inl o) L
  | .inl (.inr q), L => cread q L
  | .inr (.reveal ..), L => .pure ((), L)
  | .inr (.test c), L => (fun o => (X.shown rev c o.1, o.2)) <$> cread c L
  | .inr (.query q), L => (·, L) <$> apply (X.gate rev L q)

def St.lift {β : Type} (s : St R G P) (o : β × Log Q R) : β × St R G P := (o.1, { s with L := o.2 })

/-- A program seen from the frame of the sign `μ`. -/
noncomputable def framed {β : Type} (μ : Part R → Bool) (L : Log Q R)
    (k : KProg (Bas R M) (β × Log Q R)) : KProg (Bas R M) (β × Log Q R) :=
  apply (sgn L μ) >>= fun _ => k >>= fun o => (fun _ => o) <$> apply (sgn o.2 μ)

theorem wp_framed {β : Type} (μ L) (k : KProg (Bas R M) (β × Log Q R)) (f ψ) :
    wp (framed μ L k) f ψ = wp k (fun o φ => f o (sgn o.2 μ φ)) (sgn L μ ψ) := by
  simp only [framed, wp_bind, wp_map, wp_apply]

noncomputable def toss (g : G) (a : P) (s : St R G P) : KProg (Bas R M) (Unit × St R G P) :=
  (fun θ => ((), { s with rev := (g, a) :: s.rev, μ := fun p => θ (X.find g a p) ^^ s.μ p })) <$>
    Comp.coin (signs M (X.find g a) s.L)

noncomputable def look (g : G) (a : P) (s : St R G P) : KProg (Bas R M) (Unit × St R G P) :=
  (fun o => ((), { s with rev := (g, a) :: s.rev, op := o.toList.map (·, a) ++ s.op })) <$>
    cmeas (X.find g a) s.L

/-- A handler from its reveals and its other calls. -/
def mk' (rv : G → P → St R G P → KProg (Bas R M) (Unit × St R G P))
    (k : ∀ x : GX R M G P, St R G P → KProg (Bas R M) (GR x × Log Q R)) : Hd R M G P
  | .inr (.reveal g a), s => rv g a s
  | .inl x, s => s.lift <$> k (.inl x) s
  | .inr (.test c), s => s.lift <$> k (.inr (.test c)) s
  | .inr (.query q), s => s.lift <$> k (.inr (.query q)) s

theorem cases' (x : GX R M G P) : (∃ g a, x = .inr (.reveal g a)) ∨
    (wN x = 0 ∧ ∀ rv k s, mk' rv k x s = s.lift <$> k x s) := by
  rcases x with x | _ | _ | _
  exacts [.inr ⟨rfl, fun _ _ _ => rfl⟩, .inl ⟨_, _, rfl⟩, .inr ⟨rfl, fun _ _ _ => rfl⟩,
    .inr ⟨rfl, fun _ _ _ => rfl⟩]

noncomputable def hA : Hd R M G P := mk' X.toss fun x s => X.core s.rev x s.L
noncomputable def hF : Hd R M G P := mk' X.toss fun x s => framed s.μ s.L (X.core s.rev x s.L)
noncomputable def hM : Hd R M G P := mk' X.look fun x s => X.core s.rev x s.L

noncomputable def val (h : Hd R M G P) (c : GateGame R M G P α) (g : α → ℝ≥0∞) (s : St R G P) :
    Vec (Bas R M) → ℝ≥0∞ := wp (c.sim h s) (out fun o => g o.1)

theorem val_query (h : Hd R M G P) (x k) (g : α → ℝ≥0∞) (s ψ) :
    val h (.query x k) g s ψ = wp (h x s) (fun o => val h (k o.1) g o.2) ψ := wp_sim_query ..

theorem nsq_gate (rev L) (q : Query (fun _ : Q => Option P) M) (ψ) :
    nsq (X.gate rev L q ψ) = nsq ψ := by
  simp only [gate, LinearMap.comp_apply, nsq_swapAt, nsq_gctrl]

theorem core_sub (rev) (x : GX R M G P) (L) : Sub (X.core rev x L) := by
  rcases x with (o | q) | _ | c | q
  exacts [co_sub _ _, cread_sub _ _, .pure _, (cread_sub _ _).map _,
    (Sub.apply fun ψ => (X.nsq_gate ..).le).map _]

theorem framed_sub {β : Type} (μ L) {k : KProg (Bas R M) (β × Log Q R)} (h : Sub k) :
    Sub (framed μ L k) :=
  (Sub.apply fun _ => (nsq_sgn ..).le).bind fun _ => h.bind fun _ =>
    (Sub.apply fun _ => (nsq_sgn ..).le).map _

theorem mk'_sub {rv} {k : ∀ x : GX R M G P, St R G P → KProg (Bas R M) (GR x × Log Q R)}
    (h : ∀ g a s, Sub (rv g a s)) (hk : ∀ x s, Sub (k x s)) (x s) : Sub (mk' rv k x s) := by
  rcases cases' x with ⟨g, a, rfl⟩ | ⟨-, e⟩
  exacts [h g a s, e .. ▸ (hk x s).map _]

theorem hA_sub (x : GX R M G P) (s) : Sub (X.hA x s) :=
  mk'_sub (fun _ _ _ => (Sub.coin _).map _) (fun _ _ => X.core_sub ..) x s
theorem hF_sub (x : GX R M G P) (s) : Sub (X.hF x s) :=
  mk'_sub (fun _ _ _ => (Sub.coin _).map _) (fun _ _ => framed_sub _ _ (X.core_sub ..)) x s
theorem look_sub (g a) (s : St R G P) : Sub (X.look (M := M) g a s) := (cmeas_sub ..).map _
theorem hM_sub (x : GX R M G P) (s) : Sub (X.hM x s) :=
  mk'_sub X.look_sub (fun _ _ => X.core_sub ..) x s

variable {g : α → ℝ≥0∞}

theorem val_eff {h : Hd R M G P} (hh : ∀ x s, Sub (h x s)) (hg : ∀ a, g a ≤ 1) (c s) :
    Eff (val h c g s) := Eff.wp (Sub.sim hh c s) fun o => Eff.out (fun o => hg o.1) o

/-- Measuring is running in a frame of random signs. -/
theorem val_hM (hg : ∀ a, g a ≤ 1) (c : GateGame R M G P α) (s s' : St R G P)
    (h₁ : s.rev = s'.rev) (h₂ : s.L = s'.L) (ψ) :
    val X.hM c g s (sgn s'.L s'.μ ψ) = val X.hF c g s' ψ := by
  induction c generalizing s s' ψ with
  | pure a => exact congrArg (g a * ·) (nsq_sgn ..)
  | sample p k ih => exact congrArg (Ex p) (funext fun b => ih b s s' h₁ h₂ ψ)
  | query x k ih =>
    rw [val_query, val_query]
    rcases cases' x with ⟨g', a, rfl⟩ | ⟨-, e⟩
    · let s₀ : St R G P := ⟨(g', a) :: s'.rev, [], fun _ => false, s'.L⟩
      have e₀ : ∀ t : St R G P, t.rev = s₀.rev → t.L = s₀.L →
          val X.hM (k ()) g t = val X.hF (k ()) g s₀ := fun t a b => funext fun φ => ih () t s₀ a b φ
      show wp (X.look g' a s) _ _ = wp (X.toss g' a s') _ _
      rw [look, toss, wp_map, wp_map, wp_coin]
      simp only [fun o : Option Q => e₀ { s with
        rev := (g', a) :: s.rev, op := o.toList.map (·, a) ++ s.op } (by simp [s₀, h₁]) h₂]
      rw [wp_cmeas_sgn _ (val_eff X.hF_sub hg _ _), h₂]
      refine congrArg (Ex _) (funext fun θ => ?_)
      rw [← e₀ s₀ rfl rfl]
      exact (congrArg _ (flip_flip ..)).trans (ih () s₀
        ⟨(g', a) :: s'.rev, s'.op, fun p => θ (X.find g' a p) ^^ s'.μ p, s'.L⟩ rfl rfl ψ)
    · rw [hM, hF, e, e, wp_map, wp_map, wp_framed, h₁, h₂]
      congr 1
      funext o φ
      exact (congrArg _ (sgn_sgn ..).symm).trans (ih o.1 (s.lift o).2 (s'.lift o).2 h₁ rfl _)

/-! ### The real game -/

theorem gate_eq {rev L} (q : Query (fun _ : Q => Option P) M) {ψ : Vec (Bas R M)} (h : Valid L ψ) :
    cquery L (q.via (X.shown rev)) ψ = X.gate rev L q ψ := by
  show swapAt L (base q) (ctrl L _ (swapAt L (base q) ψ)) =
    swapAt L (base q) (gctrl L q _ (swapAt L (base q) ψ))
  congr 1
  funext b
  rw [ctrl_apply, gctrl_apply]
  by_cases hb : ∃ x, target L (base (R := R) q) b.1 = some x ∧ b.2 x = none
  · obtain ⟨x, h1, h2⟩ := hb
    have : ∀ w, q.at' w = q.at' b.1 → swapAt L (base q) ψ (w, b.2) = 0 := fun w e => by
      rw [swapAt_of_some ((target_congr (q := base q) e fun _ _ => rfl).trans h1)]
      exact h x (target_eq_some.1 h1).2 _ h2
    rw [this _ (at_src (q := q.via _) b), this _ (keeps_symm ..)]
  · refine congrArg (fun w => swapAt L (base q) ψ (w, b.2)) (reads_symm q fun c e => ?_)
    have : view L b.2 c ≠ none := fun e' => by
      have hL : L.get c = none := by
        cases h' : L.get c with
        | none => rfl
        | some r => simp [view_of_get h'] at e'
      exact hb ⟨⟨c, q.dom _ c e⟩, target_eq_some.2 ⟨e, hL⟩,
        (view_of_none ⟨c, _⟩ hL _).symm.trans e'⟩
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 this
    simp [vis, Part.total, hr]

theorem val_hA (c : GateGame R M G P α) (s : St R G P) {ψ} (h : Valid s.L ψ) :
    cval (c.sim X.real s.rev) (fun o => g o.1) s.L ψ = val X.hA c g s ψ := by
  induction c generalizing s ψ with
  | pure a => rfl
  | sample p k ih => exact congrArg (Ex p) (funext fun b => ih b s h)
  | query x k ih =>
    rw [val_query, cval, Comp.sim_query, wp_sim_bind]
    rcases x with (o | q) | ⟨g', a⟩ | c | q
    · simp only [real, op, hA, mk', core, wp_map, Comp.sim_map, Comp.sim_ask]
      exact wp_congr_always ((co_valid _ h).mono fun o φ h => ih o.1 (s.lift o).2 h)
    · simp only [real, op, hA, mk', core, wp_map, Comp.sim_map, Comp.sim_ask]
      exact wp_congr_always ((co_valid (.inr (.ask q)) h).mono fun o φ h => ih o.1 (s.lift o).2 h)
    · show _ = wp (X.toss g' a s) _ _
      rw [toss, wp_map, wp_coin, ← ex_const (signs M (X.find g' a) s.L) (wp _ _ _)]
      exact congrArg (Ex _) (funext fun θ => ih () ⟨_, _, _, _⟩ h)
    · simp only [real, op, hA, mk', core, wp_map, Comp.sim_map, Comp.sim_ask]
      exact wp_congr_always ((co_valid (.inr (.ask c)) h).mono fun o φ h =>
        ih _ (s.lift o).2 h)
    · have := co_valid (.inl (.query (q.via (X.shown s.rev)))) h
      simp only [real, op, hA, mk', core, co, wp_map, Comp.sim_map, Comp.sim_ask, wp_apply,
        always_map, always_apply] at this ⊢
      rw [← X.gate_eq q h]
      exact ih () s this

/-! ### The frame -/

theorem pr_list {γ ι : Type} (p : PMF γ) (E : ι → γ → Prop) {ε : ℝ≥0∞} (l : List ι)
    (h : ∀ i ∈ l, Pr p (E i) ≤ ε) : Pr p (fun a => ∃ i ∈ l, E i a) ≤ l.length * ε := by
  induction l with
  | nil => simp [Pr]
  | cons i l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm]
    exact (Privacy.Pr_or ..).trans
      (add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

variable {ε : ℝ≥0∞}

theorem pr_rev (hε : ∀ c a, Pr (unif R c) (fun r => X.pt c r = a) ≤ ε) (rev : List (G × P)) (c) :
    Pr (unif R c) (fun r => (X.grp c, X.pt c r) ∈ rev) ≤ rev.length * ε :=
  (Privacy.Pr_mono _ fun _ _ h => ⟨_, h, rfl⟩).trans
    (pr_list _ (fun i r => X.pt c r = i.2) rev fun i _ => hε c i.2)

/-- The sign sees a new entry only if its point is revealed. -/
def Quiet (rev : List (G × P)) (μ : Part R → Bool) : Prop :=
  ∀ p : Part R, ∀ c r, p c = none → (X.grp c, X.pt c r) ∉ rev → μ (update p c (some r)) = μ p

theorem find_update {g' a} {p : Part R} {c r} (hp : p c = none) (h : (X.grp c, X.pt c r) ≠ (g', a)) :
    X.find g' a (update p c (some r)) = X.find g' a p := by
  unfold find
  congr 1
  ext c'
  by_cases e : c' = c
  · subst e
    simp only [Set.mem_ofPred_eq, update_self, hp, Option.some.injEq, exists_eq_left', reduceCtorEq,
      false_and, exists_false, and_false, iff_false]
    exact fun e => h (Prod.ext e.1 e.2)
  · simp [update_of_ne e]

theorem both_read {μ m} {L : Log Q R} (h : Calm μ m) (q : Q) (ψ : Vec (Bas R M)) :
    Both (cread q L) (framed μ L (cread q L)) ψ (8 * rt (2 * m) * rt (nsq ψ)) := by
  cases hL : L.get q with
  | some r => exact both_of_eq (fun f _ => by simp [wp_framed, cread_of_some hL, sgn_sgn]) _
  | none =>
    by_cases hq : q ∈ M.D
    · refine both_sum (fun r => (r, ⟨q, r⟩ :: L)) (fun r => take ⟨q, hq⟩ r (swap ⟨q, hq⟩ ψ))
        (fun r => take ⟨q, hq⟩ r (sgn L μ (swap ⟨q, hq⟩ (sgn L μ ψ)))) (fun f _ => ?_) ?_
      · rw [wp_framed]
        exact ⟨wp_cread_in ⟨q, hq⟩ hL f, (wp_cread_in ⟨q, hq⟩ hL _).trans
          (Finset.sum_congr rfl fun r _ => congrArg _ (sgn_take (x := ⟨q, hq⟩) hL r _))⟩
      · simp only [← map_sub]
        refine (rt_mono (sum_nsq_take (R := R) ⟨q, hq⟩ _)).trans ?_
        rw [nsq_sub_comm]
        exact (sgn_swap h (x := ⟨q, hq⟩) hL ψ).trans (by gcongr; norm_num)
    · refine both_Ex (unif R q) (fun r => (r, ⟨q, r⟩ :: L)) (fun _ => ψ)
        (fun r => sgn (⟨q, r⟩ :: L) μ (sgn L μ ψ)) (fun f _ => ?_) ?_
      · rw [wp_framed, wp_cread_out hq hL, wp_cread_out hq hL]
        exact ⟨rfl, rfl⟩
      · simp only [nsq_sub_comm ψ]
        refine (rt_mono (sgn_fresh h hL hq ψ)).trans ?_
        rw [rt_mul, ← rt_sq_mul 8]
        gcongr
        exact rt_mono (by rw [← mul_assoc]; gcongr; norm_num)

theorem framed_map {β γ : Type} (μ L) (k : KProg (Bas R M) (β × Log Q R)) (u : β → γ) (f ψ) :
    wp (framed μ L ((fun o => (u o.1, o.2)) <$> k)) f ψ =
      wp ((fun o => (u o.1, o.2)) <$> framed μ L k) f ψ := by
  simp only [wp_framed, wp_map]

theorem both_core {μ m L} (h : Calm μ m) (rev) (x : GX R M G P) (ψ : Vec (Bas R M)) :
    Both (X.core rev x L) (framed μ L (X.core rev x L)) ψ (wT x * (8 * rt (2 * m)) * rt (nsq ψ)) := by
  rcases x with ((I | q) | q) | _ | c | q
  · refine both_of_eq (fun f _ => ?_) _
    rw [wp_framed]
    refine (wp_co_act I f).trans (.symm ((wp_co_act I _).trans ?_))
    simp only [sgn_onW, sgn_sgn]
  · refine both_one ((), L) (cquery L q ψ) (sgn L μ (cquery L q (sgn L μ ψ))) (fun f _ => ?_) ?_
    · rw [wp_framed]
      exact ⟨wp_co_query q f, wp_co_query q _⟩
    · rw [nsq_sub_comm]
      simp only [wT, Nat.cast_one, one_mul]
      exact sgn_sandwich h q _ nsq_ctrl (sgn_ctrl q) ψ
  · simp only [wT, Nat.cast_one, one_mul]
    exact both_read h q ψ
  · exact both_of_eq (fun f _ => by simp [core, wp_framed, sgn_sgn]) _
  · have := (both_read (L := L) h c ψ).map fun o => (X.shown rev c o.1, o.2)
    simp only [wT, Nat.cast_one, one_mul]
    exact ⟨fun f hf => (this.1 f hf).trans_eq (by rw [core, framed_map]),
      fun f hf => by rw [core, framed_map]; exact this.2 f hf⟩
  · refine both_one ((), L) (X.gate rev L q ψ) (sgn L μ (X.gate rev L q (sgn L μ ψ)))
      (fun f _ => ?_) ?_
    · simp only [core, wp_framed, wp_map, wp_apply, and_self]
    · rw [nsq_sub_comm]
      simp only [wT, Nat.cast_one, one_mul]
      exact sgn_sandwich h (base q) _ (nsq_gctrl q _) (sgn_gctrl q _) ψ

theorem frame_close (hε : ∀ c a, Pr (unif R c) (fun r => X.pt c r = a) ≤ ε)
    {c : GateGame R M G P α} {T n : ℕ} (hT : c.Cost wT T) (hn : c.Cost wN n) (hg : ∀ a, g a ≤ 1)
    (L ψ) :
    let s : St R G P := ⟨[], [], fun _ => false, L⟩
    let d := T * (8 * rt (2 * (n * ε))) * rt (nsq ψ)
    rt (val X.hA c g s ψ) ≤ rt (val X.hM c g s ψ) + d ∧
    rt (val X.hM c g s ψ) ≤ rt (val X.hA c g s ψ) + d := by
  intro s d
  rw [show val X.hM c g s ψ = val X.hF c g s ψ from X.val_hM hg c s s rfl rfl ψ]
  have dev : ∀ t x (s : St R G P) (ψ : Vec (Bas R M)), t + wN x ≤ n →
      (s.rev.length ≤ t ∧ X.Quiet s.rev s.μ) → Both (X.hA x s) (X.hF x s) ψ
        ((wT x * (8 * rt (2 * (n * ε))) + wT x * 0) * rt (nsq ψ)) := fun t x s ψ ht h => by
    rcases cases' x with ⟨g', a, rfl⟩ | ⟨-, e⟩
    · exact ⟨.refl _ _ _, .refl _ _ _⟩
    · rw [hA, hF, e, e, mul_zero, add_zero]
      refine (X.both_core (fun p c hp => ?_) ..).map _
      refine (Privacy.Pr_mono _ fun r _ hr => by_contra fun h' => hr (h.2 p c r hp h')).trans
        ((X.pr_rev hε ..).trans ?_)
      gcongr
      omega
  have := hybrid_budget X.hA_sub X.hF_sub (fun t s _ => s.rev.length ≤ t ∧ X.Quiet s.rev s.μ)
    wN wT wT (8 * rt (2 * (n * ε))) 0 n (fun t x s ψ _ h => ?_) hn hT hT
    (fun o => Eff.out (g := fun o => g o.1) (fun o => hg o.1) o) (t := 0) (s := s) (ψ := ψ)
    (by omega) ⟨le_rfl, fun _ _ _ _ _ => rfl⟩
  · simp only [mul_zero, add_zero] at this dev
    exact ⟨this.1 fun t x s ψ a b => (dev t x s ψ a b).1, this.2 fun t x s ψ a b => (dev t x s ψ a b).2⟩
  · rcases cases' x with ⟨g', a, rfl⟩ | ⟨e₀, e⟩
    · show Always (X.toss g' a s) _ _
      rw [toss, always_map, always_coin]
      refine fun θ _ => ⟨Nat.succ_le_succ h.1, fun p c r hp hr => ?_⟩
      simp only [List.mem_cons, not_or] at hr
      simp only [h.2 p c r hp hr.2, X.find_update hp hr.1]
    · rw [hF, e, always_map, e₀]
      exact .of_forall _ (fun _ _ => h) _

end Sylvanite.Quantum.Points
