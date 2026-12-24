import RangeKeys.Proof.OnceStep
import RangeKeys.Proof.Frame
import Common.Hops.Main
/-! # Two challenges at one index need a collision of `G` -/
noncomputable section
namespace RangeKeys.Once
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting}

abbrev Held (G : Setting) := ((Rho × Mat) × Pairs G) × State G
def first : O G (((Rho × Mat) × Keys G) × Held G) := do
  let a ← sample (unif (Rho × Mat)); let k ← each G.N fun _ => G.Γ.keygen.via hash
  pure ((a, fun i => (k i).1), (a, k), .empty)
def step (c : (Rho × Mat) × Pairs G) (x : Move G) (s : State G) : O G (x.Reply × State G) :=
  (host c.1 x s).via (below c.1.2 fun i => (c.2 i).2)
def steps (x : Move G) (u : Held G) : O G (x.Reply × Held G) := (fun r => (r.1, u.1, r.2)) <$> step u.1 x u.2
/-- The real game, won on two challenges. -/
def twice (G : Setting) : Verdict G := Game.on Point.law first steps fun _ u => pure (decide u.2.Twice)
def watch : Point G → Bool | .g .. => true | _ => false
def mark : (z : Point G) → z.Ans → Dig | .g .., o => o.1 | _, _ => 0

theorem chance_twice (𝒜 : Adversary G) : chance 𝒜 (·.s.Twice) ≤ (twice G).chance 𝒜 := by
  have e1 (p : O G (Ending G)) : lazy Point.law ((·.s.Twice) <$> p) (fun _ => none) True =
      lazy Point.law ((fun e => decide e.s.Twice) <$> p) (fun _ => none) true := by
    rw [lazy_map, lazy_map, PMF.map_apply, PMF.map_apply]
    exact tsum_congr fun e => by by_cases h : e.s.Twice <;> simp [h]
  rw [chance, e1, twice, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine lazy_le_of_fixed _ fun g => le_of_eq ?_
  simp only [RangeKeys.game, play_eq, body, Hop.play, first, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind,
    bind_map_left, Functor.map_map, Hop.fixed_bind]
  refine congrArg (fun p : PMF Bool => p true) (congrArg _ (funext fun a => congrArg _ (funext fun k => ?_)))
  rw [show steps = fun x (u : Held G) => (fun r => (r.1, u.1, r.2)) <$> step u.1 x u.2 from rfl, serve_const step,
    Hop.fixed_map, PMF.bind_map, Common.via_serve]
  refine congrArg _ (funext fun r => ?_)
  rw [Hop.fixed_map]; exact PMF.map_const _ (decide r.2.Twice)

/-! ## The log holds the tests behind each charged challenge -/
variable (g : (z : Point G) → z.Ans)
def Backed (u : Held G × Seen (Point.Ans (G := G))) : Prop := ∀ κ l v c, (u.1.2.proc κ l).known v = some c →
  From g u.1.1.1 (fun z => ⟨z, g z⟩ ∈ u.2) u.1.2 κ l v c
theorem From.mono {a} {seen seen' : Point G → Prop} {s s' : State G} {κ l v c} (h : From g a seen s κ l v c)
    (e : ∀ x op, seen (.g x op) → seen' (.g x op)) (le : s.Le s') : From g a seen' s' κ l v c :=
  let ⟨π, r, ops, h1, h2, h3⟩ := h; ⟨π, r, ops, le.holdsRequest h1, fun i => ⟨e _ _ (h2 i).1, (h2 i).2⟩, h3⟩
theorem logged_grows {α : Type} (p : O G α) (l : Seen _) :
    ∀ r ∈ (fixed g (p.serve (logger watch) l)).support, l ⊆ r.2 := by
  induction p generalizing l with
  | ret a => intro r hr; rewrite [(PMF.mem_support_pure_iff _ _).1 hr]; exact List.Subset.refl _
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b l r hb
  | ask z k ih =>
    intro r hr
    refine List.Subset.trans ?_ (ih (g z) _ r hr)
    split
    · exact List.subset_cons_self ..
    · exact List.Subset.refl _
theorem fixed_leaves {α : Type} {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α}
    (h : Leaves P p) : ∀ r ∈ (fixed g p).support, P r := by
  induction p with
  | ret a => intro r hr; rwa [(PMF.mem_support_pure_iff _ _).1 hr]
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hb
  | ask z k ih => exact ih _ (h _)
theorem backed_step (x : Move G) (u : Held G) (L) (h : Backed g (u, L)) :
    ∀ r ∈ (fixed g ((steps x u).serve (logger watch) L)).support, Backed g (r.1.2, r.2) := by
  intro r hr
  have grow := logged_grows g _ L r hr
  have still (e : Leaves (fun y => y.2 = u.2) (step u.1 x u.2)) : Backed g (r.1.2, r.2) := by
    have : r.1.2 = u := fixed_leaves g (leaves_serve (leaves_bind (P' := fun y => y.2 = u) e fun y hy => by
      show (u.1, y.2) = u; rw [hy]) _ _) r hr
    rw [this]; exact fun κ l v c hc => (h κ l v c hc).mono g (fun _ _ => (grow ·)) (.refl _)
  cases x with
  | hash y => exact still fun _ => rfl
  | commit e op => exact still fun _ => rfl
  | sign i m =>
    refine still (leaves_via ?_ _)
    simp only [host]; split
    · exact leaves_map _ fun _ => rfl
    · rfl
  | ask κ l y =>
    by_cases hl : l ∈ G.C
    · exact still (leaves_via (by simp only [host, if_pos hl]; rfl) _)
    have e : step u.1 (.ask κ l y) u.2 = (act u.2 κ l u.1.1 y).via (real u.1.1.2) := by
      simp only [step, host, if_neg hl, Common.via_via, Common.via_call]; rfl
    have nd := noDraw_via (noDraw_act u.2 κ l u.1.1 y) (noDraw_real u.1.1.2)
    rw [steps, e, fixed_eval g (noDraw_serve (r := logger watch) (noDraw_map _ nd) (fun _ _ _ => trivial) L),
      PMF.mem_support_pure_iff, eval_logger, eval_map, asked_map] at hr
    subst hr
    have le := (leaves_eval g (leaves_via (act_next u.1.1 u.2 κ l y) (real u.1.1.2))).le
    intro κ' l' v c hc
    rcases act_from g u.1.1 u.2 κ l y κ' l' v c _ rfl hc with h1 | h1
    · exact (h κ' l' v c h1).mono g (fun _ _ => List.mem_append_right _) le
    · exact h1.mono g (fun _ _ hz => List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hz, rfl⟩))) le
theorem clash {E w} (hG : G.Fit E w) {u : Held G} {L} (h : Backed g (u, L)) (t : u.2.Twice) : ¬ Hop.Apart mark L := by
  obtain ⟨κ, l, l', v, c, c', h1, h2, ne⟩ := t
  obtain ⟨π, r, ops, a1, a2, rfl⟩ := h κ l v c h1
  obtain ⟨π', r', ops', b1, b2, rfl⟩ := h κ l' v c' h2
  obtain ⟨rfl, e1, e2⟩ := ((agree G E w hG u.2 κ l l').2.2 π π' v r r' a1).2 b1
  intro apart
  have : ops = ops' := funext fun i => by
    have := apart _ (a2 i).1 _ (b2 i).1 ((a2 i).2.trans (b2 i).2.symm)
    simpa using this
  exact ne (by rw [this, challengeAt, challengeAt, e1, e2])
theorem logged_le {E w} (hG : G.Fit E w) (𝒜 : Adversary G) :
    ((twice G).logged Move.isHash watch fun b _ _ => b).chance 𝒜 ≤
      ((twice G).logged Move.isHash watch fun _ _ L => ¬ Hop.Apart mark L).chance 𝒜 := by
  have : ∀ z, Countable ((twice G).V z) := fun z : Point G => inferInstanceAs (Countable z.Ans)
  refine on_le _ (fun g s t => s = t ∧ Backed g s) (fun g F F' h => avg_le_avg fun y hy => h _ _ _ ⟨rfl, ?_⟩)
    (fun g x s t F F' ⟨e, b⟩ h => e ▸ avg_le_avg fun y hy => h _ _ _ ⟨rfl, ?_⟩) (fun g f s t ⟨e, b⟩ => ?_) 𝒜
  · refine fixed_leaves g (P := fun y => Backed g y.2) (leaves_bind (leaves_serve (P := fun y => y.2.2 = State.empty) ?_ _ _)
      fun r hr κ l v c hc => ?_) y hy
    · show Leaves _ (raise (lower first)); rw [raise_lower]
      exact leaves_any _ fun _ => leaves_any _ fun _ => rfl
    · have hc : (r.1.2.2.proc κ l).known v = some c := hc
      rw [hr] at hc; exact absurd hc (by simp [State.empty])
  · have e' : raise ((twice G).host x s.1) = steps x s.1 := raise_lower _
    rw [e'] at hy
    split at hy
    · rename_i o
      refine fixed_leaves g (P := fun y => Backed g y.2) ?_ y hy
      cases x with
      | hash | commit => exact fun _ => b
      | ask | sign => simp [Move.isHash] at o
    · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((Hop.fixed_map g _ _).symm ▸ hy :)
      exact backed_step g x s.1 s.2 b r hr
  · subst e
    show (PMF.pure (@decide (decide s.1.2.Twice = true) (propDecidable _)) : PMF Bool) true ≤
      PMF.pure (@decide (¬ Hop.Apart mark s.2) (propDecidable _)) true
    by_cases t : s.1.2.Twice
    · simp [t, clash g hG b t]
    · simp [t]

/-! ## Counts -/
theorem spread : Spread (twice G) watch mark (1 / 2 ^ 512) := by
  intro z z' y' w _ _
  rw [← mean_ind, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  match z, w with
  | .g e op, _ =>
    show mean (unif (Dig × Cover G)) (fun o => ind (o.1 = mark z' y')) ≤ _
    have := mean_ind_mem_le (unif Dig) (ε := 1 / 2 ^ 512) (fun d => by
      rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl,
        ← pow_mul, Nat.cast_pow, Nat.cast_ofNat, one_div]) {mark z' y'} 1 (by simp)
    rw [mean_unif_prod]; simpa using this
theorem profile : (twice G).Profile Move.isHash (fun _ => false) fun _ => 1 := by
  intro x s h
  cases x with
  | hash y => exact ⟨lower (hash y), rfl, fun _ => weigh_side _ le_rfl⟩
  | commit e op => exact ⟨lower (commit e op), rfl, fun _ => weigh_side _ le_rfl⟩
  | ask | sign => simp [Move.isHash] at h
def costly : Need G → Bool | .commit .. | .test .. | .sealed _ => true | _ => false
theorem real_calls (A : Mat) (x : Need G) : (real A x).Calls watch (1 * (costly x).toNat) := by
  have sh (κ l) (π : Plan G) (w) : (shares κ l π w).Calls watch 0 :=
    (Prog.Calls.each (a := 0) fun i => Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.call_zero rfl 0).map).mono (by simp)
  cases x with
  | sealed e => exact ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | openings κ π w l => exact (sh ..).map
  | response κ π v l c => exact Prog.Calls.bind (sh ..) fun _ => Prog.Calls.bind (sh ..) fun _ => Prog.Calls.pure _ 0
  | _ => exact ⟨le_rfl, fun _ => trivial⟩
theorem act_calls (hN : 1 ≤ G.N) (s : State G) (κ l a) (x : Ask G) : (act s κ l a x).Calls costly (G.N + G.Λ) := by
  have hD : G.D ≤ G.N := by unfold Setting.D Setting.f; omega
  have pad (π : Plan G) (w ops) : (pads κ π w ops).Calls costly G.N :=
    Prog.Calls.bind_le (Prog.Calls.each fun _ => Prog.Calls.call_one _) (fun _ => Prog.Calls.pure _ 0) (by omega)
  have res (s : State G) (π v c n) : (respond s κ l π v c).Calls costly n :=
    Prog.Calls.ite (Prog.Calls.call_zero rfl n).map trivial
  cases x with
  | deal =>
    exact Prog.Calls.ite trivial (Prog.Calls.bind_le (Prog.Calls.each fun _ => Prog.Calls.call_one _) (fun _ =>
      Prog.Calls.bind (Prog.Calls.each (a := 0) fun _ => Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.pure _ 0) (by omega))
  | take i =>
    exact Prog.Calls.ite (Prog.Calls.bind_le (Prog.Calls.each fun _ => Prog.Calls.call_one _)
      (fun _ => Prog.Calls.pure _ 0) (by omega)) trivial
  | give | echoDeal | echoPlan => trivial
  | spares =>
    simp only [act]; split
    · exact Prog.Calls.ite (Prog.Calls.bind_le (Prog.Calls.each (a := G.Λ * 0) fun _ => Prog.Calls.each fun _ =>
        Prog.Calls.ite (Prog.Calls.call_zero rfl 0) trivial) (fun _ => Prog.Calls.pure _ 0) (by simp)) trivial
    · trivial
  | openKey | «open» =>
    simp only [act]; split
    · exact Prog.Calls.ite (Prog.Calls.call_zero rfl _).map trivial
    · trivial
  | vouch =>
    simp only [act]; split
    · exact Prog.Calls.ite (Prog.Calls.bind_le (pad ..) (fun _ => Prog.Calls.pure _ 0) (by omega)) trivial
    · trivial
  | request =>
    simp only [act]; split
    · exact Prog.Calls.ite ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩ trivial
    · trivial
  | answer v ops =>
    simp only [act]; split
    · refine Prog.Calls.ite ?_ trivial
      cases (s.proc κ l).known v with
      | some c => exact res ..
      | none =>
        refine Prog.Calls.bind_le (b := 0) (pad ..) (fun o => ?_) (by omega)
        cases o with
        | none => trivial
        | some p => exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => Prog.Calls.ite (res ..) trivial⟩⟩
    · trivial
theorem hashes_free {α : Type} (p : P α) : (p.via (hash (G := G))).Calls watch 0 := by
  simpa using Prog.Calls.via (o := fun _ => false) (o' := watch) (k := 0) (g := hash (G := G))
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none p 0)
theorem own (hN : 1 ≤ G.N) (𝒜 : Adversary G) {n : ℕ} (hA : Sends Move.isHash 𝒜 n) :
    (twice G).Own Move.isHash (onSide watch) 𝒜 ((G.N + G.Λ) * (n + 2)) := by
  have fin {β : Type} {p : O G β} (h : p.Calls watch (G.N + G.Λ)) :
      Law.Spends (onSide watch) (lower p) (G.N + G.Λ) fun _ _ => True := by
    refine spends_of (Prog.Calls.law ?_) (Hop.leaves_true _)
    exact (Prog.Calls.via (k := 1) (o' := onSide watch) (g := fun z => call (R := Two Nothing Point.Ans) (Sum.inr z))
      (fun z => ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le
  refine (owns _ _ _ _ _ _ _ _ (twice G) _ _ 𝒜 n hA).1 (fun _ => True) _ ⟨fun _ => fin ?_, fun x s o _ => fin ?_, fun f s _ => trivial⟩
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (Prog.Calls.each fun _ => hashes_free _)
      (fun _ => Prog.Calls.pure _ 0) (by simp)
  · refine Prog.Calls.map ?_
    cases x with
    | hash | commit => simp [Move.isHash] at o
    | ask κ l y =>
      simp only [step, host]; split
      · trivial
      · simp only [Common.via_via, Common.via_call]
        exact (Prog.Calls.via (real_calls s.1.1.2) (act_calls hN s.2 κ l s.1.1 y)).mono (one_mul _).le
    | sign i m =>
      simp only [step, host]; split
      · rw [Common.via_map, Common.via_call]; exact ((hashes_free _).mono (Nat.zero_le _)).map
      · trivial

theorem oneChallenge : OneChallenge := fun G E w hG 𝒜 n v hA hv => by
  obtain ⟨h1, h2⟩ := collides _ _ _ _ (twice G) Move.isHash watch 𝒜
  refine (chance_twice 𝒜).trans (h1.symm.trans_le ((logged_le hG 𝒜).trans ?_))
  exact ((h2 v 1 _ profile hv).1 Dig mark _ (by positivity) spread).1 (own hG.size.1 𝒜 hA)
end RangeKeys.Once
