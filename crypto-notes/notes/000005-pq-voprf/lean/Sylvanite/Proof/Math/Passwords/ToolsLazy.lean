import Sylvanite.Proof.Math.Passwords.ToolsRun
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-! Tools proved on lazily sampled tables. -/
open ENNReal
namespace Sylvanite.Pw
open Sylvanite.Comp Final Final.Model Final.Uc Privacy
variable {P P' J α : Type} {RP : P → Type} {RP' : P' → Type}
  [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
  [DecidableEq P'] [∀ p, Fintype (RP' p)] [∀ p, Nonempty (RP' p)]

section
variable {Q : Type} {R : Q → Type} {M : Model Q R}

theorem unif_map_perm {A : Type} [Fintype A] [Nonempty A] (e : Equiv.Perm A) :
    (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype A := by
  ext b; rw [map_equiv_apply]; simp

theorem twist_eq (c : M.Adv (Twist RP ⊕ P') (SumR (fun q : Twist RP => RP q.1) RP') α) :
    runP M (Prod.fst <$> wrap twist c []) = runP M (via untwist c) := by
  let D := unif (SumR RP RP')
  rw [runP_eq_runH, runP_eq_runH, runH_map,
    runH_via (hg := fun
      | .inl q, L => ro D (.inl q.1) L
      | .inr p, L => ro D (.inr p) L),
    runH_wrap (hk := fun
      | .inl q, s => (ro D (.inl q.1) s.2).map fun o =>
          ((s.1.get q.1).getD q.2 o.1, if (s.1.get q.1).isSome then s.1 else q :: s.1, o.2)
      | .inr p, s => (ro D (.inr p) s.2).map fun o => (o.1, s.1, o.2)), PMF.map_comp]
  · refine runH_fst_eq (fun s L => (∀ p, L.get (.inr p) = s.2.get (.inr p)) ∧
      ∀ p, (∀ e, s.1.get p = some e → L.get (.inl p) = (s.2.get (.inl p)).map e) ∧
        (s.1.get p = none → s.2.get (.inl p) = none ∧ L.get (.inl p) = none))
      ?_ c ⟨fun _ => rfl, fun _ => ⟨nofun, fun _ => ⟨rfl, rfl⟩⟩⟩
    rintro (⟨p, e⟩ | p) ⟨E, L⟩ L' ⟨h1, h2⟩
    · have h3 : ∀ p' e', Log.get (if (E.get p).isSome then E else ⟨p, e⟩ :: E) p' = e' →
          (p' = p ∧ HEq e' (some ((E.get p).getD e))) ∨ (p' ≠ p ∧ E.get p' = e') := by
        rintro p' _ rfl
        by_cases h : p' = p
        · subst h; left; cases h : E.get p' <;> simp [h]
        · right; split_ifs <;> simp [h, Log.get_cons_ne h]
      refine .map_left (ro_lift (D := D) (D' := D) (q := .inl p) (q' := .inl p) ((E.get p).getD e)
        (unif_map_perm _) ?_ (fun a h => ?_) fun a h => ?_)
      · cases h : E.get p with
        | none => rw [((h2 p).2 h).1, ((h2 p).2 h).2]; rfl
        | some e => exact (h2 p).1 e h
      · refine ⟨rfl, h1, fun p' => ⟨fun e' he => ?_, fun he => ?_⟩⟩
        · rcases h3 _ _ he with ⟨rfl, he⟩ | ⟨-, he⟩
          · cases h' : E.get p' with
            | none => rw [((h2 p').2 h').1] at h; cases h
            | some e'' => rw [h'] at he; cases he; exact (h2 p').1 _ h'
          · exact (h2 p').1 _ he
        · rcases h3 _ _ he with ⟨rfl, he⟩ | ⟨-, he⟩
          · cases he
          · exact (h2 p').2 he
      · refine ⟨rfl, fun p' => ((Log.get_cons_ne (by simp) _ _).trans (h1 p')).trans
          (Log.get_cons_ne (by simp) _ _).symm, fun p' => ⟨fun e' he => ?_, fun he => ?_⟩⟩
        · rcases h3 _ _ he with ⟨rfl, he⟩ | ⟨hp, he⟩
          · cases he; dsimp only; rw [Log.get_cons_self, Log.get_cons_self]; rfl
          · dsimp only
            rw [Log.get_cons_ne (by simpa using hp), Log.get_cons_ne (by simpa using hp)]
            exact (h2 p').1 _ he
        · rcases h3 _ _ he with ⟨rfl, he⟩ | ⟨hp, he⟩
          · cases he
          · dsimp only
            rw [Log.get_cons_ne (by simpa using hp), Log.get_cons_ne (by simpa using hp)]
            exact (h2 p').2 he
    · refine .map_left (ro_lift (D := D) (D' := D) (q := .inr p) (q' := .inr p) id (PMF.map_id _)
        (by simpa using h1 p) (fun a _ => ?_) fun a _ => ?_)
      · exact ⟨rfl, h1, h2⟩
      · refine ⟨rfl, fun p' => ?_, fun p' => ?_⟩
        · by_cases e : p' = p
          · subst e; exact (Log.get_cons_self ..).trans (Log.get_cons_self ..).symm
          · exact ((Log.get_cons_ne (by simpa using e) _ _).trans (h1 p')).trans
              (Log.get_cons_ne (by simpa using e) _ _).symm
        · dsimp only
          rw [Log.get_cons_ne (by simp), Log.get_cons_ne (by simp)]
          exact h2 p'
  · rintro (_ | p) s m t <;> simp only [twist, run_map] <;> erw [run_call] <;>
      simp [PMF.map_comp, Function.comp_def, D]
  · rintro (_ | p) m t <;> exact run_call ..

/-! ### Guessing -/

/-- The two handlers of `guess` on the table. -/
noncomputable def tReal : ∀ q : Test RP ⊕ P, Log P RP → PMF (SumR (fun _ => Bool) RP q × Log P RP)
  | .inl q, L => (ro (unif RP) q.1 L).map fun o => (q.2 o.1, o.2)
  | .inr p, L => ro (unif RP) p L

noncomputable def tIdeal : ∀ q : Test RP ⊕ P, List P × Log P RP →
    PMF (SumR (fun _ => Bool) RP q × List P × Log P RP)
  | .inl q, s => if q.1 ∈ s.1 then (ro (unif RP) q.1 s.2).map fun o => (q.2 o.1, s.1, o.2)
      else PMF.pure (false, s)
  | .inr p, s => (ro (unif RP) p s.2).map fun o => (o.1, p :: s.1, o.2)

theorem run_testReal (q) (m : M.σ) (t) : (testReal (M := M) (RP := RP) q).run (prodH M.step (ro (unif RP))) (m, t) =
    (tReal q t).map fun o => (o.1, m, o.2) := by
  rcases q with q | q
  · simp only [testReal, run_map]; erw [run_call]; simp [tReal, PMF.map_comp, Function.comp_def]
  · exact run_call ..

open Classical in
theorem guess_aux {lam : ℝ≥0∞} {c : M.Adv (Test RP ⊕ P) (SumR (fun _ => Bool) RP) α} {n : ℕ}
    (hn : Calls c (Sum.elim (fun _ => 1) fun _ => 0) n)
    (hl : Calls c (Sum.elim (fun q => if Pr (unif RP q.1) (q.2 · = true) ≤ lam then 0 else 1) fun _ => 0) 0)
    (E : α → Prop) (m : M.σ) (l : List P) (L : Log P RP) (hL : ∀ p ∉ l, L.get p = none) :
    Pr (c.run (prodH M.step tReal) (m, L)) (fun o => E o.1) ≤
      Pr (c.run (prodH M.step tIdeal) (m, l, L)) (fun o => E o.1) + n * lam := by
  unfold Calls at hn hl
  induction hn generalizing m l L with
  | pure a n => simp
  | sample p k n _ ih =>
    simp only [run_sample, pr_bind_ex]
    exact ex_le_add _ fun b _ => ih b (hl.of_sample b) m l L hL
  | query q k n _ ih =>
    have hq := hl.of_query
    have hk := fun r => (hq.2 r).mono (Nat.sub_le _ _)
    have keep : ∀ p ∈ l, ∀ o ∈ (ro (unif RP) p L).support, ∀ p' ∉ l, o.2.get p' = none :=
      fun p hp o ho p' hp' => by
        rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e]
        · exact hL p' hp'
        · exact (Log.get_cons_ne (by rintro rfl; exact hp' hp) _ _).trans (hL p' hp')
    simp only [run_query, pr_bind_ex]
    rcases q with q | ⟨p, t⟩ | p
    · simp only [prodH, ex_map, Sum.elim_inl, zero_add]
      exact ex_le_add _ fun o _ => ih _ (hk _) _ l L hL
    · simp only [prodH, ex_map, tReal, tIdeal, Sum.elim_inl, Sum.elim_inr]
      split_ifs with hp
      · rw [ex_map]
        exact ex_le_add _ fun o ho => (ih _ (hk _) m l _ (keep p hp o ho)).trans (by gcongr; omega)
      · have ht : Pr (unif RP p) (t · = true) ≤ lam := by
          by_contra h
          have := hq.1
          simp only [Sum.elim_inr, Sum.elim_inl, if_neg h] at this
          omega
        have drop := run_drop (unif RP) M.step (via testReal (k false)) m p L
        simp only [run_via run_testReal] at drop
        have drop' := congrArg (Pr · E) drop
        simp only [pr_bind_ex, Pr_map] at drop'
        rw [ex_pure]
        refine le_trans (ex_mono (g := fun o => Pr ((k false).run (prodH M.step tReal) (m, o.2))
          (fun o => E o.1) + if t o.1 = true then 1 else 0) _ fun o _ => ?_) ?_
        · cases t o.1
          · simp
          · exact (Pr_le_one _ _).trans (by simp)
        · rw [ex_add, drop', ro_of_none _ (hL p hp), ex_map, Nat.cast_add, add_mul,
            Nat.cast_one, one_mul, add_comm lam, ← add_assoc]
          rw [pr_eq_ex] at ht
          exact add_le_add (ih _ (hk _) m l L hL) (le_of_eq_of_le (by congr!) ht)
    · simp only [prodH, ex_map, tReal, tIdeal, Sum.elim_inr, zero_add]
      refine ex_le_add _ fun o ho => ih _ (hk _) m _ _ fun p' hp' => ?_
      simp only [List.mem_cons, not_or] at hp'
      rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e]
      · exact hL p' hp'.2
      · exact (Log.get_cons_ne hp'.1 _ _).trans (hL p' hp'.2)

open Classical in
/-- Letting tests of unread cells fail changes a run by at most `n * lam`, if it makes at most `n` tests and
each passes with probability at most `lam`. -/
theorem guess {lam : ℝ≥0∞} {c : M.Adv (Test RP ⊕ P) (SumR (fun _ => Bool) RP) α} {n : ℕ}
    (hn : Calls c (Sum.elim (fun _ => 1) fun _ => 0) n)
    (hl : Calls c (Sum.elim (fun q => if Pr (unif RP q.1) (q.2 · = true) ≤ lam then 0 else 1) fun _ => 0) 0) :
    Close (n * lam) (runP M (via testReal c)) (runP M (Prod.fst <$> wrap testIdeal c [])) := by
  rw [runP_eq_runH, runP_eq_runH, runH_map, runH_via run_testReal, runH_wrap (hk := tIdeal)]
  · refine Close.of_le fun E => ?_
    simp only [runH, Pr_map, pr_bind_ex]
    exact ex_le_add _ fun m _ => guess_aux hn hl E m [] [] fun _ _ => rfl
  · rintro (q | p) s m t <;> simp only [testIdeal, tIdeal]
    · split_ifs
      · simp only [run_map]; erw [run_call]; simp [PMF.map_comp, Function.comp_def]
      · simp [PMF.pure_map]
    · simp only [run_map]; erw [run_call]; simp [PMF.map_comp, Function.comp_def]

end

/-! ### Hidden points -/
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O}

/-- A masked program reads only the hash function and the points outside `K`. On tables that agree on a
set `U` that holds those points it runs alike, keeps the agreement, and leaves the masked points alone. -/
theorem masked_local (K : Point → Prop) (U : Point → Prop) (hU : ∀ p, ¬ K p → U p)
    (d : Comp X (RX O) α) (A B : Log X (RX O)) (h1 : ∀ b, B.get (.inl b) = A.get (.inl b))
    (h2 : ∀ p, U p → B.get (.inr p) = A.get (.inr p)) :
    Lift (fun o o' => o.1 = o'.1 ∧ (∀ b, o'.2.get (.inl b) = o.2.get (.inl b)) ∧
        (∀ p, U p → o'.2.get (.inr p) = o.2.get (.inr p)) ∧ ∀ p, K p → o.2.get (.inr p) = A.get (.inr p)) 0
      ((d.subst (masked blank K)).run (ro (unif (RX O))) A)
      ((d.subst (masked blank K)).run (ro (unif (RX O))) B) := by
  rw [run_subst, run_subst]
  refine run_lift_zero (fun A' B' : Log X (RX O) => (∀ b, B'.get (.inl b) = A'.get (.inl b)) ∧
    (∀ p, U p → B'.get (.inr p) = A'.get (.inr p)) ∧ ∀ p, K p → A'.get (.inr p) = A.get (.inr p))
    ?_ d ⟨h1, h2, fun _ _ => rfl⟩
  have same : ∀ {A' B' : Log X (RX O)} {x y : X} (a : RX O x), B'.get y = A'.get y →
      Log.get (⟨x, a⟩ :: B') y = Log.get (⟨x, a⟩ :: A') y := fun {_ _ x y} a h => by
    by_cases e : y = x
    · subst e; simp
    · rw [Log.get_cons_ne e, Log.get_cons_ne e, h]
  rintro (b | p) A' B' ⟨g1, g2, g3⟩ <;> simp only [masked]
  · rw [run_ask, run_ask]
    exact ro_lift id (PMF.map_id _) (by simpa using g1 b) (fun _ _ => ⟨rfl, g1, g2, g3⟩) fun a _ =>
      ⟨rfl, fun b => same a (g1 b), fun p h => same a (g2 p h), fun p h =>
        (Log.get_cons_ne (by simp) _ _).trans (g3 p h)⟩
  · split_ifs with hp
    · exact .pure ⟨rfl, g1, g2, g3⟩
    · rw [run_ask, run_ask]
      exact ro_lift id (PMF.map_id _) (by simpa using g2 p (hU p hp)) (fun _ _ => ⟨rfl, g1, g2, g3⟩)
        fun a _ => ⟨rfl, fun b => same a (g1 b), fun p h => same a (g2 p h), fun p' h =>
          (Log.get_cons_ne (by rintro ⟨rfl⟩; exact hp h) _ _).trans (g3 p' h)⟩

/-- A handler that also keeps the record of `track`. -/
noncomputable def noted {RJ : J ⊕ P → Type} {σ : Type}
    (h : ∀ q : ((ef.model blank).E ⊕ X) ⊕ (J ⊕ P), σ → PMF (SumR (SumR (ef.model blank).RE (RX O)) RJ q × σ))
    (q : ((ef.model blank).E ⊕ X) ⊕ (J ⊕ P)) (s : (List J × (Point → Prop)) × σ) :
    PMF (SumR (SumR (ef.model blank).RE (RX O)) RJ q × (List J × (Point → Prop)) × σ) :=
  (h q s.2).map fun o => (o.1, note ef blank q s.1, o.2)

omit [DecidableEq P] in
theorem run_track {RJ : J ⊕ P → Type} {σ : Type} (h) (c : (ef.model blank).Adv (J ⊕ P) RJ α) (r) (s : σ) :
    c.run (noted h) (r, s) = ((track ef blank c r).run h s).map fun o => (o.1.1, o.1.2, o.2) := by
  rw [track, ← run_compose]; congr 1; funext q s
  simp [noted, compose, PMF.map_comp, Function.comp_def]

omit [DecidableEq P] in
theorem run_noted {RJ : J ⊕ P → Type} {σ : Type} (h) (c : (ef.model blank).Adv (J ⊕ P) RJ α) (r) (s : σ) :
    (c.run (noted h) (r, s)).map Prod.fst = (c.run h s).map Prod.fst := by
  rw [← run_map_state' (h := noted h) (h' := h) Prod.snd _ c (r, s), PMF.map_comp]; · rfl
  intro q s; simp only [noted, PMF.map_comp]; exact PMF.map_id _

/-- A point that is read only in hiding is a private cell. -/
theorem alias_eq [DecidableEq J] {pt : J → Point} (hpt : Function.Injective pt)
    {c : (ef.model blank).Adv (J ⊕ P) (SumR (fun _ => O) RP) α} {good : α → Prop}
    (h : (track ef blank c ([], fun _ => False)).All fun o => good o.1 → ∀ j ∈ o.2.1, ¬ o.2.2 (pt j))
    (E : α → Prop) :
    Pr (runP (ef.model blank) (via (hidden ef blank pt) c)) (fun a => E a ∧ good a) =
      Pr (runP (ef.model blank) c) fun a => E a ∧ good a := by
  let H₁ := fun q => (via (hidden (RP := RP) ef blank pt) (Comp.ask q)).run
    (prodH (ef.model blank).step (ro (unif RP)))
  let H₂ := prodH (ef.model blank).step (ro (unif (SumR (fun _ : J => O) RP)))
  let bad : List J × (Point → Prop) → Prop := fun r => ∃ j ∈ r.1, r.2 (pt j)
  have mono : ∀ q r, bad r → bad (note (P := P) ef blank q r) := by
    rintro ((e | b | p) | j | p) r ⟨j', h1, h2⟩
    exacts [⟨j', h1, .inl h2⟩, ⟨j', h1, h2⟩, ⟨j', h1, .inl h2⟩, ⟨j', .tail _ h1, h2⟩, ⟨j', h1, h2⟩]
  let Φ : (List J × (Point → Prop)) × (ef.τ × Log X (RX O)) × Log P RP →
      (List J × (Point → Prop)) × (ef.τ × Log X (RX O)) × Log (J ⊕ P) (SumR (fun _ => O) RP) → Prop :=
    fun s t => s.1 = t.1 ∧ s.2.1.1 = t.2.1.1 ∧ (∀ b, t.2.1.2.get (.inl b) = s.2.1.2.get (.inl b)) ∧
      (∀ p, (∀ j ∈ s.1.1, pt j ≠ p) → t.2.1.2.get (.inr p) = s.2.1.2.get (.inr p)) ∧
      (∀ j, t.2.2.get (.inl j) = if j ∈ s.1.1 then s.2.1.2.get (.inr (pt j)) else none) ∧
      (∀ p, (∀ j ∈ s.1.1, pt j ≠ p) → ¬ s.1.2 p → s.2.1.2.get (.inr p) = none) ∧
      ∀ p, t.2.2.get (.inr p) = s.2.2.get p
  have step : ∀ q s t, Φ s t → ¬ bad s.1 → Lift (fun o o' => (bad o.2.1 ∧ bad o'.2.1) ∨
      (o.1 = o'.1 ∧ Φ o.2 o'.2)) 0 (noted H₁ q s) (noted H₂ q t) := by
    rintro q ⟨r, ⟨τ, A⟩, L⟩ ⟨_, ⟨_, B⟩, L'⟩ ⟨rfl, rfl, g1, g2, g3, g4, g5⟩ hb
    by_cases hb' : bad (note ef blank q r)
    · exact .map_iff (.of_forall fun _ _ _ _ => .inl ⟨hb', hb'⟩)
    dsimp only at g1 g2 g3 g4 g5
    have ne : ∀ {x y : X} (a : RX O x) (L : Log X (RX O)), y ≠ x → Log.get (⟨x, a⟩ :: L) y = L.get y :=
      fun _ _ h => Log.get_cons_ne h _ _
    have same : ∀ {x y : X} (a : RX O x), B.get y = A.get y →
        Log.get (⟨x, a⟩ :: B) y = Log.get (⟨x, a⟩ :: A) y := fun {x y} a h => by
      by_cases e : y = x
      · subst e; simp
      · rw [ne _ _ e, ne _ _ e, h]
    refine .map_iff ?_
    simp only [H₁, H₂, via, subst_ask]
    rcases q with (e | b | p) | j | p
    · erw [run_alone, run_ask]
      have hk : ∀ j ∈ r.1, e.2 (pt j) := fun j hj => by_contra fun h => hb' ⟨j, hj, .inr h⟩
      refine .map_iff (.map_iff ((masked_local e.2 (fun p => ∀ j ∈ r.1, pt j ≠ p)
        (fun p hp j hj h => hp (h ▸ hk j hj)) (ef.impl e.1 τ) A B g1 g2).mono ?_ le_rfl))
      rintro ⟨o, A'⟩ ⟨_, B'⟩ ⟨rfl, k1, k2, k3⟩
      refine .inr ⟨rfl, rfl, rfl, k1, k2, fun j => (g3 j).trans ?_, fun p h1 h2 => ?_, g5⟩
      · exact if_ctx_congr Iff.rfl (fun hj => (k3 _ (hk j hj)).symm) fun _ => rfl
      · simp only [note, not_or, not_not] at h2
        exact (k3 p h2.2).trans (g4 p h1 h2.1)
    · erw [run_alone, run_ask]
      refine .map_iff (.map_iff (ro_lift id (PMF.map_id _) (by simpa using g1 b) ?_ ?_))
      · exact fun _ _ => .inr ⟨rfl, rfl, rfl, g1, g2, g3, g4, g5⟩
      refine fun a _ => .inr ⟨rfl, rfl, rfl,
          fun b => same a (g1 b), fun p h => same a (g2 p h), fun j => ?_, fun p h1 h2 => ?_, g5⟩
      · dsimp only; rw [ne _ _ (by simp)]; exact g3 j
      · dsimp only; rw [ne _ _ (by simp)]; exact g4 p h1 h2
    · erw [run_alone, run_ask]
      have hk : ∀ j ∈ r.1, pt j ≠ p := fun j hj h => hb' ⟨j, hj, .inr h⟩
      refine .map_iff (.map_iff (ro_lift id (PMF.map_id _) (by simpa using g2 p hk) ?_ ?_))
      · exact fun _ _ => .inr ⟨rfl, rfl, rfl, g1, g2, g3, fun p h1 h2 => g4 p h1 fun h => h2 (.inl h), g5⟩
      refine fun a _ => .inr ⟨rfl, rfl, rfl, fun b => same a (g1 b), fun p h => same a (g2 p h),
          fun j => (g3 j).trans ?_, fun p' h1 h2 => ?_, g5⟩
      · exact if_ctx_congr Iff.rfl (fun hj => (ne _ _ (by simpa using hk j hj)).symm) fun _ => rfl
      · simp only [note, not_or] at h2
        exact (ne _ _ (by simpa using h2.2)).trans (g4 p' h1 h2.1)
    · simp only [hidden]
      erw [run_alone]
      simp only [hon, subst_ask]
      erw [run_ask]
      have hj : L'.get (.inl j) = A.get (.inr (pt j)) := (g3 j).trans (by
        split_ifs with hj
        · rfl
        · exact (g4 _ (fun j' h e => hj (by rw [← hpt e]; exact h)) fun h => hb' ⟨j, .head _, h⟩).symm)
      refine .map_iff (.map_left (ro_lift (D := unif (RX O)) (D' := unif (SumR (fun _ : J => O) RP))
        (q := .inr (pt j)) (q' := .inl j) id
        ((PMF.map_id _).trans (unif_eq ..)) (by simpa using hj) ?_ ?_))
      · refine fun a ha => .inr ⟨rfl, rfl, rfl, g1,
          fun p h => g2 p fun j hj => h j (.tail _ hj), fun j' => ?_,
          fun p h => g4 p fun j hj => h j (.tail _ hj), g5⟩
        by_cases e : j' = j
        · subst e; simpa [note] using hj
        · simpa [note, e] using g3 j'
      refine fun a ha => .inr ⟨rfl, rfl, rfl,
          fun b => (g1 b).trans (ne _ _ (by simp)).symm, fun p h => ?_, fun j' => ?_, fun p h h' => ?_,
          fun p => (Log.get_cons_ne (by simp) _ _).trans (g5 p)⟩
      · exact (g2 p fun j hj => h j (.tail _ hj)).trans
          (ne _ _ (by simpa using (h j (.head _)).symm)).symm
      · by_cases e : j' = j
        · subst e; simp [note]
        · dsimp only [note]
          rw [Log.get_cons_ne (by simpa using e), ne _ _ (by simpa using hpt.ne e)]
          simpa [e] using g3 j'
      · exact (ne _ _ (by simpa using (h j (.head _)).symm)).trans (g4 p (fun j hj => h j (.tail _ hj)) h')
    · simp only [hidden]
      erw [run_call]
      refine .map_iff (ro_lift (D := unif RP) (D' := unif (SumR (fun _ : J => O) RP)) (q := p) (q' := .inr p) id
        ((PMF.map_id _).trans (unif_eq ..)) (by simpa using g5 p) ?_ ?_)
      · exact fun _ _ => .inr ⟨rfl, rfl, rfl, g1, g2, g3, g4, g5⟩
      refine fun a _ => .inr ⟨rfl, rfl, rfl, g1, g2,
          fun j => (Log.get_cons_ne (by simp) _ _).trans (g3 j), g4, fun p' => ?_⟩
      by_cases e : p' = p
      · subst e; exact (Log.get_cons_self ..).trans (Log.get_cons_self ..).symm
      · exact ((Log.get_cons_ne (by simpa using e) _ _).trans (g5 p')).trans (Log.get_cons_ne e _ _).symm
  have keep : ∀ {σ : Type} (h : ∀ q, σ → PMF (SumR _ (SumR (fun _ : J => O) RP) q × σ)) q s,
      bad s.1 → ∀ o ∈ (noted (ef := ef) (blank := blank) h q s).support, bad o.2.1 := by
    intro σ h q s hs o ho
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact mono _ _ hs
  have fin : ∀ {σ : Type} (g : ∀ q, σ → PMF (SumR _ (SumR (fun _ : J => O) RP) q × σ)) s,
      ∀ o ∈ (c.run (noted g) (([], fun _ => False), s)).support, good o.1 → ¬ bad o.2.1 := by
    intro σ g s o ho hg ⟨j, h1, h2⟩
    rw [run_track] at ho
    obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact h.run g s o' ho' hg j h1 h2
  have h0 : Φ (([], fun _ => False), (ef.t₀, []), []) (([], fun _ => False), (ef.t₀, []), []) :=
    ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => by simp, fun _ _ _ => rfl, fun _ => rfl⟩
  have e1 : runP (ef.model blank) (via (hidden ef blank pt) c) =
      (c.run (noted H₁) (([], fun _ => False), (ef.t₀, []), [])).map Prod.fst := by
    rw [run_noted, runP_eq_runH, runH]
    have : (ef.model blank).init = PMF.pure (ef.t₀, []) := PMF.pure_map _ _
    rw [this]
    erw [PMF.pure_bind]
    rw [PMF.map_comp, via, run_subst]
    simp only [H₁, via, subst_ask]
    rfl
  have e2 : runP (ef.model blank) c =
      (c.run (noted H₂) (([], fun _ => False), (ef.t₀, []), [])).map Prod.fst := by
    rw [run_noted, runP_eq_runH, runH]
    simp only [Effect.model, Model.extend, rom, PMF.pure_map, PMF.pure_bind, PMF.map_comp]
    rfl
  rw [e1, e2, Pr_map, Pr_map]
  have l1 := (run_until_bad Φ (fun s => bad s.1) (fun _ => False) (keep H₁) (by simp)
    (fun q s t hΦ hb _ => (step q s t hΦ hb).mono (fun _ _ h => h.elim (.inl ·.1) (.inr ∘ .inr)) le_rfl)
    c h0).mono_support (Ψ := fun o o' => E o.1 ∧ good o.1 → E o'.1 ∧ good o'.1) fun a ha b _ hab hE => by
      rcases hab with hb | hb | ⟨e, -⟩
      · exact absurd hb (fin _ _ a ha hE.2)
      · exact hb.elim
      · exact e ▸ hE
  have l2 := (run_until_bad Φ (fun _ => False) (fun s => bad s.1) (by simp) (keep H₂)
    (fun q s t hΦ _ hb => (step q s t hΦ (hΦ.1 ▸ hb)).mono
      (fun _ _ h => h.elim (.inr <| .inl ·.2) (.inr ∘ .inr)) le_rfl)
    c h0).mono_support (Ψ := fun o o' => ¬ (E o.1 ∧ good o.1) → ¬ (E o'.1 ∧ good o'.1))
    fun a _ b hb' hab hE hE' => by
      rcases hab with hb | hb | ⟨e, -⟩
      · exact hb
      · exact fin _ _ b hb' hE'.2 hb
      · exact hE (e ▸ hE')
  have a1 := l1.pr_le (E := fun o => E o.1 ∧ good o.1) (E' := fun o => E o.1 ∧ good o.1) fun _ _ h => h
  have a2 := l2.pr_le (E := fun o => ¬ (E o.1 ∧ good o.1)) (E' := fun o => ¬ (E o.1 ∧ good o.1))
    fun _ _ h => h
  rw [add_zero] at a1 a2
  refine le_antisymm a1 ?_
  refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top one_ne_top (Pr_le_one _ _))).1
    ((Pr_add_not _ _).trans_le ((Pr_add_not _ _).ge.trans (add_le_add le_rfl a2)))

end Sylvanite.Pw
