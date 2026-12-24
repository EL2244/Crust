import Sylvanite.Proof.Math.Quantum.HideDefs
import Sylvanite.Proof.Math.Quantum.Equiv
import Sylvanite.Proof.Math.Quantum.Block
/-! The real game with hidden points, on the compressed oracle. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum.Hide
open Hidden (fill show_ Cons)
variable {Q : Type} {R : Q → Type} {J : Type} {N : J → Type} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (N j)] [∀ j, Nonempty (N j)] {G : Hide R N}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {α : Type}

section Den
variable {Y σ : Type} {RY : Y → Type} {hash : ∀ q, Comp Y RY (R q)}
  {k : ∀ y, σ → Comp (AP R) APR (RY y × σ)}

private theorem readAll_sim (hk : ∀ q s, (hash q).sim k s = (·, s) <$> askP q) (l : List Q) (s) :
    (readAll hash l).sim k s = (·, s) <$> readAll askP l := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [readAll, hk, ih]; rfl

private theorem inGame_sim (p : Comp (AP R) APR α) (ψ : Ket M.W) :
    (inGame (M := M) p).sim (step askP) ψ = (·, ψ) <$> p := by
  induction p with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem den_sim (hk : ∀ q s, (hash q).sim k s = (·, s) <$> askP q)
    (c : Prog R M Y RY α) (s : σ) (ψ : Ket M.W) :
    (Prod.fst <$> c.sim (step hash) ψ).sim k s =
      Prod.fst <$> (c.sim (chal k) s).sim (step askP) ψ := by
  induction c generalizing s ψ with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s ψ)
  | query x f ih =>
    simp only [Comp.sim_query, map_bind, Comp.sim_bind, ih]
    rcases x with (I | q) | y
    · simp [step, chal]
    · simp [step, chal, readAll_sim hk]
    · simp [step, chal, inGame_sim]

end Den

theorem get_all {s : G.St} {ω q r} :
    (s.all ω).get q = some r ↔ ∃ k e, s.ent k = some e ∧ e.e ω = ⟨q, r⟩ := by
  have hm : ∀ x, x ∈ s.all ω ↔ ∃ k e, s.ent k = some e ∧ e.e ω = x := fun x => by
    simp [St.all]
  have hn : (s.all ω).NodupKeys := by
    rw [List.nodupKeys_iff_pairwise, St.all, List.pairwise_filterMap]
    refine (Finset.nodup_toList _).imp fun {k k'} h x hx y hy e => h ?_
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact Option.some.inj ((a.key ω).symm.trans (e ▸ b.key ω))
  rw [← hm]
  exact List.mem_dlookup_iff hn

theorem get_all_none {s : G.St} {k} (h : s.ent k = none) {q} (hq : G.key q = some k) (ω) :
    (s.all ω).get q = none := Option.eq_none_iff_forall_ne_some.2 fun r e => by
  obtain ⟨k', a, ha, e⟩ := get_all.1 e
  have := a.key ω
  rw [e, hq] at this
  cases this
  simp [h] at ha

theorem all_put {s : G.St} {k} (h : s.ent k = none) (e : G.Ent k) (ω) :
    ((s.put e).all ω).Same (e.e ω :: s.all ω) := fun q => Option.ext fun r => by
  rw [get_all]
  rcases he : e.e ω with ⟨q', r'⟩
  have hk : G.key q' = some k := by have := e.key ω; rwa [he] at this
  by_cases hq : q = q'
  · subst hq
    rw [Log.get_cons_self]
    constructor
    · rintro ⟨k', a, ha, ea⟩
      have := a.key ω
      rw [ea, hk] at this
      cases this
      simp only [St.put, Function.update_self, Option.some.injEq] at ha
      subst ha
      rw [he] at ea
      simpa using ea
    · rintro ⟨rfl⟩
      exact ⟨k, e, by simp [St.put], he⟩
  · rw [Log.get_cons_ne hq, get_all]
    constructor
    · rintro ⟨k', a, ha, ea⟩
      by_cases hk' : k' = k
      · subst hk'
        simp only [St.put, Function.update_self, Option.some.injEq] at ha
        subst ha
        exact absurd (congrArg Sigma.fst (ea.symm.trans he)) hq
      · exact ⟨k', a, by simpa [St.put, hk'] using ha, ea⟩
    · rintro ⟨k', a, ha, ea⟩
      have hk' : k' ≠ k := fun e => by subst e; simp [h] at ha
      exact ⟨k', a, by simpa [St.put, hk'] using ha, ea⟩

theorem get_append (T L : Log Q R) (q) : Log.get (T ++ L) q = (T.get q).or (L.get q) :=
  List.dlookup_append ..

/-- A read depends on the table through its entry at the input alone. -/
theorem wp_cread_congr {q : Q} {L L' : Log Q R} (h : L'.get q = L.get q)
    {f f' : R q × Log Q R → Vec (Bas R M) → ℝ≥0∞}
    (h₁ : ∀ r, L.get q = some r → f' (r, L') = f (r, L))
    (h₂ : L.get q = none → ∀ r, f' (r, ⟨q, r⟩ :: L') = f (r, ⟨q, r⟩ :: L)) (ψ) :
    wp (cread q L') f' ψ = wp (cread q L) f ψ := by
  cases e : L.get q with
  | some r => simp only [cread, h, e, wp, h₁ r e]
  | none => simp only [cread, h, e, wp_map, h₂ e]

private theorem bet_ent (s : G.St) (φ) (ω) : (s.bet φ).all ω = s.all ω := by
  unfold St.bet; split_ifs <;> rfl

private theorem aux (ω : ∀ j, N j) (g : α × G.St → ℝ≥0∞) (c : Prog R M G.X G.XR α) (s : G.St)
    (L L' : Log Q R) (h : L'.Same (s.all ω ++ L)) (ψ) :
    wp ((c.sim (chal (real ω)) s).sim co L') (out fun o => g o.1) ψ =
      wp (c.sim (realK ω) (s, L)) (out fun o => g (o.1, o.2.1)) ψ := by
  induction c generalizing s L L' ψ with
  | pure a => rfl
  | sample p k ih => exact tsum_congr fun b => congrArg _ (ih b s L L' h ψ)
  | query x f ih =>
    simp only [Comp.sim_query, Comp.sim_bind, wp_bind]
    rcases x with (I | q) | (q | ⟨A, hA⟩ | ⟨k, x⟩ | φ)
    · simp only [chal, Comp.sim_map, Comp.sim_ask, wp_map, co, realK, wp]
      exact Finset.sum_congr rfl fun j _ => ih j s L L' h _
    · simp only [chal, Comp.sim_map, Comp.sim_ask, wp_map, co, realK, wp_apply]
      rw [cquery_of_agree fun c _ => h c]
      exact ih _ s L L' h _
    · have e : (chal (M := M) (real ω) (.inr (.ask q)) s).sim co L' =
          (fun o => ((o.1, s), o.2)) <$> cread q L' := by
        simp [chal, real, inGame, askP, co]
      rw [e]
      simp only [wp_map, realK, readT]
      have hq := (h q).trans (get_append ..)
      cases eT : (s.all ω).get q with
      | some r =>
        rw [eT, Option.some_or] at hq
        simp only [cread, hq]
        exact ih _ s L L' h _
      | none =>
        rw [eT, Option.none_or] at hq
        refine wp_cread_congr hq (fun r _ => funext fun φ => ih _ s L L' h _)
          (fun _ r => funext fun φ => ih _ s _ _ (fun q' => ?_) _) ψ
        by_cases e' : q' = q
        · subst e'; simp [get_append, eT]
        · simp [get_append, Log.get_cons_ne e', h q']
    · exact ih (show_ s.ρ ω A) { s with ρ := show_ s.ρ ω A } L L' h ψ
    · cases ek : s.ent k with
      | some a =>
        simp only [chal, real, realK, ek, Option.isSome_some, if_true]
        exact ih _ s L L' h ψ
      | none =>
        have e : (chal (M := M) (real ω) (.inr (.hide k x)) s).sim co L' =
            (fun o => ((x.eq ω o.1, s.put (x.ent (x.eq ω o.1))), o.2)) <$> cread (x.pt ω) L' := by
          simp [chal, real, inGame, askP, co, ek]
        rw [e]
        simp only [wp_map, realK, ek, Option.isSome_none, Bool.false_eq_true, if_false]
        have eT := get_all_none ek (x.key ω) ω
        have hq := (h (x.pt ω)).trans (get_append ..)
        rw [eT, Option.none_or] at hq
        have hp : ∀ r q', Log.get ((s.put (x.ent (x.eq ω r))).all ω ++ L) q' =
            Log.get (⟨x.pt ω, r⟩ :: L') q' := fun r q' => by
          rw [get_append, all_put ek]
          simp only [Pt.ent, Equiv.symm_apply_apply]
          by_cases e' : q' = x.pt ω
          · subst e'; simp
          · simp [get_append, Log.get_cons_ne e', h q']
        refine wp_cread_congr hq (fun r hr => funext fun φ => ih _ _ L L' (fun q' => ?_) _)
          (fun _ r => funext fun φ => ih _ _ _ _ (fun q' => (hp r q').symm) _) ψ
        rw [hp]
        by_cases e' : q' = x.pt ω
        · subst e'; simp [hq, hr]
        · rw [Log.get_cons_ne e']
    · exact ih () (s.bet φ) L L' (by rwa [bet_ent]) ψ

theorem play_eq (c : Prog R M G.X G.XR α) (s : G.St) (L : Log Q R) (ω : ∀ j, N j)
    (g : α × G.St → ℝ≥0∞) :
    Ex (play c s L ω) g =
      wp (c.sim (realK ω) (s, L)) (out fun o => g (o.1, o.2.1)) (start R M) := by
  rw [← aux ω g c s L _ (fun _ => rfl), ← cval, ← law_eq_cval, law, play, den, den,
    den_sim fun q s => by simp [ask, real]]

end Sylvanite.Quantum.Hide
