import GyreHelped.Engine.Proof.Check.Sound
import GyreHelped.Engine.Proof.Shares.Points
/-! # Rules for completeness

On lanes, inputs are *honest* when each answers its node truly, and a coin is *good* when it is no small number (so no node).
`Live P c` says that honest inputs with good coins never stop `c`, and that some honest inputs reach a pass whose result has
`P` (when the lanes are distinct, so that a list has polynomials with the listed lanes). -/
noncomputable section
namespace GyreHelped.Engine
open Common Classical Finset Polynomial Function
set_option linter.constructorNameAsVariable false

variable {κ : ℕ} {α : Type}

/-- Each input answers its node truly. -/
def Honest (c : Plan κ (Fin κ → Fq) α) (V : List (Input κ)) : Prop :=
  ∀ V₀ e, V₀ ++ [e] <+: V → (c.run V₀).Answers e
/-- No coin is a small number. -/
def GoodCoins (V : List (Input κ)) : Prop := ∀ r, Input.coin r ∈ V → ∀ j : ℕ, j ≤ 32 → r ≠ Ext.of (j : Fq)
/-- Honest inputs with good coins never stop the plan, and some honest inputs reach a pass with `P`. -/
def Live (P : α → Prop) (c : Plan κ (Fin κ → Fq) α) : Prop :=
  (∀ V, Honest c V → GoodCoins V → ¬ (c.run V).Stopped) ∧
    (κ ≤ q → ∃ V, Honest c V ∧ ∃ a, c.run V = .pass a ∧ P a)

theorem honest_nil (c : Plan κ (Fin κ → Fq) α) : Honest c [] := fun V₀ e h => by simp at h
theorem Honest.head {c : Plan κ (Fin κ → Fq) α} {e : Input κ} {V : List (Input κ)} (h : Honest c (e :: V)) : c.Answers e :=
  h [] e (by simp)
theorem Honest.tail {c : Plan κ (Fin κ → Fq) α} {e : Input κ} {V : List (Input κ)} (h : Honest c (e :: V)) :
    Honest (c.after e) V := fun V₀ e' hp => by simpa using h (e :: V₀) e' (by simpa using hp)
theorem honest_cons {c : Plan κ (Fin κ → Fq) α} {e : Input κ} {V : List (Input κ)} (h1 : c.Answers e)
    (h2 : Honest (c.after e) V) : Honest c (e :: V) := fun V₀ e' hp => by
  rw [prefix_cons_iff] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨V₁, rfl, hp⟩
  · exact h1
  · simpa using h2 V₁ e' hp
theorem GoodCoins.tail {e : Input κ} {V : List (Input κ)} (h : GoodCoins (e :: V)) : GoodCoins V :=
  fun r hr => h r (List.mem_cons_of_mem _ hr)
theorem goodCoins_cons {e : Input κ} {V : List (Input κ)} (he : ∀ r, e = .coin r → ∀ j : ℕ, j ≤ 32 → r ≠ Ext.of (j : Fq))
    (h : GoodCoins V) : GoodCoins (e :: V) := fun r hr => by
  rcases List.mem_cons.1 hr with rfl | hr
  · exact he r rfl
  · exact h r hr

theorem live_pass {P : α → Prop} {a : α} (h : P a) : Live P (.pass a : Plan κ (Fin κ → Fq) α) := by
  refine ⟨fun V hV _ => ?_, fun _ => ⟨[], honest_nil _, a, rfl, h⟩⟩
  rcases V with _ | ⟨e, V⟩
  · simp [Plan.Stopped]
  · exact absurd hV.head (by cases e <;> simp [Plan.Answers])

/-- A node that takes one kind of input, answered by `e₀`, and goes on to `k`. -/
theorem live_step {P : α → Prop} {c k : Plan κ (Fin κ → Fq) α} (e₀ : Input κ) (hns : ¬ c.Stopped)
    (hans : ∀ e, c.Answers e → e = e₀) (ha : c.Answers e₀) (he : c.after e₀ = k) (hgood : ∀ r, e₀ ≠ .coin r)
    (h : Live P k) : Live P c := by
  refine ⟨fun V hV hg => ?_, fun hq => ?_⟩
  · rcases V with _ | ⟨e, V⟩
    · exact hns
    · obtain rfl := hans e hV.head
      rw [Plan.run_cons, he]
      exact h.1 V (he ▸ hV.tail) hg.tail
  · obtain ⟨V, hV, a, hr, hP⟩ := h.2 hq
    exact ⟨e₀ :: V, honest_cons ha (he ▸ hV), a, by rw [Plan.run_cons, he, hr], hP⟩

theorem live_echo {P : α → Prop} {k : Plan κ (Fin κ → Fq) α} (h : Live P k) : Live P (.echo k) :=
  live_step .echoed (by simp [Plan.Stopped]) (fun e he => by cases e <;> simp_all [Plan.Answers]) trivial rfl
    (fun _ h => by cases h) h
theorem live_take {P : α → Prop} {k : Plan κ (Fin κ → Fq) α} (h : Live P k) : Live P (.take k) :=
  live_step .taken (by simp [Plan.Stopped]) (fun e he => by cases e <;> simp_all [Plan.Answers]) trivial rfl
    (fun _ h => by cases h) h
theorem live_deal {P : α → Prop} {r c : ℕ} {k : Plan κ (Fin κ → Fq) α} (h : Live P k) : Live P (.deal r c k) :=
  live_step .dealt (by simp [Plan.Stopped]) (fun e he => by cases e <;> simp_all [Plan.Answers]) trivial rfl
    (fun _ h => by cases h) h
theorem live_show {P : α → Prop} {v : List (Show (Fin κ → Fq))} {k : List (Fin κ → Fq) → Plan κ (Fin κ → Fq) α}
    (h : Live P (k (v.map Show.value))) : Live P (.show v k) :=
  live_step (.shown (v.map Show.value)) (by simp [Plan.Stopped])
    (fun e he => by cases e <;> simp_all [Plan.Answers]) rfl (by simp) (fun _ h => by cases h) h

/-- The polynomials of degree below `κ` through the lanes of a list's values. -/
def lanePolys (v : List ((Fin κ → Fq) × ℕ)) : List Fq[X] := v.map fun x => lanePoly κ x.1

theorem laneBasis_eval_live (hκ : κ ≤ q) (s t : Fin κ) : (laneBasis s).eval (lanePt t) = if s = t then 1 else 0 := by
  have hinj : Set.InjOn (lanePt : Fin κ → Fq) (univ : Finset (Fin κ)) := fun a _ b _ h => lanePt_injective hκ h
  have e : laneBasis s = Lagrange.basis univ lanePt s := rfl
  rw [e]
  by_cases h : s = t
  · subst h; rw [if_pos rfl, Lagrange.eval_basis_self hinj (mem_univ _)]
  · rw [if_neg h, Lagrange.eval_basis_of_ne h (mem_univ _)]

theorem lanePoly_eval (hκ : κ ≤ q) (ℓ : Fin κ → Fq) (t : Fin κ) : (lanePoly κ ℓ).eval (lanePt t) = ℓ t := by
  simp only [lanePoly, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, eval_finset_sum,
    eval_smul, laneBasis_eval_live hκ, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

theorem lanesOf_lanePolys (hκ : κ ≤ q) (v : List ((Fin κ → Fq) × ℕ)) : LanesOf v (lanePolys v) := by
  refine ⟨by simp [lanePolys], fun i hi s => ?_⟩
  rw [lanePolys, List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map,
    lanePoly_eval hκ]

theorem live_list {P : α → Prop} {v : List ((Fin κ → Fq) × ℕ)} {k : List Fq[X] → Plan κ (Fin κ → Fq) α}
    (h : ∀ ps, LanesOf v ps → Live P (k ps)) : Live P (.list v k) := by
  refine ⟨fun V hV hg => ?_, fun hq => ?_⟩
  · rcases V with _ | ⟨e, V⟩
    · simp [Plan.Stopped]
    · have ha := hV.head
      cases e with
      | listed ps =>
        have ht := hV.tail
        simp only [Plan.after_list_listed, if_pos ha.1] at ht
        rw [Plan.run_cons, Plan.after_list_listed, if_pos ha.1]
        exact (h ps ha).1 V ht hg.tail
      | _ => simp [Plan.Answers] at ha
  · have hl := lanesOf_lanePolys hq v
    obtain ⟨V, hV, a, hr, hP⟩ := (h _ hl).2 hq
    refine ⟨.listed (lanePolys v) :: V, honest_cons hl ?_, a, ?_, hP⟩
    · rw [Plan.after_list_listed, if_pos hl.1]; exact hV
    · rw [Plan.run_cons, Plan.after_list_listed, if_pos hl.1, hr]

theorem of_ne_of_nat {i j : ℕ} (hi : i < q) (hj : j < q) (h : i ≠ j) : Ext.of (i : Fq) ≠ Ext.of (j : Fq) := fun e => by
  have := congrFun e 0
  simp only [Ext.of, if_pos rfl] at this
  exact h (natCast_inj_lt hi hj this)

theorem live_coin {P : α → Prop} {t : Tag} {k : Ext Fq → Plan κ (Fin κ → Fq) α}
    (h : ∀ r, (∀ j : ℕ, j ≤ 32 → r ≠ Ext.of (j : Fq)) → Live P (k r)) : Live P (.coin t k) := by
  refine ⟨fun V hV hg => ?_, fun hq => ?_⟩
  · rcases V with _ | ⟨e, V⟩
    · simp [Plan.Stopped]
    · have ha := hV.head
      cases e with
      | coin r =>
        have ht := hV.tail
        simp only [Plan.after_coin_coin] at ht
        rw [Plan.run_cons, Plan.after_coin_coin]
        exact (h r (hg r (by simp))).1 V ht hg.tail
      | _ => simp [Plan.Answers] at ha
  · have hgood : ∀ j : ℕ, j ≤ 32 → Ext.of ((33 : ℕ) : Fq) ≠ Ext.of (j : Fq) := fun j hj =>
      of_ne_of_nat (by unfold q; omega) (by unfold q; omega) (by omega)
    obtain ⟨V, hV, a, hr, hP⟩ := (h _ hgood).2 hq
    exact ⟨.coin (Ext.of ((33 : ℕ) : Fq)) :: V, honest_cons trivial (by simpa using hV), a,
      by rw [Plan.run_cons, Plan.after_coin_coin, hr], hP⟩

theorem Live.mono {P Q : α → Prop} {c : Plan κ (Fin κ → Fq) α} (h : Live P c) (hPQ : ∀ a, P a → Q a) : Live Q c :=
  ⟨h.1, fun hq => let ⟨V, hV, a, hr, hP⟩ := h.2 hq; ⟨V, hV, a, hr, hPQ a hP⟩⟩
end GyreHelped.Engine
