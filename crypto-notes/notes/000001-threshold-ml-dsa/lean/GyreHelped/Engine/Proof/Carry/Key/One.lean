import GyreHelped.Engine.Proof.Carry.Key.Lift
import GyreHelped.Engine.Proof.Carry.Sign.Sends
import GyreHelped.Engine.Proof.Key.Natural
import GyreHelped.Engine.Proof.Key.Counts
import GyreHelped.Engine.Proof.Check.Natural
import GyreHelped.Engine.Proof.PlanMap
/-! # Batch 1's result along a view

Along a view on which batch 1 passes, its result reads the program's tape alone, through the rounds of the view (`oneOut`). With
one lane a public value is the same at every helper, so the result is affine in the tape: it moves by `z` times the result with
no public part when the tape moves by `z` times a change (`oneOut_add`), and read at 0 through helpers whose weights sum to one it
is the result on the tape read so (`oneOut_through`). -/
noncomputable section
namespace GyreHelped.Engine.KeyLink
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {S S' α β : Type}

theorem follow_map (f : S → S') (g : α → β) : ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (V : List (Input κ)),
    (c.map f g).follow (log.map (Prod.map (Show.map f) id)) V =
      (c.follow log V).map fun y => (g y.1, y.2.1.map (Prod.map (Show.map f) id), y.2.2)
  | .ret a, log, V => rfl
  | .ask v k, log, [] => rfl
  | .ask v k, log, e :: V => by
    cases e with
    | shown o =>
      rw [Circ.map, follow_ask_shown, follow_ask_shown, List.length_map]
      split_ifs
      · rw [← follow_map f g (k o) (log ++ v.zip o) V, List.map_append, List.zip_map_left]
      · rfl
    | _ => rfl

/-- The result of a circuit along the rounds of a batch's view. -/
def passOut (c : Circ κ S α) (V : List (Input κ)) : Option α := (c.follow [] (V.drop 2)).map (·.1)
theorem passOut_map (f : S → S') (g : α → β) (c : Circ κ S α) (V : List (Input κ)) :
    passOut (c.map f g) V = (passOut c V).map g := by
  unfold passOut
  rw [show ([] : List (Show S' × (Fin κ → Fq))) = ([] : List (Show S × (Fin κ → Fq))).map (Prod.map (Show.map f) id) from rfl,
    follow_map, Option.map_map, Option.map_map]
  rfl
theorem passOut_of_pass [AddCommGroup S] [Module Fq S] {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {n nC : ℕ} {τ τ' : ℕ → S}
    {c : Circ g.κ S α} {V : List (Input g.κ)} {a : α} (h : (batch g pub n nC τ τ' c).run V = .pass a) : passOut c V = some a := by
  obtain ⟨-, os, Lg, W, rfl, hos⟩ := SignLift.batch_follow g pub n nC τ τ' c h
  simp only [passOut, List.drop_succ_cons, List.drop_zero, hos, Option.map_some]

/-- In the clear, a batch that passes on a view whose rounds opened true lanes has in it the openings of the circuit's run. -/
theorem programShown_of_true {g : Geometry} {n nC : ℕ} {τ τ' : ℕ → Fin g.κ → Fq} {c : Circ g.κ (Fin g.κ → Fq) α}
    {V : List (Input g.κ)} {a : α} (h : (batch g LinearMap.id n nC τ τ' c).run V = .pass a)
    (ht : ∀ V₀ o, V₀ ++ [.shown o] <+: V → Input.echoed ∉ V₀ → ((batch g LinearMap.id n nC τ τ' c).run V₀).ShowTrue o) :
    Hide.programShown V = c.opened := by
  obtain ⟨hcap, os, Lg, W, rfl, hos⟩ := SignLift.batch_follow g LinearMap.id n nC τ τ' c h
  have e : Hide.programShown (.dealt :: .taken :: (os.map .shown ++ .dealt :: .echoed :: W)) = os := by
    have : ∀ os : List (List (Fin g.κ → Fq)), ((os.map Input.shown ++ .dealt :: .echoed :: W).takeWhile
        fun i => !(i matches .echoed)).filterMap (fun | .shown o => some o | _ => none) = os := fun os => by
      induction os with
      | nil => simp
      | cons o os ih => simpa using ih
    simpa [Hide.programShown] using this os
  rw [e]
  have key : ∀ (c : Circ g.κ (Fin g.κ → Fq) α) (log : List (Show (Fin g.κ → Fq) × (Fin g.κ → Fq)))
      (os : List (List (Fin g.κ → Fq))) (k : α → List (Show (Fin g.κ → Fq) × (Fin g.κ → Fq)) → Plan g.κ (Fin g.κ → Fq) α),
      (∃ y : α × List (Show (Fin g.κ → Fq) × (Fin g.κ → Fq)), c.follow log (os.map .shown) = some (y.1, y.2, [])) →
      (∀ os₀ o, os₀ ++ [o] <+: os → ((c.plan k log).run (os₀.map .shown)).ShowTrue o) → os = c.opened := by
    intro c
    induction c with
    | ret a =>
      rintro log os k ⟨y, hy⟩ -
      simp only [Circ.follow, Option.some.injEq, Prod.mk.injEq, List.map_eq_nil_iff] at hy
      rw [hy.2.2]; rfl
    | ask v c ih =>
      rintro log (_ | ⟨o, os⟩) k ⟨y, hy⟩ ht
      · simp [follow_ask_nil] at hy
      rw [List.map_cons, follow_ask_shown] at hy
      split_ifs at hy with ho
      have h0 : o = v.map Show.value := ht [] o (by simp)
      have := ih o (log ++ v.zip o) os k ⟨y, hy⟩ fun os₀ o' h' => by
        have := ht (o :: os₀) o' (by simpa using h')
        rwa [List.map_cons, Plan.run_cons, Circ.plan, Plan.after_show_shown, if_pos ho] at this
      rw [this, h0]; rfl
  refine key c [] os (fun a log => check g LinearMap.id n τ τ' log (.pass a)) ⟨(a, Lg), by simpa using hos []⟩ fun os₀ o h' => ?_
  have := ht (.dealt :: .taken :: os₀.map .shown) o (by
    obtain ⟨R, rfl⟩ := h'
    exact ⟨R.map .shown ++ .dealt :: .echoed :: W, by simp⟩) (by simp)
  unfold batch at this
  rwa [if_neg (by omega)] at this

/-! ## Batch 1 -/

section One
variable [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S']
/-- Batch 1's result along the view `V`, on the tape `τ` (zero if it has none). -/
def oneOut (V : List (Input 1)) (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ : ℕ → S) : Key.Out1 S :=
  (passOut (Key.circuit pub τ) V).join.getD ⟨0, 0, 0, 0⟩
theorem oneOut_map (V : List (Input 1)) (f : S →ₗ[Fq] S') (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ : ℕ → S) :
    oneOut V (f ∘ₗ pub) (f ∘ τ) = (oneOut V pub τ).map f := by
  unfold oneOut
  rw [Key.natural.1 f pub τ, passOut_map]
  rcases passOut (Key.circuit pub τ) V with _ | _ | o
  · exact Key.out_ext (funext fun _ => (map_zero f).symm) (funext fun _ => (map_zero f).symm) (funext fun _ => (map_zero f).symm)
      (funext fun _ => (map_zero f).symm)
  · exact Key.out_ext (funext fun _ => (map_zero f).symm) (funext fun _ => (map_zero f).symm) (funext fun _ => (map_zero f).symm)
      (funext fun _ => (map_zero f).symm)
  · rfl
theorem oneOut_congr (V : List (Input 1)) (pub : (Fin 1 → Fq) →ₗ[Fq] S) {τ τ₁ : ℕ → S} (h : ∀ u < Key.tapeLen, τ u = τ₁ u) :
    oneOut V pub τ = oneOut V pub τ₁ := by
  unfold oneOut
  rw [Key.counts.2.1 pub τ τ₁ h]
/-- Where batch 1 with no values passes live, batch 1 on any tapes passes with the result along the view. -/
theorem batch1_pass {V : List (Input 1)} {o : Key.Out1 PUnit} (h : (batch1Skel p).run V = .pass (some o))
    (pub : (Fin 1 → Fq) →ₗ[Fq] S) (τ τ' : ℕ → S) :
    (batch (Key.geo p.M p.h) pub Key.tapeLen Key.showLen τ τ' (Key.circuit pub τ)).run V = .pass (some (oneOut V pub τ)) := by
  have e := keyOn_map Check.natural Key.natural p.M p.h pub (0 : S →ₗ[Fq] PUnit) τ τ'
  rw [show (0 : S →ₗ[Fq] PUnit) ∘ₗ pub = 0 from Subsingleton.elim _ _, show (0 : S →ₗ[Fq] PUnit) ∘ τ = 0 from Subsingleton.elim _ _,
    show (0 : S →ₗ[Fq] PUnit) ∘ τ' = 0 from Subsingleton.elim _ _] at e
  unfold batch1Skel at h
  rw [← e, Plan.run_map] at h
  obtain ⟨a, ha, hs⟩ := Plan.map_eq_pass h
  obtain ⟨o', rfl⟩ : ∃ o', a = some o' := by cases a <;> simp_all
  rw [ha, oneOut, passOut_of_pass ha]
  rfl
/-- The coin's sharings are kept as the tape holds them. -/
theorem oneOut_coins {V : List (Input 1)} {pub : (Fin 1 → Fq) →ₗ[Fq] S} {τ : ℕ → S} (h : ∀ i < 16, τ (Key.coinPlace i) = 0) :
    (oneOut V pub τ).coins = 0 := by
  have key : ∀ o, passOut (Key.circuit pub τ) V = some (some o) → o.coins = 0 := by
    intro o ho
    unfold passOut Key.circuit at ho
    rcases hV : V.drop 2 with _ | ⟨e, W⟩ <;> rw [hV] at ho
    · simp [follow_ask_nil] at ho
    cases e <;> simp only [Circ.follow, Option.map_none, reduceCtorEq] at ho
    split_ifs at ho
    · rcases W with _ | ⟨e, W⟩
      · simp [follow_ask_nil] at ho
      cases e <;> simp only [Circ.follow, Option.map_none, reduceCtorEq] at ho
      split_ifs at ho
      · simp only [Option.map_some, Option.some.injEq] at ho
        obtain ⟨bit, -, ho⟩ := Option.bind_eq_some_iff.1 ho
        obtain ⟨trit, -, rfl⟩ := Option.map_eq_some_iff.1 ho
        exact funext fun i => h i i.2
      · simp at ho
    · simp at ho
  unfold oneOut
  rcases e : passOut (Key.circuit pub τ) V with _ | _ | o
  · rfl
  · rfl
  · exact key o e
end One

/-- The value of the one lane, as a linear map. -/
abbrev laneZero : (Fin 1 → Fq) →ₗ[Fq] Fq := LinearMap.proj 0
theorem pubAt_one (b : Fin p.M) : (pubAt b : (Fin 1 → Fq) →ₗ[Fq] Fq) = laneZero := by
  ext
  simp [pubAt, At, evalAt, lanePoly, laneBasis]

/-- **The result moves with the tape.** -/
theorem oneOut_add (V : List (Input 1)) (τ e : ℕ → Fq) (z : Fq) :
    oneOut V laneZero (fun u => τ u + z * e u) =
      ⟨(oneOut V laneZero τ).s1 + z • (oneOut V 0 e).s1, (oneOut V laneZero τ).s2 + z • (oneOut V 0 e).s2,
        (oneOut V laneZero τ).rho + z • (oneOut V 0 e).rho, (oneOut V laneZero τ).coins + z • (oneOut V 0 e).coins⟩ := by
  let pub : (Fin 1 → Fq) →ₗ[Fq] Fq × Fq := laneZero.prod 0
  let T : ℕ → Fq × Fq := fun u => (τ u, e u)
  have h1 := oneOut_map V (LinearMap.fst Fq Fq Fq) pub T
  have h2 := oneOut_map V (LinearMap.snd Fq Fq Fq) pub T
  have h3 := oneOut_map V (LinearMap.fst Fq Fq Fq + z • LinearMap.snd Fq Fq Fq) pub T
  rw [show LinearMap.fst Fq Fq Fq ∘ₗ pub = laneZero from rfl] at h1
  rw [show LinearMap.snd Fq Fq Fq ∘ₗ pub = 0 from rfl] at h2
  rw [show (LinearMap.fst Fq Fq Fq + z • LinearMap.snd Fq Fq Fq) ∘ₗ pub = laneZero from by ext; simp [pub]] at h3
  rw [show oneOut V laneZero τ = _ from h1, show oneOut V 0 e = _ from h2, show oneOut V laneZero (fun u => τ u + z * e u) = _ from h3]
  rfl

/-- **The result at 0 through `J (h + 1)`** is the result on the tape read so. -/
theorem oneOut_through (hp : p.Ok) (V : List (Input 1)) (τ : Fin p.M → ℕ → Fq) (f : ∀ {S : Type}, Key.Out1 S → S)
    (hf : ∀ {S S' : Type} (g : S → S') (o : Key.Out1 S), f (o.map g) = g (f o)) :
    through (p.J (p.h + 1)) 0 (fun b => f (oneOut V laneZero (τ b))) =
      f (oneOut V laneZero fun u => through (p.J (p.h + 1)) 0 fun b => τ b u) := by
  let pub : (Fin 1 → Fq) →ₗ[Fq] (Fin p.M → Fq) := LinearMap.pi fun _ => laneZero
  let T : ℕ → Fin p.M → Fq := fun u b => τ b u
  let F : (Fin p.M → Fq) →ₗ[Fq] Fq := ∑ b ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) b 0 • LinearMap.proj b
  have hF : ∀ v, F v = through (p.J (p.h + 1)) 0 v := fun v => by simp [F, through, LinearMap.sum_apply]
  have hw : ∑ b ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) b 0 = 1 := by
    have := sum_helperWeight_of_fit (M := p.M) (by have := (geo_ok hp).2.2.2; simp only at this; unfold q; omega)
      (J := p.J (p.h + 1)) (P := 1) (by rw [degree_one, Key.card_Jh p hp]; exact_mod_cast Nat.succ_pos _) (v := fun _ => 1)
      (fun _ _ => eval_one) 0
    simpa using this
  have h1 : ∀ b, oneOut V laneZero (τ b) = (oneOut V pub T).map (LinearMap.proj b : (Fin p.M → Fq) →ₗ[Fq] Fq) :=
    fun b => oneOut_map V (LinearMap.proj b) pub T
  have h2 := oneOut_map V F pub T
  rw [show F ∘ₗ pub = laneZero from LinearMap.ext fun ℓ => by
    rw [LinearMap.comp_apply, hF]; simp [through, pub, ← Finset.sum_mul, hw]] at h2
  rw [show (fun u => through (p.J (p.h + 1)) 0 fun b => τ b u) = F ∘ T from funext fun u => (hF _).symm, h2, hf, hF]
  exact congrArg _ (funext fun b => by rw [h1, hf]; rfl)
end GyreHelped.Engine.KeyLink
