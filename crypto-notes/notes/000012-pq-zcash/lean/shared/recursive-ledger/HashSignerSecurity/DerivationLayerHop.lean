import HashSignerSecurity.DerivationSimulation
open Finset BigOperators Classical Function
namespace HashSigs.SeedDerive
open QuantumForgery OracleWorlds
variable (G : Game) {D S0 Lab Sib : Type} [Fintype S0] [Nonempty S0] [Fintype Lab] [Nonempty Lab]
  [Fintype Sib] [Nonempty Sib] {r : ℕ}
local notation "Sl" => (Lab → G.Sd) × Sib
local notation "Q'" => Qy D (Lab × G.X) (G.Y ⊕ S0)
local notation "A'" => ((G.A × Sib) ⊕ G.A ⊕ Sl) ⊕ S0
local notation "Qb" => Qy (D × Fin r) G.X G.Y
local notation "Ab" => G.A ⊕ G.Sd
variable {C : Type} (law : D → C → S0)
local notation "Ω" => ((G.F × (S0 → Sl)) × (D → C)) × (D → Sl) × (D × Fin r → G.Sd)
noncomputable def a0 (ω : Ω) (_ : Hs Q' A') : Q' → A' :=
  gen G ω.1.1.1 (fun d => law d (ω.1.2 d)) (fun _ => True) ω.1.1.2 ω.2.1
noncomputable def a1 (ω : Ω) (θ : Hs Q' A') : Q' → A' :=
  gen G ω.1.1.1 (fun d => law d (ω.1.2 d)) (fun d => asked θ (.corrupt d)) ω.1.1.2 ω.2.1
def SS (ω : Ω) (θ : Hs Q' A') (q : Q') : Prop :=
  ∃ d, ¬ asked θ (.corrupt d) ∧ q = .ev (.inr (law d (ω.1.2 d)))
noncomputable def Ψ (ω : Ω) : Ω :=
  (((ω.1.1.1, put (fun d => law d (ω.1.2 d)) ω.1.1.2 ω.2.1), ω.1.2), fun d => ω.1.1.2 (law d (ω.1.2 d)), ω.2.2)
noncomputable def Φ (η : Hs Q' A') (ω : Ω) : Ω :=
  (ω.1, TL G ω.2.1 ω.2.2 (lab η), fun u => match (lab η u.1)[u.2.1]? with
    | some l => (ω.2.1 u.1).1 l
    | none => ω.2.2 u)
theorem Φ_inj (η : Hs Q' A') : Injective (Φ G (C := C) (r := r) η) := fun ω ω' h => by
  simp only [Φ, Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  refine Prod.ext a (Prod.ext (funext fun d => Prod.ext ?_ (congrArg (·.2) (congrFun b d) :)) (funext fun u => ?_))
  · have b1 := congrArg (·.1) (congrFun b d)
    simp only [TL] at b1
    refine ovr_bg b1 fun j y k => ?_
    simpa only [k] using congrFun c (d, j)
  · cases k : (lab η u.1)[u.2.1]? with
    | none => simpa only [k] using congrFun c u
    | some y => exact (TL_at G _ _ (lab_nodup η _) k).symm.trans ((congrArg (fun z => (z u.1).1 y) b).trans (TL_at G ω'.2.1 ω'.2.2 (lab_nodup η _) k))
theorem Φ_ans (f m h T) (sd : D × Fin r → G.Sd) {η θ : Hs Q' A'} {q : Q'}
    (s : (θ <:+ η ∧ q.isEv) ∨ ∃ a, (q, a) :: θ <:+ η) :
    gen G f m (fun d => asked θ (.corrupt d)) h (TL G T sd (lab η)) q = ansL G f m h T sd θ q := by
  have s0 : θ <:+ η := s.elim (·.1) fun ⟨_, k⟩ => suf_tail k
  rcases q with ⟨d, x⟩ | d | y | z
  · obtain ⟨a, s⟩ := s.resolve_left fun k => k.2
    simp only [ansL, gen, TL]; congr 4
    refine ovr_congr (fun i => ?_) (fun _ _ => rfl) rfl
    by_cases c : asked θ (.corrupt d)
    · simp [stp, c, (lab_prefix_mono s0 d).2 c]
    · exact same_idx s (by simp [lab, stp, c, mem_ins]) _
  · rfl
  · rfl
  · simp only [ansL, gen]; congr 3
    refine ovr_congr (fun _ => Iff.rfl) (fun d k => ?_) rfl
    simp only [TL, stp, (lab_prefix_mono s0 d).2 k.1]
variable [Fintype D] [Fintype C] [Nonempty C]
noncomputable def fam (μ : ℝ) (h0 : 0 ≤ μ) (hμ : ∀ d x, pr (fun c => law d c = x) ≤ μ) :
    Fam (a1 G (Lab := Lab) (Sib := Sib) (r := r) law) Qy.isEv (SS G law) fun _ q => if q.isEv then crd D * μ else 0 where
  W := C
  ι := D
  l d := ⟨fun ω => ω.1.2 d, fun ω v => ((ω.1.1, update ω.1.2 d v), ω.2), by simp, by simp⟩
  hid _ θ d := ¬ asked θ (.corrupt d)
  tgt _ q d v := q = .ev (.inr (law d v))
  hS _ _ _ h := h
  ha _ _ _ _ := nask_tail
  he _ q _ _ _ e h k := ((asked_cons _ _ _).1 k).elim (fun k => by have k : q = _ := k; rw [k] at e; exact e) h
  hb ω q a θ d v h := by
    rcases q with ⟨d', x⟩ | d' | y | z
    · rfl
    · have : d' ≠ d := fun e => h ((asked_cons _ _ _).2 (.inl (e ▸ rfl)))
      simp [a1, gen, this]
    · rfl
    · simp only [a1, gen]; congr 3
      refine ovr_congr (fun d' => and_congr_right fun k => ?_) (fun _ _ => rfl) rfl
      have : d' ≠ d := fun e => nask_tail h (e ▸ k)
      rw [update_of_ne this]
  hc _ _ _ _ h := h
  hd _ _ _ _ _ h := h
  hw ω θ q := sum_supp _ id _ _ h0 (fun _ v h => h.2 ▸ True.intro) (fun _ _ _ _ _ _ e => e)
    fun d v h => le_trans (pr_mono fun x hx => by
      have := hx.2.symm.trans h.2; injection this with this; injection this) (hμ d (law d v))

set_option synthInstance.maxSize 4000 in
/-- One layer of derivation costs one hop. -/
theorem layer [Nonempty (D × Fin r)] (μ : ℝ) (h0 : 0 ≤ μ) (hμ : ∀ d x, pr (fun c => law d c = x) ≤ μ)
    {a b φ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hφ : 0 ≤ φ) (hG : G.Sec (fun (_ : D × Fin r) s => s) a b φ) :
    (G.derive S0 Lab Sib r).Sec law (√(crd D * μ) + a) (crd D * μ + b) (φ + crd D ^ 2 * μ) := by
  intro R p ψ q c hR hψ hq hc
  let Gd : Ω → Prop := fun ω => Injective fun d => law d (ω.1.2 d)
  let E0 : Ω → _ → Hs Q' A' → Prop := fun ω o θ => Gd ω ∧ Evt G r ω.1.1.1 ω.2.1 o θ
  let lf : Lens Ω ((G.F × (S0 → Sl)) × (D → C)) := ⟨fun ω => ω.1, fun ω v => (v, ω.2), by simp, by simp⟩
  let lc : Lens Ω (D → C) := ⟨fun ω => ω.1.2, fun ω v => ((ω.1.1, v), ω.2), by simp, by simp⟩
  let lb : Lens Ω (G.F × (D × Fin r → G.Sd)) :=
    ⟨fun ω => (ω.1.1.1, ω.2.2), fun ω v => (((v.1, ω.1.1.2), ω.1.2), ω.2.1, v.2), by simp, by simp⟩
  have w0 : 𝔼 ω : (G.F × (S0 → Sl)) × (D → C),
      prob (fun _ => (G.derive S0 Lab Sib r).ans ω.1 fun u => law u (ω.2 u))
        ((G.derive S0 Lab Sib r).Wins ω.1 fun u => law u (ω.2 u)) p [] ψ ≤
      (𝔼 ω : Ω, prob (a0 G law ω) (E0 ω) p [] ψ) + crd D ^ 2 * μ := by
    rw [← lf.expect_get]
    refine (ex_inj _ (fun ω => (prob_le _ _ _ _).trans (by simp [hψ])) Gd (Ψ G law) ?_).trans
      (add_le_add (expect_le_expect fun ω _ => ?_) ?_)
    · intro ω ω' g g' e
      simp only [Ψ, Prod.mk.injEq] at e
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4, e5⟩ := e
      rw [← e3] at e2 e4
      refine Prod.ext (Prod.ext (Prod.ext e1 (ovr_bg e2 ?_)) e3) (Prod.ext (funext fun d => ?_) e5)
      · rintro d _ rfl; exact congrFun e4 d
      · rw [← put_at g ω.1.1.2 ω.2.1, e2, put_at g]
    · split_ifs with g
      · have pt : ∀ d, put (fun d => law d (ω.1.2 d)) ω.1.1.2 ω.2.1 (law d (ω.1.2 d)) = ω.2.1 d := put_at g _ _
        have : a0 G law ω = fun _ => (G.derive S0 Lab Sib r).ans (lf.get (Ψ G law ω)).1
            fun u => law u ((lf.get (Ψ G law ω)).2 u) := by
          funext θ y
          rcases y with ⟨d, x⟩ | d | y | z
          · simp only [a0, gen, Game.ans, lf, Ψ, pt]
          · rfl
          · rfl
          · simp only [a0, gen, true_and]; rfl
        rw [this]
        refine prob_mono (fun o θ k => ⟨g, ?_⟩) _ _ _
        simp only [Game.Wins, lf, Ψ, pt] at k
        exact k
      · exact prob_nonneg _ _ _ _
    · exact (lc.expect_get fun v => ind (¬ Injective fun d => law d (v d))).le.trans
        (birthday' law μ h0 hμ)
  have e0 : 0 ≤ crd D * μ := by positivity
  have hop := hop_small Qy.isEv (a0 G law) (a1 G law) (SS G law) Gd (fun ω _ θ y n => by
      rcases y with ⟨d, x⟩ | d | y | z <;> try rfl
      simp only [a0, a1, gen]; congr 3
      refine ovr_congr (fun d => and_congr_left fun k => ⟨fun _ => ?_, fun _ => trivial⟩) (fun _ _ => rfl) rfl
      by_contra w; exact n ⟨d, w, by rw [k]⟩) E0 (fun _ _ _ k => k.1) p ψ hψ q c hq hc
    (fun _ => crd D * μ) (fun _ => e0) fun x y hx hy => (fam G law μ h0 hμ).bound hR hx hy p ψ
  rw [expect_const univ_nonempty] at hop
  have lw := relabel (a1 G law) (fun ω : Ω => ansL G ω.1.1.1 (fun d => law d (ω.1.2 d)) ω.1.1.2 ω.2.1 ω.2.2)
    (fun ω o θ => E0 ω o θ ∧ clean (SS G law ω) θ)
    (fun ω o η => Evt G r ω.1.1.1 (TL G ω.2.1 ω.2.2 (lab η)) o η) (Φ G) (Φ_inj G) (fun _ _ _ k => k.1.2)
    (fun η ω θ x s => Φ_ans G _ _ _ _ _ (.inl ⟨s, hR x⟩)) (fun η ω θ y z s => Φ_ans G _ _ _ _ _ (.inr ⟨z, s⟩)) p ψ
  have fin : √(𝔼 ω : Ω, prob (a1 G law ω) (fun o θ => E0 ω o θ ∧ clean (SS G law ω) θ) p [] ψ) ≤
      2 * q * a + √(c * b + φ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, lw.trans ?_⟩
    rw [lb.expect]
    refine expect_le univ_nonempty fun j _ => ?_
    have main := hG (RB G r R j.1.1.2) (sim G (fun d => law d (j.1.2 d)) j.1.1.2 j.2.1 p [] j.2.2) ψ q c
      (fun x => by simp only [RB]; split <;> trivial) hψ (nq_sim _ _ _ _ _ _ _ _ hq) (nc_sim _ _ _ _ _ _ _ _ hc)
    refine le_trans (ex_le' fun w => ?_) (Real.sqrt_le_iff.1 main).2
    exact prob_sim G _ _ _ w.1 w.2 hR p [] [] _ ψ ⟨by simp, by simp, by simp, by simp [Ord], by simp [Ord]⟩
  have s1 := sqrt_shift (z := c * (crd D * μ)) (by positivity) (by positivity) (by positivity) fin
  have s2 := sqrt_shift (x := 2 * q * (√(crd D * μ) + a)) (y := c * b + φ + c * (crd D * μ)) (z := crd D ^ 2 * μ)
    (by positivity) (by positivity) (by positivity) (hop.trans (by linarith))
  refine le_trans (Real.sqrt_le_sqrt (le_trans (ex_le' fun _ => le_rfl) w0)) (s2.trans (le_of_eq ?_))
  congr 2; ring
end HashSigs.SeedDerive
