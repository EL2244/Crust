import GyreHelped.Engine.Proof.Luck.MassArmed
import GyreHelped.Engine.Proof.Luck.FactsSkel
/-! # The mass of a signing batch

Once a coin of a signing batch is armed, every honest helper is a member with both takes made. With one key for all of them, each
member's plan is the plan on vectors of points read at its own point, so each armed coin is seen on that plan along one member's
view, and the caps of `MassBatch` bound the bad values tag by tag. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Finset Function Common Polynomial
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField}

theorem held_eq {κ : ℕ} (ω : Table p L) (x : Proc p κ) (d : Dealing p) {V W : List (Input κ)} {k : ℕ} (hV : k < takesIn V)
    (hW : k < takesIn W) : x.held ω d V k = x.held ω d W k := by
  unfold Proc.held
  split
  · rw [if_pos hV, if_pos hW]
  · rfl
/-- What all helpers hold of public lane values. -/
def pubAll (p : Setup) (κ : ℕ) : (Fin κ → Fq) →ₗ[Fq] (Fin p.M → Fq) := LinearMap.pi fun a => pubAt a
/-- The point of one helper. -/
abbrev evAt (a : Fin p.M) : (Fin p.M → Fq) →ₗ[Fq] Fq := LinearMap.proj a
theorem honest_lt (hp : p.Ok) : p.D₀ < p.M :=
  lt_of_lt_of_le hp.D₀_lt_honest ((card_le_univ _).trans (Fintype.card_fin _).le)

section Sign
variable (expandA : Rho → Mat) (ω : Table p L) (s : State p L) (rid : Rid p) (A : Mat)
/-- The plan of a signing batch on the vectors of all helpers' points. -/
def signVec : Plan p.κ (Fin p.M → Fq) (Fin rid.task.val → Circuit.Out p.κ (Fin p.M → Fq)) :=
  signOn (pubAll p p.κ) rid.task A (fun u a => (signTapes ω s rid a).1 u) fun u a => (signTapes ω s rid a).2 u
variable {expandA ω s rid A}

theorem signVec_list {V : List (Input p.κ)} {v k} (h : (signVec ω s rid A).run V = .list v k) :
    2 ≤ takesIn V ∧ ∀ x ∈ v, x.2 = p.D₀ := by
  unfold signVec signOn at h
  exact ⟨Shape.batch_list_takes _ _ _ _ _ _ _ h, Shape.batch_list_degree _ _ _ _ _ _ _ h⟩

/-- A member's plan is the plan on vectors read at its point, once both takes are made. -/
theorem signAt_vec (hK : Check.Natural) (hC : Circuit.Natural) {b : Fin p.M} {y : Proc p p.κ} (hy : s.member rid b = some y)
    (hA : expandA y.pk.1 = A) (h2 : 2 ≤ takesIn y.view) {V : List (Input p.κ)} (hV : 2 ≤ takesIn V) :
    (y.signAt expandA ω V).map id (fun _ => ()) = ((signVec ω s rid A).run V).map (evAt b) fun _ => () := by
  obtain ⟨-, hpa, hn, -, ht⟩ := member_iff.1 hy
  obtain ⟨run, task, ns⟩ := rid
  dsimp only at hn ht
  subst ht hA
  have e : y.signPlan expandA ω V = (signVec ω s ⟨run, y.task, ns⟩ (expandA y.pk.1)).map (evAt b)
      fun o i => (o i).map (evAt b) := by
    unfold signVec
    rw [signOn_map hK hC]
    simp only [Proc.signPlan, hpa, hn]
    have e0 : (evAt b ∘ fun u a => (signTapes ω s ⟨run, y.task, ns⟩ a).1 u) = (y.held ω (.inl (y.task, ns)) V 0).1 := by
      funext u
      simp only [Function.comp, LinearMap.coe_proj, Function.eval, signTapes, hy, Option.map_some, Option.getD_some]
      rw [held_eq ω y _ (V := y.view) (W := V) (by omega) (by omega)]
    have e1 : (evAt b ∘ fun u a => (signTapes ω s ⟨run, y.task, ns⟩ a).2 u) = (y.held ω (.inl (y.task, ns)) V 1).1 := by
      funext u
      simp only [Function.comp, LinearMap.coe_proj, Function.eval, signTapes, hy, Option.map_some, Option.getD_some]
      rw [held_eq ω y _ (V := y.view) (W := V) (by omega) (by omega)]
    rw [e0, e1]
    rfl
  rw [Proc.signAt, e, Plan.run_map, map_map]
  rfl

variable {sl : Key.Slots L}
/-- At an armed coin, every honest helper is a member whose view extends the echo, with both takes made. -/
theorem armed_members (hb : Basic expandA sl ω s) {V W : List (Input p.κ)} {t : Tag} (hp : p.Ok)
    (hW : (signBatch expandA ω s rid).echoed W) (hT : takesIn W = takesIn V)
    (hc : ∀ b, b ∉ p.Ch → ∀ f ∈ (signBatch expandA ω s rid).plan b, ∃ k, f V = .coin t k) :
    2 ≤ takesIn V ∧ ∀ b, b ∉ p.Ch → ∃ y, s.member rid b = some y ∧ W <+: y.view ∧ 2 ≤ takesIn y.view := by
  have mem : ∀ b, b ∉ p.Ch → ∃ y, s.member rid b = some y ∧ W <+: y.view := fun b h =>
    let ⟨y, hy, hv, _⟩ := (hb.said b _ (hW b h)).2; ⟨y, hy, hv⟩
  obtain ⟨b, h⟩ := honest_exists hp
  obtain ⟨y, hy, -⟩ := mem b h
  obtain ⟨k, hk⟩ := hc b h (fun V => (y.signAt expandA ω V).map id fun _ => ()) (by simp [signBatch, hy])
  obtain ⟨k₀, hk₀, -⟩ := Plan.map_eq_coin hk
  obtain ⟨-, hpa, hn, -, -⟩ := member_iff.1 hy
  simp only [Proc.signAt, Proc.signPlan, hpa, hn] at hk₀
  have h2 := Shape.batch_coin_takes _ _ _ _ _ _ _ hk₀
  refine ⟨h2, fun b h => ?_⟩
  obtain ⟨y, hy, hv⟩ := mem b h
  exact ⟨y, hy, hv, by have := takesIn_le hv; omega⟩

/-- An armed coin of a signing batch is seen on the plan on vectors, along an honest member's view. -/
theorem armed_seen_sign (hK : Check.Natural) (hC : Circuit.Natural) (hp : p.Ok) (hb : Basic expandA sl ω s)
    (hA : ∀ b y, b ∉ p.Ch → s.member rid b = some y → expandA y.pk.1 = A) {b₀ : Fin p.M} {y₀ : Proc p p.κ} (h₀ : b₀ ∉ p.Ch)
    (hy₀ : s.member rid b₀ = some y₀) {V : List (Input p.κ)} {t : Tag} (h : (signBatch expandA ω s rid).Armed V t) :
    CoinSeen (g := p.toGeometry) (signVec ω s rid A) evAt y₀.view V t := by
  obtain ⟨W, hW, -, hT, hcut, hlist, -, hc⟩ := h.split
  obtain ⟨h2, mem⟩ := armed_members hb hp hW hT hc
  obtain ⟨y, hy, hWy, h2y⟩ := mem b₀ h₀
  obtain rfl : y₀ = y := Option.some.inj (hy₀.symm.trans hy)
  constructor
  · obtain ⟨k, hk⟩ := hc b₀ h₀ (fun V => (y₀.signAt expandA ω V).map id fun _ => ()) (by simp [signBatch, hy])
    rw [signAt_vec hK hC hy (hA _ _ h₀ hy) h2y h2] at hk
    obtain ⟨k₀, hk₀, -⟩ := Plan.map_eq_coin hk
    exact ⟨k₀, hk₀⟩
  rintro V₀ ps Z rfl hV₀ -
  refine ⟨(hcut V₀ hV₀ ⟨_, (List.append_assoc ..).symm⟩).trans hWy, fun v k hl b hbh => ?_⟩
  obtain ⟨y, hy, hWy, h2y⟩ := mem b hbh
  have e := signAt_vec (ω := ω) hK hC hy (hA _ _ hbh hy) h2y (signVec_list hl).1
  rw [hl] at e
  rcases hlist (V₀ ++ [.echoed]) ps ⟨Z, by simp⟩ with h1 | h1
  · obtain ⟨v', k', Ls, hv', ho, rfl⟩ := hb.listed rid b y _ ps hy (h1.trans hWy)
    rw [hv'] at e
    have e' : v' = v.map (Prod.map (evAt b) id) := by simpa using (Plan.list.inj e).1
    rw [← e']
    refine through_of_opens_mass hp ho fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (e' ▸ hx)
    exact lt_of_eq_of_lt ((signVec_list hl).2 z hz) (honest_lt hp)
  · have := h1 b hbh (fun V => (y.signAt expandA ω V).map id fun _ => ()) (by simp [signBatch, hy])
    rwa [e] at this
end Sign

/-- The lanes' plan and the plan on vectors have the same budgets. -/
theorem sign_budget {S : Type} [AddCommGroup S] [Module Fq S] (t : TaskNo p) (A : Mat) (pub : (Fin p.κ → Fq) →ₗ[Fq] S)
    (τ τ' : ℕ → S) (σ σ' : ℕ → Fin p.κ → Fq) (V : List (Input p.κ)) (m : ℕ) :
    ((signOn LinearMap.id t A σ σ').run V).budget m = ((signOn pub t A τ τ').run V).budget m := by
  refine budget_eq Check.natural (g := p.toGeometry) LinearMap.id pub _ _ σ σ' τ τ' _ _
    (fun o b => (o b).map (0 : (Fin p.κ → Fq) →ₗ[Fq] Unit)) (fun o b => (o b).map (0 : S →ₗ[Fq] Unit)) ?_ V m
  rw [Circuit.natural, Circuit.natural]
  congr 1 <;> exact Subsingleton.elim _ _

/-- **Mass of a signing batch.** -/
theorem signMass : SignMass := by
  intro hS hC p L sl H E ω s rid hp hs
  have hb : Basic E sl ω s := (reaches p L sl H E ω hp).2 s hs
  rcases isEmpty_or_nonempty {x : List (Input p.κ) × Tag // ArmedIn E sl ω s (.inl (rid, x.1), x.2)} with he | ⟨⟨x₁, V₁, h₁, -⟩⟩
  · simp
  obtain ⟨W₁, hW₁, -, hT₁, -, -, -, hc₁⟩ := h₁.split
  obtain ⟨-, mem⟩ := armed_members hb hp hW₁ hT₁ hc₁
  obtain ⟨b₀, h₀⟩ := honest_exists hp
  obtain ⟨y₀, hy₀, -, -⟩ := mem b₀ h₀
  have hA : ∀ b y, b ∉ p.Ch → s.member rid b = some y → E y.pk.1 = E y₀.pk.1 := fun b y _ hy => by rw [member_pk hb hy₀ hy]
  have seen : ∀ {V t}, (signBatch E ω s rid).Armed V t → CoinSeen (g := p.toGeometry) (signVec ω s rid (E y₀.pk.1)) evAt y₀.view V t :=
    armed_seen_sign Check.natural Circuit.natural hp hb hA h₀ hy₀
  have heq : ∀ {V V' t}, (signBatch E ω s rid).Armed V t → (signBatch E ω s rid).Armed V' t → Input.hashed V = Input.hashed V' := by
    intro V V' t h h'
    have a := seen h
    have b := seen h'
    unfold signVec signOn at a b
    exact CoinSeen.hashed_eq hp hp.D₀_lt_honest a b
  let n := rid.task.val * Circuit.size p.κ
  have bound : ∀ (H' : List (Input p.κ)) (t : Tag), (BadAt E sl ω s (.inl (rid, H'), t)).ncard ≤ cap n t := by
    intro H' t
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (card_le_cap (g := p.toGeometry) (Y := y₀.view) (ev := evAt)
      (pub := pubAll p p.κ) (τ' := fun u a => (signTapes ω s rid a).2 u) (c := Circuit.groups (pubAll p p.κ) rid.task.val (E y₀.pk.1) fun u a => (signTapes ω s rid a).1 u)
      hC hp hp.D₀_lt_honest
      (soundBad p.toGeometry n (rid.task.val * Circuit.shows p.κ) (laneTape (κ := p.κ) fun b => (signTapes ω s rid b).1)
        (laneTape (κ := p.κ) fun b => (signTapes ω s rid b).2) (Circuit.groups LinearMap.id rid.task.val (E y₀.pk.1)
          (laneTape (κ := p.κ) fun b => (signTapes ω s rid b).1)))
      (fun V t _ => (card_soundBad hS _ _ _ _ _ _ V).trans (sign_budget rid.task _ _ _ _ _ _ V _).le)
      (fun a => (signTapes ω s rid a).1) (fun _ _ _ => rfl)
      (sentAfter fun b V' => ((s.member rid b).map fun y => (y.signAt E ω V').map id fun _ => ()).getD .stop)
      (fun V δ v k _ hl a ha => ?_) t)
    · rintro r ⟨V, a, y, hV, -, ha, hy, hr⟩
      refine ⟨V, seen hV, ?_⟩
      unfold signBad at hr
      rwa [hA a y ha hy] at hr
    · obtain ⟨y, hy, -, h2⟩ := mem a ha
      have e := signAt_vec (ω := ω) Check.natural Circuit.natural hy (hA _ _ ha hy) h2 (Shape.batch_list_takes _ _ _ _ _ _ _ hl)
      unfold sentAfter
      simp only [hy, Option.map_some, Option.getD_some]
      rw [e, show (signVec ω s rid (E y₀.pk.1)).run (V ++ [.coin δ]) = .list v k from hl]
      simp [Plan.map]
  calc _ ≤ ∑' x : {x : List (Input p.κ) × Tag // ArmedIn E sl ω s (.inl (rid, x.1), x.2)}, (cap n x.1.2 : ℝ≥0∞) :=
        ENNReal.tsum_le_tsum fun x => by exact_mod_cast bound x.1.1 x.1.2
    _ ≤ ∑' t, (cap n t : ℝ≥0∞) := by
        refine ENNReal.tsum_comp_le_tsum_of_injective (f := fun x : {x : List (Input p.κ) × Tag //
          ArmedIn E sl ω s (.inl (rid, x.1), x.2)} => x.1.2) ?_ fun t => (cap n t : ℝ≥0∞)
        rintro ⟨⟨H₁, t⟩, V, hV, e⟩ ⟨⟨H₂, t'⟩, V', hV', e'⟩ (rfl : t = t')
        exact Subtype.ext (Prod.ext (e.symm.trans ((heq hV hV').trans e')) rfl)
    _ ≤ _ := tsum_cap n
end GyreHelped.Engine.Luck
