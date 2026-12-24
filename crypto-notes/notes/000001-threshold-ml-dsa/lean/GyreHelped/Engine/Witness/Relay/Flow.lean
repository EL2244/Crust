import GyreHelped.Engine.Witness.Relay.Defs
import GyreHelped.Engine.Proof.PlanMap
import GyreHelped.Engine.Proof.LowDegree
/-! # A batch passes on true inputs

On tapes of polynomials of degree at most `D₀`, a batch is the image of the same batch on the submodule of such polynomials, so each
held value keeps that degree and each show has degree at most `2 D₀`. Read on lanes it is the batch in the clear, which true inputs
with coins off the nodes never stop (`Check.Complete`). So the batch passes with the result of its circuit run in the clear
(`flow_batch`, `flow_sign`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial

variable {κ M D : ℕ} {α β γ α₀ : Type}

theorem Flow.bind {Φ : α → Prop} {Ψ : β → Prop} {k : α → Plan κ Fq[X] β} (hk : ∀ a, Φ a → Flow M Ψ (k a)) :
    ∀ {c : Plan κ Fq[X] α}, Flow M Φ c → Flow M Ψ (c.bind k)
  | .deal _ _ c, h => Flow.bind hk (c := c) h
  | .take c, h => Flow.bind hk (c := c) h
  | .echo c, h => Flow.bind hk (c := c) h
  | .show .., h => ⟨h.1, Flow.bind hk h.2⟩
  | .list .., h => ⟨h.1, Flow.bind hk h.2⟩
  | .coin .., h => fun r hr => Flow.bind hk (h r hr)
  | .sealed .., h => ⟨h.1, Flow.bind hk h.2⟩
  | .pass a, h => hk a h
  | .stop, h => h
theorem Flow.mono {Φ Ψ : α → Prop} (i : ∀ a, Φ a → Ψ a) : ∀ {c : Plan κ Fq[X] α}, Flow M Φ c → Flow M Ψ c
  | .deal _ _ c, h => Flow.mono i (c := c) h
  | .take c, h => Flow.mono i (c := c) h
  | .echo c, h => Flow.mono i (c := c) h
  | .show .., h => ⟨h.1, Flow.mono i h.2⟩
  | .list .., h => ⟨h.1, Flow.mono i h.2⟩
  | .coin .., h => fun r hr => Flow.mono i (h r hr)
  | .sealed .., h => ⟨h.1, Flow.mono i h.2⟩
  | .pass a, h => i a h
  | .stop, h => h

/-! ## Polynomials of low degree -/

/-- The polynomials of degree at most `D`. -/
abbrev Lo (D : ℕ) : Submodule Fq Fq[X] := degreeLE Fq (D : WithBot ℕ)
theorem mem_Lo {P : Fq[X]} : P ∈ Lo D ↔ P.natDegree ≤ D := mem_degreeLE.trans natDegree_le_iff_degree_le.symm
theorem Lo.deg (x : Lo D) : ((Lo D).subtype x).natDegree ≤ D := mem_Lo.1 x.2
/-- The lanes of such a polynomial. -/
abbrev loLanes (κ D : ℕ) : Lo D →ₗ[Fq] (Fin κ → Fq) := toLanes κ ∘ₗ (Lo D).subtype
/-- Public values as such polynomials. -/
def loPub (h : κ - 1 ≤ D) : (Fin κ → Fq) →ₗ[Fq] Lo D :=
  (lanePoly κ).codRestrict (Lo D) fun v => mem_Lo.2 ((lanePoly_natDegree_le v).trans h)
theorem val_loPub (h : κ - 1 ≤ D) : (Lo D).subtype ∘ₗ loPub h = lanePoly κ := rfl
theorem lanes_loPub (h : κ - 1 ≤ D) (hκ : κ ≤ q) : loLanes κ D ∘ₗ loPub h = LinearMap.id := toLanes_comp_lanePoly hκ

theorem showMap_map {S S' S'' : Type} (f : S → S') (g : S' → S'') (y : Show S) : (y.map f).map g = y.map (g ∘ f) := by
  simp [Show.map, List.map_map, Prod.map_comp_map]
theorem show_deg (y : Show (Lo D)) : (y.map (Lo D).subtype).value.natDegree ≤ 2 * D := by
  obtain ⟨l, z⟩ := y
  refine (natDegree_add_le _ _).trans (max_le ?_ ((Lo.deg z).trans (by omega)))
  induction l with
  | nil => simp [Show.map]
  | cons a l ih =>
    refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ih)
    have := Lo.deg a.1; have := Lo.deg a.2
    change ((Lo D).subtype a.1).natDegree + ((Lo D).subtype a.2).natDegree ≤ _
    omega
theorem show_lanes (y : Show (Lo D)) : toLanes κ (y.map (Lo D).subtype).value = (y.map (loLanes κ D)).value := by
  rw [← Show.value_toLanes, showMap_map]; rfl

/-- True inputs with coins off the nodes never stop the plan in the clear, and it passes only with `P`. -/
def Clear (P : γ → Prop) (c : Plan κ (Fin κ → Fq) γ) : Prop :=
  ∀ V, Honest c V → GoodCoins V → ¬ (c.run V).Stopped ∧ ∀ a, c.run V = .pass a → P a
theorem Clear.after {P : γ → Prop} {c : Plan κ (Fin κ → Fq) γ} (h : Clear P c) {e : Input κ} (he : c.Answers e)
    (hr : ∀ r, e = .coin r → Off r) : Clear P (c.after e) :=
  fun V h1 h2 => h (e :: V) (honest_cons he h1) (goodCoins_cons hr h2)

theorem flow_of (hM : 2 * D < M) {gv : α₀ → α} {gl : α₀ → γ} {P : γ → Prop} : ∀ c : Plan κ (Lo D) α₀,
    (∀ V, Shape.AtDegree D (c.run V)) → Clear P (c.map (loLanes κ D) gl) →
      Flow M (fun a => ∃ a₀, a = gv a₀ ∧ P (gl a₀)) (c.map (Lo D).subtype gv)
  | .deal _ _ c, hv, h => flow_of hM c (fun V => hv (.dealt :: V)) (h.after (e := .dealt) trivial (by simp))
  | .take c, hv, h => flow_of hM c (fun V => hv (.taken :: V)) (h.after (e := .taken) trivial (by simp))
  | .echo c, hv, h => flow_of hM c (fun V => hv (.echoed :: V)) (h.after (e := .echoed) trivial (by simp))
  | .coin _ c, hv, h => fun r hr => flow_of hM (c r) (fun V => hv (.coin r :: V))
      (h.after (e := .coin r) trivial fun _ e => Input.coin.inj e ▸ hr)
  | .show v c, hv, h => by
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨y₀, -, rfl⟩ := List.mem_map.1 hy
      exact (show_deg y₀).trans_lt hM
    set o := (v.map (Show.map (Lo D).subtype)).map fun y => toLanes κ y.value with ho
    have hl : o.length = v.length := by simp [ho]
    refine flow_of hM (c o) (fun V => by simpa [hl] using hv (.shown o :: V)) ?_
    have := h.after (e := .shown o) (by
      show o = (v.map (Show.map (loLanes κ D))).map Show.value
      rw [ho, List.map_map, List.map_map]
      exact List.map_congr_left fun y _ => show_lanes y) (by simp)
    simpa [Plan.map, hl] using this
  | .list v c, hv, h => by
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.1 hy
      have h1 : y₀.2 = D := hv [] y₀ hy₀
      have h2 := Lo.deg y₀.1
      exact ⟨h2.trans h1.ge, by change ((Lo D).subtype y₀.1).natDegree < M; omega⟩
    set ps := (v.map (Prod.map (Lo D).subtype id)).map (·.1) with hps
    have hl : ps.length = v.length := by simp [hps]
    refine flow_of hM (c ps) (fun V => by simpa [hl] using hv (.listed ps :: V)) ?_
    have := h.after (e := .listed ps) (by
      refine ⟨by simp [hl], fun i hi s => ?_⟩
      rw [List.length_map] at hi
      simp [hps, List.getD_eq_getElem?_getD, hi]) (by simp)
    simpa [Plan.map, hl] using this
  | .sealed .., hv, _ => (hv []).elim
  | .pass a, _, h => ⟨a, rfl, (h [] (honest_nil _) (by simp [GoodCoins])).2 _ rfl⟩
  | .stop, _, h => (h [] (honest_nil _) (by simp [GoodCoins])).1 trivial

/-! ## A batch -/

theorem circ_honest {K : α → List (Show (Fin κ → Fq) × (Fin κ → Fq)) → Plan κ (Fin κ → Fq) β} {b : β} :
    ∀ (c : Circ κ (Fin κ → Fq) α) log V, Honest (c.plan K log) V → (c.plan K log).run V = .pass b →
      ∃ log' W, (K c.run.2 log').run W = .pass b
  | .ret _, log, V, _, h => ⟨log, V, h⟩
  | .ask v c, log, [], _, h => by cases h
  | .ask v c, log, e :: V, hV, h => by
    have h1 := hV.head
    have h2 := hV.tail
    cases e <;> try exact h1.elim
    obtain rfl : _ = v.map Show.value := h1
    simp only [Circ.plan, Plan.run_cons, Plan.after_show_shown, List.length_map, if_true] at h h2
    exact circ_honest (c _) _ V h2 h

theorem clear_batch (g : Geometry) (n nC : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) (c : Circ g.κ (Fin g.κ → Fq) α) (h0 : n + nC ≤ 2 ^ 24)
    (h1 : n + c.log.length ≤ 2 ^ 24) (h2 : (c.log.map (·.pairs.length)).sum ≤ 16 ^ 8) :
    Clear (· = c.run.2) (batch g LinearMap.id n nC τ τ' c) := by
  refine fun V hV hc => ⟨(Check.complete g n nC τ τ' c h0 h1 h2).1 V hV hc, fun a ha => ?_⟩
  unfold batch at hV ha
  rw [if_neg (by omega)] at hV ha
  rcases OneKey.deal_run ha (by simp) with ⟨-, h⟩ | ⟨V, rfl, ha⟩
  · cases h
  rcases OneKey.take_run ha (by simp) with ⟨-, h⟩ | ⟨V, rfl, ha⟩
  · cases h
  obtain ⟨log, W, h⟩ := circ_honest c _ V hV.tail.tail ha
  obtain ⟨W₁, W₂, rfl, i, F, G, H, e⟩ := (Shape.thru_check g LinearMap.id
    (T := fun x => ∃ i F G H, x = lastOpen g n τ τ' i F G H (.pass c.run.2)) n τ τ' log _ fun i F G H => ⟨i, F, G, H, rfl⟩).split h
  rw [Plan.run_append, e] at h
  exact (Shape.lastOpen_pass g h).1.symm

/-- **A batch passes**, on polynomials, with a result whose lanes are those of its circuit run in the clear. -/
theorem flow_batch {g : Geometry} (hκ : g.κ - 1 ≤ g.D₀) (hq : g.κ ≤ q) (hM : 2 * g.D₀ < M) (n nC : ℕ) (τ τ' : ℕ → Lo g.D₀)
    (c : Circ g.κ (Lo g.D₀) α₀) (gv : α₀ → α) (gl : α₀ → γ) (h0 : n + nC ≤ 2 ^ 24)
    (h1 : n + (c.map (loLanes g.κ g.D₀) gl).log.length ≤ 2 ^ 24)
    (h2 : ((c.map (loLanes g.κ g.D₀) gl).log.map (·.pairs.length)).sum ≤ 16 ^ 8) :
    Flow M (fun a => ∃ a₀, a = gv a₀ ∧ gl a₀ = (c.map (loLanes g.κ g.D₀) gl).run.2)
      (batch g (lanePoly g.κ) n nC ((Lo g.D₀).subtype ∘ τ) ((Lo g.D₀).subtype ∘ τ') (c.map (Lo g.D₀).subtype gv)) := by
  have e := batch_map (Lo g.D₀).subtype g (loPub hκ) gv n nC τ τ' c
  rw [val_loPub] at e
  rw [← e]
  refine flow_of (gl := gl) (P := (· = (c.map (loLanes g.κ g.D₀) gl).run.2)) hM _ (Shape.batch_atDegree g _ n nC τ τ' c) ?_
  rw [batch_map, lanes_loPub hκ hq]
  exact clear_batch g n nC _ _ _ h0 h1 h2

theorem outMap_map {S S' S'' : Type} (f : S → S') (g : S' → S'') (o : Circuit.Out κ S) : (o.map f).map g = o.map (g ∘ f) := by
  simp only [Circuit.Out.map, showMap_map]; rfl

variable {p : Setup}
attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows batch in
/-- **A signing batch of one group passes**, on polynomials of degree at most `D₀`, with the outputs of its circuit in the clear. -/
theorem flow_sign (hp : p.Ok) (t : TaskNo p) (ht : t.val = 1) (A : Mat) (τ τ' : ℕ → Fq[X]) (h : ∀ x, (τ x).natDegree ≤ p.D₀)
    (h' : ∀ x, (τ' x).natDegree ≤ p.D₀) :
    Flow p.M (OutsFor p.D₀ (Circuit.groups LinearMap.id t.val A (toLanes p.κ ∘ τ)).run.2) (signOn (lanePoly p.κ) t A τ τ') := by
  obtain ⟨t, ht'⟩ := t
  obtain rfl : t = 1 := ht
  have hκ : p.κ ≤ 512 := by obtain ⟨h1, h2, h3, h4⟩ := hp.1; unfold Geometry.D₀ at h3; omega
  have hq : p.κ ≤ q := hκ.trans (by norm_num [q])
  have hD : p.κ - 1 ≤ p.D₀ := by unfold Geometry.D₀; omega
  have h1 : Circuit.size p.κ ≤ 134872 := by rw [Circuit.size_eq]; split_ifs <;> norm_num
  have h2 : Circuit.shows p.κ ≤ 136408 := by rw [Circuit.shows_eq]; split_ifs <;> norm_num
  let τ₀ : ℕ → Lo p.D₀ := fun x => ⟨τ x, mem_Lo.2 (h x)⟩
  let τ₀' : ℕ → Lo p.D₀ := fun x => ⟨τ' x, mem_Lo.2 (h' x)⟩
  have el : (Circuit.groups (loPub hD) 1 A τ₀).map (loLanes p.κ p.D₀) (fun o b => (o b).map (loLanes p.κ p.D₀)) =
      Circuit.groups LinearMap.id 1 A (toLanes p.κ ∘ τ) := by rw [Circuit.natural, lanes_loPub hD hq]; rfl
  have ev : (Circuit.groups (loPub hD) 1 A τ₀).map (Lo p.D₀).subtype (fun o b => (o b).map (Lo p.D₀).subtype) =
      Circuit.groups (lanePoly p.κ) 1 A τ := by rw [Circuit.natural]; rfl
  have hlog := log_length (Circuit.counts p.κ 1 LinearMap.id A (toLanes p.κ ∘ τ))
  have := flow_batch (g := p.toGeometry) hD hq hp.1.2.2.1 (1 * Circuit.size p.κ) (1 * Circuit.shows p.κ) τ₀ τ₀'
    (Circuit.groups (loPub hD) 1 A τ₀) (fun o b => (o b).map (Lo p.D₀).subtype) (fun o b => (o b).map (loLanes p.κ p.D₀))
    (by omega) (by rw [el, hlog]; omega) (by
      rw [el]
      refine (pairs_le _ (Few.log (m := 23 * p.κ + 23) ?_)).trans ?_
      · unfold Circuit.groups
        exact Few.all fun _ => prepareBy_few _ _ _ A
      rw [hlog]
      calc 1 * Circuit.shows p.κ * (23 * p.κ + 23) ≤ 136408 * (23 * 512 + 23) := by gcongr; omega
        _ ≤ 16 ^ 8 := by norm_num)
  rw [el, ev] at this
  refine Flow.mono (fun a ⟨a₀, e, e'⟩ => ?_) this
  subst e
  refine ⟨(funext fun b => outMap_map _ _ _).trans e', fun b => ⟨fun i => Lo.deg _, fun c => Lo.deg _, fun c => Lo.deg _,
    fun i => show_deg _⟩⟩
end GyreHelped.Engine.Witness
