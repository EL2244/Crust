import GyreHelped.Engine.Proof.OneKey
/-! # The outputs and the key of a passed signing batch

Once an honest helper has passed a signing batch, every honest helper is a member of it and stands at its last echo on the same
view, so every honest helper has kept the run's key, and what each keeps of the batch is the value of the plan on polynomials read
at its point. That value is a result of the circuit on the polynomial tapes, whose outputs keep their degrees
(`Circuit.Degrees`), and its lanes are the result of the circuit run in the clear. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

namespace Outputs

section Batch
variable {S α β : Type}

/-- Every path of a circuit's plan to a pass goes through a node that meets `T`, if the rest does so after each result that meets
`P` and every result of the circuit meets `P`. -/
theorem thru_plan_results {κ : ℕ} {T : Plan κ S β → Prop} {P : α → Prop} (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β)
    (hk : ∀ a log, P a → Shape.Thru T (k a log)) {c : Circ κ S α} (hc : c.Results P) (log : List (Show S × (Fin κ → Fq))) :
    Shape.Thru T (c.plan k log) := by
  induction c generalizing log with
  | ret a => exact hk a log hc
  | ask v c ih => exact .shows fun o => ih o (hc o) _

variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n nC : ℕ) (τ τ' : ℕ → S)
  (c : Circ g.κ S α)

/-- **The value of a passing batch is a result of its circuit**: it meets what every result meets. -/
theorem batch_results {P : α → Prop} (hc : c.Results P) {V : List (Input g.κ)} {a : α}
    (h : (batch g pub n nC τ τ' c).run V = .pass a) : P a := by
  have ht : Shape.Thru (fun x => ∃ i F G H a', P a' ∧ x = lastOpen g n τ τ' i F G H (.pass a')) (batch g pub n nC τ τ' c) := by
    unfold batch
    split_ifs
    · exact .stop
    · exact .deal <| .take <| thru_plan_results _
        (fun a' _ ha => Shape.thru_check g pub _ _ _ _ _ fun i F G H => ⟨i, F, G, H, a', ha, rfl⟩) hc _
  obtain ⟨V₀, V₂, rfl, i, F, G, H, a', ha, hx⟩ := ht.split h
  rw [Shape.run_append, hx] at h
  obtain ⟨rfl, -⟩ := Shape.lastOpen_pass g h
  exact ha

/-- A batch passes after both its takes. -/
theorem batch_pass_takes {V : List (Input g.κ)} {a : α} (h : (batch g pub n nC τ τ' c).run V = .pass a) : 2 ≤ takesIn V := by
  obtain ⟨V₁, δ, ps, -, -, -, -, rfl, ⟨k, hk⟩, -⟩ := Shape.batch_pass_degree g pub n nC τ τ' c h
  exact le_trans (Shape.batch_coin_takes g pub n nC τ τ' c hk) (takesIn_mono (List.prefix_append _ _))

/-- A batch stands at its last echo, or has passed, only after both its takes. -/
theorem batch_final_takes {V : List (Input g.κ)} {a : α} (h : OneKey.Final a ((batch g pub n nC τ τ' c).run V)) :
    2 ≤ takesIn V := by
  rcases h with h | h
  · have h' : (batch g pub n nC τ τ' c).run (V ++ [.echoed]) = .pass a := by rw [Plan.run_concat, h]; rfl
    have := batch_pass_takes g pub n nC τ τ' c h'
    simpa [takesIn, List.filter_append] using this
  · exact batch_pass_takes g pub n nC τ τ' c h
end Batch

/-- A plan at its last echo, or past it, keeps its value along any further inputs. -/
theorem final_run {κ : ℕ} {S α : Type} {X : Plan κ S α} {a o : α} (ha : OneKey.Final a X) {T : List (Input κ)}
    (ho : OneKey.Final o (X.run T)) : o = a := by
  have stop : ∀ U : List (Input κ), ¬ OneKey.Final o ((Plan.stop : Plan κ S α).run U) := fun U h => by
    rw [Shape.run_stop] at h; rcases h with h | h <;> cases h
  have pass : ∀ U : List (Input κ), OneKey.Final o ((Plan.pass a : Plan κ S α).run U) → o = a := fun U h => by
    cases U with
    | nil => rcases h with h | h <;> cases h; rfl
    | cons e U => exact absurd h (stop U)
  rcases ha with rfl | rfl
  · cases T with
    | nil => rcases ho with h | h <;> cases h; rfl
    | cons e T => cases e <;> first | exact pass T ho | exact absurd ho (stop T)
  · exact pass T ho

variable {p : Setup} {L : Layer.LockField} {E : Rho → Mat} {ω : Table p L} {s : State p L}

theorem m_lt_honest (hp : p.Ok) : p.D₀ + p.κ - 1 < #p.honest := by
  have h1 : #p.honest = p.M - #p.Ch := by
    rw [Setup.honest, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  obtain ⟨⟨k1, -, k3, -⟩, -, -, -, hc, -⟩ := hp
  have : p.D₀ = p.h + p.κ - 1 := rfl
  omega

/-- **What an honest member keeps of a batch** is the value of the plan on polynomials at the last echo, read at its point. -/
theorem member_out (hK : Check.Natural) (hC : Circuit.Natural) (hp : p.Ok) {rid : Rid p} {x : Proc p p.κ} {j : Fin p.M}
    (hf : SignFacts E ω s rid x j) {b : Fin p.M} {y : Proc p p.κ} (hb : b ∉ p.Ch) (hy : s.member rid b = some y)
    {W : List (Input p.κ)} (hW : W <+: y.view) {a : Fin rid.task.val → Circuit.Out p.κ Fq[X]}
    (ha : (polyPlan E ω s rid x).run W = .echo (.pass a)) (g : Fin rid.task.val) :
    ((lastOut (y.signAt E ω) y.view).bind fun o => if h : g.val < y.task.val then some (o ⟨g.val, h⟩) else none) =
      some ((a g).map (evalAt (helperPt b))) := by
  obtain ⟨-, hpa, hn, -, ht⟩ := State.member_spec hy
  have key := hf.key b y hb hy
  have h2W : 2 ≤ takesIn W := batch_final_takes _ _ _ _ _ _ _ (Or.inl ha)
  obtain ⟨r, t, ns⟩ := rid
  dsimp only at ht hn
  subst ht
  set Q := (polyPlan E ω s ⟨r, y.task, ns⟩ x).map (evalAt (helperPt b)) fun o g => (o g).map (evalAt (helperPt b)) with hQ
  have hat : ∀ U, U <+: y.view → 2 ≤ takesIn U → y.signAt E ω U = Q.run U := by
    intro U hU h2
    have h0 : ∀ i, ((polyTapes ω s ⟨r, y.task, ns⟩).1 i).eval (helperPt b) = (y.held ω (.inl (y.task, ns)) U 0).1 i := by
      intro i
      simp only [polyTapes]
      rw [honestPoly_eval hp _ hb, signTapes, hy, Option.map_some, Option.getD_some, Proc.held_prefix ω y _ hU (by omega)]
    have h1 : ∀ i, ((polyTapes ω s ⟨r, y.task, ns⟩).2 i).eval (helperPt b) = (y.held ω (.inl (y.task, ns)) U 1).1 i := by
      intro i
      simp only [polyTapes]
      rw [honestPoly_eval hp _ hb, signTapes, hy, Option.map_some, Option.getD_some, Proc.held_prefix ω y _ hU (by omega)]
    rw [signAt_eq_map hK hC E ω hpa hn U h0 h1, key, hQ, Plan.run_map]
  have hQW : OneKey.Final (fun g => (a g).map (evalAt (helperPt b))) (Q.run W) := by
    left; rw [hQ, Plan.run_map, ha]; rfl
  have hl : lastOut (y.signAt E ω) y.view = some fun g => (a g).map (evalAt (helperPt b)) := by
    refine OneKey.findSome_unique (fun U hU o ho => ?_) ⟨W, (List.mem_inits _ _).2 hW, ?_⟩
    · have hU := (List.mem_inits _ _).1 hU
      have ho := (OneKey.final_iff _).1 ho
      have h2 : 2 ≤ takesIn U := by
        have := ho
        unfold Proc.signAt at this
        rw [Proc.signPlan_eq hpa hn] at this
        exact batch_final_takes _ _ _ _ _ _ _ this
      rw [hat U hU h2] at ho
      rcases List.prefix_or_prefix_of_prefix hU hW with ⟨T, rfl⟩ | ⟨T, rfl⟩
      · rw [Shape.run_append] at hQW
        exact (final_run ho hQW).symm
      · rw [Shape.run_append] at ho
        exact final_run hQW ho
    · exact (OneKey.final_iff _).2 (by rw [hat W hW h2W]; exact hQW)
  rw [hl, Option.bind_some, dif_pos g.2]

/-- **The outputs of a true batch**: they fit their degrees, with the lanes of the circuit run in the clear. -/
theorem outputs_of_true (hK : Check.Natural) (hC : Circuit.Natural) (hD : Circuit.Degrees) (hp : p.Ok) {rid : Rid p}
    {x : Proc p p.κ} {j : Fin p.M} (hf : SignFacts E ω s rid x j) (ht : BatchTrue ω s rid (E x.pk.1) x.view) :
    OutputsTrue E ω s rid (E x.pk.1) := by
  obtain ⟨-, hdeg, -, hclear⟩ := ht
  have hPc := signOn_toLanes hK hC hp rid.task (E x.pk.1) (polyTapes ω s rid).1 (polyTapes ω s rid).2
  have hc' : ((polyPlan E ω s rid x).run x.view).map (toLanes p.κ) (fun o g => (o g).map (toLanes p.κ)) =
      .pass (Circuit.groups LinearMap.id rid.task.val (E x.pk.1) (laneTape fun b => (signTapes ω s rid b).1)).run.2 := by
    rw [← Plan.run_map, hPc]; exact hclear
  obtain ⟨a, hP, ha⟩ := Plan.map_eq_pass hc'
  obtain ⟨W, hWW, hW⟩ := Shape.batch_pass_echo _ _ _ _ _ _ _ hP
  have hκ : p.κ - 1 ≤ p.D₀ := by have : p.D₀ = p.h + p.κ - 1 := rfl; omega
  have hres := batch_results _ _ _ _ _ _ _ (hD p.κ rid.task.val p.D₀ (E x.pk.1) (polyTapes ω s rid).1 hκ hdeg) hP
  have hout : ∀ b, b ∉ p.Ch → ∀ g : Fin rid.task.val, ((s.member rid b).bind fun y =>
      (lastOut (y.signAt E ω) y.view).bind fun o => if h : g.val < y.task.val then some (o ⟨g.val, h⟩) else none) =
        some ((a g).map (evalAt (helperPt b))) := by
    intro b hb g
    obtain ⟨y, hy, hWy⟩ := hf.echo W (by rw [hWW]) b hb
    rw [Option.mem_def] at hy
    rw [hy, Option.bind_some]
    exact member_out hK hC hp hf hb hy hWy hW g
  have one : ∀ (g : Fin rid.task.val) (f : Circuit.Out p.κ Fq → Fq) (P : Fq[X]), P.natDegree < #p.honest →
      (∀ b : Fin p.M, f ((a g).map (evalAt (helperPt b))) = P.eval (helperPt b)) →
      (honestPoly fun b => (((s.member rid b).bind fun y => (lastOut (y.signAt E ω) y.view).bind fun o =>
        if h : g.val < y.task.val then some (o ⟨g.val, h⟩) else none).map f).getD 0) = P := by
    intro g f P hP hv
    refine honestPoly_eq hp hP fun b hb => ?_
    rw [hout b hb g, Option.map_some, Option.getD_some, hv b]
  have lt := hp.D₀_lt_honest
  unfold OutputsTrue
  dsimp only
  intro g
  obtain ⟨d1, d2, d3, d4⟩ := hres g
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [one g (·.xi k) ((a g).xi k) (lt_of_le_of_lt (d1 k) lt) fun b => rfl, ha]
    exact ⟨d1 k, rfl⟩
  · rw [one g (·.x k) ((a g).x k) (lt_of_le_of_lt (d2 k) lt) fun b => rfl, ha]
    exact ⟨d2 k, rfl⟩
  · rw [one g (·.e k) ((a g).e k) (lt_of_le_of_lt (d3 k) lt) fun b => rfl, ha]
    exact ⟨d3 k, rfl⟩
  · rw [one g (fun o => (o.m k).value) ((a g).m k).value (lt_of_le_of_lt (d4 k) (m_lt_honest hp))
      fun b => Show.value_evalAt _ _, ha]
    exact ⟨d4 k, (Show.value_toLanes p.κ _).symm⟩
end Outputs

variable {p : Setup} {L : Layer.LockField} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}

/-- The facts that a signing batch's truth needs hold for each joined batch process of an honest helper. -/
theorem Basic.signFacts' (hp : p.Ok) (hb : Basic E sl ω s) {x : Proc p p.κ} (hx : x ∈ s.batches) {j : Fin p.M}
    {ns : Fin p.M → Nonce p} (hpa : x.party = .inl j) (hn : x.nonces = some ns) : SignFacts E ω s ⟨x.run, x.task, ns⟩ x j :=
  hb.signFacts hx hpa hn fun b o _ ho => by
    have e1 := OneKey.helperKey_eq_keyOf hp hb ho
    rw [OneKey.member_pk hp hb (hb.member_self hx hpa hn), ← e1]

/-- **The outputs of a passed signing batch**, with no luck. -/
theorem Basic.outputs (hp : p.Ok) (hK : Check.Natural) (hC : Circuit.Natural) (hD : Circuit.Degrees) (hS : Check.Sound)
    (hb : Basic E sl ω s) (hl : ¬ Lucky E sl ω s) : ∀ x ∈ s.batches, ∀ j ns, x.party = .inl j → j ∉ p.Ch →
      x.nonces = some ns → (x.signAt E ω x.view).Passed → OutputsTrue E ω s ⟨x.run, x.task, ns⟩ (E x.pk.1) :=
  fun _ hx _ _ hpa hj hn hpass =>
    Outputs.outputs_of_true hK hC hD hp (hb.signFacts' hp hx hpa hn) ((hb.signFacts' hp hx hpa hn).batchTrue hp hK hC hS hj hpass hl)

/-- **Every honest helper has kept the key of a passed batch's run**, with no luck needed. -/
theorem Basic.stored (hp : p.Ok) (hb : Basic E sl ω s) : ∀ x ∈ s.batches, ∀ j ns, x.party = .inl j → j ∉ p.Ch →
    x.nonces = some ns → (x.signAt E ω x.view).Passed →
      ∀ b, b ∉ p.Ch → ∃ o, helperKey E sl ω s b x.run = some o ∧ (o.rho, o.t) = x.pk := by
  intro x hx j ns hpa _ hn hpass b hb'
  have hf := hb.signFacts' hp hx hpa hn
  obtain ⟨outs, hout⟩ : ∃ outs, (x.signPlan E ω x.view).run x.view = .pass outs := by
    revert hpass; unfold Proc.signAt; cases (x.signPlan E ω x.view).run x.view <;> simp [Plan.Passed]
  rw [Proc.signPlan_eq hpa hn] at hout
  obtain ⟨W, hWW, -⟩ := Shape.batch_pass_echo _ _ _ _ _ _ _ hout
  obtain ⟨y, hy, -⟩ := hf.echo W (by rw [hWW]) b hb'
  rw [Option.mem_def] at hy
  obtain ⟨hyb, hyp, -, hyr, -⟩ := State.member_spec hy
  obtain ⟨j', hj', -, -, -, -, o, ho, hpk⟩ := hb.batches _ y hyb
  rw [hyp] at hj'
  obtain rfl := Sum.inl.inj hj'
  rw [hyr] at ho
  exact ⟨o, ho, hpk.symm.trans (hf.key b y hb' hy)⟩
end GyreHelped.Engine
