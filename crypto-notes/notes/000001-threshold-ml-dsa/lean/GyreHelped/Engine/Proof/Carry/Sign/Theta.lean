import GyreHelped.Engine.Proof.Carry.Sign.Link
import GyreHelped.Engine.Proof.Hide.Holds
/-! # A signing batch's part of the bijection of a cell

A batch with no lane handed off is left as it is. A batch with a lane handed off was passed by an honest sender; its lanes handed off
take the draws of their hand-offs, and the table moves by the map of Hides for the clear change that Prepares makes (`signTheta`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

namespace SignLift

variable {p : Setup} {L : Layer.LockField} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L}

attribute [local irreducible] tapePoly clear

section Moved
variable {π : State p L} {rid : Rid p} {ρ : Rho} {V : List (Input p.κ)} {c1 : Deal.Count}

theorem tapePoly_agree {ω ω' : Table p L} (h : BatchAgree rid ω ω') : tapePoly E π rid ρ V ω = tapePoly E π rid ρ V ω' := by
  funext u
  rcases lt_or_ge u (prog E rid ρ).n with hu | hu
  · rw [tapePoly_lt ω hu, tapePoly_lt ω' hu, read_agree h]
  · rw [tapePoly_ge ω hu, tapePoly_ge ω' hu]

/-- **A passed batch is linked to the moved table.** -/
theorem linked_moved (hp : p.Ok) (h : Cell E π rid ρ V c1) {j₀ : Fin p.M} {x₀ : Proc p p.κ} (hx₀ : π.member rid j₀ = some x₀)
    (hj₀ : j₀ ∉ p.Ch) (hV : x₀.view = V) {gp n : ℕ} {r : Run p} {x : Draws p L n} {ω₁ ω' : Table p L} {e : ℕ → Fin p.κ → Fq}
    (he : ∀ u, (prog E rid ρ).n ≤ u → e u = 0) (hm : Moved E π rid ρ V e x.1 ω') (ha : BatchAgree rid ω₁ ω')
    (hr : Reached H E sl ω₁ π) (hl : ¬ Lucky E sl ω₁ π)
    (ho : (Circuit.groups LinearMap.id rid.task.val (E ρ) (clear E π rid ρ V x.1 + e)).opened = (clearRun E π rid ρ V x.1).opened)
    (hd : ∀ g, ((Circuit.groups LinearMap.id rid.task.val (E ρ) (clear E π rid ρ V x.1 + e)).run.2 g).d =
        ((clearRun E π rid ρ V x.1).run.2 g).d ∧
      ((Circuit.groups LinearMap.id rid.task.val (E ρ) (clear E π rid ρ V x.1 + e)).run.2 g).void =
        ((clearRun E π rid ρ V x.1).run.2 g).void)
    (hlane : ∀ k a (hk : k < n) (hg : a.2.1 < rid.task.val), (π.lanes r)[k]? = some a → a.1.rid = rid →
      ((clearRun E π rid ρ V x.1).run.2 ⟨a.2.1, hg⟩).void a.2.2 = false →
      ((Circuit.groups LinearMap.id rid.task.val (E ρ) (clear E π rid ρ V x.1 + e)).run.2 ⟨a.2.1, hg⟩).lane a.2.2 =
        (x.2.2.2.2 ⟨k, hk⟩).lane (E ρ) fun i => ((clearRun E π rid ρ V x.1).run.2 ⟨a.2.1, hg⟩).d i a.2.2) :
    SignLinked H E sl gp n π r rid ω₁ x := by
  have tp : ∀ u, tapePoly E π rid ρ V ω₁ u = tapePoly E π rid ρ V x.1 u + Deal.lift p.C' (e u) := fun u => by
    rw [tapePoly_agree ha]; exact hm.tapePoly hp he u
  have cl : clear E π rid ρ V x.1 + e = clear E π rid ρ V ω₁ := by
    rw [← hm.clear hp he]
    funext u
    rw [clear_apply, clear_apply, tapePoly_agree ha]
  have ho' := ho
  rw [cl] at ho' hd hlane
  have t₁ := trueAt_of hp h hr hl hx₀ hj₀ hV
  have t₂ : TrueAt E π rid ρ V x.1 := t₁.back hp tp ho'
  obtain ⟨O₁, p₁, c₁, d₁⟩ := exists_polyOut hp t₁
  obtain ⟨O₂, p₂, c₂, d₂⟩ := exists_polyOut hp t₂
  have dv : ∀ g, (O₁ g).d = (O₂ g).d ∧ (O₁ g).void = (O₂ g).void := fun g => by
    have := hd g
    rw [← c₁, ← c₂] at this
    exact this
  refine ⟨fun s mv n' y hs hls hmv hy h1 h2 h3 => twin_of_eq (procs_moved hp h hm ha t₂ ho hs hls hmv hy h1 h2 h3) _,
    fun s y hs hls hy h1 h2 h3 => ?_, fun g => ?_⟩
  · obtain ⟨n', hy⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨j, -, hj, hmem⟩ := member_of (GyreHelped.Engine.Reached.basic hs) hy h1 h2 h3
    have hc := ((GyreHelped.Engine.Reached.core hs).batch n' y hy).counted
    have ex := Later.extends H E sl ω₁ hls
    refine ⟨?_, fun o₁ o₂ e₁ e₂ g => ?_⟩
    · have := signAt_same E ω₁ x.1 hj h3 y.view
      revert this
      cases y.signAt E ω₁ y.view <;> cases y.signAt E x.1 y.view <;> simp [Hide.Same]
    · have hg : g.val < rid.task.val := h2 ▸ g.2
      rw [show o₁ g = _ from final_out hp h p₁ ex hmem hc List.prefix_rfl (.inr e₁) g.2 hg,
        show o₂ g = _ from final_out hp h p₂ ex hmem hc List.prefix_rfl (.inr e₂) g.2 hg]
      funext l
      simp only [pubOf, Circuit.Out.map, (dv _).1, (dv _).2]
  have said := fun k a (ha : (π.lanes r)[k]? = some a) =>
    (lane_said hp (GyreHelped.Engine.Reached.basic hr) (List.mem_of_getElem? ha)).2.2
  by_cases hg : g < rid.task.val
  swap
  · refine ⟨0, by simp, by simp, by simp, by simp, by simp, fun b _ o₁ o₂ e₁ _ => ?_, fun k a hk ha hra hga => ?_⟩
    · obtain ⟨y, hy, e₁⟩ := Option.bind_eq_some_iff.1 e₁
      obtain ⟨_, -, e₁⟩ := Option.bind_eq_some_iff.1 e₁
      rw [dif_neg (by rw [(member_iff.1 hy).2.2.2.2]; exact hg)] at e₁
      cases e₁
    · obtain ⟨b, y, outs, -, hy, -, hgy, -⟩ := said k a ha
      rw [(member_iff.1 hy).2.2.2.2, hra, hga] at hgy
      exact absurd hgy hg
  have sub : ∀ {P Q : Fq[X]} {d : ℕ}, P.natDegree ≤ d → Q.natDegree ≤ d → (P - Q).natDegree ≤ d := fun h1 h2 =>
    (natDegree_sub_le _ _).trans (max_le h1 h2)
  refine ⟨(fun i => (O₁ ⟨g, hg⟩).xi i - (O₂ ⟨g, hg⟩).xi i, fun i => (O₁ ⟨g, hg⟩).x i - (O₂ ⟨g, hg⟩).x i,
      fun i => (O₁ ⟨g, hg⟩).e i - (O₂ ⟨g, hg⟩).e i, fun i => ((O₁ ⟨g, hg⟩).m i).value - ((O₂ ⟨g, hg⟩).m i).value),
    fun i => sub ((d₁ _).1 i) ((d₂ _).1 i), fun i => sub ((d₁ _).2.1 i) ((d₂ _).2.1 i), fun i => sub ((d₁ _).2.2.1 i) ((d₂ _).2.2.1 i),
    fun i => sub ((d₁ _).2.2.2 i) ((d₂ _).2.2.2 i), fun b hb => ?_, fun b hb o₁ o₂ e₁ e₂ => ?_,
    fun k a hk ha hra hga b y _ hy => ?_⟩
  · have := p₁.agree p₂ (helperPt b) (fun u => by
      rw [tp, eval_add, (Hide.lift_low hp.1 (card_C' hp) (e u)).2 b (Ch_subset_C' p hb), add_zero]) ⟨g, hg⟩
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> rw [eval_sub, sub_eq_zero]
    · exact congrArg (·.xi i) this
    · exact congrArg (·.x i) this
    · exact congrArg (·.e i) this
    · rw [← Show.value_evalAt, ← Show.value_evalAt]
      exact congrArg (fun o => (o.m i).value) this
  · obtain rfl := Option.some.inj (e₁.symm.trans (outAt_eq hp h p₁ hb hg))
    obtain rfl := Option.some.inj (e₂.symm.trans (outAt_eq hp h p₂ hb hg))
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> simp only [Circuit.Out.map, Pi.add_apply, comp_apply, Show.value_evalAt, eval_sub] <;>
      simp only [evalAt, leval_apply, add_sub_cancel]
  · subst hga
    obtain ⟨b', y', outs, hb', hy', ho', hgy, hpub, hvoid⟩ := said k a ha
    rw [hra] at hy'
    have e1 := final_out hp h p₁ (Extends.refl π) hy' (h.counted _ _ hy') List.prefix_rfl (.inr ho') hgy hg
    rw [e1] at hpub hvoid
    have hv : ((clearRun E π rid ρ V x.1).run.2 ⟨a.2.1, hg⟩).void a.2.2 = false := by
      rw [← c₂]; exact (congrFun (dv _).2 _).symm.trans hvoid
    have e2 := hlane k a hk hg ha hra hv
    rw [← c₁, ← c₂] at e2
    have e3 : (a.pub.map (·.2)).getD 0 = Bare.lowD fun i => ((O₂ ⟨a.2.1, hg⟩).map (toLanes p.κ)).d i a.2.2 := by
      rw [hpub]
      simp only [pubOf, Circuit.Out.map, (dv _).1, Option.map_some, Option.getD_some]
    intro D dl sv
    have e4 : dl = ((O₁ ⟨a.2.1, hg⟩).map (toLanes p.κ)).lane a.2.2 := by
      simp only [dl, D]
      rw [e3, lane_low, h.pk b y hy, e2]
    have e5 : sv = ((O₂ ⟨a.2.1, hg⟩).map (toLanes p.κ)).lane a.2.2 := simLane_eq hp h p₂ hg (d₂ _) _
    rw [e4, e5]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;>
      simp only [Circuit.Out.lane, Circuit.Out.map, Pi.sub_apply, comp_apply, Show.value_toLanes, eval_sub] <;> rfl
end Moved
end SignLift

open SignLift in
/-- **A signing batch's part of the bijection of a cell.** -/
theorem signTheta : SignTheta := by
  intro p L sl H E gp n π r rid hp _ _ ⟨ω₀, hr₀, _⟩
  by_cases hno : ∀ k a, k < n → (π.lanes r)[k]? = some a → a.1.rid ≠ rid
  · exact ⟨Equiv.refl _, fun x => ⟨⟨fun _ _ => rfl, rfl⟩, rfl, rfl, rfl, fun _ _ => rfl, fun ω₁ ha _ _ => linked_same ha hno⟩⟩
  simp only [not_forall, not_not] at hno
  obtain ⟨k₀, a₀, -, ha₀, hra₀⟩ := hno
  obtain ⟨-, -, j₀, x₀, outs, hj₀, hx₀, ho, -⟩ := lane_said hp hr₀.basic (List.mem_of_getElem? ha₀)
  rw [hra₀] at hx₀
  obtain ⟨c1, h⟩ := cell_of_pass hp hr₀ hx₀ (by rw [ho]; trivial)
  let At (l : Fin rid.task.val × Fin p.κ) (k : Fin n) : Prop :=
    ∃ a, (π.lanes r)[k.val]? = some a ∧ a.1.rid = rid ∧ a.2 = (l.1.val, l.2)
  let idx (l : Fin rid.task.val × Fin p.κ) : Option (Fin n) := if hk : ∃ k, At l k then some hk.choose else none
  have spec : ∀ l k, idx l = some k → At l k := fun l k hk => by
    simp only [idx] at hk
    split_ifs at hk with h'
    exact Option.some.inj hk ▸ h'.choose_spec
  obtain ⟨Λ, hΛ⟩ := exists_lambda Hide.hides_holds hp h idx fun l l' k hk hk' => by
    obtain ⟨a, h1, -, h2⟩ := spec l k hk
    obtain ⟨a', h1', -, h2'⟩ := spec l' k hk'
    obtain rfl := Option.some.inj (h1.symm.trans h1')
    have := h2.symm.trans h2'
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Fin.ext this.1) this.2
  refine ⟨Λ, fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4, e, he, hm, ho', hd⟩ := hΛ x
  refine ⟨hm.off, h1, h2, h3, fun k hk => h4 k fun l hl => hk ?_, fun ω₁ ha hr ⟨_, hw⟩ =>
    linked_moved hp h hx₀ hj₀ rfl he hm ha hr hw.2.2.2.2 ho' (fun g => ⟨(hd g).1, (hd g).2.1⟩) fun k a hk hg hka hra hv =>
      (hd _).2.2 _ ⟨k, hk⟩ ?_ hv⟩
  · obtain ⟨a, h1, h2, -⟩ := spec l k hl
    exact mem_filter.2 ⟨mem_range.2 k.2, a, h1, h2⟩
  · have hx : ∃ k', At (⟨a.2.1, hg⟩, a.2.2) k' := ⟨⟨k, hk⟩, a, hka, hra, rfl⟩
    obtain ⟨a', h1, h2, h3⟩ := hx.choose_spec
    simp only [idx, dif_pos hx]
    exact congrArg some (Fin.ext (lane_unique hp hr h1 hka (h2.trans hra.symm) h3))
end GyreHelped.Engine
