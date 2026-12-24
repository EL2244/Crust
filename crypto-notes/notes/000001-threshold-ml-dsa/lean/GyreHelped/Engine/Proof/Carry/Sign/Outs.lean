import GyreHelped.Engine.Proof.Carry.Sign.Truth
import GyreHelped.Engine.Proof.Circuit.Degrees
import GyreHelped.Engine.Proof.Deal.Maps
/-! # The outputs of a true batch

On a table on which the batch is true, the program on the polynomials through the honest points ends, along the view's rounds, with
outputs `O` of their degrees whose lanes are those of the run in the clear (`exists_polyOut`). Each honest helper passes with the
points of `O` (`final_out`, `outAt_eq`), so the simulator's lanes are the lanes of `O` (`simLane_eq`). -/
noncomputable section
namespace GyreHelped.Engine.SignLift
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

attribute [local irreducible] tapePoly clear

theorem results_follow {κ : ℕ} {S α : Type} {P : α → Prop} : ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq)))
    (V : List (Input κ)) (y), c.Results P → c.follow log V = some y → P y.1
  | .ret a, log, V, y, h, e => by cases e; exact h
  | .ask v c, log, [], y, _, e => by simp [follow_ask_nil] at e
  | .ask v c, log, i :: V, y, h, e => by
    cases i with
    | shown o =>
      rw [follow_ask_shown] at e
      split_ifs at e
      exact results_follow (c o) _ V y (h o) e
    | _ => simp [Circ.follow] at e

section Outs
variable (E : Rho → Mat) (π : State p L) (rid : Rid p) (ρ : Rho) (V : List (Input p.κ))
/-- The program on the polynomials through the honest points. -/
abbrev polyRun (ω : Table p L) : Circ p.κ Fq[X] (Fin rid.task.val → Circuit.Out p.κ Fq[X]) :=
  Circuit.groups (lanePoly p.κ) rid.task.val (E ρ) (tapePoly E π rid ρ V ω)
/-- `O` is the result of the program on polynomials along the view's rounds. -/
def PolyOut (ω : Table p L) (O : Fin rid.task.val → Circuit.Out p.κ Fq[X]) : Prop :=
  ∃ Lg W, (polyRun E π rid ρ V ω).follow [] (V.drop 2) = some (O, Lg, W)

variable {E π rid ρ V} {c1 : Deal.Count}
theorem exists_polyOut (hp : p.Ok) {ω : Table p L} (h : TrueAt E π rid ρ V ω) : ∃ O, PolyOut E π rid ρ V ω O ∧
    (∀ g, (O g).map (toLanes p.κ) = (clearRun E π rid ρ V ω).run.2 g) ∧
    ∀ g, (∀ i, ((O g).xi i).natDegree ≤ p.D₀) ∧ (∀ k, ((O g).x k).natDegree ≤ p.D₀) ∧ (∀ k, ((O g).e k).natDegree ≤ p.D₀) ∧
      ∀ i, ((O g).m i).value.natDegree ≤ p.D₀ + p.κ - 1 := by
  have hf := Deal.ok_facts hp.1
  obtain ⟨W, hV⟩ := h.view
  have hc : (polyRun E π rid ρ V ω).map (toLanes p.κ) (fun o b => (o b).map (toLanes p.κ)) = clearRun E π rid ρ V ω := by
    rw [Circuit.natural, toLanes_comp_lanePoly (by rw [Deal.q_val]; omega)]
    exact congrArg _ (funext fun u => (clear_apply E π rid ρ V ω u).symm)
  have hd : V.drop 2 = (clearRun E π rid ρ V ω).opened.map .shown ++ .dealt :: .echoed :: W := by
    conv_lhs => rw [hV]
    rfl
  obtain ⟨Lg, hL⟩ := follow_opened (clearRun E π rid ρ V ω) [] (.dealt :: .echoed :: W)
  have e := follow_map (toLanes p.κ) (fun (o : Fin rid.task.val → Circuit.Out p.κ Fq[X]) b => (o b).map (toLanes p.κ))
    (polyRun E π rid ρ V ω) [] (V.drop 2)
  rw [hc, List.map_nil, hd, hL, ← hd] at e
  obtain ⟨y, hy, e'⟩ := Option.map_eq_some_iff.1 e.symm
  refine ⟨y.1, ⟨y.2.1, y.2.2, hy⟩, fun g => congrFun (congrArg Prod.fst e') g, ?_⟩
  exact results_follow _ _ _ y (Circuit.degrees p.κ rid.task.val p.D₀ (E ρ) _ (by omega) fun i _ => h.deg i) hy

/-- Read at a point, the result along the view's rounds is that of the program on the values of the tape at that point. -/
theorem PolyOut.at {ω : Table p L} {O} (h : PolyOut E π rid ρ V ω O) (x : Fq) (τ : ℕ → Fq)
    (hτ : ∀ u < (prog E rid ρ).n, τ u = (tapePoly E π rid ρ V ω u).eval x) {y}
    (hy : (Circuit.groups (At p.κ x) rid.task.val (E ρ) τ).follow [] (V.drop 2) = some y) (g) : y.1 g = (O g).map (evalAt x) := by
  obtain ⟨Lg, W, hO⟩ := h
  have hc : Circuit.groups (At p.κ x) rid.task.val (E ρ) τ = (polyRun E π rid ρ V ω).map (evalAt x) fun o b => (o b).map (evalAt x) :=
    Hide.circ_at (prog E rid ρ) (signProg_natural _ _ _) _ τ x hτ
  have e := follow_map (evalAt x) (fun (o : Fin rid.task.val → Circuit.Out p.κ Fq[X]) b => (o b).map (evalAt x))
    (polyRun E π rid ρ V ω) [] (V.drop 2)
  rw [← hc, List.map_nil, hy, hO] at e
  exact congrFun (congrArg Prod.fst (Option.some.inj e)) g

/-- Outputs on tapes that agree at a point agree at that point. -/
theorem PolyOut.agree {ω ω' : Table p L} {O O'} (h : PolyOut E π rid ρ V ω O) (h' : PolyOut E π rid ρ V ω' O') (x : Fq)
    (hx : ∀ u, (tapePoly E π rid ρ V ω u).eval x = (tapePoly E π rid ρ V ω' u).eval x) (g) :
    (O g).map (evalAt x) = (O' g).map (evalAt x) := by
  obtain ⟨Lg, W, hO⟩ := id h
  have e := follow_map (evalAt x) (fun (o : Fin rid.task.val → Circuit.Out p.κ Fq[X]) b => (o b).map (evalAt x))
    (polyRun E π rid ρ V ω) [] (V.drop 2)
  have hc : Circuit.groups (At p.κ x) rid.task.val (E ρ) (fun u => (tapePoly E π rid ρ V ω u).eval x) =
      (polyRun E π rid ρ V ω).map (evalAt x) fun o b => (o b).map (evalAt x) :=
    Hide.circ_at (prog E rid ρ) (signProg_natural _ _ _) (tapePoly E π rid ρ V ω) (fun u => (tapePoly E π rid ρ V ω u).eval x) x
      fun _ _ => Eq.refl _
  rw [← hc, List.map_nil, hO] at e
  exact h'.at x _ (fun u _ => hx u) e g

/-- **A helper of the batch that stands at its last echo or has passed keeps the points of `O`.** -/
theorem final_out (hp : p.Ok) (h : Cell E π rid ρ V c1) {ω : Table p L} {O} (hO : PolyOut E π rid ρ V ω O) {s : State p L}
    (e : Extends s π) {b : Fin p.M} {y : Proc p p.κ} (hy : s.member rid b = some y) (hc : Counted y) {W : List (Input p.κ)}
    (hW : W <+: y.view) {outs} (hf : OneKey.Final outs (y.signAt E ω W)) {g : ℕ} (hg : g < y.task.val) (hg' : g < rid.task.val) :
    outs ⟨g, hg⟩ = (O ⟨g, hg'⟩).map (evalAt (helperPt b)) := by
  obtain ⟨y', hy', gr, -⟩ := e.member hy
  have hρ : y.pk.1 = ρ := by rw [← h.pk b y' hy', gr.same.2.2.2]
  have hb : b ∉ p.Ch := fun hb => by rw [h.none b hb] at hy'; cases hy'
  have hV := (hW.trans gr.view).trans (h.view b y' hy').1
  have held := fun hk => held_heldIn (π := π) ω e hy hc hW (k := 0) hk
  obtain ⟨-, h1, h2, -, h4⟩ := member_iff.1 hy
  obtain ⟨r, t, ns⟩ := rid
  dsimp only at h2 h4
  subst h4 hρ
  obtain ⟨U, hU, hr⟩ : ∃ U, (U = [] ∨ U = [.echoed]) ∧ (y.signPlan E ω W).run (W ++ U) = .pass outs := by
    rcases hf with hf | hf
    · exact ⟨[.echoed], .inr rfl, by rw [Shape.run_append]; unfold Proc.signAt at hf; rw [hf]; rfl⟩
    · exact ⟨[], .inl rfl, by rw [List.append_nil]; exact hf⟩
  rw [signPlan_at E ω h1 h2] at hr
  obtain ⟨-, os, Lg, W', hWe, hos⟩ := batch_follow _ _ _ _ _ _ _ hr
  have hA : .dealt :: .taken :: os.map .shown <+: W := by
    have : (.dealt :: .taken :: os.map .shown) ++ [.dealt] <+: W ++ U := by rw [hWe]; exact ⟨.echoed :: W', by simp⟩
    rcases hU with rfl | rfl
    · exact (List.prefix_append _ _).trans (by simpa using this)
    · rcases prefix_snoc this with h | ⟨-, h⟩
      · exact (List.prefix_append _ _).trans h
      · cases h
  have ht : 0 < takesIn W := lt_of_lt_of_le (by simp [takesIn]) (takesIn_mono hA)
  obtain ⟨R, hR⟩ := hA.trans hV
  refine hO.at (helperPt b) _ (fun u hu => ?_) (y := (outs, Lg, R)) (by rw [← hR]; exact hos R) _
  rw [tapePoly_lt ω hu, honestPoly_eval hp _ hb, read_tape hp h ω b hu, ← held ht]

/-- **What each honest helper keeps of each group** is the point of `O`. -/
theorem outAt_eq (hp : p.Ok) (h : Cell E π rid ρ V c1) {ω : Table p L} {O} (hO : PolyOut E π rid ρ V ω O) {b : Fin p.M}
    (hb : b ∉ p.Ch) {g : ℕ} (hg : g < rid.task.val) : outAt E ω π rid b g = some ((O ⟨g, hg⟩).map (evalAt (helperPt b))) := by
  obtain ⟨y, hy⟩ := h.mem b hb
  have ht := (member_iff.1 hy).2.2.2.2
  have hg' : g < y.task.val := ht ▸ hg
  obtain ⟨outs, ho⟩ : ∃ outs, lastOut (y.signAt E ω) y.view = some outs := by
    refine Option.ne_none_iff_exists'.1 fun hn => ?_
    have := List.findSome?_eq_none_iff.1 hn V.dropLast ((List.mem_inits _ _).2 (h.view b y hy).2)
    obtain ⟨o, hl⟩ := h.last
    have hρ := h.pk b y hy
    obtain ⟨-, h1, h2, -, h4⟩ := member_iff.1 hy
    obtain ⟨r, t, ns⟩ := rid
    dsimp only at h2 h4
    subst h4 hρ
    rw [at_skeleton (signProg_natural _ _ _) b (y.held ω (.inl (y.task, ns)) V.dropLast 0).1
      (y.held ω (.inl (y.task, ns)) V.dropLast 1).1] at hl
    obtain ⟨k, hk, hk'⟩ := Plan.map_eq_echo hl
    obtain ⟨a, rfl, -⟩ := Plan.map_eq_pass hk'.symm
    have hs : y.signAt E ω V.dropLast = .echo (.pass a) := by
      unfold Proc.signAt
      rw [signPlan_at E ω h1 h2]
      exact hk
    simp only [hs] at this
    cases this
  obtain ⟨W, hW, hf⟩ := OneKey.lastOut_spec ho
  unfold outAt
  rw [hy, Option.bind_some, ho, Option.bind_some, dif_pos hg', final_out hp h hO (Extends.refl π) hy (h.counted b y hy) hW hf hg' hg]

theorem card_J (hp : p.Ok) {m : ℕ} (hm : m ≤ p.M - p.h) : #(p.J m) = m := OneKey.card_firstOut _ (by rw [card_C' hp]; exact hm)

theorem through_eval (hp : p.Ok) {m k : ℕ} (hm : m ≤ p.M - p.h) (P : Vec k Fq[X]) (hP : ∀ i, (P i).natDegree < m)
    (v : Fin p.M → Vec k Fq) (hv : ∀ b, b ∉ p.Ch → v b = fun i => (P i).eval (helperPt b)) (x : Fq) :
    through (p.J m) x v = fun i => (P i).eval x := by
  funext i
  have hf := Deal.ok_facts hp.1
  rw [← sum_helperWeight_of_fit (by rw [Deal.q_val]; omega) (J := p.J m)
    (Deal.degree_lt_of_natDegree_le le_rfl (by rw [card_J hp hm]; exact hP i)) (v := fun b => v b i)
    (fun b hb => by rw [hv b (mem_J_honest hb)]) x]
  simp [through, Finset.sum_apply]

/-- **The simulator's lanes are the lanes of `O`.** -/
theorem simLane_eq (hp : p.Ok) (h : Cell E π rid ρ V c1) {ω : Table p L} {O} (hO : PolyOut E π rid ρ V ω O) {g : ℕ}
    (hg : g < rid.task.val) (hd : (∀ i, ((O ⟨g, hg⟩).xi i).natDegree ≤ p.D₀) ∧ (∀ k, ((O ⟨g, hg⟩).x k).natDegree ≤ p.D₀) ∧
      (∀ k, ((O ⟨g, hg⟩).e k).natDegree ≤ p.D₀) ∧ ∀ i, ((O ⟨g, hg⟩).m i).value.natDegree ≤ p.D₀ + p.κ - 1) (l : Fin p.κ) :
    simLane E ω π rid g l = ((O ⟨g, hg⟩).map (toLanes p.κ)).lane l := by
  have hf := Deal.ok_facts hp.1
  have hD := hp.1.2.2.1
  have ho := fun b hb => outAt_eq hp h hO (b := b) hb hg
  unfold simLane Circuit.Out.lane
  dsimp only
  rw [through_eval hp (by omega) (O ⟨g, hg⟩).xi (fun i => Nat.lt_succ_of_le (hd.1 i)) _ fun b hb => by rw [ho b hb]; rfl,
    through_eval hp (by omega) (O ⟨g, hg⟩).x (fun i => Nat.lt_succ_of_le (hd.2.1 i)) _ fun b hb => by rw [ho b hb]; rfl,
    through_eval hp (by omega) (O ⟨g, hg⟩).e (fun i => Nat.lt_succ_of_le (hd.2.2.1 i)) _ fun b hb => by rw [ho b hb]; rfl,
    through_eval hp (by omega) (fun i => ((O ⟨g, hg⟩).m i).value) (fun i => by have := hd.2.2.2 i; omega) _ fun b hb => by
      rw [ho b hb]; exact funext fun i => Show.value_evalAt _ _]
  simp only [Circuit.Out.map, Show.value_toLanes]
  rfl
end Outs
end GyreHelped.Engine.SignLift
