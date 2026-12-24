import GyreHelped.Engine.Proof.Correct
/-! # Batch 1 of key generation is true, but for luck

The proof follows that of a signing batch. A helper's view of key generation begins with the dealing and the take of the forms,
and batch 1 runs on the rest of the view. Batch 1 on the polynomials through the honest helpers' tapes passes where an honest
helper's batch 1 passes; while it has not stopped, each honest helper's plan of key generation stands at the same node, read at the
helper's point. The lists of the view are then those of the plan on polynomials, the degree test bounds the degree of the tapes,
and `Check.Sound` gives the shows and the result in the clear. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- A plan followed by a rest runs as the plan, followed by the rest, while the plan has not stopped. -/
theorem Plan.run_bind_of_ne_stop {κ : ℕ} {S α β : Type} (k : α → Plan κ S β) (U : List (Input κ)) :
    ∀ c : Plan κ S α, c.run U ≠ .stop → (c.bind k).run U = (c.run U).bind k := by
  induction U with
  | nil => intro c _; rfl
  | cons e U ih =>
    intro c h
    rw [Shape.run_cons] at h
    rw [Shape.run_cons, Shape.run_cons, ← ih _ h]
    have hc : c.after e ≠ .stop := fun hs => h (by rw [hs]; exact Shape.run_stop U)
    congr 1
    cases c <;> cases e <;> simp only [Plan.after, Plan.bind, ne_eq, not_true_eq_false] at hc ⊢ <;> split_ifs <;> rfl

/-- A view with no sealed list has none at any place. -/
theorem sealedAt_eq_none {V : List (Input 1)} (h : ∀ ps, Input.sealed ps ∉ V) (i : ℕ) : sealedAt V i = none := by
  unfold sealedAt
  rw [List.getElem?_eq_none_iff, List.filterMap_eq_nil_iff.2, List.length_nil]
  · exact Nat.zero_le _
  intro W hW
  split
  · rename_i ps hl
    exact absurd (((List.mem_inits _ _).1 hW).subset (List.mem_of_getLast? hl)) (h ps)
  · rfl

theorem State.keyProc_party {s : State p L} {a : Role p} {r : Run p} {y : Proc p 1} (h : s.keyProc a r = some y) :
    y.party = a := by
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  exact this.1

/-- A view on which a helper's key generation has not stopped begins with the dealing and the take of the forms. -/
theorem Proc.keyAt_head {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {y : Proc p 1} {b : Fin p.M}
    (hb : y.party = .inl b) {Hd U : List (Input 1)} (hH : Hd.length = 2) (h : y.keyAt expandA sl ω (Hd ++ U) ≠ .stop) :
    Hd = [.dealt, .taken] := by
  obtain ⟨e₁, e₂, rfl⟩ := List.length_eq_two.1 hH
  unfold Proc.keyAt Proc.keyPlan at h
  simp only [hb, Key.plan, List.cons_append, List.nil_append, Shape.run_cons] at h
  cases e₁ <;> try exact absurd (Shape.run_stop _) h
  cases e₂ <;> first | rfl | exact absurd (Shape.run_stop _) h

/-- After the forms, a helper's key generation is its batch 1 followed by the rest. -/
theorem Proc.keyAt_batch1 (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) {y : Proc p 1} {b : Fin p.M}
    (hb : y.party = .inl b) (U : List (Input 1)) :
    ∃ rest : Option (Key.Out1 Fq) → Plan 1 Fq (KeyOut p L sl), y.keyAt expandA sl ω (.dealt :: .taken :: U) =
      ((keyBatch1 ω y b (.dealt :: .taken :: U)).bind rest).run U := by
  unfold Proc.keyAt Proc.keyPlan
  simp only [hb]
  exact ⟨_, rfl⟩

section Key
variable (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L) (r : Run p)

/-- What the truth of batch 1 needs of the state: for helper `j`'s process `x` in run `r`'s key generation, every echo of `x`'s view was
made by every honest helper on a prefix of its view at which its plan stood at an echo; and each list that an honest helper
accepted was accepted by `Opens` on its plan's values at that view. -/
structure KeyFacts (x : Proc p 1) (j : Fin p.M) : Prop where
  mem : s.keyProc (.inl j) r = some x
  echo : ∀ V, V ++ [.echoed] <+: x.view → ∀ b, b ∉ p.Ch →
    ∃ y ∈ s.keyProc (.inl b) r, V <+: y.view ∧ ∃ k, y.keyAt expandA sl ω V = .echo k
  lists : ∀ b y V ps, b ∉ p.Ch → s.keyProc (.inl b) r = some y → V ++ [.listed ps] <+: y.view → ∃ v k Ls,
    y.keyAt expandA sl ω V = .list v k ∧ Opens b v Ls ∧ ps = polysOf p.M v.length Ls

variable {expandA sl ω s r}

/-- The facts with no algebra give `KeyFacts` for each process of a helper in a run's key generation. -/
theorem Basic.keyFacts (h : Basic expandA sl ω s) {x : Proc p 1} {j : Fin p.M} (hx : s.keyProc (.inl j) r = some x) :
    KeyFacts expandA sl ω s r x j :=
  ⟨hx, fun V hV b hb => (h.said b _ (h.keyEchoed r j x V hx hV b hb)).2, fun b y V ps _ hy hV => h.keyListed r b y V ps hy hV⟩

/-- The polynomial tapes of batch 1: through the honest helpers' points. -/
def keyPolyTapes (ω : Table p L) (s : State p L) (r : Run p) : (ℕ → Fq[X]) × (ℕ → Fq[X]) :=
  (fun i => honestPoly fun a => (keyTapes ω s r a).1 i, fun i => honestPoly fun a => (keyTapes ω s r a).2 i)

/-- Batch 1 on the polynomial tapes. -/
abbrev keyPoly (ω : Table p L) (s : State p L) (r : Run p) : Plan 1 Fq[X] (Option (Key.Out1 Fq[X])) :=
  batch (Key.geo p.M p.h) (lanePoly 1) Key.tapeLen Key.showLen (keyPolyTapes ω s r).1 (keyPolyTapes ω s r).2
    (Key.circuit (lanePoly 1) (keyPolyTapes ω s r).1)

/-- Each honest helper's batch 1, at a prefix of its view with the takes of both tapes, is batch 1 on the polynomial tapes read at
its point. -/
theorem keyBatch1_poly (hK : Check.Natural) (hN : Key.Natural) (hp : p.Ok) {b : Fin p.M} {y : Proc p 1} (hb : b ∉ p.Ch)
    (hy : s.keyProc (.inl b) r = some y) {V : List (Input 1)} (hV : V <+: y.view) (h3 : 3 ≤ takesIn V) :
    keyBatch1 ω y b V = (keyPoly ω s r).map (evalAt (helperPt b)) (Option.map (Key.Out1.map (evalAt (helperPt b)))) := by
  refine keyBatch1_eq_map hK hN ω y b V (fun i => ?_) fun i => ?_
  · simp only [keyPolyTapes]
    rw [honestPoly_eval hp _ hb, keyTapes, hy, Option.map_some, Option.getD_some, Proc.held_prefix ω y _ hV (by omega)]
  · simp only [keyPolyTapes]
    rw [honestPoly_eval hp _ hb, keyTapes, hy, Option.map_some, Option.getD_some, Proc.held_prefix ω y _ hV (by omega)]

theorem takesIn_head (U : List (Input 1)) : takesIn (.dealt :: .taken :: U) = takesIn U + 1 := by
  simp [takesIn]

/-- While batch 1 on the polynomial tapes has not stopped, each honest helper's key generation stands at its node, read at the
helper's point and followed by the rest. -/
theorem keyAt_poly (hK : Check.Natural) (hN : Key.Natural) (hp : p.Ok) {b : Fin p.M} {y : Proc p 1} (hb : b ∉ p.Ch)
    (hy : s.keyProc (.inl b) r = some y) {U : List (Input 1)} (hU : .dealt :: .taken :: U <+: y.view) (h2 : 2 ≤ takesIn U)
    (hs : (keyPoly ω s r).run U ≠ .stop) :
    ∃ rest : Option (Key.Out1 Fq) → Plan 1 Fq (KeyOut p L sl), y.keyAt expandA sl ω (.dealt :: .taken :: U) =
      (((keyPoly ω s r).run U).map (evalAt (helperPt b)) (Option.map (Key.Out1.map (evalAt (helperPt b))))).bind rest := by
  obtain ⟨rest, e⟩ := Proc.keyAt_batch1 expandA sl ω (State.keyProc_party hy) U
  refine ⟨rest, ?_⟩
  rw [e, keyBatch1_poly hK hN hp hb hy hU (by rw [takesIn_head]; omega), Plan.run_bind_of_ne_stop, Plan.run_map]
  rw [Plan.run_map]
  exact fun h => hs (Plan.map_eq_stop h)

/-- Lists of a helper's view before one of its echoes are true at each honest helper: accepted by `Opens`, and each column takes at the
helper's point the value that its plan sends. -/
theorem KeyFacts.lists_true {x : Proc p 1} {j : Fin p.M} (hf : KeyFacts expandA sl ω s r x j) (hp : p.Ok)
    {W' : List (Input 1)} (hW : W' ++ [.echoed] <+: x.view) {V : List (Input 1)} {ps : List Fq[X]}
    (hV : V ++ [.listed ps] <+: W') {b : Fin p.M} (hb : b ∉ p.Ch) :
    ∃ y ∈ s.keyProc (.inl b) r, V ++ [.listed ps] <+: y.view ∧ ∃ v k Ls, y.keyAt expandA sl ω V = .list v k ∧ Opens b v Ls ∧
      ps = polysOf p.M v.length Ls ∧ ∀ i < v.length, (ps.getD i 0).eval (helperPt b) = (v.getD i (0, 0)).1 := by
  obtain ⟨y, hy, hWy, -⟩ := hf.echo W' hW b hb
  obtain ⟨v, k, Ls, h1, h2, h3⟩ := hf.lists b y V ps hb hy (hV.trans hWy)
  refine ⟨y, hy, hV.trans hWy, v, k, Ls, h1, h2, h3, fun i hi => ?_⟩
  rw [h3, polysOf_eval hp.helperPt_injective Ls hi b, h2.2.1]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases v[i]? with _ | ⟨a, d⟩ <;> simp

/-- The lists of a helper's view are true at every prefix before one of its echoes (`ListsTrue`). -/
theorem KeyFacts.listsTrue (hp : p.Ok) {x : Proc p 1} {j : Fin p.M} (hf : KeyFacts expandA sl ω s r x j)
    {W' : List (Input 1)} (hW : W' ++ [.echoed] <+: x.view) {V₂ : List (Input 1)} (hV₂ : V₂ <+: W') :
    ListsTrue (fun b => (s.keyProc (.inl b) r).map fun y => y.keyAt expandA sl ω) V₂ := by
  intro V₀ ps hV₀ b hb f hf'
  obtain ⟨y, hy, -, v, k, Ls, hl', -, -, hev⟩ := hf.lists_true hp hW (hV₀.trans hV₂) hb
  dsimp only at hf'
  rw [Option.mem_def] at hy
  rw [hy, Option.mem_def, Option.map_some, Option.some.injEq] at hf'
  subst hf'
  exact ⟨v, k, hl', hev⟩

/-- A list of batch 1 before an echo, as accepted: it has as many polynomials as the plan on polynomials has values there, they are
these values, and they have degree at most `h`. -/
theorem KeyFacts.list_eq (hK : Check.Natural) (hN : Key.Natural) (hp : p.Ok) {x : Proc p 1} {j : Fin p.M}
    (hf : KeyFacts expandA sl ω s r x j) (hj : j ∉ p.Ch) {W' : List (Input 1)}
    (hW : .dealt :: .taken :: W' ++ [.echoed] <+: x.view) {U : List (Input 1)} {ps : List Fq[X]} (hU : U ++ [.listed ps] <+: W')
    {vP : List (Fq[X] × ℕ)} {kP : List Fq[X] → Plan 1 Fq[X] (Option (Key.Out1 Fq[X]))}
    (hP : (keyPoly ω s r).run U = .list vP kP) :
    ps.length = vP.length ∧ ∀ i < vP.length, ps.getD i 0 = (vP.getD i (0, 0)).1 ∧ (ps.getD i 0).natDegree ≤ p.h := by
  have h2 : 2 ≤ takesIn U := Shape.batch_list_takes _ _ _ _ _ _ _ hP
  have hU' : (.dealt :: .taken :: U) ++ [.listed ps] <+: .dealt :: .taken :: W' := by simpa using hU
  -- each honest helper's list is the polynomial plan's, read at its point
  have each : ∀ b, b ∉ p.Ch → ∃ Ls, Opens b (vP.map (Prod.map (evalAt (helperPt b)) id)) Ls ∧ ps = polysOf p.M vP.length Ls ∧
      ∀ i < vP.length, (ps.getD i 0).eval (helperPt b) = (vP.getD i (0, 0)).1.eval (helperPt b) := by
    intro b hb
    obtain ⟨y, hy, hpre, v, k, Ls, hl, hO, hps, hev⟩ := hf.lists_true hp hW hU' hb
    obtain ⟨rest, e⟩ := keyAt_poly (expandA := expandA) (sl := sl) hK hN hp hb hy ((List.prefix_append _ _).trans hpre) h2
      (by rw [hP]; simp)
    rw [hl, hP] at e
    simp only [Plan.map, Plan.bind, Plan.list.injEq] at e
    obtain ⟨rfl, -⟩ := e
    rw [List.length_map] at hps hev
    refine ⟨Ls, hO, hps, fun i hi => ?_⟩
    rw [hev i hi, List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
    simp
  obtain ⟨Ls, hO, hps, -⟩ := each j hj
  refine ⟨by rw [hps]; simp [polysOf], fun i hi => ?_⟩
  have hfit := hO.2.2 i (by simpa using hi)
  have hmem : vP.getD i (0, 0) ∈ vP := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have hd : ((vP.map (Prod.map (evalAt (helperPt j)) id)).getD i (0, 0)).2 = p.h := by
    have := Shape.batch_list_degree _ _ _ _ _ _ _ hP _ hmem
    rw [List.getD_eq_getElem _ _ hi] at this
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, Prod.map_snd, id, this]
    simp [Geometry.D₀]
  rw [hd] at hfit
  have hM : p.h < p.M := by have := hp.1.2.2.1; have := hp.1.1; unfold Geometry.D₀ at *; omega
  have hd1 : (ps.getD i 0).natDegree ≤ p.h := by
    rw [hps, List.getD_eq_getElem _ _ (by simpa [polysOf] using hi)]
    simp only [polysOf, List.getElem_map, List.getElem_range]
    exact throughPts_natDegree_le hp.helperPt_injective hM hfit
  have hh := hp.h_lt_honest
  have hd2 : (vP.getD i (0, 0)).1.natDegree < #p.honest :=
    keyOn_list_low hK hN _ _ (by omega) (fun _ => honestPoly_natDegree_lt hp _) (fun _ => honestPoly_natDegree_lt hp _) U hP _ hmem
  refine ⟨eq_of_honest hp (by omega) hd2 fun b hb => ?_, hd1⟩
  obtain ⟨-, -, -, hev⟩ := each b hb
  exact hev i hi

/-- At a prefix of batch 1 with no sealed list, the bad coins of key generation for a tag other than the test of form's are those
of batch 1: `Check.Sound`'s on the lanes of the polynomial tapes, and at the degree test `degreeBad`. -/
theorem keyBad_batch1 {U : List (Input 1)} (hU : ∀ ps, Input.sealed ps ∉ U) {tag : Tag} (ht : tag ≠ .form) :
    keyBad expandA sl ω s r (.dealt :: .taken :: U) tag =
      soundBad (Key.geo p.M p.h) Key.tapeLen Key.showLen (toLanes 1 ∘ (keyPolyTapes ω s r).1) (toLanes 1 ∘ (keyPolyTapes ω s r).2)
          (Key.circuit LinearMap.id (toLanes 1 ∘ (keyPolyTapes ω s r).1)) U ∪
        if tag = .degree then degreeBad p.h Key.tapeLen (fun b => (keyTapes ω s r b).1)
          (sentAfter (fun b V' => ((s.keyProc (.inl b) r).map fun y => y.keyAt expandA sl ω V').getD .stop)
            (.dealt :: .taken :: U)) else ∅ := by
  have h1 : (fun b => ((s.keyProc (.inl b) r).map fun y => (y.held ω (.inr ()) y.view 1).1).getD 0) =
      fun b => (keyTapes ω s r b).1 := by
    funext b; unfold keyTapes; cases s.keyProc (.inl b) r <;> rfl
  have h2 : (fun b => ((s.keyProc (.inl b) r).map fun y => (y.held ω (.inr ()) y.view 2).1).getD 0) =
      fun b => (keyTapes ω s r b).2 := by
    funext b; unfold keyTapes; cases s.keyProc (.inl b) r <;> rfl
  have hs : ∀ ps, Input.sealed ps ∉ Input.dealt :: Input.taken :: U := fun ps h => by
    simp only [List.mem_cons, reduceCtorEq, false_or] at h
    exact hU ps h
  unfold keyBad
  simp only [if_neg ht, sealedAt_eq_none hs]
  rw [h1, h2]
  rfl

/-- **Batch 1 of key generation, once an honest helper has passed it, is true but for luck.** -/
theorem KeyFacts.keyTrue (hp : p.Ok) (hK : Check.Natural) (hN : Key.Natural) (hS : Check.Sound) {x : Proc p 1} {j : Fin p.M}
    (hf : KeyFacts expandA sl ω s r x j) (hj : j ∉ p.Ch) {V : List (Input 1)} (hV : V <+: x.view)
    (hpass : ((keyBatch1 ω x j V).run (V.drop 2)).Passed) (hl : ¬ Lucky expandA sl ω s) : KeyTrue ω s r (V.drop 2) := by
  obtain ⟨o, hout⟩ : ∃ o, (keyBatch1 ω x j V).run (V.drop 2) = .pass o := by
    revert hpass; cases (keyBatch1 ω x j V).run (V.drop 2) <;> simp [Plan.Passed]
  -- the view begins with the forms' dealing and take
  obtain ⟨W, rfl⟩ : ∃ W, V = .dealt :: .taken :: W := by
    obtain ⟨W', hW', -⟩ := Shape.batch_pass_echo _ _ _ _ _ _ _ hout
    have hlen : 2 ≤ V.length := by
      have := congrArg List.length hW'
      simp only [List.length_drop, List.length_append, List.length_singleton] at this
      omega
    have hVe : V = V.take 2 ++ W' ++ [.echoed] := by rw [List.append_assoc, ← hW', List.take_append_drop]
    obtain ⟨y, hy, -, k, hk⟩ := hf.echo (V.take 2 ++ W') (hVe ▸ hV) j hj
    have := Proc.keyAt_head (State.keyProc_party hy) (Hd := V.take 2) (by simp [hlen]) (by rw [hk]; simp)
    exact ⟨V.drop 2, by rw [← List.take_append_drop 2 V, this]; rfl⟩
  change KeyTrue ω s r W
  change (keyBatch1 ω x j (.dealt :: .taken :: W)).run W = .pass o at hout
  have h2W : 2 ≤ takesIn W := by
    obtain ⟨V₁, δ, ps, i, F, G, H, hW1, ⟨kd, hkd⟩, -⟩ := Shape.batch_pass_degree _ _ _ _ _ _ _ hout
    exact le_trans (Shape.batch_coin_takes _ _ _ _ _ _ _ hkd) (takesIn_mono (by rw [hW1]; exact List.prefix_append _ _))
  -- batch 1 on the polynomial tapes passes
  obtain ⟨aP, hPW⟩ : ∃ aP, (keyPoly ω s r).run W = .pass aP := by
    rw [keyBatch1_poly hK hN hp hj hf.mem hV (by rw [takesIn_head]; omega), Plan.run_map] at hout
    obtain ⟨aP, h1, -⟩ := Plan.map_eq_pass hout
    exact ⟨aP, h1⟩
  have hPp : ((keyPoly ω s r).run W).Passed := by rw [hPW]; trivial
  obtain ⟨W', hWW, -⟩ := Shape.batch_pass_echo _ _ _ _ _ _ _ hPW
  have hWe : .dealt :: .taken :: W' ++ [.echoed] <+: x.view := by rw [hWW] at hV; simpa using hV
  have full : ∀ {U : List (Input 1)}, U <+: W → .dealt :: .taken :: U <+: x.view := fun h =>
    List.IsPrefix.trans (by simpa using h) hV
  have noSeal : ∀ {U : List (Input 1)}, U <+: W → ∀ ps, Input.sealed ps ∉ U := by
    intro U hU ps hm
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hm
    have hne := Plan.run_after_ne_stop (V := A) (e := .sealed ps) (List.IsPrefix.trans ⟨B, by simp⟩ hU) hPp
    cases hA : (keyPoly ω s r).run A with
    | sealed v k => exact Shape.batch_not_sealed _ _ _ _ _ _ _ hA
    | _ => rw [hA] at hne; exact hne rfl
  have atList : ∀ {U : List (Input 1)} {ps}, U ++ [.listed ps] <+: W → ∃ vP kP, (keyPoly ω s r).run U = .list vP kP := by
    intro U ps hU
    have hne := Plan.run_after_ne_stop hU hPp
    cases hA : (keyPoly ω s r).run U with
    | list v k => exact ⟨v, k, rfl⟩
    | _ => rw [hA] at hne; exact absurd rfl hne
  -- a coin of batch 1 is read by the helper's key generation at a coin of the same tag
  have luck : ∀ {U : List (Input 1)} {c t k}, U ++ [.coin c] <+: W → (keyPoly ω s r).run U = .coin t k →
      c ∉ keyBad expandA sl ω s r (.dealt :: .taken :: U) t := by
    intro U c t k hU hk hbad
    obtain ⟨rest, e⟩ := keyAt_poly (expandA := expandA) (sl := sl) hK hN hp hj hf.mem
      (full ((List.prefix_append _ _).trans hU)) (Shape.batch_coin_takes _ _ _ _ _ _ _ hk) (by rw [hk]; simp)
    rw [hk] at e
    have hU' : U ++ [.coin c] <+: W' := prefix_dropLast (hWW ▸ hU) (by simp)
    exact hl (Or.inr ⟨r, j, x, .dealt :: .taken :: U, c, t, _, hj, hf.mem, full hU, e,
      hf.listsTrue hp hWe (by simpa using (List.prefix_append _ _).trans hU'), hbad⟩)
  -- batch 1 in the clear
  have hPc : ∀ U, (batch (Key.geo p.M p.h) LinearMap.id Key.tapeLen Key.showLen (toLanes 1 ∘ (keyPolyTapes ω s r).1)
      (toLanes 1 ∘ (keyPolyTapes ω s r).2) (Key.circuit LinearMap.id (toLanes 1 ∘ (keyPolyTapes ω s r).1))).run U =
      ((keyPoly ω s r).run U).map (toLanes 1) (Option.map (Key.Out1.map (toLanes 1))) := by
    intro U; rw [← keyOn_toLanes hK hN, Plan.run_map]
  have hsb := soundBad_spec hS (Key.geo p.M p.h) Key.tapeLen Key.showLen (toLanes 1 ∘ (keyPolyTapes ω s r).1)
    (toLanes 1 ∘ (keyPolyTapes ω s r).2) (Key.circuit LinearMap.id (toLanes 1 ∘ (keyPolyTapes ω s r).1))
  have hPcW := hPc W
  rw [hPW] at hPcW
  obtain ⟨ha, hshows⟩ := hsb.2 W _ hPcW (fun U ps hU => by
      obtain ⟨vP, kP, hP⟩ := atList hU
      obtain ⟨hlen, heq⟩ := hf.list_eq hK hN hp hj hWe (prefix_dropLast (hWW ▸ hU) (by simp)) hP
      rw [hPc, hP]
      refine ⟨by simpa using hlen, fun i hi s' => ?_⟩
      simp only [List.length_map] at hi
      rw [(heq i hi).1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, toLanes, List.getElem?_eq_getElem hi])
    fun U c hU hbad => by
      have hne := Plan.run_after_ne_stop hU hPp
      have hb := hsb.1 U
      rw [hPc] at hb
      cases hA : (keyPoly ω s r).run U with
      | coin t k =>
        have ht : t ≠ .form := by
          rintro rfl
          rw [hA] at hb
          exact absurd (Finset.card_pos.2 ⟨c, hbad⟩) (by simp only [Plan.map, Plan.budget] at hb; omega)
        refine luck hU hA ?_
        rw [keyBad_batch1 (noSeal ((List.prefix_append _ _).trans hU)) ht]
        exact Finset.mem_union_left _ hbad
      | _ => rw [hA] at hne; exact hne rfl
  refine ⟨fun U hU a ha => ?_, fun u hu => ?_, fun U o' hU hne => ?_, ?_⟩
  · obtain ⟨y, hy, hpre, -⟩ := hf.echo (.dealt :: .taken :: U) (full hU) a ha
    obtain ⟨B, hB⟩ := hpre
    exact ⟨y, hy, B, by rw [← hB]; rfl⟩
  · by_contra hdeg
    have hmis : ¬ FitsOn p.honest p.h (fun b => (keyTapes ω s r b).1 u) := by
      rw [fitsOn_honest_iff hp hp.h_lt_honest]; exact hdeg
    obtain ⟨V₁, δ, ps, i, F, G, H, hW1, ⟨kd, hkd⟩, kl, hkl⟩ := Shape.batch_pass_degree _ _ _ _ _ _ _ hPW
    have hlist : V₁ ++ [.coin δ] ++ [.listed ps] <+: W := by rw [hW1]; simp
    have hlist' : V₁ ++ [.coin δ] ++ [.listed ps] <+: W' := prefix_dropLast (hWW ▸ hlist) (by simp)
    obtain ⟨hlen, heq⟩ := hf.list_eq hK hN hp hj hWe hlist' hkl
    simp only [List.length_map, List.length_append, List.length_ofFn] at hlen heq
    refine luck ((List.prefix_append _ _).trans hlist) hkd ?_
    rw [keyBad_batch1 (noSeal (((List.prefix_append _ _).trans (List.prefix_append _ _)).trans hlist)) (by simp), if_pos rfl]
    refine Finset.mem_union_right _ ?_
    unfold degreeBad
    rw [if_pos ⟨u, hu, hmis⟩]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i' hi'
    refine ⟨ps.getD (48 + i') 0, (heq _ (by omega)).2, fun a ha => ?_⟩
    obtain ⟨ya, hya, -, va, ka, Lsa, hla, -, hpsa, heva⟩ := hf.lists_true hp hWe
      (V := .dealt :: .taken :: (V₁ ++ [.coin δ])) (ps := ps) (by simpa using hlist') (Setup.mem_honest.1 ha)
    have hva : va.length = 64 := by
      have := congrArg List.length hpsa
      simp only [polysOf, List.length_map, List.length_range] at this
      omega
    have hat : sentAfter (fun b V' => ((s.keyProc (.inl b) r).map fun y => y.keyAt expandA sl ω V').getD .stop)
        (.dealt :: .taken :: V₁) δ a = va.map (·.1) := by
      unfold sentAfter
      rw [Option.mem_def] at hya
      simp only [hya, Option.map_some, Option.getD_some, List.cons_append, hla]
    beta_reduce
    rw [hat, heva (48 + i') (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  · have hst := hshows U o' hU hne
    have hne' := Plan.run_after_ne_stop hU hPp
    rw [hPc] at hst
    change ∃ v k, (keyPoly ω s r).run U = .show v k ∧ _
    cases hA : (keyPoly ω s r).run U with
    | «show» vP kP =>
      refine ⟨vP, kP, rfl, ?_⟩
      rw [hA] at hst
      simp only [Plan.map, Plan.ShowTrue] at hst
      rw [hst, List.map_map]
      exact List.map_congr_left fun y _ => Show.value_toLanes 1 y
    | _ => rw [hA] at hne'; exact absurd rfl hne'
  · exact hPcW.trans (congrArg Plan.pass ha)

/-- The key generation half of `AllTrue`, from the facts with no algebra and no luck. -/
theorem Basic.keyTrue (hp : p.Ok) (hK : Check.Natural) (hN : Key.Natural) (hS : Check.Sound) (h : Basic expandA sl ω s)
    (hl : ¬ Lucky expandA sl ω s) : ∀ x ∈ s.keys, ∀ j, x.party = .inl j → j ∉ p.Ch → ∀ V, V <+: x.view →
      ((keyBatch1 ω x j V).run (V.drop 2)).Passed → KeyTrue ω s x.run (V.drop 2) := by
  intro x hx j hpa hj V hV hpass
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
  exact (h.keyFacts (hpa ▸ (h.keys n x hn).2.1)).keyTrue hp hK hN hS hj hV hpass hl
end Key
end GyreHelped.Engine
