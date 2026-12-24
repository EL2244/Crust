import GyreHelped.Engine.Proof.Carry.Key.Cell
import GyreHelped.Engine.Proof.Carry.Step.Proc
/-! # The moves of the planted run's key generation

When the honest parties of the planted run's key generation send the same on two tables, read on the cell's plans (`CellSends`),
each move of one of their processes gives the same answer and state on both, with the planting on the second, while the game can
still end in the cell (`procs_of_cell`). A helper's plan stands at one kind of node on both tables. At a sealed list the planting
acts once the run counts at its place, and its gap is the cell's, since every honest helper then stands at batch 1's last echo or
later; while the run does not count the helper accepts no sealed list; and if it counts at another place, the game has left the
cell. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type}

section Parts
variable {sl : Key.Slots L} {c c' : Plan 1 Fq (KeyOut p L sl)}
theorem keyPre_congr (mv : Move p L) (x : Proc p 1) (j : Fin p.M) (s : State p L)
    (hs : (∃ v k, c = .sealed v k) ↔ ∃ v k, c' = .sealed v k) (hl : (∃ o, c = .echo (.pass o)) ↔ ∃ o, c' = .echo (.pass o)) :
    keyPre sl mv c x j s = keyPre sl mv c' x j s := by
  unfold keyPre
  split
  · obtain ⟨v, k, rfl⟩ := hs.1 ⟨_, _, rfl⟩; rfl
  · obtain ⟨o, rfl⟩ := hl.1 ⟨_, rfl⟩; rfl
  · rename_i h1 h2
    split
    · obtain ⟨v, k, e⟩ := hs.2 ⟨_, _, rfl⟩; exact (h1 _ v k rfl e).elim
    · obtain ⟨o, e⟩ := hl.2 ⟨_, rfl⟩; exact (h2 _ o rfl e).elim
    · rfl
theorem keyLast_congr (ω ω' : Table p L) (mv : Move p L) (x : Proc p 1)
    (hl : (∃ o, c = .echo (.pass o)) ↔ ∃ o, c' = .echo (.pass o))
    (ht : ∀ o o', c = .echo (.pass o) → c' = .echo (.pass o') → p.settingA = false →
      x.toHolders sl ω o = x.toHolders sl ω' o') : keyLast sl ω mv c x = keyLast sl ω' mv c' x := by
  unfold keyLast
  split
  · obtain ⟨o', rfl⟩ := hl.1 ⟨_, rfl⟩
    dsimp only
    split_ifs with h
    · rfl
    · rw [ht _ o' rfl rfl (by simpa using (not_or.1 h).2)]
  · rename_i h1
    split
    · obtain ⟨o, e⟩ := hl.2 ⟨_, rfl⟩; exact (h1 _ o rfl e).elim
    · rfl
/-- The points of a sealed list, if the plan stands at one. -/
def sealedVals {κ : ℕ} {α : Type} : Plan κ Fq α → List Fq
  | .sealed v _ => v.map (·.1)
  | _ => []
end Parts

theorem planting_eq {gp : ℕ} (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) {s : State p L} {r : Run p} (hP : s.Planted gp r)
    (V : List (Input 1)) (j : Fin p.M) (v : List Fq) : planting gp pk ω s r V j v =
      v.zipWith (fun a g => a + zAt p j * g) (plantGap pk ω s r (V.filter fun i => i matches .sealed _).length) := by
  unfold planting plantGap
  rw [if_pos hP]
  rfl
theorem plantGap_congr (pk : (Rho × Mat) × Vec 6 Fq) (ω : Table p L) {s s' : State p L} {r : Run p}
    (h : ∀ b, b ∉ p.Ch → batch1Out ω s b r = batch1Out ω s' b r) : plantGap pk ω s r = plantGap pk ω s' r := by
  have e : ∀ f : Key.Out1 Fq → Fq, (through (p.J (p.h + 1)) 0 fun b => ((batch1Out ω s b r).map f).getD 0) =
      through (p.J (p.h + 1)) 0 fun b => ((batch1Out ω s' b r).map f).getD 0 :=
    fun f => sum_congr rfl fun b hb => by dsimp only; rw [h b (mem_J_honest hb)]
  funext i
  unfold plantGap
  simp only [e]

section Twin
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω₁ ω₂ : Table p L} {s π : State p L} {r : Run p} {gp : ℕ}
  {pk : (Rho × Mat) × Vec 6 Fq} {U₁ : List (Input 1)} {pc pf pr pt : List Fq[X]} {δ : Ext Fq}
/-- A move of a process of the planted run's key generation, on the two tables. -/
theorem procStep_cell (hg : π.born[gp]? = some r) (hπ : Reached H E sl ω₁ π) (hc : CellShape π r U₁ pc δ pf pr pt)
    (hS : CellSends E sl pk π r ω₁ ω₂) (hs : Reached H E sl ω₁ s) (hl : Later H E sl ω₁ s π) (mv : Move p L) {n : ℕ}
    (hn : s.procRun (.inr n) = some r) :
    TwinD (fun y y' => Later H E sl ω₁ y.2 π → y = y')
      (procStep (Q := Q) (R := R) E sl (fun _ _ _ _ v => v) ω₁ mv (.inr n) s)
      (procStep E sl (planting gp pk ω₂) ω₂ mv (.inr n) s) := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hn
  have hok := hs.core.key x (List.mem_of_getElem? hx)
  cases hp : x.party with
  | inr i =>
    have e : ∀ nm, formsSent sl ω₁ { x with dealNamed := nm } = formsSent sl ω₂ { x with dealNamed := nm } :=
      fun nm => hS.forms _ rfl hok.honest
    have e' : procStep (Q := Q) (R := R) E sl (fun _ _ _ _ v => v) ω₁ mv (.inr n) s =
        procStep E sl (planting gp pk ω₂) ω₂ mv (.inr n) s := by
      unfold procStep
      simp only [hx]
      split
      · rename_i j hj; cases hp.symm.trans hj
      · simp only [e]
    rw [e']
    exact (TwinD.refl' _).mono fun _ _ h _ => h
  | inl j =>
    have hj : j ∉ p.Ch := by have := hok.honest; rw [hp] at this; exact this
    have hk : s.keyProc (.inl j) x.run = some x := by rw [← hp]; exact find_of_uniq hs.core.uniq hx
    obtain ⟨y, hy, g⟩ := hl.extends.keyProc hk
    have hct := hok.counted
    have st : ∀ ω, y.keyAt E sl ω x.view = x.keyAt E sl ω x.view := fun ω => keyAt_stable E sl ω g hct le_rfl
    have sk : ∀ ω, _ := fun ω => keyAt_skel E sl ω hp x.view
    have sk' := (sk ω₁).trans (sk ω₂).symm
    have hsl : (∃ v k, x.keyAt E sl ω₁ x.view = .sealed v k) ↔ ∃ v k, x.keyAt E sl ω₂ x.view = .sealed v k :=
      ⟨fun ⟨v, k, h⟩ => by rw [h] at sk'; obtain ⟨v', k', h', -⟩ := Plan.map_eq_sealed sk'.symm; exact ⟨v', k', h'⟩,
        fun ⟨v, k, h⟩ => by rw [h] at sk'; obtain ⟨v', k', h', -⟩ := Plan.map_eq_sealed sk'; exact ⟨v', k', h'⟩⟩
    have hla : (∃ o, x.keyAt E sl ω₁ x.view = .echo (.pass o)) ↔ ∃ o, x.keyAt E sl ω₂ x.view = .echo (.pass o) :=
      ⟨fun ⟨o, h⟩ => keyAt_last E sl ω₂ hp (by rw [← sk ω₁, h]; rfl), fun ⟨o, h⟩ => keyAt_last E sl ω₁ hp (by rw [← sk ω₂, h]; rfl)⟩
    have sd : ∀ ω, Hide.sends (x.keyPlan E sl ω x.view) (fun k => (x.held ω (.inr ()) x.view k).2) x.view =
        Hide.sends (cellPlan E sl ω π x.run j) (cellCover sl ω π x.run j) x.view := fun ω => by
      rw [← sends_cell hπ hy ω g.view]
      unfold Hide.sends
      rw [show (y.keyPlan E sl ω x.view).run x.view = (x.keyPlan E sl ω x.view).run x.view from st ω]
      simp only [held_stable ω g hct _ le_rfl]
    have sends : (¬ ∃ v k, x.keyAt E sl ω₁ x.view = .sealed v k) →
        Hide.sends (x.keyPlan E sl ω₁ x.view) (fun k => (x.held ω₁ (.inr ()) x.view k).2) x.view =
          Hide.sends (x.keyPlan E sl ω₂ x.view) (fun k => (x.held ω₂ (.inr ()) x.view k).2) x.view := fun h => by
      rw [sd, sd]
      refine hS.sends j y _ hj hy g.view fun ⟨v, k, e⟩ => h ?_
      obtain ⟨k', e'⟩ := cell_sealed hπ hy ω₁ g.view e
      exact ⟨v, k', (st ω₁).symm.trans e'⟩
    have last : keyLast sl ω₁ mv (x.keyAt E sl ω₁ x.view) x = keyLast sl ω₂ mv (x.keyAt E sl ω₂ x.view) x := by
      refine keyLast_congr ω₁ ω₂ mv x hla fun o o' h h' hA => ?_
      have h5 : 5 ≤ takesIn x.view := five_takes_of_last (E := E) (sl := sl) (by rw [← sk ω₁, h]; rfl)
      exact hS.toHolders j y _ o o' hA hj hy g.view (by rw [← keyAt_cell hπ hy ω₁ g.view h5, st, h])
        (by rw [← keyAt_cell hπ hy ω₂ g.view h5, st, h']) x rfl hp
    rw [procStep_key E sl _ ω₁ mv hx hp, procStep_key E sl _ ω₂ mv hx hp, last, keyPre_congr mv x j s hsl hla]
    obtain ⟨b, l, e, hb, hlg, hsb⟩ := keyPre_spec mv (x.keyAt E sl ω₂ x.view) x j s
    generalize keyPre sl mv (x.keyAt E sl ω₂ x.view) x j s = s₀ at e ⊢
    have step : stepPlan (Q := Q) (R := R) (keyMarks x.run fun _ v => v) j (fun k => (x.held ω₁ (.inr ()) x.view k).2)
        (keySent sl ω₁ x j) (x.keyAt E sl ω₁ x.view) mv x s₀.said =
        stepPlan (keyMarks x.run fun _ _ => sealedVals (x.keyAt E sl ω₁ x.view)) j (fun k => (x.held ω₂ (.inr ()) x.view k).2)
          (keySent sl ω₂ x j) (x.keyAt E sl ω₂ x.view) mv x s₀.said := by
      refine stepPlan_congr _ _ j _ _ _ _ mv x _ (Hide.same_of_map _ _ _ _ sk') (fun v k v' k' h h' => ?_)
        (fun v k v' k' h h' => ?_) (fun r' k d nm h => ?_) (fun v k v' k' m h _ _ _ => by rw [h]; rfl)
        (fun v k v' k' m Ls h _ _ => .inl (by rw [h]; rfl))
      · have := sends (by rw [h]; simp)
        unfold Hide.sends at this
        rw [show (x.keyPlan E sl ω₁ x.view).run x.view = _ from h, show (x.keyPlan E sl ω₂ x.view).run x.view = _ from h'] at this
        exact this
      · have := sends (by rw [h]; simp)
        unfold Hide.sends at this
        rw [show (x.keyPlan E sl ω₁ x.view).run x.view = _ from h, show (x.keyPlan E sl ω₂ x.view).run x.view = _ from h'] at this
        exact this
      · obtain ⟨h1, h2⟩ := keyAt_deal E sl ω₁ x h
        rw [(hct.deals (by rw [hp]; rfl)).1, h1]
        unfold keySent
        dsimp only
        split_ifs with h0
        · rw [hS.forms { x with dealNamed := x.dealNamed ++ [nm] } rfl hok.honest]
        · rw [hS.deals { x with dealNamed := x.dealNamed ++ [nm] } j _ rfl hp hj (by omega) h2]
    rw [step]
    by_cases hm : x.run ∈ s₀.born
    swap
    · subst e
      rw [stepPlan_own_eq x.run _ (fun V v => planting gp pk ω₂ _ x.run V j v) j _ _ _ mv x _ (fun hh h => hm (hsb hh h))
        (fun a V v h => ?_) hj]
      · exact (TwinD.refl' _).mono fun _ _ h _ => h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨i, h⟩ := hlg _ h; cases h
      · exact hm (hb.subset (hs.bornInv.sealed a _ V v h))
    by_cases hP : s₀.Planted gp x.run
    swap
    · refine (stepPlan_own_twin _ _ _ _ _ _ _ _ _ _).map fun a a' _ hl' => absurd ?_ hP
      unfold State.Planted
      rw [if_pos hm]
      obtain ⟨u, hu⟩ := hl'.extends.born
      obtain ⟨i, hi, hr⟩ := List.getElem_of_mem hm
      have h1 : π.born[i]? = some x.run := by
        rw [← hu]; exact (List.getElem?_append_left hi).trans (by rw [List.getElem?_eq_getElem hi, hr])
      obtain ⟨hi', e1⟩ := List.getElem?_eq_some_iff.1 h1
      obtain ⟨hg', e2⟩ := List.getElem?_eq_some_iff.1 hg
      obtain rfl : i = gp := (List.Nodup.getElem_inj_iff hπ.core.bornNodup).1 (e1.trans e2.symm)
      rw [List.getElem?_eq_getElem hi, hr]
    have own : ∀ v' k', x.keyAt E sl ω₂ x.view = .sealed v' k' →
        sealedVals (x.keyAt E sl ω₁ x.view) = planting gp pk ω₂ s₀ x.run x.view j (v'.map (·.1)) := fun v' k' h' => by
      obtain ⟨v, k, h⟩ := hsl.2 ⟨v', k', h'⟩
      obtain ⟨k₁, c₁⟩ := sealed_cell hπ hy ω₁ g.view ((st ω₁).trans h)
      obtain ⟨k₂, c₂⟩ := sealed_cell hπ hy ω₂ g.view ((st ω₂).trans h')
      have hV := echo_of_sealed hs hl.extends hc hj hk ω₁ h
      have gap : plantGap pk ω₂ s₀ x.run = plantGap pk ω₂ π x.run := by
        subst e
        exact plantGap_congr pk ω₂ fun b hb => batch1Out_eq_cell hs hl.extends hπ hc hk hV ω₂ hb
      rw [planting_eq pk ω₂ hP, gap, h]
      exact hS.sealed j y _ v k₁ v' k₂ hj hy g.view c₁ c₂
    have same : Hide.Same (x.keyAt E sl ω₂ x.view) (x.keyAt E sl ω₂ x.view) := Hide.same_of_map id id id id rfl
    rw [stepPlan_congr (keyMarks x.run fun _ _ => sealedVals (x.keyAt E sl ω₁ x.view))
      (fun V v => planting gp pk ω₂ s₀ x.run V j v) j _ (fun k => (x.held ω₂ (.inr ()) x.view k).2) _ (keySent sl ω₂ x j) mv x _
      same
      (fun v k v' k' h h' => by obtain ⟨rfl, -⟩ := Plan.show.inj (h.symm.trans h'); rfl)
      (fun v k v' k' h h' => by obtain ⟨rfl, -⟩ := Plan.list.inj (h.symm.trans h'); rfl) (fun _ _ _ _ _ => rfl)
      (fun v k v' k' m _ h' _ _ => own v' k' h') (fun v k v' k' m Ls _ h' _ => .inl (own v' k' h'))]
    exact (TwinD.refl' _).mono fun _ _ h _ => h

/-- **The moves of the planted run's key generation are twins** on the two tables, with the planting on the second, while the game
can still end in the cell. -/
theorem procs_of_cell (hg : π.born[gp]? = some r) (hπ : Reached H E sl ω₁ π) (hc : CellShape π r U₁ pc δ pf pr pt)
    (hS : CellSends E sl pk π r ω₁ ω₂) (s : State p L) (mv : Move p L) (n : ℕ) (hs : Reached H E sl ω₁ s)
    (hl : Later H E sl ω₁ s π) (hm : mv.proc = some (.inr n)) (hn : s.procRun (.inr n) = some r) :
    TwinD (fun y y' => Later H E sl ω₁ y.2 π → y = y')
      (answerWith (Q := Empty) (R := fun _ => Unit) H E sl (fun _ _ _ _ v => v) ω₁ mv s)
      (answerWith (Q := Empty) (R := fun _ => Unit) H E sl (planting gp pk ω₂) ω₂ mv s) := by
  cases mv <;> first
    | (obtain rfl := Option.some.inj hm; exact procStep_cell hg hπ hc hS hs hl _ hn)
    | cases hm
end Twin
end GyreHelped.Engine
