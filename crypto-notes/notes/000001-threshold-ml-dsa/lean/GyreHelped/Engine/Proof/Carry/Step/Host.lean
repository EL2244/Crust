import GyreHelped.Engine.Proof.Carry.Plan
import GyreHelped.Engine.Proof.Carry.Step.Held
import GyreHelped.Engine.Proof.Carry.Step.Frame
/-! # A move that the simulator answers by the game's host, and that reads no stream of a hand-off

On such a move the game's host with shifted streams is the game's host, and the middle game's host is the game's host on the
simulator's table with the planting. If the move leaves the takes and the rounds alone, the states stay beside each other
(`beside_frame`). So the move is a step of the link once the two hosts are twins with equal results (`twin_of_host`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ}

/-! ## Twins under maps -/

section Twin
variable {Z β β' γ γ' : Type} {V : Z → Type}
theorem TwinD.map {P : β → β' → Prop} {P' : γ → γ' → Prop} {t : Prog Z V β} {t' : Prog Z V β'} (h : TwinD P t t')
    {f : β → γ} {f' : β' → γ'} (hP : ∀ a b, P a b → P' (f a) (f' b)) : TwinD P' (f <$> t) (f' <$> t') := by
  induction h with
  | ret h => exact .ret (hP _ _ h)
  | draw _ ih => exact .draw ih
  | ask _ ih => exact .ask ih
theorem TwinD.map_right {P : β → β' → Prop} {P' : β → γ' → Prop} {t : Prog Z V β} {t' : Prog Z V β'} (h : TwinD P t t')
    {f' : β' → γ'} (hP : ∀ a b, P a b → P' a (f' b)) : TwinD P' t (f' <$> t') := by
  induction h with
  | ret h => exact .ret (hP _ _ h)
  | draw _ ih => exact .draw ih
  | ask _ ih => exact .ask ih
end Twin

/-! ## Processes read the coin hash alone -/

section Via
variable {Q : Type} {R : Q → Type} (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L)
  (f : (x : Q ⊕ Oracle p L) → Act p L Q R (Two R Oracle.Reply x)) (hf : ∀ z, f (.inr (.coin z)) = ask (.coin z))
include hf
theorem stepPlan_via {α : Type} (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan κ Fq α) (mv : Move p L) (x : Proc p κ) (said : Log p) :
    (stepPlan (Q := Q) (R := R) mk j cv sent c mv x said).via f = stepPlan mk j cv sent c mv x said := by
  unfold stepPlan
  split
  · rfl
  · split <;> simp only [via_pure, via_map, ask, via_call, hf]
theorem procStep_via (ω : Table p L) (mv : Move p L) (n : PId) (s : State p L) :
    (procStep (Q := Q) (R := R) expandA sl plant ω mv n s).via f = procStep expandA sl plant ω mv n s := by
  unfold procStep
  split
  · split
    · split
      · simp only [via_map, stepPlan_via f hf]
      · rfl
    · rfl
  · split
    · split
      · simp only [via_map, stepPlan_via f hf]
      · split <;> rfl
    · rfl
end Via

/-! ## The states stay beside each other -/

section Keep
variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {ω₁ : Table p L} {s s' : State p L}
theorem lanes_nil {r : Run p} (h : ∀ y ∈ s.takes, y.2.1.rid.run ≠ r) : s.lanes r = [] := by
  unfold State.lanes
  rw [List.filter_eq_nil_iff.2 fun lab hl => ?_]
  · rfl
  simp only [List.mem_reverse, List.mem_dedup, List.mem_map] at hl
  obtain ⟨y, hy, rfl⟩ := hl
  simpa using h y hy
/-- A move that leaves the takes and the rounds alone keeps the states beside each other. If it makes the planted run count, no
label of that run was taken yet. -/
theorem beside_frame {n gp : ℕ} {x : Draws p L n} {w : MidState p L} (hr : Reached H expandA sl ω₁ s)
    (hr' : Reached H expandA sl ω₁ s') (e : Extends s s') (f : Frame s s') (hb : Beside expandA sl gp x s w) :
    Beside expandA sl gp x s' (({ w.1 with s := s', gcache := fun _ => none } : SimState p L), w.2) := by
  have hl : ∀ r, s'.lanes r = s.lanes r := fun r => by unfold State.lanes; rw [f.takes]
  have hrec : ∀ K a k v, bareRec expandA x K s' a k v = bareRec expandA x K s a k v := fun K a k v => by
    unfold bareRec; rw [f.msg1, f.e2]
  have hv3 : ∀ a rec j, w.2.nonces a = some rec → (rec.v3 j).isSome → (s'.v3 a j).isSome := fun a rec j h1 h2 => by
    rw [f.v3]; exact hb.v3 a rec j h1 h2
  obtain ⟨u, hu⟩ := e.born
  by_cases hg : gp < s.born.length
  · have eb : s'.born[gp]? = s.born[gp]? := by rw [← hu, List.getElem?_append_left hg]
    refine ⟨rfl, rfl, hb.asked, hb.keyed, ?_, fun K r hK hr₀ => ?_, ?_, fun a => ?_, hv3⟩
    · rw [eb, f.takes]; exact hb.named
    · rw [eb] at hr₀
      obtain ⟨r', h1, h2⟩ := hb.named.1 (by rw [show w.2.K = some K from hK]; rfl)
      obtain rfl := Option.some.inj (h1.symm.trans hr₀)
      rw [namedK_stable x hr e h2]
      exact hb.K K _ hK hr₀
    · simp only [eb, hl]; exact hb.count
    · simp only [eb, hl, hrec]; exact hb.recs a
  · have e0 : s.born[gp]? = none := List.getElem?_eq_none (by omega)
    have hK : w.2.K = none := by
      cases h : w.2.K with
      | none => rfl
      | some K => obtain ⟨r, h1, -⟩ := hb.named.1 (by rw [h]; rfl); rw [e0] at h1; cases h1
    have hc : w.2.count = 0 := by rw [hb.count, e0]; rfl
    have hn : ∀ a, w.2.nonces a = none := fun a => by rw [hb.recs a, e0]; rfl
    have fresh : ∀ r, s'.born[gp]? = some r → ∀ y ∈ s.takes, y.2.1.rid.run ≠ r := by
      rintro r h y hy rfl
      have nd := hr'.core.bornNodup
      rw [← hu, List.getElem?_append_right (by omega)] at h
      rw [← hu] at nd
      exact (List.nodup_append.1 nd).2.2 _ (hr.bornInv.takes y hy) _ (List.mem_of_getElem? h) rfl
    refine ⟨rfl, rfl, hb.asked, hb.keyed, ?_, fun K r h => ?_, ?_, fun a => ?_, hv3⟩
    · show w.2.K.isSome ↔ _
      rw [hK, f.takes]
      exact ⟨fun h => (by cases h), fun ⟨r, h, y, hy, e⟩ => absurd e (fresh r h y hy)⟩
    · rw [show w.2.K = none from hK] at h; cases h
    · show w.2.count = _
      rw [hc]
      cases h : s'.born[gp]? with
      | none => rfl
      | some r => simp [hl, lanes_nil (fresh r h)]
    · show w.2.nonces a = _
      rw [hn a]
      cases h : s'.born[gp]? with
      | none => rfl
      | some r => simp [hl, lanes_nil (fresh r h)]

/-- **A move of the game's host on both sides.** If the shift leaves the move alone, the simulator answers it by the game's host,
it leaves the takes and the rounds alone, and the game's host on the two tables are twins with equal results while the game can
still end in the cell, then the two answers are twins that keep the states beside each other. -/
theorem twin_of_host {n gp : ℕ} {π : State p L} {x : Draws p L n} {w : MidState p L} {mv : Move p L}
    (hr : Reached H expandA sl ω₁ s) (hb : Beside expandA sl gp x s w) (hmv : ¬ mv matches .oracle _)
    (hreal : ∀ sh, hostReal H expandA sl sh ω₁ mv s = answer H expandA sl ω₁ mv s)
    (hsim : ∀ pk z, simAnswer H expandA sl gp n pk x.1 mv z = simHost H expandA sl gp pk x.1 mv z)
    (hf : Leaves (fun y => Frame s y.2) (answer (Q := Empty) (R := fun _ => Unit) H expandA sl ω₁ mv s))
    (ht : TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y = y') (answer (Q := Empty) (R := fun _ => Unit) H expandA sl ω₁ mv s)
      (answerWith H expandA sl (planting gp (x.pk expandA) x.1) x.1 mv s)) :
    TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y.1 = y'.1 ∧ Beside expandA sl gp x y.2 y'.2)
      (hostReal H expandA sl (shiftOf expandA sl gp π ω₁ x) ω₁ mv s) (midHost H expandA sl gp x mv w) := by
  have hn := hostReal_next H expandA sl (fun _ _ _ _ => 0) ω₁ mv s
  rw [hreal] at hn
  rw [hreal, midHost, midAnswer_host H expandA sl gp n _ _ _ _ _ mv w hmv (hsim _ _) hb.cache, hb.sim]
  refine (ht.with_leaves (P' := fun y y' => Later H expandA sl ω₁ y.2 π → y = y' ∧ Next H expandA sl ω₁ s y.2 ∧ Frame s y.2)
    (leaves_and hn hf) fun a b hq hab hl => ⟨hab hl, hq⟩).map_right fun a b h hl => ?_
  obtain ⟨rfl, h1, h2⟩ := h hl
  exact ⟨rfl, beside_frame hr (hr.tail h1) h1.extends h2 hb⟩
end Keep
end GyreHelped.Engine
