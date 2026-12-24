import MoulinUnaided.Carries.Proof.Honest.CalmMid
import MoulinUnaided.Carries.Proof.Honest.CopyMember
import MoulinUnaided.Proof.EngineWitness.CalmRun
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Calm
open Classical Finset
variable {G : Setup} (X : Crew G) (D : Scene G) (skip : Set Test)

def PassC (j : Party G) : Prop := (.ownE2 ∈ skip ∨ E2 1 ((X.τ j).pr (earlyC X D))) ∧ (.e3 ∈ skip ∨ (X.τ j).E3 (lanedC X D)) ∧
  (.e4 ∈ skip ∨ (X.τ j).E4 (chal X D)) ∧ (.ownE5 ∈ skip ∨ (X.lateC D).Binds {j} 1 (chal X D)
    ((X.τ j).sentC (X.lateC D) j (chal X D)) ((X.τ j).z (chal X D)))
def keptOfC (out : Results) (j : Party G) : Kept G :=
  if j ∈ D.t.old then ⟨sharesC X D j, X.given D j, some out, (X.ran D).2.1, X.shown D, (X.ran D).2.2, (X.τ j).x.loose⟩
  else ⟨0, X.given D j, none, ⟨X.g, saidBy D.t X.g (X.given D), []⟩, 0, [], 0⟩
def outcomeC : Party G → Option (Kept G) := (X.ran D).1.elim (fun _ => none) fun out =>
  if ∀ j ∈ D.t.old, PassC X D skip j then fun j => if j ∈ D.t.old ∪ D.t.new then some (keptOfC X D out j) else none
  else fun _ => none
variable {X D skip}
theorem outcome_failC (h : ¬ ∀ j ∈ D.t.old, PassC X D skip j) : outcomeC X D skip = fun _ => none := by
  unfold outcomeC
  cases (X.ran D).1 with
  | none => rfl
  | some out => exact if_neg h
theorem relay_coinC (hS : D.t.old.Nonempty) {mA mB : Party G → Sent G} (i : Fin 3) (hm : ∀ j, (mA j).coin = some (X.c j i))
    {j : Party G} {e : Echo} (he : (merge D.t mA mB j).echo = some e) :
    (relayC D.t D.L X.g (merge D.t mA mB) j).coin = X.c (D.t.old.min' hS) i := by
  have hh : (D.t.old.sort (· ≤ ·)).head? = some (D.t.old.min' hS) := by
    rw [min'_eq_sorted_zero, List.head?_eq_getElem?, List.getElem?_eq_getElem]
  simp only [relayC, he, hh, Option.bind_some, merge_old _ _ _ (min'_mem _ hS), hm, Option.getD_some]
def heldByC (X : Crew G) (D : Scene G) (j : Party G) (p : Fin 192) (n : Cell) : Fq :=
  if p.val % #D.t.old = #{i ∈ D.t.old | i < j} ∧ ∃ c, ¬ D.L.Shown D.t p c then co (carryOf X D p) n else 0
theorem shares_eqC {A B : Scene G} (hA : A.s = D.s) (ht : B.t = D.t) (hL : B.L = D.L) (j : Party G) {r : Got G}
    (hr : r.held = heldByC X D j) : (Sum.elim (Sum.elim (fun y => cell (A.phase (X.τ j).x y.1) y.2)
      (0 : Fin 192 × Cell → Fq) ∘ Sum.inl) (B.keeps j ((X.τ j).slots (earlyC X D) j) r) : Var → Fq) = sharesC X D j := by
  funext v
  rcases v with x | ⟨p, c⟩
  · rw [shares_inlC, Sum.elim_inl, Function.comp_apply, Sum.elim_inl, Scene.phase, Scene.phase, hA]
  · rw [shares_inrC, Sum.elim_inr, Scene.keeps, ht, hL]
    refine ite_congr rfl (fun _ => rfl) fun hs => congrArg _ ?_
    by_cases hj : p.val % #D.t.old = #{i ∈ D.t.old | i < j}
    · rw [carried_cast (κ := carryOf X D p) fun n => by rw [hr, heldByC, if_pos ⟨hj, c, hs⟩], Scene.T, ht]
    · rw [Scene.carried, Scene.T, ht, if_neg hj, if_neg hj]
theorem EvenC.sends' (h : EvenC X D) {α : Type} {n : ℕ} {K : Party G → Option α} {A : Scene G} (hs : A.s = D.s) (ht : A.t = D.t)
    {s : ℕ} {γ : O} (hγ : s = 8 → γ = chal X D) {mA mB : Party G → Sent G} {f : Party G → Got G × Scene G → Steps G α}
    {g : Party G → Got G → Steps G α} (hm : ∀ j x, (mA j).body.ring x = if x.step = s then (X.τ j).sentC A j γ x else 0)
    (φ ψ : Party G → Got G → Got G) (hφ : let R := relayC D.t D.L X.g (merge D.t mA mB)
      (∀ j ∈ D.t.old, φ j (R j) = R j) ∧ ∀ j ∈ D.t.new, j ∉ D.t.old → ψ j (R j) = R j)
    (H : ∀ R : Party G → Got G, Ends D.t (relayC D.t D.L X.g) n (fun j => f j (φ j (R j), X.afterC A γ s))
      (fun j => g j (ψ j (R j))) K) :
    Ends D.t (relayC D.t D.L X.g) (n + 1) (fun j => A.exchange j s (mA j) >>= f j) (fun j => send (mB j) >>= g j) K :=
  h.sends hs ht hγ hm _ (fun _ _ => rfl) ((H _).congr (fun j hj => by rw [hφ.1 j hj]) fun j hj ho => by rw [hφ.2 j hj ho])
theorem given_eqC {mA mB : Party G → Sent G} (h : ∀ i, (mA i).dealing = (X.afterC D 0 1).dealing i
    (Sum.elim (fun y => cell ((X.afterC D 0 1).phase (X.τ i).x y.1) y.2) 0) (X.τ i).x.loose) (j : Party G) :
    X.given D j = (relayC D.t D.L X.g (merge D.t mA mB) j).given :=
  (sum_congr rfl fun i _ => by rw [h]; rfl).trans (sum_merge (D := D) mA mB fun m : Sent G => m.dealing (some j)).symm
theorem third_eqC (hs : (fun p c => if D.L.Shown D.t p c then read3C X D p c else 0) = X.shown D) {mA mB : Party G → Sent G}
    (h1 : ∀ i, (mA i).body.pr = (X.τ i).pr (earlyC X D))
    (h2 : ∀ i x, (mA i).body.ring x = if x.step = 3 then (X.τ i).sentC (earlyC X D) i 0 x else 0)
    (h3 : ∀ i, (mA i).echo = if D.t.to.isSome then some .four else none)
    (h4 : ∀ i p c, D.L.Shown D.t p c → (mA i).body.cells p c = (X.τ i).slots (earlyC X D) i p c) {j : Party G} (hj : j ∈ D.t.old) :
    let r := relayC D.t D.L X.g (merge D.t mA mB) j
    { r with body := { r.body with pr := ∑ i ∈ D.t.old, (X.τ i).pr (earlyC X D), cells := X.shown D }
             held := heldByC X D j, g := X.g0 D } = r := by
  intro r
  have hc : carries D.t (merge D.t mA mB · |>.body) = carryOf X D := by
    funext p
    unfold carries carryOf
    rw [sum_merge (D := D) _ _ fun m : Sent G => m.body.ring (.x p), sum_congr rfl fun i _ => (h2 i _).trans (if_pos rfl)]
  have e1 : ∑ i ∈ D.t.old, (X.τ i).pr (earlyC X D) = r.body.pr :=
    (sum_congr rfl fun i _ => (h1 i).symm).trans (sum_merge (D := D) _ _ fun m : Sent G => m.body.pr).symm
  have e2 : X.shown D = r.body.cells := by
    rw [← hs]
    funext p c
    refine ite_congr rfl (fun h => ?_) fun _ => rfl
    rw [read3C, cellsC, hc, sum_merge (D := D) _ _ fun m : Sent G => m.body.cells p c, sum_congr rfl fun i _ => h4 i p c h]
  have e3 : heldByC X D j = r.held := by
    unfold heldByC
    rw [← hc]
    rfl
  have e4 : X.g0 D = r.g := by
    simp only [r, relayC, merge_old _ _ _ hj, h3, Crew.g0]
    split_ifs <;> simp_all
  rw [e1, e2, e3, e4]
theorem ends_doneC (hS : D.t.old.Nonempty) (out : Results) {hub : (Party G → Sent G) → Party G → Got G} {n : ℕ}
    {σ : Party G → Var → Fq} (e : ∀ j, σ j = sharesC X D j) : Ends D.t hub (n + 1)
      (fun j => pure ⟨σ j, X.given D j, some out, (X.ran D).2.1, X.shown D, (X.ran D).2.2, (X.τ j).x.loose⟩)
      (fun j => pure ⟨0, X.given D j, none, ⟨X.g, saidBy D.t X.g (X.given D), []⟩, 0, [], 0⟩)
      fun j => if j ∈ D.t.old ∪ D.t.new then some (keptOfC X D out j) else none := by
  obtain rfl : σ = sharesC X D := funext e
  exact Ends.ret hS _ _
def openedC (D : Scene G) (x : Party G → FirstDraws G) : Body G :=
  commonC D.t D.L fun i => (merge D.t (fun j => { body.ring := D.first (x j) }) (fun _ => {}) i).body
theorem EvenC.named_eq (h : EvenC X D) {v : Party G → Body G → Fin 192 → Cell → Fq}
    (hv : ∀ j ∈ D.t.old, Cong QK (padOf (v j (openedC D fun i => (X.τ i).x))) (X.τ j).pad) (h16 : .ownE2 ∈ skip → .e2 ∈ skip)
    (h18 : .e4 ∈ skip ∨ .ownE5 ∈ skip → .binds ∈ skip ∧ .claims ∈ skip ∧ .ko ∈ skip ∧ .e6 ∈ skip) :
    honestRunC D X.g (fun j => .mk (naming (v j) ((X.τ j).replayC D j skip (X.c j)).run)) = .pure (outcomeC X D skip) := by
  have hS := h.old
  have hc := coins_eq (X := X) hS
  have hb (j) : (relayC D.t D.L X.g (merge D.t (fun j => { body.ring := fun f => if f.step = 1 then (X.τ j).sentC D j 0 f else 0 })
      fun _ => {}) j).body = openedC D fun i => (X.τ i).x := by
    simp only [step_oneC]
    rfl
  show Ends D.t (relayC D.t D.L X.g) 32 (fun j => .mk (naming (v j) ((X.τ j).replayC D j skip (X.c j)).run))
    (fun j => newcomer j (D.t.to.getD 0)) _
  simp only [newcomer_eq]
  unfold Tape.replayC
  dsimp only
  refine Ends.congr ?_ (fun j _ => congrArg OptionT.run (naming_fly (v j) j 1 _ _)) fun _ _ _ => rfl
  refine h.sends rfl rfl (by omega) (fun _ _ => rfl) _ (fun _ _ => rfl) ?_
  dsimp only
  simp only [hb]
  refine h.keys (A := X.afterC D 0 1) rfl rfl hv (fun _ => rfl)
    (fun j r => { r with given := X.given D j, coin := ((X.coins D).1, r.coin.2) }) (fun j r => { r with given := X.given D j })
    ?_ fun R2 => ?_
  · intro R
    have hg (j) : X.given D j = (R j).given := given_eqC (fun _ => rfl) j
    refine ⟨fun j hj => ?_, fun j _ _ => by rw [hg]⟩
    have : (X.coins D).1 = (R j).coin.1 := by
      rw [hc, relay_coinC hS 0 (fun _ => rfl) (e := .one) (by rw [merge_old _ _ _ hj])]
    rw [hg, this]
  dsimp +instances only
  rw [show ({ X.afterC (X.afterC D 0 1) 0 2 with c1 := (X.coins D).1 } : Scene G) = earlyC X D from rfl]
  refine Ends.pass (fun _ _ => .inr (h.t14)) ?_
  refine Ends.test (fun _ _ => Busy.fly ..) (fun _ _ _ => Busy.lift ..)
    (fun hn => outcome_failC fun hp => hn fun j hj => (hp j hj).1) fun p16 => ?_
  refine h.sends' (A := earlyC X D) rfl rfl (by omega) (fun _ _ => rfl) (fun j r => { r with
      body := { r.body with pr := ∑ i ∈ D.t.old, (X.τ i).pr (earlyC X D), cells := X.shown D }, held := heldByC X D j
      g := X.g0 D }) (fun _ r => { r with g := X.g }) ?_ fun R3 => ?_
  · intro R
    refine ⟨fun j hj => ?_, fun j hj ho => ?_⟩
    · exact third_eqC (h.shown_eq) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ h => if_pos h) hj
    · have : (R j).g = X.g := by simp only [R, relayC, merge_new _ _ _ hj ho, if_true]
      rw [← this]
  dsimp only
  refine Ends.pass (fun _ _ => ?_) ?_
  · by_cases h0 : .ownE2 ∈ skip
    · exact .inl (h16 h0)
    · exact .inr (h.t16 fun j hj => (p16 j hj).resolve_left h0)
  refine h.middle (A := X.afterC (earlyC X D) 0 3) (n := 5) rfl (fun j => shares_eqC rfl rfl rfl j rfl)
    (fun _ _ => Busy.lift ..) (fun _ _ _ => rfl) (fun e => by rw [outcomeC, e]; rfl) fun i => ?_
  rw [show 5 + i = i + 1 + 1 + 1 + 1 + 1 by omega]
  rcases hr : X.ran D with ⟨_ | out, hh, seen⟩
  · have : outcomeC X D skip = fun _ => none := by rw [outcomeC, hr]; rfl
    rw [this]
    exact Ends.stop ⟨_, min'_mem _ hS, rfl⟩ (fun _ _ => .inl rfl) fun _ _ _ => Busy.lift ..
  obtain rfl : hh = (X.ran D).2.1 := by rw [hr]
  obtain rfl : seen = (X.ran D).2.2 := by rw [hr]
  dsimp +instances only
  refine Ends.opening (X.c (D.t.old.min' hS) 1) (fun j hj => relay_coinC hS 1 (fun _ => rfl) (e := .two)
    (by rw [merge_old _ _ _ hj])) ?_
  rw [show (X.c (D.t.old.min' hS) 1).2.1 = (X.coins D).2.1 by rw [hc]]
  have hl : lanedC X D = _ := rfl
  conv at hl => rhs; unfold lanedC; dsimp only
  rw [← hl]
  refine Ends.test (fun _ _ => Busy.fly ..) (fun _ _ _ => Busy.lift ..)
    (fun hn => outcome_failC fun hp => hn fun j hj => (hp j hj).2.1) fun p15 => ?_
  refine h.sends (A := lanedC X D) rfl rfl (by omega) (fun _ _ => rfl) _ (fun _ _ => rfl) ?_
  rw [← late_eqC]
  dsimp +instances only
  refine Ends.opening (X.c (D.t.old.min' hS) 2) (fun j hj => relay_coinC hS 2 (fun _ => rfl) (e := .three)
    (by rw [merge_old _ _ _ hj])) ?_
  rw [show challenge (X.c (D.t.old.min' hS) 2).2.2 = chal X D by rw [chal, hc]]
  refine Ends.test (fun _ _ => Busy.guard (Busy.fly ..)) (fun _ _ _ => Busy.lift ..)
    (fun hn => outcome_failC fun hp => hn fun j hj => (hp j hj).2.2.1) fun p17 => ?_
  refine Ends.test (fun _ _ => Busy.fly ..) (fun _ _ _ => Busy.lift ..)
    (fun hn => outcome_failC fun hp => hn fun j hj => (hp j hj).2.2.2) fun p18 => ?_
  refine h.sends (A := X.lateC D) rfl rfl (fun _ => rfl) (fun _ _ => rfl) _ (fun _ _ => rfl) ?_
  rw [show X.afterC (X.lateC D) (chal X D) 8 = lastC X D from rfl]
  dsimp only
  have h89 : (.binds ∈ skip ∧ .claims ∈ skip ∧ .ko ∈ skip ∧ .e6 ∈ skip) ∨ (lastC X D).E5 (chal X D) ∧
      (lastC X D).E6 (∑ j ∈ D.t.old, (X.τ j).pr (earlyC X D)) := by
    by_cases h0 : .e4 ∈ skip ∨ .ownE5 ∈ skip
    · exact .inl (h18 h0)
    · exact .inr (h.t18 fun j hj => ⟨(p17 j hj).resolve_left fun e => h0 (.inl e), (p18 j hj).resolve_left fun e => h0 (.inr e)⟩)
  have hb : Test.binds ∈ skip ∨ _ := h89.imp (·.1) (·.1.1)
  have hc : Test.claims ∈ skip ∨ _ := h89.imp (·.2.1) (·.1.2.1)
  have hk : Test.ko ∈ skip ∨ _ := h89.imp (·.2.2.1) (·.1.2.2)
  have h19 : Test.e6 ∈ skip ∨ _ := h89.imp (·.2.2.2) (·.2)
  simp only [guard, hb, hc, hk, h19, h.t20, or_true, if_true, pure_bind]
  have : outcomeC X D skip = fun j => if j ∈ D.t.old ∪ D.t.new then some (keptOfC X D out j) else none := by
    rw [outcomeC, show (X.ran D).1 = some out by rw [hr]]
    exact if_pos fun j hj => ⟨p16 j hj, p15 j hj, p17 j hj, p18 j hj⟩
  rw [this]
  refine ends_doneC hS out fun j => ?_
  refine shares_eqC (A := X.afterC D 0 1) (B := X.afterC (earlyC X D) 0 3) ?_ ?_ ?_ j ?_ <;> rfl
theorem FairC.calm_eq (h : FairC X D) (h16 : .ownE2 ∈ skip → .e2 ∈ skip)
    (h18 : .e4 ∈ skip ∨ .ownE5 ∈ skip → .binds ∈ skip ∧ .claims ∈ skip ∧ .ko ∈ skip ∧ .e6 ∈ skip) :
    honestRunC D X.g (fun j => (X.τ j).replayC D j skip (X.c j)) = .pure (outcomeC X D skip) := by
  refine Eq.trans ?_ (h.even.named_eq (v := fun _ _ => 0) (fun j hj => ?_) h16 h18)
  swap
  · rw [padOf_zero, (h.ranged j hj).pad]
    exact Cong.refl _ _
  let m (j : Party G) : Sent G :=
    if j ∈ D.t.old then { body.ring := fun f => if f.step = 1 then (X.τ j).sentC D j 0 f else 0 } else {}
  have hk (j) : ∃ k, upTo (if j ∈ D.t.old then (X.τ j).replayC D j skip (X.c j) else newcomer j (D.t.to.getD 0)).run =
      pure (.inr (m j, k)) := by
    simp only [m]
    split_ifs
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  choose k hk using hk
  have h0 (j) : (relayC D.t D.L X.g (fun i => if i ∈ D.t.old ∪ D.t.new then m i else {}) j).held = 0 := by
    funext p c
    have e : ∑ i ∈ D.t.old, (if i ∈ D.t.old ∪ D.t.new then m i else {}).body.ring (.x p) = 0 :=
      sum_eq_zero fun i hi => by
        rw [if_pos (mem_union_left _ hi)]
        simp only [m, if_pos hi]
        exact if_neg (by simp [Field.step])
    show (if _ then ((co (onCo _ _) c : ℤ) : Fq) else 0) = 0
    rw [e, co_onCo, if_pos c.2, co_zero]
    simp [MirroredPick.carry]
  refine (lawD_together_fly _ _ _ _ m k fun j _ => hk j).trans (Eq.trans ?_ (lawD_together_fly _ _ _ _ m
    (fun j r => if j ∈ D.t.old then k j { r with held := 0 } else k j r) fun j _ => ?_).symm)
  · refine congrArg (fun p => lawD false (together _ _ _ p)) (funext fun j => ?_)
    split_ifs
    · exact congrArg (fun x => k j { relayC D.t D.L X.g (fun i => if i ∈ D.t.old ∪ D.t.new then m i else {}) j with held := x })
        (h0 j)
    all_goals rfl
  · have := hk j
    by_cases hj : j ∈ D.t.old
    · simp only [if_pos hj] at this ⊢
      exact upTo_naming _ this
    · simp only [if_neg hj] at this ⊢
      exact this
end MoulinUnaided.Engine.Witness.Calm
