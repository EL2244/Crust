import Block.Engine.Proof.Witness.CalmMid
import Block.Engine.Proof.Witness.CopyMember
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (cell_zero co_onCo co_zero ext_co)
export MoulinUnaided.Engine (Witness.Test.binds Witness.Test.claims Witness.Test.e6 Witness.Test.ko)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Calm
open Classical Finset
variable {G : Setup} (X : Crew G) (D : Scene G) (skip : Set Test)

def Pass (j : Party G) : Prop := (.ownE2 ∈ skip ∨ E2 D.L.block 1 ((X.τ j).pr (early X D))) ∧
  (.e3 ∈ skip ∨ (X.τ j).E3 (laned X D)) ∧ (.e4 ∈ skip ∨ (X.τ j).E4 (chal X D)) ∧ (.ownE5 ∈ skip ∨ (X.late D).Binds {j} 1 (chal X D)
    ((X.τ j).sent (X.late D) j (chal X D)) ((X.τ j).z (chal X D)))
def keptOf (out : Results) (j : Party G) : Kept G :=
  if j ∈ D.t.old then ⟨shares X D j, X.given D j, some out, (X.ran D).2.1, X.shown D, (X.ran D).2.2, (X.τ j).x.loose,
    (X.coins D).1.2⟩
  else ⟨0, X.given D j, none, ⟨X.g, saidBy D.t X.g (X.given D), []⟩, 0, [], 0, 0⟩
def outcome : Party G → Option (Kept G) := (X.ran D).1.elim (fun _ => none) fun out =>
  if ∀ j ∈ D.t.old, Pass X D skip j then fun j => if j ∈ D.t.old ∪ D.t.new then some (keptOf X D out j) else none
  else fun _ => none
variable {X D skip}
theorem outcome_fail (h : ¬ ∀ j ∈ D.t.old, Pass X D skip j) : outcome X D skip = fun _ => none := by
  unfold outcome
  cases (X.ran D).1 with
  | none => rfl
  | some out => exact if_neg h
theorem relay_coin (hS : D.t.old.Nonempty) {mA mB : Party G → Sent G} (i : Fin 3) (hm : ∀ j, (mA j).coin = some (X.c j i))
    {j : Party G} {e : Echo} (he : (merge D.t mA mB j).echo = some e) :
    (relay D.t D.L X.g (merge D.t mA mB) j).coin = X.c (D.t.old.min' hS) i := by
  have hh : (D.t.old.sort (· ≤ ·)).head? = some (D.t.old.min' hS) := by
    rw [min'_eq_sorted_zero, List.head?_eq_getElem?, List.getElem?_eq_getElem]
  simp only [relay, he, hh, Option.bind_some, merge_old _ _ _ (min'_mem _ hS), hm, Option.getD_some]
theorem coins_eq (hS : D.t.old.Nonempty) : X.coins D =
    ((X.c (D.t.old.min' hS) 0).1, (X.c (D.t.old.min' hS) 1).2.1, (X.c (D.t.old.min' hS) 2).2.2) := by
  have hh : (D.t.old.sort (· ≤ ·)).head? = some (D.t.old.min' hS) := by
    rw [min'_eq_sorted_zero, List.head?_eq_getElem?, List.getElem?_eq_getElem]
  rw [Crew.coins, hh]
  rfl
def heldBy (X : Crew G) (D : Scene G) (j : Party G) (p : Fin 728) (c : Cell) : Fq :=
  if p.val % #D.t.old = #{i ∈ D.t.old | i < j} ∧ ¬ D.L.Shown D.t p c then read3 X D p c else 0
theorem shares_eq {A B : Scene G} (hA : A.s = D.s) (ht : B.t = D.t) (hL : B.L = D.L) (j : Party G) {r : Got G}
    (hr : r.held = heldBy X D j) : (Sum.elim (Sum.elim (fun y => cell (A.phase (X.τ j).x y.1) y.2)
      (0 : Fin 728 × Cell → Fq) ∘ Sum.inl) fun y => B.back j r y - cell ((X.τ j).hm B y.1) y.2 : Var → Fq) = shares X D j := by
  funext v
  rcases v with x | ⟨p, c⟩
  · rw [shares_inl, Sum.elim_inl, Function.comp_apply, Sum.elim_inl, Scene.phase, Scene.phase, hA]
  · rw [shares_inr, Sum.elim_inr, Scene.back, hr, heldBy, hm_congr _ ht hL, Scene.T, ht, hL]
    dsimp only
    split_ifs <;> rfl
theorem Even.sends' (h : Even X D) {α : Type} {n : ℕ} {K : Party G → Option α} {A : Scene G} (hs : A.s = D.s) (ht : A.t = D.t)
    {s : ℕ} {γ : O} (hγ : s = 8 → γ = chal X D) {mA mB : Party G → Sent G} {f : Party G → Got G × Scene G → Steps G α}
    {g : Party G → Got G → Steps G α} (hm : ∀ j x, (mA j).body.ring x = if x.step = s then (X.τ j).sent A j γ x else 0)
    (φ ψ : Party G → Got G → Got G) (hφ : let R := relay D.t D.L X.g (merge D.t mA mB)
      (∀ j ∈ D.t.old, φ j (R j) = R j) ∧ ∀ j ∈ D.t.new, j ∉ D.t.old → ψ j (R j) = R j)
    (H : ∀ R : Party G → Got G, Ends D.t (relay D.t D.L X.g) n (fun j => f j (φ j (R j), X.after A γ s))
      (fun j => g j (ψ j (R j))) K) :
    Ends D.t (relay D.t D.L X.g) (n + 1) (fun j => A.exchange j s (mA j) >>= f j) (fun j => send (mB j) >>= g j) K :=
  h.sends hs ht hγ hm _ (fun _ _ => rfl) ((H _).congr (fun j hj => by rw [hφ.1 j hj]) fun j hj ho => by rw [hφ.2 j hj ho])
theorem sum_merge {β : Type} [AddCommMonoid β] (mA mB : Party G → Sent G) (p : Sent G → β) :
    ∑ i ∈ D.t.old, p (merge D.t mA mB i) = ∑ i ∈ D.t.old, p (mA i) :=
  sum_congr rfl fun i hi => by rw [merge_old _ _ _ hi]
theorem given_eq {mA mB : Party G → Sent G} (h : ∀ i, (mA i).dealing = (X.after D 0 1).dealing i
    (Sum.elim (fun y => cell ((X.after D 0 1).phase (X.τ i).x y.1) y.2) 0) (X.τ i).x.loose) (j : Party G) :
    X.given D j = (relay D.t D.L X.g (merge D.t mA mB) j).given :=
  (sum_congr rfl fun i _ => by rw [h]; rfl).trans (sum_merge (D := D) mA mB fun m : Sent G => m.dealing (some j)).symm
theorem third_eq (hs : (fun p c => if D.L.Shown D.t p c then read3 X D p c else 0) = X.shown D) {mA mB : Party G → Sent G}
    (h1 : ∀ i, (mA i).body.pr = (X.τ i).pr (early X D))
    (h2 : ∀ i x, (mA i).body.ring x = if x.step = 3 then (X.τ i).sent (early X D) i 0 x else 0)
    (h3 : ∀ i, (mA i).echo = if D.t.to.isSome then some .four else none) {j : Party G} (hj : j ∈ D.t.old) :
    let r := relay D.t D.L X.g (merge D.t mA mB) j
    { r with body := { r.body with pr := ∑ i ∈ D.t.old, (X.τ i).pr (early X D), cells := X.shown D }
             held := heldBy X D j, g := X.g0 D } = r := by
  intro r
  have hc : cells D.t (merge D.t mA mB · |>.body) = read3 X D := by
    funext p
    unfold cells read3
    rw [sum_merge (D := D) _ _ fun m : Sent G => m.body.ring (.x p), sum_congr rfl fun i _ => (h2 i _).trans (if_pos rfl)]
  have e1 : ∑ i ∈ D.t.old, (X.τ i).pr (early X D) = r.body.pr :=
    (sum_congr rfl fun i _ => (h1 i).symm).trans (sum_merge (D := D) _ _ fun m : Sent G => m.body.pr).symm
  have e2 : X.shown D = r.body.cells := by
    rw [← hs, ← hc]
    rfl
  have e3 : heldBy X D j = r.held := by
    unfold heldBy
    rw [← hc]
    rfl
  have e4 : X.g0 D = r.g := by
    simp only [r, relay, merge_old _ _ _ hj, h3, Crew.g0]
    split_ifs <;> simp_all
  rw [e1, e2, e3, e4]
theorem ends_done (hS : D.t.old.Nonempty) (out : Results) {hub : (Party G → Sent G) → Party G → Got G} {n : ℕ}
    {σ : Party G → Var → Fq} (e : ∀ j, σ j = shares X D j) : Ends D.t hub (n + 1)
      (fun j => pure ⟨σ j, X.given D j, some out, (X.ran D).2.1, X.shown D, (X.ran D).2.2, (X.τ j).x.loose, (X.coins D).1.2⟩)
      (fun j => pure ⟨0, X.given D j, none, ⟨X.g, saidBy D.t X.g (X.given D), []⟩, 0, [], 0, 0⟩)
      fun j => if j ∈ D.t.old ∪ D.t.new then some (keptOf X D out j) else none := by
  obtain rfl : σ = shares X D := funext e
  exact Ends.ret hS _ _
def opened (D : Scene G) (x : Party G → FirstDraws G) : Body G :=
  common D.t D.L fun i => (merge D.t (fun j => { body.ring := D.first (x j) }) (fun _ => {}) i).body
theorem naming_fly {α : Type} (v : Body G → Fin 728 → Cell → Fq) (j : Party G) (n : ℕ) (m : Sent G)
    (f : Got G × Scene G → Steps G α) : (OptionT.mk (naming v (D.exchange j n m >>= f).run) : Steps G α) =
      D.exchange j n m >>= fun r => f ({ r.1 with held := v r.1.body }, r.2) := by
  apply OptionT.ext
  show naming v (D.exchange j n m >>= f).run = _
  rw [run_fly, run_fly]
  rfl
theorem Even.named_eq (h : Even X D) {v : Party G → Body G → Fin 728 → Cell → Fq}
    (hv : ∀ j ∈ D.t.old, Cong QK (padOf (v j (opened D fun i => (X.τ i).x))) (X.τ j).pad) (h16 : .ownE2 ∈ skip → .e2 ∈ skip)
    (h18 : .e4 ∈ skip ∨ .ownE5 ∈ skip → .binds ∈ skip ∧ .claims ∈ skip ∧ .ko ∈ skip ∧ .e6 ∈ skip) :
    honestRun D X.g (fun j => .mk (naming (v j) ((X.τ j).replay D j skip (X.c j)).run)) = .pure (outcome X D skip) := by
  have hS := h.old
  have hc := coins_eq (X := X) hS
  have hb (j) : (relay D.t D.L X.g (merge D.t (fun j => { body.ring := fun f => if f.step = 1 then (X.τ j).sent D j 0 f else 0 })
      fun _ => {}) j).body = opened D fun i => (X.τ i).x := by
    simp only [step_one]
    rfl
  show Ends D.t (relay D.t D.L X.g) 32 (fun j => .mk (naming (v j) ((X.τ j).replay D j skip (X.c j)).run))
    (fun j => newcomer j (D.t.to.getD 0)) _
  simp only [newcomer_eq]
  unfold Tape.replay
  dsimp only
  refine Ends.congr ?_ (fun j _ => congrArg OptionT.run (naming_fly (v j) j 1 _ _)) fun _ _ _ => rfl
  refine h.sends rfl rfl (by omega) (fun _ _ => rfl) _ (fun _ _ => rfl) ?_
  dsimp only
  simp only [hb]
  refine h.keys (A := X.after D 0 1) rfl rfl hv (fun _ => rfl)
    (fun j r => { r with given := X.given D j, coin := ((X.coins D).1, r.coin.2) }) (fun j r => { r with given := X.given D j })
    ?_ fun R2 => ?_
  · intro R
    have hg (j) : X.given D j = (R j).given := given_eq (fun _ => rfl) j
    refine ⟨fun j hj => ?_, fun j _ _ => by rw [hg]⟩
    have : (X.coins D).1 = (R j).coin.1 := by
      rw [hc, relay_coin hS 0 (fun _ => rfl) (e := .one) (by rw [merge_old _ _ _ hj])]
    rw [hg, this]
  dsimp +instances only
  rw [show ({ X.after (X.after D 0 1) 0 2 with c1 := (X.coins D).1 } : Scene G) = early X D from rfl]
  refine Ends.pass (fun _ _ => .inr (h.t14)) ?_
  refine Ends.test (fun _ _ => Busy.fly ..) (fun _ _ _ => Busy.lift ..)
    (fun hn => outcome_fail fun hp => hn fun j hj => (hp j hj).1) fun p16 => ?_
  refine h.sends' (A := early X D) rfl rfl (by omega) (fun _ _ => rfl) (fun j r => { r with
      body := { r.body with pr := ∑ i ∈ D.t.old, (X.τ i).pr (early X D), cells := X.shown D }, held := heldBy X D j
      g := X.g0 D }) (fun _ r => { r with g := X.g }) ?_ fun R3 => ?_
  · intro R
    refine ⟨fun j hj => ?_, fun j hj ho => ?_⟩
    · exact third_eq (h.shown_eq) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hj
    · have : (R j).g = X.g := by simp only [R, relay, merge_new _ _ _ hj ho, if_true]
      rw [← this]
  dsimp only
  refine Ends.pass (fun _ _ => ?_) ?_
  · by_cases h0 : .ownE2 ∈ skip
    · exact .inl (h16 h0)
    · exact .inr (h.t16 fun j hj => (p16 j hj).resolve_left h0)
  refine h.middle (A := X.after (early X D) 0 3) (n := 13) rfl (fun j => shares_eq rfl rfl rfl j rfl)
    (fun _ _ => Busy.lift ..) (fun _ _ _ => rfl) (fun e => by rw [outcome, e]; rfl) fun i => ?_
  rw [show 13 + i = 8 + i + 1 + 1 + 1 + 1 + 1 by omega]
  rcases hr : X.ran D with ⟨_ | out, hh, seen⟩
  · have : outcome X D skip = fun _ => none := by rw [outcome, hr]; rfl
    rw [this]
    exact Ends.stop ⟨_, min'_mem _ hS, rfl⟩ (fun _ _ => .inl rfl) fun _ _ _ => Busy.lift ..
  obtain rfl : hh = (X.ran D).2.1 := by rw [hr]
  obtain rfl : seen = (X.ran D).2.2 := by rw [hr]
  dsimp +instances only
  refine Ends.opening (X.c (D.t.old.min' hS) 1) (fun j hj => relay_coin hS 1 (fun _ => rfl) (e := .two)
    (by rw [merge_old _ _ _ hj])) ?_
  rw [show (X.c (D.t.old.min' hS) 1).2.1 = (X.coins D).2.1 by rw [hc]]
  have hl : laned X D = _ := rfl
  conv at hl => rhs; unfold laned; dsimp only
  rw [← hl]
  refine Ends.test (fun _ _ => Busy.fly ..) (fun _ _ _ => Busy.lift ..)
    (fun hn => outcome_fail fun hp => hn fun j hj => (hp j hj).2.1) fun p15 => ?_
  refine h.sends (A := laned X D) rfl rfl (by omega) (fun _ _ => rfl) _ (fun _ _ => rfl) ?_
  rw [← late_eq]
  dsimp +instances only
  refine Ends.opening (X.c (D.t.old.min' hS) 2) (fun j hj => relay_coin hS 2 (fun _ => rfl) (e := .three)
    (by rw [merge_old _ _ _ hj])) ?_
  rw [show challenge (X.c (D.t.old.min' hS) 2).2.2 = chal X D by rw [chal, hc]]
  refine Ends.test (fun _ _ => Busy.guard (Busy.fly ..)) (fun _ _ _ => Busy.lift ..)
    (fun hn => outcome_fail fun hp => hn fun j hj => (hp j hj).2.2.1) fun p17 => ?_
  refine Ends.test (fun _ _ => Busy.fly ..) (fun _ _ _ => Busy.lift ..)
    (fun hn => outcome_fail fun hp => hn fun j hj => (hp j hj).2.2.2) fun p18 => ?_
  refine h.sends (A := X.late D) rfl rfl (fun _ => rfl) (fun _ _ => rfl) _ (fun _ _ => rfl) ?_
  rw [show X.after (X.late D) (chal X D) 8 = last X D from rfl]
  dsimp only
  have h89 : (.binds ∈ skip ∧ .claims ∈ skip ∧ .ko ∈ skip ∧ .e6 ∈ skip) ∨ (last X D).E5 (chal X D) ∧
      (last X D).E6 (∑ j ∈ D.t.old, (X.τ j).pr (early X D)) := by
    by_cases h0 : .e4 ∈ skip ∨ .ownE5 ∈ skip
    · exact .inl (h18 h0)
    · exact .inr (h.t18 fun j hj => ⟨(p17 j hj).resolve_left fun e => h0 (.inl e), (p18 j hj).resolve_left fun e => h0 (.inr e)⟩)
  have hb : Test.binds ∈ skip ∨ _ := h89.imp (·.1) (·.1.1)
  have hc : Test.claims ∈ skip ∨ _ := h89.imp (·.2.1) (·.1.2.1)
  have hk : Test.ko ∈ skip ∨ _ := h89.imp (·.2.2.1) (·.1.2.2)
  have h19 : Test.e6 ∈ skip ∨ _ := h89.imp (·.2.2.2) (·.2)
  simp only [guard, hb, hc, hk, h19, h.t20, or_true, if_true, pure_bind]
  have : outcome X D skip = fun j => if j ∈ D.t.old ∪ D.t.new then some (keptOf X D out j) else none := by
    rw [outcome, show (X.ran D).1 = some out by rw [hr]]
    exact if_pos fun j hj => ⟨p16 j hj, p15 j hj, p17 j hj, p18 j hj⟩
  rw [this]
  refine ends_done hS out fun j => ?_
  refine shares_eq (A := X.after D 0 1) (B := X.after (early X D) 0 3) ?_ ?_ ?_ j ?_ <;> rfl
theorem upTo_naming {α : Type} (v : Body G → Fin 728 → Cell → Fq) {p : PartyProg G α} {m k} (h : upTo p = pure (.inr (m, k))) :
    upTo (naming v p) = pure (.inr (m, fun r => k { r with held := v r.body })) := by
  rcases p with a | ⟨n, k'⟩ | ⟨l | m', k'⟩ <;> cases h
  rfl
theorem Fair.calm_eq (h : Fair X D) (h16 : .ownE2 ∈ skip → .e2 ∈ skip)
    (h18 : .e4 ∈ skip ∨ .ownE5 ∈ skip → .binds ∈ skip ∧ .claims ∈ skip ∧ .ko ∈ skip ∧ .e6 ∈ skip) :
    honestRun D X.g (fun j => (X.τ j).replay D j skip (X.c j)) = .pure (outcome X D skip) := by
  refine Eq.trans ?_ (h.even.named_eq (v := fun _ _ => 0) (fun j hj => ?_) h16 h18)
  swap
  · rw [padOf_zero, (h.ranged j hj).pad]
    exact Cong.refl _ _
  let m (j : Party G) : Sent G :=
    if j ∈ D.t.old then { body.ring := fun f => if f.step = 1 then (X.τ j).sent D j 0 f else 0 } else {}
  have hk (j) : ∃ k, upTo (if j ∈ D.t.old then (X.τ j).replay D j skip (X.c j) else newcomer j (D.t.to.getD 0)).run =
      pure (.inr (m j, k)) := by
    simp only [m]
    split_ifs
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  choose k hk using hk
  have h0 (j) : (relay D.t D.L X.g (fun i => if i ∈ D.t.old ∪ D.t.new then m i else {}) j).held = 0 := by
    funext p c
    have e : ∑ i ∈ D.t.old, (if i ∈ D.t.old ∪ D.t.new then m i else {}).body.ring (.x p) = 0 :=
      sum_eq_zero fun i hi => by
        rw [if_pos (mem_union_left _ hi)]
        simp only [m, if_pos hi]
        exact if_neg (by simp [Field.step])
    have z : products #D.t.old 0 = 0 := ext_co fun i hi => by
      rw [products, co_onCo, if_pos hi, co_zero, mul_zero, rnd, mul_zero, zero_add,
        Int.ediv_eq_zero_of_lt (by positivity) (by have : (0 : ℤ) < 2 ^ (40 + Nat.size (15 * #D.t.old)) := by positivity
                                                   omega), zero_mul]
    show (if _ then cell (products _ _) c else 0) = 0
    rw [e, z, cell_zero, ite_self]
  refine (lawD_together_fly _ _ _ _ m k fun j _ => hk j).trans (Eq.trans ?_ (lawD_together_fly _ _ _ _ m
    (fun j r => if j ∈ D.t.old then k j { r with held := 0 } else k j r) fun j _ => ?_).symm)
  · refine congrArg (fun p => lawD false (together _ _ _ p)) (funext fun j => ?_)
    split_ifs
    · exact congrArg (fun x => k j { relay D.t D.L X.g (fun i => if i ∈ D.t.old ∪ D.t.new then m i else {}) j with held := x })
        (h0 j)
    all_goals rfl
  · have := hk j
    by_cases hj : j ∈ D.t.old
    · simp only [if_pos hj] at this ⊢
      exact upTo_naming _ this
    · simp only [if_neg hj] at this ⊢
      exact this
end MoulinBlock.Engine.Witness.Calm
