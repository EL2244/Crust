import GyreHelped.Engine.Witness.Relay.Defs
import GyreHelped.Engine.Proof.Hide.Walk
/-! # The relay takes all helpers through their plan

Let each helper's plan be one plan on polynomials read at its point, wherever its tapes hold what was dealt (`Twin`), and let that plan
pass on true inputs (`Flow`). Then the relay takes every honest helper to the pass (`Seats.drive`): what the helpers send of a show
is its value at their points less covers with zero lanes, so the lanes through all of them are the true lanes; their lists are points of
polynomials that fit, so each accepts; and each reads the coin that the coordinator read. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Finset hiding image

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {α β γ 𝕋 : Type}
variable {O : Fix p L} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {w : Own p L} {ω : Table p L} {C : Crew p L κ}

theorem must_ask {st : Step p} {n : PId} {s : State p L} {Φ : List (List Fq) → State p L → Prop} :
    Must O H E sl ω (st.ask n) s Φ ↔ Goes O (stepOn E sl ω st n s) fun y => Φ y.1 y.2 := by cases st <;> rfl
theorem Own.tab_honest {j : Fin p.M} (h : j ∉ p.Ch) : w.tab ω (.inl j) = ω := if_neg h
theorem Own.tab_bad {j : Fin p.M} (h : j ∈ p.Ch) : w.tab ω (.inl j) = w.ω := if_pos h

/-- How the state holds the processes of a crew: their list, their numbers, the node at which a process stands, what it sends at a
dealing and at an echo, its entries in the log, a relation that its steps keep, a fact that a sealed list makes, and a fact that an
echo makes. -/
structure Seats (C : Crew p L κ) (α : Type) where
  (get : State p L → List (Proc p κ)) (mk' : ℕ → PId) (idx : Fin p.M → ℕ) (node : Table p L → Proc p κ → Plan κ Fq α)
  (dealOut : Table p L → Proc p κ → Fin p.M → (Role p → ℕ → Fq) → Deal.Count → List (List Fq))
  (echoOut : Table p L → Proc p κ → List (List Fq)) (echo : List (Input κ) → Said p) (sealOf : List (Input κ) → List Fq → Said p)
  (Keeps : State p L → State p L → Prop) (B : State p L → Prop) (Last : Table p L → Fin p.M → Proc p κ → State p L → Prop)

namespace Seats
variable (F : Seats C α)
/-- One step sets process `n` and keeps the rest. -/
def To (s : State p L) (n : ℕ) (x : Proc p κ) (s' : State p L) : Prop :=
  F.get s' = (F.get s).set n x ∧ F.Keeps s s' ∧ ∀ e ∈ s.said, e ∈ s'.said
/-- Steps of the honest helpers keep the rest. -/
def On (s s' : State p L) : Prop := F.Keeps s s' ∧ (∀ e ∈ s.said, e ∈ s'.said) ∧
  ∀ n, (∀ j, j ∉ p.Ch → F.idx j ≠ n) → (F.get s')[n]? = (F.get s)[n]?
/-- The honest helpers' processes are those of the record. -/
def Holds (w : Own p L) (s : State p L) (D : Desk p κ) : Prop := ∀ j, j ∉ p.Ch → (F.get s)[F.idx j]? = some (C.proc w D j)

variable (E sl w) in
/-- What the steps of a helper's process do, on any table and any answers. -/
structure Steps : Prop where
  pid : ∀ j, C.pid j = F.mk' (F.idx j)
  inj : ∀ i j, i ∉ p.Ch → j ∉ p.Ch → F.idx i = F.idx j → i = j
  alone : ∀ x, (C.alone x).1 = F.mk' 0 ∧ (F.get (C.alone x).2)[0]? = some x
  refl : ∀ s, F.Keeps s s
  trans : ∀ s s' s'', F.Keeps s s' → F.Keeps s' s'' → F.Keeps s s''
  keepB : ∀ s s', F.Keeps s s' → F.B s → F.B s'
  keepLast : ∀ ω j x s s', (∀ e ∈ s.said, e ∈ s'.said) → F.Last ω j x s → F.Last ω j x s'
  deal : ∀ O ω s n D j nm r c k, (F.get s)[n]? = some (C.proc w D j) → F.node ω (C.proc w D j) = .deal r c k →
    Goes O (stepOn E sl ω (.deal nm) (F.mk' n) s) fun y => y.1 = F.dealOut ω (C.proc w D j) j nm ⟨r, c⟩ ∧
      F.To s n { C.proc w D j with view := D.V ++ [.dealt], dealNamed := (C.proc w D j).dealNamed ++ [nm], counts := D.cs ++ [⟨r, c⟩] } y.2
  take : ∀ O ω s n D j nm got k, (F.get s)[n]? = some (C.proc w D j) → F.node ω (C.proc w D j) = .take k →
    Goes O (stepOn E sl ω (.take nm got) (F.mk' n) s) fun y => F.To s n
      { C.proc w D j with view := D.V ++ [.taken], takeNamed := (C.proc w D j).takeNamed ++ [nm], got := (C.proc w D j).got ++ [got] } y.2
  sendShow : ∀ O ω s n D j v k, (F.get s)[n]? = some (C.proc w D j) → F.node ω (C.proc w D j) = .show v k →
    Goes O (stepOn E sl ω .send (F.mk' n) s) fun y => y.1 = [v.mapIdx fun i y =>
      y.value - ((C.proc w D j).held ω C.dealing D.V (takesIn D.V - 1)).2 (coversUsed D.V + i)] ∧ F.To s n (C.proc w D j) y.2
  shown : ∀ O ω s n D j v k (o : List (Fin κ → Fq)), (F.get s)[n]? = some (C.proc w D j) → F.node ω (C.proc w D j) = .show v k →
    o.length = v.length → Goes O (stepOn E sl ω (.shown (o.map List.ofFn)) (F.mk' n) s) fun y =>
      F.To s n (C.proc w (D.next (.shown o)) j) y.2
  say : ∀ O ω s n D j k, (F.get s)[n]? = some (C.proc w D j) → F.node ω (C.proc w D j) = .echo k →
    Goes O (stepOn E sl ω .echo (F.mk' n) s) fun y => y.1 = F.echoOut ω (C.proc w D j) ∧ F.To s n (C.proc w D j) y.2 ∧
      (j, F.echo D.V) ∈ y.2.said ∧ F.Last ω j (C.proc w D j) y.2
  pass : ∀ O ω s n D j k, (F.get s)[n]? = some (C.proc w D j) → F.node ω (C.proc w D j) = .echo k →
    (∀ a, a ∉ p.Ch → (a, F.echo D.V) ∈ s.said) →
    Goes O (stepOn E sl ω .pass (F.mk' n) s) fun y => F.To s n (C.proc w (D.next .echoed) j) y.2
  sendList : ∀ O ω s n D j v k, (F.get s)[n]? = some (C.proc w D j) → F.node ω (C.proc w D j) = .list v k →
    Goes O (stepOn E sl ω .send (F.mk' n) s) fun y => y.1 = [v.map (·.1)] ∧ F.To s n (C.proc w D j) y.2
  lists : ∀ O ω s n D j v k Ls, (F.get s)[n]? = some (C.proc w D j) → F.node ω (C.proc w D j) = .list v k → Opens j v Ls →
    Goes O (stepOn E sl ω (.lists Ls) (F.mk' n) s) fun y => F.To s n (C.proc w (D.next (.listed (polysOf p.M v.length Ls))) j) y.2
  toss : ∀ O ω s n D j t k, (F.get s)[n]? = some (C.proc w D j) → F.node ω (C.proc w D j) = .coin t k →
    Goes O (stepOn E sl ω .toss (F.mk' n) s) fun y =>
      F.To s n (C.proc w (D.next (.coin (O (.coin (C.coinIn (Input.hashed D.V) t))))) j) y.2
  sendSealed : ∀ O ω s n D j v k, (F.get s)[n]? = some (C.proc w D j) → F.node ω (C.proc w D j) = .sealed v k →
    Goes O (stepOn E sl ω .send (F.mk' n) s) fun y => y.1 = [v.map (·.1)] ∧ F.To s n (C.proc w D j) y.2 ∧
      (j, F.sealOf D.V (v.map (·.1))) ∈ y.2.said ∧ F.B y.2
  sealed : ∀ O ω s n D j v k Ls, (F.get s)[n]? = some (C.proc w D j) → F.node ω (C.proc w D j) = .sealed v k → Opens j v Ls →
    (∀ a, a ∉ p.Ch → (a, F.sealOf D.V (Ls a)) ∈ s.said) →
    Goes O (stepOn E sl ω (.sealed Ls) (F.mk' n) s) fun y => F.To s n (C.proc w (D.next (.sealed (polysOf p.M v.length Ls))) j) y.2

variable {F} (hF : F.Steps E sl w)
include hF
theorem Steps.on_refl (s : State p L) : F.On s s := ⟨hF.refl s, fun _ h => h, fun _ _ => rfl⟩
theorem Steps.on_trans {s s' s'' : State p L} (h : F.On s s') (h' : F.On s' s'') : F.On s s'' :=
  ⟨hF.trans _ _ _ h.1 h'.1, fun e he => h'.2.1 e (h.2.1 e he), fun n hn => (h'.2.2 n hn).trans (h.2.2 n hn)⟩

/-- One step of each honest helper, in turn. -/
theorem Steps.all {s : State p L} {D D' : Desk p κ} (hs : F.Holds w s D) (c : Fin p.M → List (List Fq)) (st : Fin p.M → Step p)
    (R : Fin p.M → List (List Fq) → Prop) (Q : Fin p.M → State p L → Prop) (hQ : ∀ j s₁ s₂, F.On s₁ s₂ → Q j s₁ → Q j s₂)
    (hc : ∀ j ∈ p.Ch, R j (c j))
    (h : ∀ j, j ∉ p.Ch → ∀ s₁, F.On s s₁ → (F.get s₁)[F.idx j]? = some (C.proc w D j) →
      Goes O (stepOn E sl ω (st j) (F.mk' (F.idx j)) s₁) fun y => R j y.1 ∧ F.To s₁ (F.idx j) (C.proc w D' j) y.2 ∧ Q j y.2) :
    Must O H E sl ω (each p.M fun j => if j ∈ p.Ch then pure (c j) else (st j).ask (C.pid j)) s fun ys s' =>
      (∀ j, R j (ys j)) ∧ F.On s s' ∧ F.Holds w s' D' ∧ ∀ j, j ∉ p.Ch → Q j s' := by
  refine (must_each (fun m s₁ => F.On s s₁ ∧ ∀ j : Fin p.M, j ∉ p.Ch → m ≤ j.val → (F.get s₁)[F.idx j]? = some (C.proc w D j))
    (fun j a s₁ => R j a ∧ (j ∉ p.Ch → (F.get s₁)[F.idx j]? = some (C.proc w D' j) ∧ Q j s₁)) (fun i s₁ ⟨a1, a2⟩ => ?_)
    ⟨hF.on_refl s, fun j hj _ => hs j hj⟩).mono fun ys s' ⟨⟨b1, _⟩, b2⟩ =>
      ⟨fun j => (b2 j).1, b1, fun j hj => ((b2 j).2 hj).1, fun j hj => ((b2 j).2 hj).2⟩
  by_cases hi : i ∈ p.Ch
  · rw [if_pos hi]
    exact ⟨⟨a1, fun j hj hm => a2 j hj (by omega)⟩, ⟨hc i hi, fun h => (h hi).elim⟩, fun _ _ _ h => h⟩
  rw [if_neg hi, hF.pid, must_ask]
  have hx := a2 i hi le_rfl
  refine (h i hi s₁ a1 hx).mono fun y ⟨c1, ⟨c2, c3, c4⟩, c5⟩ => ?_
  have other (n : ℕ) (hn : F.idx i ≠ n) : (F.get y.2)[n]? = (F.get s₁)[n]? := by rw [c2, List.getElem?_set_ne hn]
  have hon : F.On s₁ y.2 := ⟨c3, c4, fun n hn => other n (hn i hi)⟩
  refine ⟨⟨hF.on_trans a1 hon, fun j hj hm => (other _ fun e => ?_).trans (a2 j hj (by omega))⟩,
    ⟨c1, fun _ => ⟨by rw [c2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1], c5⟩⟩, fun j hj b ⟨d1, d2⟩ =>
      ⟨d1, fun h => ⟨(other _ fun e => ?_).trans (d2 h).1, hQ j _ _ hon (d2 h).2⟩⟩⟩
  · have := hF.inj i j hi hj e; subst this; omega
  · have := hF.inj i j hi h e; subst this; exact lt_irrefl _ hj

/-- Each helper takes a step and replies. -/
theorem Steps.askAll {s : State p L} {D D' : Desk p κ} (hs : F.Holds w s D) (st : Fin p.M → Step p) (out : Fin p.M → List (List Fq))
    (Q : Fin p.M → State p L → Prop) (hQ : ∀ j s₁ s₂, F.On s₁ s₂ → Q j s₁ → Q j s₂)
    (h : ∀ j O s₁ n, (F.get s₁)[n]? = some (C.proc w D j) → Goes O (stepOn E sl (w.tab ω (.inl j)) (st j) (F.mk' n) s₁) fun y =>
      y.1 = out j ∧ F.To s₁ n (C.proc w D' j) y.2 ∧ Q j y.2) :
    Must O H E sl ω (C.askAll E sl w D st) s fun ys s' => ys = out ∧ F.On s s' ∧ F.Holds w s' D' ∧ ∀ j, j ∉ p.Ch → Q j s' := by
  refine (hF.all hs _ st (fun j a => a = out j) Q hQ (fun j hj => ?_) fun j hj s₁ _ hx => ?_).mono
    fun ys s' h => ⟨funext h.1, h.2⟩
  · have := (h j w.O _ 0 (hF.alone _).2).run.1
    rwa [Own.tab_bad hj, ← (hF.alone (C.proc w D j)).1] at this
  · have := h j O s₁ _ hx
    rwa [Own.tab_honest hj] at this
/-- Each honest helper takes a step. -/
theorem Steps.tellAll {s : State p L} {D D' : Desk p κ} (hs : F.Holds w s D) (st : Fin p.M → Step p)
    (h : ∀ j, j ∉ p.Ch → ∀ s₁, F.On s s₁ → (F.get s₁)[F.idx j]? = some (C.proc w D j) →
      Goes O (stepOn E sl ω (st j) (F.mk' (F.idx j)) s₁) fun y => F.To s₁ (F.idx j) (C.proc w D' j) y.2) :
    Must O H E sl ω (C.tellAll st) s fun _ s' => F.On s s' ∧ F.Holds w s' D' :=
  (hF.all hs _ st (fun _ _ => True) (fun _ _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)
    fun j hj s₁ a b => (h j hj s₁ a b).mono fun _ c => ⟨trivial, c, trivial⟩).mono fun _ _ h => ⟨h.2.1, h.2.2.1⟩
end Seats

/-! ## Points of polynomials -/

/-- Each helper's points of a list of polynomials. -/
def ptsOf (v : List (Fq[X] × ℕ)) (a : Fin p.M) : List Fq := v.map fun y => y.1.eval (helperPt a)

theorem opens_ptsOf {v : List (Fq[X] × ℕ)} (hv : ∀ y ∈ v, y.1.natDegree ≤ y.2 ∧ y.1.natDegree < p.M) (j : Fin p.M) :
    Opens j (v.map (Prod.map (evalAt (helperPt j)) id)) (ptsOf v) := by
  refine ⟨fun a => by simp [ptsOf], by simp [ptsOf], fun i hi => ?_⟩
  rw [List.length_map] at hi
  refine ⟨v[i].1, ?_, fun a _ => ?_⟩
  · simpa [List.getD_eq_getElem?_getD, hi] using (hv _ (List.getElem_mem hi)).1
  · simp [ptsOf, List.getD_eq_getElem?_getD, hi]
theorem polysOf_ptsOf (hp : p.Ok) {v : List (Fq[X] × ℕ)} (hv : ∀ y ∈ v, y.1.natDegree ≤ y.2 ∧ y.1.natDegree < p.M) :
    polysOf p.M v.length (ptsOf (p := p) v) = v.map (·.1) := by
  refine List.ext_getElem (by simp [polysOf]) fun i h1 h2 => ?_
  have hi : i < v.length := by simpa using h2
  have hd := (hv _ (List.getElem_mem hi)).2
  simp only [polysOf, List.getElem_map, List.getElem_range]
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hp.helperPt_injective (fun a => ?_) ?_
  · rw [throughPts_eval hp.helperPt_injective]
    simp [ptsOf, List.getD_eq_getElem?_getD, hi]
  · rw [Fintype.card_fin]
    exact max_lt (throughPts_natDegree_lt (by omega) _) hd
theorem lanesFrom_eq (hp : p.Ok) {v : List (Show Fq[X])} (hv : ∀ y ∈ v, y.value.natDegree < p.M) {cv : Fin p.M → ℕ → Fq}
    (hc : ∀ i < v.length, throughLanes κ univ (fun j => cv j i) = 0) :
    lanesFrom κ v.length (fun j => [(v.map (Show.map (evalAt (helperPt j)))).mapIdx fun i y => y.value - cv j i]) =
      v.map fun y => toLanes κ y.value := by
  refine List.ext_getElem (by simp [lanesFrom]) fun i h1 h2 => ?_
  have hi : i < v.length := by simpa using h2
  simp only [lanesFrom, List.getElem_map, List.getElem_range, List.headD_cons]
  have e : (fun j : Fin p.M => ((v.map (Show.map (evalAt (helperPt j)))).mapIdx fun i y => y.value - cv j i).getD i 0) =
      toHelpers p.M v[i].value - fun j => cv j i := by
    funext j
    simp [List.getD_eq_getElem?_getD, hi, Show.value_evalAt, toHelpers_apply]
  rw [e, map_sub, hc i hi, sub_zero]
  refine Deal.throughLanes_toHelpers hp.1.2.2.2 κ univ _ ?_
  rw [card_univ, Fintype.card_fin]
  exact Deal.degree_lt_of_natDegree_le le_rfl (hv _ (List.getElem_mem hi))

/-! ## The record -/

theorem proc_dealt (D : Desk p κ) (c : Deal.Count) (ys : Fin p.M → List (List Fq)) (j : Fin p.M) :
    C.proc w (C.dealt D c ys) j = { C.proc w D j with view := D.V ++ [.dealt], dealNamed := (C.proc w D j).dealNamed ++ [w.stream C.run C.dealing D.cs.length (.inl j)], counts := D.cs ++ [c] } := by
  simp [Crew.proc, Crew.dealt, List.range_succ]
theorem proc_taken (D : Desk p κ) (j : Fin p.M) :
    C.proc w D.taken j = { C.proc w D j with view := D.V ++ [.taken], takeNamed := (C.proc w D j).takeNamed ++ [fun a => w.stream C.run C.dealing D.gs.length a (.inl j)], got := (C.proc w D j).got ++ [fun a => D.mail a j] } := by
  simp [Crew.proc, Desk.taken, List.range_succ]
theorem takesIn_snoc (V : List (Input κ)) (e : Input κ) : takesIn (V ++ [e]) = takesIn V + if e = .taken then 1 else 0 := by
  cases e <;> simp [takesIn]

/-- Each take in the record delivered what `spec` names for its number and its dealing's counts. -/
def Desk.Good (spec : ℕ → Deal.Count → Role p → Fin p.M → List Fq) (D : Desk p κ) : Prop :=
  D.gs.length = takesIn D.V ∧ D.gs.length ≤ D.cs.length ∧
    ∀ k < D.gs.length, D.gs.getD k (fun _ _ => []) = spec k (D.cs.getD k ⟨0, 0⟩)
/-- The record is good, with the dealing `pend` sent and not yet taken, and `m` covers left of the last take. -/
def Desk.Books (spec : ℕ → Deal.Count → Role p → Fin p.M → List Fq) (z : ℕ) (D : Desk p κ) (pend : Option Deal.Count) (m : ℕ) :
    Prop :=
  D.Good spec ∧ (pend = none → D.cs.length = D.gs.length) ∧
    (∀ c, pend = some c → D.gs.length < D.cs.length ∧ D.cs.getD D.gs.length ⟨0, 0⟩ = c ∧ D.mail = spec D.gs.length c ∧
      D.cs.length = D.gs.length + 1) ∧
    (0 < m → z < D.gs.length ∧ coversUsed D.V + m ≤ (D.cs.getD (D.gs.length - 1) ⟨0, 0⟩).cover)

theorem Desk.Books.next {spec z} {D : Desk p κ} {pend m} (h : D.Books spec z pend m) {e : Input κ} (he : e ≠ .taken)
    (hs : ∀ o, e ≠ .shown o) (l : Fin p.M → List (List Fq)) : Desk.Books spec z { D.next e with last := l } pend m :=
  ⟨⟨by simpa [Desk.next, takesIn_snoc, he] using h.1.1, h.1.2⟩, h.2.1, h.2.2.1,
    fun hm => by simpa [Desk.next, Hide.coversUsed_append_other _ _ hs he] using h.2.2.2 hm⟩

namespace Seats
variable {F : Seats C α} (hF : F.Steps E sl w) (hp : p.Ok) (hO : ∀ z, Off (O (.coin z)))
  (Pl : Fin p.M → 𝕋 → Plan κ Fq α) (ag : Fin p.M → 𝕋 → ℕ → ℕ → Prop) (tp : Fin p.M → Desk p κ → 𝕋) (z : ℕ)
  (spec : ℕ → Deal.Count → Role p → Fin p.M → List Fq) (g : Fin p.M → β → α) (gs : β → γ)
  (hat : ∀ D j, F.node (w.tab ω (.inl j)) (C.proc w D j) = (Pl j (tp j D)).run D.V)
  (hag : ∀ D j, D.Good spec → ∀ k < D.gs.length, ag j (tp j D) k (D.cs.getD k ⟨0, 0⟩).random)
  (hdeal : ∀ (D : Desk p κ) c, D.cs.length = D.gs.length → Sum.elim (fun i b => (F.dealOut (w.tab ω (.inl i)) (C.proc w D i) i
    (w.stream C.run C.dealing D.cs.length (.inl i)) c).getD b.val []) C.hold = spec D.cs.length c)
  (hcov : ∀ D : Desk p κ, D.Good spec → ∀ k < D.gs.length, z ≤ k → ∀ x < (D.cs.getD k ⟨0, 0⟩).cover,
    throughLanes κ univ (fun j => ((C.proc w D j).held (w.tab ω (.inl j)) C.dealing D.V k).2 x) = 0)

variable (F w ω) in
/-- The facts that the moves leave: a sealed list in the view has made `B`, and if the view ends in an echo, the record holds the
replies to it and the state holds what it made. -/
def Left (s : State p L) (D : Desk p κ) : Prop := ((∃ ps, Input.sealed ps ∈ D.V) → F.B s) ∧
  ∀ W, D.V = W ++ [.echoed] → ∀ j, D.last j = F.echoOut (w.tab ω (.inl j)) (C.proc w { D with V := W } j) ∧
    (j ∉ p.Ch → F.Last ω j (C.proc w { D with V := W } j) s)

include hF in
theorem Steps.left {s s' : State p L} {D D' : Desk p κ} (h : F.Left w ω s D) (ho : F.On s s') {e : Input κ} (hV : D'.V = D.V ++ [e])
    (h1 : e ≠ .echoed) (h2 : (∃ ps, e = .sealed ps) → F.B s') : F.Left w ω s' D' := by
  refine ⟨fun ⟨ps, hps⟩ => ?_, fun W hW => (h1 (List.append_inj_right' (hV.symm.trans hW) rfl |> List.cons.inj).1).elim⟩
  rw [hV, List.mem_append, List.mem_singleton] at hps
  exact hps.elim (fun h' => hF.keepB _ _ ho.1 (h.1 ⟨ps, h'⟩)) fun h' => h2 ⟨ps, h'.symm⟩

include hF hp hO hat hag hdeal hcov in
/-- **The relay takes all helpers to the pass.** -/
theorem drive {Φ : β → Prop} (c : Plan κ Fq[X] β) : Flow p.M Φ c → ∀ (D : Desk p κ) (s : State p L) pend m, F.Holds w s D →
    D.Books spec z pend m → F.Left w ω s D →
    (∀ j τ, (∀ k < D.gs.length, ag j τ k (D.cs.getD k ⟨0, 0⟩).random) →
      Twin (ag j τ) z (c.map (evalAt (helperPt j)) (g j)) ((Pl j τ).run D.V) D.gs.length pend m) →
    Must O H E sl ω (C.drive E sl w (c.map (fun _ => ()) gs) D) s fun y s' => ∃ b, Φ b ∧ y.1 = some (gs b) ∧ F.On s s' ∧
      F.Holds w s' y.2 ∧ y.2.Good spec ∧ F.Left w ω s' y.2 ∧ ∀ j, F.node (w.tab ω (.inl j)) (C.proc w y.2 j) = .pass (g j b) := by
  have fin {s s₁ : State p L} (h : F.On s s₁) (y : Option γ × Desk p κ) (s' : State p L) : (∃ b, Φ b ∧ y.1 = some (gs b) ∧ F.On s₁ s' ∧
      F.Holds w s' y.2 ∧ y.2.Good spec ∧ F.Left w ω s' y.2 ∧ ∀ j, F.node (w.tab ω (.inl j)) (C.proc w y.2 j) = .pass (g j b)) →
      ∃ b, Φ b ∧ y.1 = some (gs b) ∧ F.On s s' ∧ F.Holds w s' y.2 ∧ y.2.Good spec ∧ F.Left w ω s' y.2 ∧
        ∀ j, F.node (w.tab ω (.inl j)) (C.proc w y.2 j) = .pass (g j b) :=
    fun ⟨b, h1, h2, h3, h4⟩ => ⟨b, h1, h2, hF.on_trans h h3, h4⟩
  have tab {j : Fin p.M} (hj : j ∉ p.Ch) {x : Proc p κ} {c : Plan κ Fq α} (h : F.node (w.tab ω (.inl j)) x = c) : F.node ω x = c := by
    rwa [Own.tab_honest hj] at h
  induction c with
  | stop => exact fun h => h.elim
  | pass b =>
    intro hc D s pend m hs hb hl ht
    exact ⟨b, hc, rfl, hF.on_refl s, hs, hb.1, hl, fun j => (hat D j).trans (ht j _ (hag D j hb.1))⟩
  | deal r n k ih =>
    intro hc D s pend m hs hb hl ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    have hpend : pend = none := (hn ⟨0, by have := hp.1.2.2.1; omega⟩).1
    have hlen := hb.2.1 hpend
    refine (hF.askAll (D' := C.dealt D ⟨r, n⟩ fun _ => []) hs _ (fun i => F.dealOut (w.tab ω (.inl i)) (C.proc w D i) i
      (w.stream C.run C.dealing D.cs.length (.inl i)) ⟨r, n⟩) (fun _ _ => True) (fun _ _ _ _ _ => trivial)
      fun j O s₁ n' hx => ?_).bind fun ys s₁ ⟨e, h1, h2, _⟩ => ?_
    · obtain ⟨-, k', hk, -⟩ := hn j
      rw [proc_dealt]
      exact (hF.deal O _ s₁ n' D j _ _ _ _ hx hk).mono fun y h => ⟨h.1, h.2, trivial⟩
    have keep (k : ℕ) (hk : k < D.gs.length) : (D.cs ++ [(⟨r, n⟩ : Deal.Count)]).getD k ⟨0, 0⟩ = D.cs.getD k ⟨0, 0⟩ :=
      List.getD_append _ _ _ _ (by omega)
    refine (ih hc (C.dealt D ⟨r, n⟩ ys) s₁ (some ⟨r, n⟩) m h2 ⟨⟨?_, ?_, fun k hk => ?_⟩, by simp, fun c hc => ?_, fun hm => ?_⟩
      (hF.left hl h1 rfl (by simp) (by simp)) fun j τ hτ => ?_).mono (fin h1)
    · simpa [Crew.dealt, takesIn_snoc] using hb.1.1
    · simp [Crew.dealt, hlen]
    · exact (hb.1.2.2 k hk).trans (congrArg _ (keep k hk).symm)
    · obtain rfl := Option.some.inj hc
      refine ⟨by simp [Crew.dealt, hlen], by simp [Crew.dealt, ← hlen], ?_, by simp [Crew.dealt, hlen]⟩
      subst e
      exact (hdeal D _ hlen).trans (by rw [hlen]; rfl)
    · obtain ⟨a1, a2⟩ := hb.2.2.2 hm
      refine ⟨a1, ?_⟩
      show coversUsed (D.V ++ [.dealt]) + m ≤ ((D.cs ++ [(⟨r, n⟩ : Deal.Count)]).getD (D.gs.length - 1) ⟨0, 0⟩).cover
      rw [keep _ (by omega), Hide.coversUsed_append_other _ _ (by simp) (by simp)]
      exact a2
    · obtain ⟨-, k', hk, h⟩ := ht j τ fun k hk => by rw [← keep k hk]; exact hτ k hk
      show Twin _ _ _ ((Pl j τ).run (D.V ++ [.dealt])) _ _ _
      rw [Plan.run_append, hk]
      exact h
  | take k ih =>
    intro hc D s pend m hs hb hl ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    obtain ⟨-, cnt, -, hpend, -⟩ := hn ⟨0, by have := hp.1.2.2.1; omega⟩
    obtain ⟨b1, b2, b3, b4⟩ := hb.2.2.1 cnt hpend
    refine (hF.tellAll (D' := D.taken) hs _ fun j hj s₁ _ hx => ?_).bind fun ys s₁ ⟨h1, h2⟩ => ?_
    · obtain ⟨k', -, hk, -⟩ := hn j
      rw [proc_taken]
      exact hF.take O _ s₁ _ D j _ _ _ hx (tab hj hk)
    refine (ih hc D.taken s₁ none (if D.gs.length < z then 0 else cnt.cover) h2
      ⟨⟨?_, ?_, fun k hk => ?_⟩, fun _ => by simp [Desk.taken, b4], by simp, fun hm => ?_⟩
      (hF.left hl h1 rfl (by simp) (by simp)) fun j τ hτ => ?_).mono (fin h1)
    · simpa [Desk.taken, takesIn_snoc] using hb.1.1
    · simp [Desk.taken, b4]
    · show (D.gs ++ [D.mail]).getD k _ = spec k (D.cs.getD k _)
      by_cases e : k < D.gs.length
      · rw [List.getD_append _ _ _ _ e]; exact hb.1.2.2 k e
      · obtain rfl : k = D.gs.length := by simp [Desk.taken] at hk; omega
        rw [b2, ← b3]; simp
    · split_ifs at hm ⊢ with h
      · cases hm
      · refine ⟨by simp [Desk.taken]; omega, ?_⟩
        simp [Desk.taken, coversUsed, ← b2]
    · obtain ⟨k', cnt', hk, e, h⟩ := ht j τ fun k hk => hτ k (by simp [Desk.taken]; omega)
      obtain rfl : cnt = cnt' := Option.some.inj (hpend.symm.trans e)
      show Twin _ _ _ ((Pl j τ).run (D.V ++ [.taken])) (D.gs ++ [D.mail]).length _ _
      rw [Plan.run_append, hk, List.length_append]
      exact h (b2 ▸ hτ D.gs.length (by simp [Desk.taken]))
  | echo k ih =>
    intro hc D s pend m hs hb hl ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    refine (hF.askAll (D' := D) hs _ (fun j => F.echoOut (w.tab ω (.inl j)) (C.proc w D j))
      (fun j s => (j, F.echo D.V) ∈ s.said ∧ F.Last (w.tab ω (.inl j)) j (C.proc w D j) s)
      (fun j _ _ h h' => ⟨h.2.1 _ h'.1, hF.keepLast _ _ _ _ _ h.2.1 h'.2⟩) fun j O s₁ n' hx => ?_).bind fun ys s₁ ⟨e, h1, h2, h3⟩ => ?_
    · obtain ⟨k', hk, -⟩ := hn j
      exact hF.say O _ s₁ n' D j _ hx hk
    refine (hF.tellAll (D' := D.next .echoed) h2 _ fun j hj s₂ ho hx => ?_).bind fun _ s₂ ⟨h4, h5⟩ => ?_
    · obtain ⟨k', hk, -⟩ := hn j
      exact hF.pass O _ s₂ _ D j _ hx (tab hj hk) fun a ha => ho.2.1 _ (h3 a ha).1
    refine (ih hc { D.next .echoed with last := ys } s₂ pend m h5 (hb.next (by simp) (by simp) _)
      ⟨fun ⟨ps, hps⟩ => hF.keepB _ _ (hF.on_trans h1 h4).1 (hl.1 ⟨ps, by simpa [Desk.next] using hps⟩), fun W hW j => ?_⟩
      fun j τ hτ => ?_).mono (fin (hF.on_trans h1 h4))
    · obtain rfl : D.V = W := List.append_inj_left' hW rfl
      refine ⟨congrFun e j, fun hj => hF.keepLast _ _ _ _ _ h4.2.1 ?_⟩
      have := (h3 j hj).2
      rwa [Own.tab_honest hj] at this
    · obtain ⟨k', hk, h⟩ := ht j τ hτ
      show Twin _ _ _ ((Pl j τ).run (D.V ++ [.echoed])) _ _ _
      rw [Plan.run_append, hk]
      exact h
  | coin t k ih =>
    intro hc D s pend m hs hb hl ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    refine must_bind.2 ?_
    show Must O H E sl ω (C.tellAll (fun _ => .toss) >>= fun _ => C.drive E sl w ((k (O (.coin (C.coinIn (Input.hashed D.V) t)))).map _ gs)
      (D.next (.coin (O (.coin (C.coinIn (Input.hashed D.V) t)))))) s _
    generalize hr : O (.coin (C.coinIn (Input.hashed D.V) t)) = r
    refine (hF.tellAll (D' := D.next (.coin r)) hs _ fun j hj s₂ ho hx => ?_).bind fun _ s₂ ⟨h4, h5⟩ => ?_
    · obtain ⟨k', hk, -⟩ := hn j
      exact hr ▸ hF.toss O _ s₂ _ D j _ _ hx (tab hj hk)
    refine (ih r (hc r (hr ▸ hO _)) (D.next (.coin r)) s₂ pend m h5 (hb.next (by simp) (by simp) _)
      (hF.left hl h4 rfl (by simp) (by simp)) fun j τ hτ => ?_).mono (fin h4)
    obtain ⟨k', hk, h⟩ := ht j τ hτ
    show Twin _ _ _ ((Pl j τ).run (D.V ++ [.coin r])) _ _ _
    rw [Plan.run_append, hk]
    exact h r
  | list v k ih =>
    intro hc D s pend m hs hb hl ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    refine (hF.askAll (D' := D) hs _ (fun j => [ptsOf v j]) (fun _ _ => True) (fun _ _ _ _ _ => trivial)
      fun j O s₁ n' hx => ?_).bind fun ys s₁ ⟨e, h1, h2, _⟩ => ?_
    · obtain ⟨k', hk, -⟩ := hn j
      exact (hF.sendList O _ s₁ n' D j _ _ hx hk).mono fun y h => ⟨by rw [h.1, List.map_map]; rfl, h.2, trivial⟩
    subst e
    simp only [List.headD_cons, List.length_map, polysOf_ptsOf hp hc.1]
    refine (hF.tellAll (D' := D.next (.listed (v.map (·.1)))) h2 _ fun j hj s₂ ho hx => ?_).bind fun _ s₂ ⟨h4, h5⟩ => ?_
    · obtain ⟨k', hk, -⟩ := hn j
      have := hF.lists O _ s₂ _ D j _ _ _ hx (tab hj hk) (opens_ptsOf hc.1 j)
      rwa [List.length_map, polysOf_ptsOf hp hc.1] at this
    refine (ih _ hc.2 (D.next (.listed (v.map (·.1)))) s₂ pend m h5 (hb.next (by simp) (by simp) _)
      (hF.left hl (hF.on_trans h1 h4) rfl (by simp) (by simp)) fun j τ hτ => ?_).mono (fin (hF.on_trans h1 h4))
    obtain ⟨k', hk, h⟩ := ht j τ hτ
    show Twin _ _ _ ((Pl j τ).run (D.V ++ [.listed (v.map (·.1))])) D.gs.length _ _
    rw [Plan.run_append, hk]
    simpa using h _
  | sealed v k ih =>
    intro hc D s pend m hs hb hl ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat] at hn
    refine (hF.askAll (D' := D) hs _ (fun j => [ptsOf v j]) (fun j s => (j, F.sealOf D.V (ptsOf v j)) ∈ s.said ∧ F.B s)
      (fun j _ _ h h' => ⟨h.2.1 _ h'.1, hF.keepB _ _ h.1 h'.2⟩) fun j O s₁ n' hx => ?_).bind fun ys s₁ ⟨e, h1, h2, h3⟩ => ?_
    · obtain ⟨k', hk, -⟩ := hn j
      have := hF.sendSealed O _ s₁ n' D j _ _ hx hk
      rwa [List.map_map] at this
    subst e
    simp only [List.headD_cons, List.length_map, polysOf_ptsOf hp hc.1]
    refine (hF.tellAll (D' := D.next (.sealed (v.map (·.1)))) h2 _ fun j hj s₂ ho hx => ?_).bind fun _ s₂ ⟨h4, h5⟩ => ?_
    · obtain ⟨k', hk, -⟩ := hn j
      have := hF.sealed O _ s₂ _ D j _ _ _ hx (tab hj hk) (opens_ptsOf hc.1 j) fun a ha => ho.2.1 _ (h3 a ha).1
      rwa [List.length_map, polysOf_ptsOf hp hc.1] at this
    obtain ⟨a, ha⟩ : ∃ a, a ∉ p.Ch := by
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hp.h_lt_honest)
      exact ⟨a, Setup.mem_honest.1 ha⟩
    refine (ih _ hc.2 (D.next (.sealed (v.map (·.1)))) s₂ pend m h5 (hb.next (by simp) (by simp) _)
      (hF.left hl (hF.on_trans h1 h4) rfl (by simp) fun _ => hF.keepB _ _ h4.1 (h3 a ha).2) fun j τ hτ => ?_).mono
      (fin (hF.on_trans h1 h4))
    obtain ⟨k', hk, h⟩ := ht j τ hτ
    show Twin _ _ _ ((Pl j τ).run (D.V ++ [.sealed (v.map (·.1))])) D.gs.length _ _
    rw [Plan.run_append, hk]
    simpa using h _
  | «show» v k ih =>
    intro hc D s pend m hs hb hl ht
    have hn (j) := ht j _ (hag D j hb.1)
    simp only [Plan.map, Twin, ← hat, List.length_map] at hn
    obtain ⟨-, -, hm, -⟩ := hn ⟨0, by have := hp.1.2.2.1; omega⟩
    refine (hF.askAll (D' := D) hs _ (fun j => [(v.map (Show.map (evalAt (helperPt j)))).mapIdx fun i y => y.value -
      ((C.proc w D j).held (w.tab ω (.inl j)) C.dealing D.V (takesIn D.V - 1)).2 (coversUsed D.V + i)]) (fun _ _ => True)
      (fun _ _ _ _ _ => trivial) fun j O s₁ n' hx => ?_).bind fun ys s₁ ⟨e, h1, h2, _⟩ => ?_
    · obtain ⟨k', hk, -⟩ := hn j
      exact (hF.sendShow O _ s₁ n' D j _ _ hx hk).mono fun y h => ⟨h.1, h.2, trivial⟩
    subst e
    simp only [List.length_map]
    obtain ⟨hv, hc⟩ := hc
    rw [lanesFrom_eq hp hv fun i hi => by
      obtain ⟨a1, a2⟩ := hb.2.2.2 (by omega)
      rw [← hb.1.1]
      exact hcov D hb.1 _ (by omega) (by omega) _ (by omega)]
    generalize ho : (v.map fun y => toLanes κ y.value) = o at hc
    have hlen : o.length = v.length := by rw [← ho, List.length_map]
    refine (hF.tellAll (D' := D.next (.shown o)) h2 _ fun j hj s₂ _ hx => ?_).bind fun _ s₂ ⟨h4, h5⟩ => ?_
    · obtain ⟨k', hk, -⟩ := hn j
      exact hF.shown O _ s₂ _ D j _ _ _ hx (tab hj hk) (by simpa using hlen)
    refine (ih _ hc (D.next (.shown o)) s₂ pend (m - v.length) h5
      ⟨⟨by simpa [Desk.next, takesIn_snoc] using hb.1.1, hb.1.2⟩, hb.2.1, hb.2.2.1, fun h => ?_⟩
      (hF.left hl (hF.on_trans h1 h4) rfl (by simp) (by simp)) fun j τ hτ => ?_).mono (fin (hF.on_trans h1 h4))
    · obtain ⟨a1, a2⟩ := hb.2.2.2 (by omega)
      refine ⟨a1, ?_⟩
      show coversUsed (D.V ++ [.shown o]) + _ ≤ (D.cs.getD (D.gs.length - 1) _).cover
      rw [Hide.coversUsed_append_shown]; omega
    obtain ⟨k', hk, -, h⟩ := ht j τ hτ
    show Twin _ _ _ ((Pl j τ).run (D.V ++ [.shown o])) D.gs.length _ _
    rw [Plan.run_append, hk]
    simpa [hlen] using h o (by simpa using hlen)
end Seats
end GyreHelped.Engine.Witness
