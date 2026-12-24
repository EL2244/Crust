import GyreHelped.Engine.Witness.RunPath
import GyreHelped.Engine.Witness.RunPlan
import GyreHelped.Engine.Proof.Correct
/-! # All helpers in step

When no helper is corrupt, a coordinator can move all `M` helpers' processes of one batch or key generation along the honest path
of one plan in the clear, a node at a time (`Fam.drive`): each helper holds the value at its own point of the polynomials of
degree below `κ` through the lanes, so its plan is the plan in the clear read at its point. At a round of shows every helper gets
the true lanes; at a list every helper gets each helper's own points; at an echo or a sealed list all helpers first make their
entries and then go on; at a coin each reads the one answer of the coin hash. A family (`Fam`) gives the processes and the moves
of one helper. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {α β : Type}

/-- What a process records as it runs: what was named at its dealings, their counts, what was named and delivered at its takes,
and its view. -/
structure Rec (p : Setup) (κ : ℕ) where
  (dn : List (Role p → ℕ → Fq)) (cs : List Deal.Count) (tn : List (Role p → ℕ → Fq)) (gs : List (Role p → List Fq))
  (V : List (Input κ))
/-- The process with the record, not stopped. -/
def withRec (x : Proc p κ) (R : Rec p κ) : Proc p κ :=
  { x with dealNamed := R.dn, counts := R.cs, takeNamed := R.tn, got := R.gs, view := R.V, halted := false }
/-- The record after one more input. -/
def Rec.next (R : Rec p κ) (e : Input κ) : Rec p κ := { R with V := R.V ++ [e] }
/-- The record after a dealing, with no stream named. -/
def Rec.dealt (R : Rec p κ) (r n : ℕ) : Rec p κ := { R with dn := R.dn ++ [0], cs := R.cs ++ [⟨r, n⟩], V := R.V ++ [.dealt] }
/-- The record after a take of what was delivered. -/
def Rec.taken (R : Rec p κ) (got : Role p → List Fq) : Rec p κ :=
  { R with tn := R.tn ++ [0], gs := R.gs ++ [got], V := R.V ++ [.taken] }

section Fam
variable (O : Fix p L) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (c₀ : Ext Fq)

/-- The processes of all helpers in one batch or key generation: where they stand in the state, their plans at their records, how
they mark the log, a relation `Frame` that the moves keep, a fact `B` that a sealed list makes, and a fact `Last` that a helper's
last echo makes. -/
structure Places (p : Setup) (L : Layer.LockField) (κ : ℕ) (α : Type) where
  (get : State p L → List (Proc p κ)) (idx : Fin p.M → ℕ) (base : Fin p.M → Proc p κ) (node : Fin p.M → Rec p κ → Plan κ Fq α)
  (echo : List (Input κ) → Said p) (sealOf : List (Input κ) → List Fq → Said p)
  (Frame : State p L → State p L → Prop) (B : State p L → Prop) (Last : Fin p.M → List (Input κ) → State p L → Prop)

namespace Places
variable (F : Places p L κ α)
/-- Helper `j`'s process has the record. -/
def Holds (s : State p L) (j : Fin p.M) (R : Rec p κ) : Prop := (F.get s)[F.idx j]? = some (withRec (F.base j) R)
/-- Some moves lead on, keep the frame, and keep the log. -/
def On (s s' : State p L) : Prop := Leads O H E sl ω s s' ∧ F.Frame s s' ∧ ∀ e ∈ s.said, e ∈ s'.said
/-- Some moves give helper `j`'s process the record and change no other process of the family. -/
def To (s : State p L) (j : Fin p.M) (R : Rec p κ) (s' : State p L) : Prop :=
  F.On O H E sl ω s s' ∧ F.get s' = (F.get s).set (F.idx j) (withRec (F.base j) R)
end Places

/-- The moves of one helper, at each node. -/
structure Fam (F : Places p L κ α) : Prop where
  inj : Injective F.idx
  refl : ∀ s, F.Frame s s
  trans : ∀ s s' s'', F.Frame s s' → F.Frame s' s'' → F.Frame s s''
  keepB : ∀ s s', F.Frame s s' → F.B s → F.B s'
  keepLast : ∀ j V s s', F.On O H E sl ω s s' → F.Last j V s → F.Last j V s'
  deal : ∀ s j R r n k, F.Holds s j R → F.node j R = .deal r n k → ∃ s', F.To O H E sl ω s j (R.dealt r n) s'
  take : ∀ s j R k got, F.Holds s j R → F.node j R = .take k → ∃ s', F.To O H E sl ω s j (R.taken got) s'
  shown : ∀ s j R v k (o : List (Fin κ → Fq)), F.Holds s j R → F.node j R = .show v k → o.length = v.length →
    ∃ s', F.To O H E sl ω s j (R.next (.shown o)) s'
  say : ∀ s j R k, F.Holds s j R → F.node j R = .echo k →
    ∃ s', F.To O H E sl ω s j R s' ∧ (j, F.echo R.V) ∈ s'.said ∧ ((∃ o, k = .pass o) → F.Last j R.V s')
  pass : ∀ s j R k, F.Holds s j R → F.node j R = .echo k → (∀ a, (a, F.echo R.V) ∈ s.said) →
    ∃ s', F.To O H E sl ω s j (R.next .echoed) s'
  lists : ∀ s j R v k Ls, F.Holds s j R → F.node j R = .list v k → Opens j v Ls →
    ∃ s', F.To O H E sl ω s j (R.next (.listed (polysOf p.M v.length Ls))) s'
  toss : ∀ s j R t k, F.Holds s j R → F.node j R = .coin t k → ∃ s', F.To O H E sl ω s j (R.next (.coin c₀)) s'
  send : ∀ s j R v k, F.Holds s j R → F.node j R = .sealed v k →
    ∃ s', F.To O H E sl ω s j R s' ∧ (j, F.sealOf R.V (v.map (·.1))) ∈ s'.said ∧ F.B s'
  sealed : ∀ s j R v k Ls, F.Holds s j R → F.node j R = .sealed v k → Opens j v Ls → (∀ a, (a, F.sealOf R.V (Ls a)) ∈ s.said) →
    ∃ s', F.To O H E sl ω s j (R.next (.sealed (polysOf p.M v.length Ls))) s'

variable {O H E sl ω c₀} {F : Places p L κ α} (hF : Fam O H E sl ω c₀ F)
include hF

theorem Fam.on_refl (s : State p L) : F.On O H E sl ω s s := ⟨.refl s, hF.refl s, fun _ h => h⟩
theorem Fam.on_trans {s s' s'' : State p L} (h : F.On O H E sl ω s s') (h' : F.On O H E sl ω s' s'') : F.On O H E sl ω s s'' :=
  ⟨h.1.trans h'.1, hF.trans _ _ _ h.2.1 h'.2.1, fun e he => h'.2.2 e (h.2.2 e he)⟩

/-- If each helper can take its step in any later state, all can, one after another. -/
theorem Fam.all {s : State p L} {R R' : Fin p.M → Rec p κ} (hs : ∀ j, F.Holds s j (R j)) (Q : Fin p.M → State p L → Prop)
    (hQ : ∀ j s₁ s₂, F.On O H E sl ω s₁ s₂ → Q j s₁ → Q j s₂)
    (h : ∀ j s₁, F.On O H E sl ω s s₁ → F.Holds s₁ j (R j) → ∃ s₂, F.To O H E sl ω s₁ j (R' j) s₂ ∧ Q j s₂) :
    ∃ s', F.On O H E sl ω s s' ∧ ∀ j, F.Holds s' j (R' j) ∧ Q j s' := by
  have key : ∀ S : Finset (Fin p.M), ∃ s', F.On O H E sl ω s s' ∧ (∀ j ∈ S, F.Holds s' j (R' j) ∧ Q j s') ∧
      ∀ j ∉ S, F.Holds s' j (R j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨s, hF.on_refl s, by simp, fun j _ => hs j⟩
    | insert a S ha ih =>
      obtain ⟨s₁, h1, h2, h3⟩ := ih
      obtain ⟨s₂, ⟨h4, h5⟩, h6⟩ := h a s₁ h1 (h3 a ha)
      have keep : ∀ j R₀, j ≠ a → F.Holds s₁ j R₀ → F.Holds s₂ j R₀ := fun j R₀ hj hR => by
        unfold Places.Holds at *
        rw [h5, List.getElem?_set_ne fun e => hj (hF.inj e).symm]; exact hR
      refine ⟨s₂, hF.on_trans h1 h4, fun j hj => ?_, fun j hj => ?_⟩
      · by_cases e : j = a
        · subst e
          refine ⟨?_, h6⟩
          have := h3 j ha
          unfold Places.Holds at *
          rw [h5, List.getElem?_set_self (List.getElem?_eq_some_iff.1 this).1]
        · have hj' := (mem_insert.1 hj).resolve_left e
          exact ⟨keep j _ e (h2 j hj').1, hQ j _ _ h4 (h2 j hj').2⟩
      · rw [mem_insert, not_or] at hj
        exact keep j _ hj.1 (h3 j hj.2)
  obtain ⟨s', h1, h2, -⟩ := key univ
  exact ⟨s', h1, fun j => h2 j (mem_univ j)⟩

theorem Fam.all' {s : State p L} {R R' : Fin p.M → Rec p κ} (hs : ∀ j, F.Holds s j (R j))
    (h : ∀ j s₁, F.On O H E sl ω s s₁ → F.Holds s₁ j (R j) → ∃ s₂, F.To O H E sl ω s₁ j (R' j) s₂) :
    ∃ s', F.On O H E sl ω s s' ∧ ∀ j, F.Holds s' j (R' j) :=
  let ⟨s', h1, h2⟩ := hF.all hs (fun _ _ => True) (fun _ _ _ _ _ => trivial) fun j s₁ a b => (h j s₁ a b).imp fun _ c => ⟨c, trivial⟩
  ⟨s', h1, fun j => (h2 j).1⟩
omit hF

/-! ## Lists of public values -/

/-- Each helper's points of a list of lane values. -/
def pointsOf (v : List ((Fin κ → Fq) × ℕ)) (a : Fin p.M) : List Fq := v.map fun y => pubAt a y.1

theorem opens_pointsOf {v : List ((Fin κ → Fq) × ℕ)} (hv : ∀ y ∈ v, κ - 1 ≤ y.2) (j : Fin p.M) :
    Opens j (v.map (Prod.map (pubAt j) id)) (pointsOf v) := by
  refine ⟨fun a => by simp [pointsOf], by simp [pointsOf], fun i hi => ?_⟩
  rw [List.length_map] at hi
  refine ⟨lanePoly κ v[i].1, (lanePoly_natDegree_le _).trans ?_, fun a _ => ?_⟩
  · simpa [List.getD_eq_getElem?_getD, hi] using hv _ (List.getElem_mem hi)
  · simp [pointsOf, List.getD_eq_getElem?_getD, hi]; rfl

theorem polysOf_pointsOf (hp : p.Ok) (hκ : 1 ≤ κ ∧ κ ≤ p.M) (v : List ((Fin κ → Fq) × ℕ)) :
    polysOf p.M v.length (pointsOf (p := p) v) = lanePolys v := by
  refine List.ext_getElem (by simp [polysOf, lanePolys]) fun i h1 h2 => ?_
  have hi : i < v.length := by simpa [lanePolys] using h2
  simp only [polysOf, lanePolys, List.getElem_map, List.getElem_range]
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hp.helperPt_injective (fun a => ?_) ?_
  · rw [throughPts_eval hp.helperPt_injective]
    simp [pointsOf, List.getD_eq_getElem?_getD, hi]; rfl
  · rw [Fintype.card_fin]
    refine max_lt (throughPts_natDegree_lt (by omega) _) ?_
    have := lanePoly_natDegree_le v[i].1
    omega

include hF
/-- **All helpers follow the honest path.** Let each helper's plan, at every good record, be the plan `P` in the clear at the
record's view, read at the helper's point; and let good records stay good. From good records at the view `V`, where `P` stands at
`c`, some moves take all helpers along the honest path of `c` to its pass. -/
theorem Fam.drive (hp : p.Ok) (hκ : 1 ≤ κ ∧ κ ≤ p.M) (P : Plan κ (Fin κ → Fq) β) (g : Fin p.M → β → α)
    (Good : Fin p.M → Rec p κ → Prop) (got : Fin p.M → Rec p κ → Role p → List Fq)
    (hnode : ∀ j R, Good j R → F.node j R = (P.run R.V).map (pubAt j) (g j))
    (hnext : ∀ j R e, Good j R → e ≠ .taken → Good j (R.next e)) (hdealt : ∀ j R r n, Good j R → Good j (R.dealt r n))
    (htaken : ∀ j R, Good j R → Good j (R.taken (got j R)))
    {c : Plan κ (Fin κ → Fq) β} {b : β} (hc : Ends c₀ c b) :
    ∀ (V : List (Input κ)) (s : State p L) (R : Fin p.M → Rec p κ), P.run V = c →
      (∀ j, F.Holds s j (R j) ∧ Good j (R j) ∧ (R j).V = V) →
      ∃ (U : List (Input κ)) (s' : State p L) (R' : Fin p.M → Rec p κ), F.On O H E sl ω s s' ∧ P.run (V ++ U) = .pass b ∧
        (∀ j, F.Holds s' j (R' j) ∧ Good j (R' j) ∧ (R' j).V = V ++ U) ∧ ((∃ ps, Input.sealed ps ∈ U) → F.B s') ∧
        (∀ W, V ++ U = W ++ [.echoed] → V <+: W → ∀ j, F.Last j W s') := by
  -- one round, then the rest
  have round : ∀ {c k : Plan κ (Fin κ → Fq) β} {b : β} (e : Input κ) {V : List (Input κ)} {s s₁ : State p L}
      {R₁ : Fin p.M → Rec p κ}, P.run V = c → c.after e = k → F.On O H E sl ω s s₁ →
      (∀ j, F.Holds s₁ j (R₁ j) ∧ Good j (R₁ j) ∧ (R₁ j).V = V ++ [e]) → ((∃ ps, e = .sealed ps) → F.B s₁) →
      (e = .echoed → (∃ a, k = .pass a) → ∀ j, F.Last j V s₁) →
      (∀ (V : List (Input κ)) (s : State p L) (R : Fin p.M → Rec p κ), P.run V = k →
        (∀ j, F.Holds s j (R j) ∧ Good j (R j) ∧ (R j).V = V) →
        ∃ (U : List (Input κ)) (s' : State p L) (R' : Fin p.M → Rec p κ), F.On O H E sl ω s s' ∧ P.run (V ++ U) = .pass b ∧
          (∀ j, F.Holds s' j (R' j) ∧ Good j (R' j) ∧ (R' j).V = V ++ U) ∧ ((∃ ps, Input.sealed ps ∈ U) → F.B s') ∧
        (∀ W, V ++ U = W ++ [.echoed] → V <+: W → ∀ j, F.Last j W s')) →
      ∃ (U : List (Input κ)) (s' : State p L) (R' : Fin p.M → Rec p κ), F.On O H E sl ω s s' ∧ P.run (V ++ U) = .pass b ∧
        (∀ j, F.Holds s' j (R' j) ∧ Good j (R' j) ∧ (R' j).V = V ++ U) ∧ ((∃ ps, Input.sealed ps ∈ U) → F.B s') ∧
        (∀ W, V ++ U = W ++ [.echoed] → V <+: W → ∀ j, F.Last j W s') := by
    intro c k b e V s s₁ R₁ hV he h1 h2 hB hL ih
    have hk : P.run (V ++ [e]) = k := by rw [Plan.run_append, hV]; exact he
    obtain ⟨U, s', R', h3, h4, h5, h6, h7⟩ := ih (V ++ [e]) s₁ R₁ hk h2
    refine ⟨e :: U, s', R', hF.on_trans h1 h3, by simpa using h4, fun j => by simpa using h5 j, fun ⟨ps, hps⟩ => ?_,
      fun W hW hVW j => ?_⟩
    · rcases List.mem_cons.1 hps with h | h
      · exact hF.keepB _ _ h3.2.1 (hB ⟨ps, h.symm⟩)
      · exact h6 ⟨ps, h⟩
    · obtain ⟨T, rfl⟩ := hVW
      rw [List.append_assoc, List.append_right_inj] at hW
      cases T with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hW
        rw [List.append_nil] at h4 ⊢
        exact hF.keepLast j _ _ _ h3 (hL rfl ⟨b, hk.symm.trans h4⟩ j)
      | cons e' T =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hW
        exact h7 _ (by simp) ⟨T, by simp⟩ j
  have node : ∀ {V c} {s : State p L} {R : Fin p.M → Rec p κ}, P.run V = c →
      (∀ j, F.Holds s j (R j) ∧ Good j (R j) ∧ (R j).V = V) → ∀ j, F.node j (R j) = c.map (pubAt j) (g j) :=
    fun hV hR j => by rw [hnode j _ (hR j).2.1, (hR j).2.2, hV]
  induction hc with
  | pass a =>
    refine fun V s R hV hR => ⟨[], s, R, hF.on_refl s, by simpa using hV, by simpa using hR, by simp, fun W hW hVW => ?_⟩
    have := hVW.length_le
    rw [List.append_nil] at hW
    simp [hW] at this
  | @deal r n k a _ ih =>
    intro V s R hV hR
    obtain ⟨s₁, h1, h2⟩ := hF.all' (R' := fun j => (R j).dealt r n) (fun j => (hR j).1)
      fun j s₁ _ h => hF.deal s₁ j _ r n _ h (node hV hR j)
    exact round .dealt hV rfl h1 (fun j => ⟨h2 j, hdealt j _ r n (hR j).2.1, by simp [Rec.dealt, (hR j).2.2]⟩) (by simp) (by simp) ih
  | @take k a _ ih =>
    intro V s R hV hR
    obtain ⟨s₁, h1, h2⟩ := hF.all' (R' := fun j => (R j).taken (got j (R j))) (fun j => (hR j).1)
      fun j s₁ _ h => hF.take s₁ j _ _ _ h (node hV hR j)
    exact round .taken hV rfl h1 (fun j => ⟨h2 j, htaken j _ (hR j).2.1, by simp [Rec.taken, (hR j).2.2]⟩) (by simp) (by simp) ih
  | @shows v k a _ ih =>
    intro V s R hV hR
    obtain ⟨s₁, h1, h2⟩ := hF.all' (R' := fun j => (R j).next (.shown (v.map Show.value))) (fun j => (hR j).1)
      fun j s₁ _ h => hF.shown s₁ j _ _ _ _ h (node hV hR j) (by simp)
    exact round (.shown (v.map Show.value)) hV (by simp) h1 (fun j => ⟨h2 j, hnext j _ _ (hR j).2.1 (by simp), by simp [Rec.next, (hR j).2.2]⟩)
      (by simp) (by simp) ih
  | @echo k a _ ih =>
    intro V s R hV hR
    obtain ⟨s₁, h1, h2⟩ := hF.all (R' := R) (fun j => (hR j).1)
      (fun j s => (j, F.echo V) ∈ s.said ∧ ((∃ o, k = .pass o) → F.Last j V s))
      (fun j _ _ h h' => ⟨h.2.2 _ h'.1, fun e => hF.keepLast j _ _ _ h (h'.2 e)⟩) fun j s₁ _ h => by
        obtain ⟨s₂, a1, a2, a3⟩ := hF.say s₁ j _ _ h (node hV hR j)
        rw [(hR j).2.2] at a2 a3
        exact ⟨s₂, a1, a2, fun ⟨o, e⟩ => a3 ⟨_, by rw [e]; rfl⟩⟩
    obtain ⟨s₂, h3, h4⟩ := hF.all' (R' := fun j => (R j).next .echoed) (fun j => (h2 j).1)
      fun j s₂ ho h => hF.pass s₂ j _ _ h (node hV hR j) fun a => (hR j).2.2 ▸ ho.2.2 _ (h2 a).2.1
    exact round .echoed hV rfl (hF.on_trans h1 h3)
      (fun j => ⟨h4 j, hnext j _ _ (hR j).2.1 (by simp), by simp [Rec.next, (hR j).2.2]⟩) (by simp)
      (fun _ e j => hF.keepLast j _ _ _ h3 ((h2 j).2.2 e)) ih
  | @list v k a hv _ ih =>
    intro V s R hV hR
    obtain ⟨s₁, h1, h2⟩ := hF.all' (R' := fun j => (R j).next (.listed (lanePolys v))) (fun j => (hR j).1) fun j s₁ _ h => by
      have := hF.lists s₁ j _ _ _ _ h (node hV hR j) (opens_pointsOf hv j)
      rwa [List.length_map, polysOf_pointsOf hp hκ] at this
    exact round (.listed (lanePolys v)) hV (by simp [lanePolys_length]) h1
      (fun j => ⟨h2 j, hnext j _ _ (hR j).2.1 (by simp), by simp [Rec.next, (hR j).2.2]⟩) (by simp) (by simp) ih
  | @coin t k a _ ih =>
    intro V s R hV hR
    obtain ⟨s₁, h1, h2⟩ := hF.all' (R' := fun j => (R j).next (.coin c₀)) (fun j => (hR j).1)
      fun j s₁ _ h => hF.toss s₁ j _ _ _ h (node hV hR j)
    exact round (.coin c₀) hV rfl h1 (fun j => ⟨h2 j, hnext j _ _ (hR j).2.1 (by simp), by simp [Rec.next, (hR j).2.2]⟩) (by simp) (by simp) ih
  | @sealed v k a hv _ ih =>
    intro V s R hV hR
    obtain ⟨s₁, h1, h2⟩ := hF.all (R' := R) (fun j => (hR j).1) (fun j s => (j, F.sealOf V (pointsOf v j)) ∈ s.said ∧ F.B s)
      (fun j _ _ h h' => ⟨h.2.2 _ h'.1, hF.keepB _ _ h.2.1 h'.2⟩) fun j s₁ _ h => by
        have := hF.send s₁ j _ _ _ h (node hV hR j)
        rwa [(hR j).2.2, List.map_map] at this
    obtain ⟨s₂, h3, h4⟩ := hF.all' (R' := fun j => (R j).next (.sealed (lanePolys v))) (fun j => (h2 j).1) fun j s₂ ho h => by
      have := hF.sealed s₂ j _ _ _ _ h (node hV hR j) (opens_pointsOf hv j) fun a => (hR j).2.2 ▸ ho.2.2 _ (h2 a).2.1
      rwa [List.length_map, polysOf_pointsOf hp hκ] at this
    have j₀ : Fin p.M := ⟨0, by omega⟩
    exact round (.sealed (lanePolys v)) hV (by simp [lanePolys_length]) (hF.on_trans h1 h3)
      (fun j => ⟨h4 j, hnext j _ _ (hR j).2.1 (by simp), by simp [Rec.next, (hR j).2.2]⟩)
      (fun _ => hF.keepB _ _ h3.2.1 (h2 j₀).2.2) (by simp) ih
end Fam
end GyreHelped.Engine.Witness
