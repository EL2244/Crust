import GyreHelped.Engine.Proof.Carry.Step.RoundTakes
/-! # Facts of reached states for the hand-off and the rounds

A batch process that has passed keeps its view, so what a sender hands off is the same when it is read at a
later state; a live lane of a taken label is among the lanes taken under its run, whose count only grows; a holder's key reads the
table at its run's places alone; and the relation of the states is kept by a move that leaves the bare layer's records true. -/
noncomputable section
namespace GyreHelped.Engine.Rounds
open Classical Finset Function Common
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-! ## What a sender hands off -/

section Reach
variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s s' : State p L}
/-- A batch process that has passed keeps its view in every later state. -/
theorem later_frozen (h : Reached H expandA sl ω s) (hl : Later H expandA sl ω s s') {n : ℕ} {x : Proc p p.κ}
    {ns : Fin p.M → Nonce p} (hx : s.batches[n]? = some x) (hn : x.nonces = some ns) (hp : (x.signAt expandA ω x.view).Passed) :
    ∃ dn cn tn gt hl', s'.batches[n]? = some (x.upd dn cn tn gt x.view hl') ∧ Proc.Grows x (x.upd dn cn tn gt x.view hl') := by
  induction hl with
  | refl => exact ⟨_, _, _, _, _, hx, .refl x⟩
  | tail hl hn' ih =>
    obtain ⟨dn, cn, tn, gt, hl', hx₁, g₁⟩ := ih
    have hr := Relation.ReflTransGen.trans h hl
    have e := Next.extends H expandA sl ω hn'
    obtain ⟨mv, r, hpos⟩ := hn'
    have A := Leaves.of_possible (P := fun y : mv.Reply × State p L => Adds expandA sl ω _ y.2)
      (answer_adds (Q := Empty) (R := fun _ => Unit) H (Reached.core hr) (Reached.labelInv hr) mv) hpos
    obtain ⟨x₂, hx₂, g₂⟩ := e.batches n _ hx₁
    have hv := A.frozen n _ x₂ hx₁ hx₂ (by
      show (Proc.signAt expandA ω (x.upd dn cn tn gt x.view hl') x.view).Passed
      rw [signAt_stable expandA ω g₁ ((Reached.core h).batch n x hx).counted le_rfl]; exact hp)
    have g := g₁.trans g₂
    obtain ⟨dn', cn', tn', gt', vw', hl'', rfl⟩ := g.upd ((g.nonces ns hn).trans hn.symm)
    dsimp only at hv
    subst hv
    exact ⟨_, _, _, _, _, hx₂, g⟩
/-- What a sender that has passed hands off, read at any later state and on any table on which it has passed and holds a key. -/
theorem sentShare_later (h : Reached H expandA sl ω s) (hl : Later H expandA sl ω s s') {n : ℕ} {x : Proc p p.κ}
    {a : Fin p.M} {ns : Fin p.M → Nonce p} (hx : s.batches[n]? = some x) (ha : x.party = .inl a) (hn : x.nonces = some ns)
    (hp : (x.signAt expandA ω x.view).Passed) (ω' : Table p L) {outs : Fin x.task.val → Circuit.Out p.κ Fq}
    {key : KeyOut p L sl} (ho : x.signAt expandA ω' x.view = .pass outs) (hk : helperKey expandA sl ω' s a x.run = some key)
    (rq : Request p) (pub : List (Pub p)) (g : ℕ) (hg : g < x.task.val) :
    sentShare expandA sl ω' s' ⟨⟨x.run, x.task, ns⟩, rq, pub⟩ g a =
      ((outs ⟨g, hg⟩).xi, (outs ⟨g, hg⟩).x, Layer.packE (outs ⟨g, hg⟩).e, Layer.packMask (fun i => ((outs ⟨g, hg⟩).m i).value),
        fun i => if i ∈ rq.signers then Layer.dot L (fun e => sl.elt (key.levels rq.level i e))
          (L.pack (Layer.packE (outs ⟨g, hg⟩).e, (outs ⟨g, hg⟩).xi, (outs ⟨g, hg⟩).x)) else 0) := by
  obtain ⟨dn, cn, tn, gt, hl', hx', gr⟩ := later_frozen h hl hx hn hp
  have core := Reached.core h
  obtain ⟨j, hj, -, -, hns, -⟩ := (core.batch n x hx).own
  obtain rfl : j = a := Sum.inl.inj (hj.symm.trans ha)
  have hm : s'.member ⟨x.run, x.task, ns⟩ j = some (x.upd dn cn tn gt x.view hl') :=
    member_iff.2 ⟨by rw [show ((⟨x.run, x.task, ns⟩ : Rid p).nonces j).val = n from hns ns hn]; exact hx', ha, hn, rfl, rfl⟩
  have h1 : Proc.signAt expandA ω' (x.upd dn cn tn gt x.view hl') x.view = .pass outs :=
    (signAt_stable expandA ω' gr (core.batch n x hx).counted le_rfl).trans ho
  have h2 : helperKey expandA sl ω' s' j x.run = some key :=
    helperKey_stable expandA sl ω' (Later.extends H expandA sl ω hl) (fun y hy => (core.key y hy).counted) hk
  unfold sentShare
  simp only [hm]
  rw [h1, h2]
  simp only [dif_pos hg]
end Reach

/-! ## Lanes -/

theorem lanes_run {s : State p L} {r : Run p} {a : Name p} (h : a ∈ s.lanes r) : a.1.rid.run = r := by
  unfold State.lanes at h
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at h
  obtain ⟨lab, ⟨-, hl⟩, g, -, l, -, rfl⟩ := h
  simpa using hl
theorem took_mem {s : State p L} {a : Name p} {j : Fin p.N} {named : ℕ → Fin p.M → Layer.Share L p.N}
    (h : s.took a j = some named) : (j, a.1, named) ∈ s.takes := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := List.mem_of_find?_eq_some hy
  obtain ⟨rfl, h2⟩ : y.1 = j ∧ y.2.1 = a.1 := by simpa using List.find?_some hy
  rw [← h2]; exact h1
/-- A live lane of a taken label is among the lanes taken under its run. -/
theorem mem_lanes {s : State p L} {a : Name p} {j : Fin p.N} {named : ℕ → Fin p.M → Layer.Share L p.N} {d : Vec 6 Fq}
    (h : s.took a j = some named) (hd : a.pub = some (false, d)) : a ∈ s.lanes a.1.rid.run := by
  have ht := took_mem h
  obtain ⟨lab, g, l⟩ := a
  unfold State.lanes
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map]
  refine ⟨lab, ⟨by simpa using ⟨j, named, ht⟩, by simp⟩, g, ?_, l, ⟨List.mem_finRange l, by simp [hd]⟩, rfl⟩
  obtain ⟨i, hi, -⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨h1, h2, -⟩ := List.idxOf?_eq_some_iff.1 hi
  have h3 := List.getElem_mem h1
  rw [h2] at h3
  exact h3
theorem length_flatMap_le {α β : Type} (f : α → List β) {l l' : List α} (hl : l.Nodup) (hs : l ⊆ l') :
    (l.flatMap f).length ≤ (l'.flatMap f).length := by
  obtain ⟨u, hu, hu'⟩ := hl.subperm hs
  rw [← (hu.flatMap_right f).length_eq]
  exact (hu'.flatMap f).length_le
/-- The count of lanes taken under a run only grows. -/
theorem lanes_le {s s' : State p L} (h : s.takes <+: s'.takes) (r : Run p) : (s.lanes r).length ≤ (s'.lanes r).length := by
  unfold State.lanes
  refine length_flatMap_le _ (List.Nodup.filter _ (by simp only [List.nodup_reverse, List.nodup_dedup])) fun lab hl => ?_
  simp only [List.mem_filter, List.mem_dedup, List.mem_reverse, List.mem_map] at hl ⊢
  obtain ⟨⟨y, hy, rfl⟩, h2⟩ := hl
  exact ⟨⟨y, h.subset hy, rfl⟩, h2⟩

/-! ## A holder's key reads its run's places -/

theorem holderKey_agree (expandA : Rho → Mat) (sl : Key.Slots L) {r : Run p} {ω ω' : Table p L} (h : Table.Agree r ω ω')
    (s : State p L) (i : Fin p.N) : holderKey expandA sl ω s i r = holderKey expandA sl ω' s i r := by
  unfold holderKey
  extract_lets share S n
  split
  · simp only [h.helperKey_eq expandA sl s]
  · refine Option.bind_congr fun y _ => ?_
    extract_lets kept yv mv kept' yv' mv'
    have hk : kept = kept' := funext fun a => Option.bind_congr fun x hx => by rw [h.keyAt_eq expandA sl x (keyProc_run hx)]
    have hr : ∀ a z, kept' a = some z → z.1.maskStreams ω = z.1.maskStreams ω' := by
      intro a z hz
      obtain ⟨x, hx, hz⟩ := Option.bind_eq_some_iff.1 hz
      have : z.1 = x := by
        split at hz
        · rw [← Option.some.inj hz]
        · simp at hz
      rw [this, h.maskStreams_eq x (keyProc_run hx)]
    have hy : yv = yv' := by
      funext a
      simp only [yv, yv', hk]
      split
      · rfl
      · exact congrArg (Option.getD · 0) (Option.map_congr fun z hz => by rw [hr a z hz])
    have hm : mv = mv' := by
      funext a
      simp only [mv, mv', hk]
      split
      · rfl
      · exact congrArg (Option.getD · 0) (Option.map_congr fun z hz => by rw [hr a z hz])
    rw [hk, hy, hm]
end GyreHelped.Engine.Rounds
