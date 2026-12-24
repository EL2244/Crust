import Refine.GyreHelpedBatch.Proof.Play.BatchBase
/-! # The moves of a batch process -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable (ω : Table c.p lock) (n : ℕ) (pk : Rho × Vec 6 Fq)
/-- The node at which the model's process stands. -/
def nodeOf (e : Entry c) : Plan c.k Fq (Fin e.t → Circuit.Out c.k Fq) := (procOf O key e pk).signAt GyreHelped.expand ω e.y.view
/-- The record holds the entry's process at number `n`. -/
structure Up (s : Rec c) (e : Entry c) : Prop where
  reach : Reach ω s
  proc : s.batches[n]? = some (procOf O key e pk)
  deals : e.y.counts.length = dealsOf e.y.view
/-- Only process `n` and the log have changed. -/
def Moved (s s' : Rec c) (made : Log c.p) : Prop := ∃ m, s' = { s with batches := s.batches.set n m, said := made ++ s.said }
variable {O key ω n pk} {g : F11} {T : Tab c} {s s' s'' : Rec c} {e : Entry c}
theorem Moved.refl {m} (h : s.batches[n]? = some m) : Moved n s s [] := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨s.batches[n], by rw [List.set_getElem_self]; rfl⟩
theorem Moved.trans {a b} (h : Moved n s s' a) (h' : Moved n s' s'' b) : Moved n s s'' (b ++ a) := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨m', rfl⟩ := h'
  exact ⟨m', by simp⟩
theorem like (e : Entry c) : (nodeOf O key ω pk e).map nil forget = (e.blank O key).map nil forget :=
  (sign_skel e pk _).trans (blank_skel e).symm
theorem node_skel' (e : Entry c) : (nodeOf O key ω pk e).map nil forget = (skel c e.t).run e.y.view := sign_skel e pk _

/-- One move of the process, as a step of its plan. -/
def stepOf (O : Oracles) (key : Keys c) (ω : Table c.p lock) (pk : Rho × Vec 6 Fq) (e : Entry c) (mv : Move c.p lock) (said : Log c.p) :
    Host c (List (List Fq) × Proc c.p c.k × Log c.p) :=
  stepPlan { echo := .echo e.rid, sealOf := none, coin := fun V t => (.inl (e.rid, V), t) } e.j
    (fun k => ((procOf O key e pk).held ω (.inl (e.t, e.ns)) e.y.view k).2)
    (fun k nm cnt => (List.finRange c.M).map (Deal.sent c.g cnt
      (Proc.streams ω { procOf O key e pk with dealNamed := (procOf O key e pk).dealNamed ++ [nm] } (.inl (e.t, e.ns)) k) e.j))
    (nodeOf O key ω pk e) mv (procOf O key e pk) said
theorem proc_step (h : s.batches[n]? = some (procOf O key e pk)) (mv : Move c.p lock) :
    procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv (.inl n) s =
      (fun y => (y.1, { s with batches := s.batches.set n y.2.1, said := y.2.2 })) <$> stepOf O key ω pk e mv s.said := by
  unfold procStep
  simp only [h]
  rfl
/-- A move whose step is `pure (out, m, said)`. -/
theorem Up.stepped (h : Up O key ω n pk s e) {mv : Move c.p lock} {v : List (List Fq)} {e' : Entry c} {made out}
    (d : Under T (procStep GyreHelped.expand slots (fun _ _ _ _ v => v) ω mv (.inl n) s) (v, s')) (r : Reach ω s')
    (st : ∀ y, Under T (stepOf O key ω pk e mv s.said) y → y = (out, procOf O key e' pk, made ++ s.said))
    (hd : e'.y.counts.length = dealsOf e'.y.view) : v = out ∧ Up O key ω n pk s' e' ∧ Moved n s s' made := by
  rw [proc_step h.proc, under_map] at d
  obtain ⟨y, u, d⟩ := d
  obtain rfl := st y u
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj d
  exact ⟨rfl, ⟨r, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h.proc).1, hd⟩, _, rfl⟩
theorem dealsOf_snoc {κ : ℕ} (V : List (Engine.Input κ)) (i) : dealsOf (V ++ [i]) = dealsOf V + if i = .dealt then 1 else 0 := by
  simp [dealsOf, List.countP_append, List.countP_cons]
theorem step_eq {mv said y a} (e1 : stepOf O key ω pk e mv said = pure a) (u : Under T (stepOf O key ω pk e mv said) y) : y = a := by
  rw [e1] at u; exact u.symm

variable (h : Up O key ω n pk s e)
include h
theorem Up.take {k v e'} (hn : nodeOf O key ω pk e = .take k) (d : Did g ω T (e.taken O key n v) s e' s') :
    e' = { e with y := { e.y.after [.taken] with got := e.y.got ++ [v] } } ∧ Up O key ω n pk s' e' ∧ Moved n s s' [] := by
  obtain ⟨o, s₁, d1, d2⟩ := did_bind.1 d
  obtain ⟨rfl, rfl⟩ := did_pure.1 d2
  refine ⟨rfl, (h.stepped (out := []) (did_move.1 d1) (d1.reach h.reach).1 (fun y => step_eq ?_) ?_).2⟩
  · unfold stepOf stepPlan
    rw [hn]
    simp only [procOf, Helper.after, List.length_append, List.length_singleton, List.range_succ, List.map_append, List.map_singleton]
    rfl
  · exact h.deals.trans (by simp [Helper.after, dealsOf_snoc])
theorem Up.pass {k v} (hn : nodeOf O key ω pk e = .echo k) (hs : ∀ a ∉ c.Ch, (a, Said.echo e.rid e.y.view) ∈ s.said)
    (d : Did g ω T (move (.pass (.inl n))) s v s') : Up O key ω n pk s' { e with y := e.y.after [.echoed] } ∧ Moved n s s' [] := by
  refine (h.stepped (out := []) (did_move.1 d) (d.reach h.reach).1 (fun y => step_eq ?_) ?_).2
  · unfold stepOf stepPlan
    rw [hn]
    refine (if_neg (by simp [procOf])).trans ?_
    dsimp only
    rw [if_pos (by exact hs)]
    rfl
  · exact h.deals.trans (by simp [Helper.after, dealsOf_snoc])
theorem Up.shown {x k v} {o : List (Fin c.k → Fq)} (hn : nodeOf O key ω pk e = .show x k) (ho : o.length = x.length) (dg pairs)
    (d : Did g ω T (move (.shown (.inl n) (o.map ofFn))) s v s') :
    Up O key ω n pk s' { e with y := { e.y with dg := dg, view := e.y.view ++ [.shown o], pairs := pairs } } ∧ Moved n s s' [] := by
  have e1 : (o.map ofFn).map lanesOf = o := by
    rw [List.map_map]
    exact List.map_id'' (fun f => _root_.funext fun s => by simp [lanesOf]) _
  refine (h.stepped (out := []) (did_move.1 d) (d.reach h.reach).1 (fun y => step_eq ?_) ?_).2
  · unfold stepOf stepPlan
    rw [hn]
    refine (if_neg (by simp [procOf])).trans ?_
    dsimp only
    rw [if_pos ((List.length_map _).trans ho), e1]
    rfl
  · exact h.deals.trans (by simp [dealsOf_snoc])
theorem Up.lists {x k v L} (hn : nodeOf O key ω pk e = .list x k) (ho : Opens (p := c.p) e.j x L) (dg)
    (d : Did g ω T (move (.lists (.inl n) L)) s v s') :
    Up O key ω n pk s' { e with y := { e.y with dg := dg, view := e.y.view ++ [.listed (polysOf c.M x.length L)] } } ∧ Moved n s s' [] := by
  refine (h.stepped (out := []) (did_move.1 d) (d.reach h.reach).1 (fun y => step_eq ?_) ?_).2
  · unfold stepOf stepPlan
    rw [hn]
    refine (if_neg (by simp [procOf])).trans ?_
    dsimp only
    rw [if_pos ho]
    rfl
  · exact h.deals.trans (by simp [dealsOf_snoc])
theorem Up.toss {t k v r} (hn : nodeOf O key ω pk e = .coin t k) (hr : T (.coin (.inl (e.rid, Input.hashed e.y.view), t)) = some r)
    (d : Did g ω T (move (.toss (.inl n))) s v s') : Up O key ω n pk s' { e with y := e.y.after [.coin r] } ∧ Moved n s s' [] := by
  refine (h.stepped (out := []) (did_move.1 d) (d.reach h.reach).1 (fun y u => ?_) ?_).2
  · unfold stepOf stepPlan at u
    rw [hn] at u
    dsimp only at u
    rw [if_neg (by simp [procOf]), under_map] at u
    obtain ⟨a, ⟨v, e1, rfl⟩, rfl⟩ := u
    obtain rfl : r = v := Option.some.inj (hr.symm.trans e1)
    rfl
  · exact h.deals.trans (by simp [Helper.after, dealsOf_snoc])
theorem Up.echo {k v} (hn : nodeOf O key ω pk e = .echo k) (d : Did g ω T (move (.echo (.inl n))) s v s') :
    Up O key ω n pk s' e ∧ Moved n s s' [(e.j, .echo e.rid e.y.view)] := by
  refine (h.stepped (out := []) (did_move.1 d) (d.reach h.reach).1 (fun y => step_eq ?_) h.deals).2
  unfold stepOf stepPlan
  rw [hn]
  exact if_neg (by simp [procOf])
theorem Up.sendShow {x k v} (hn : nodeOf O key ω pk e = .show x k) (d : Did g ω T (move (.send (.inl n))) s v s') :
    v = [x.mapIdx fun i y => y.value - ((procOf O key e pk).held ω (.inl (e.t, e.ns)) e.y.view (takesIn e.y.view - 1)).2
      (coversUsed e.y.view + i)] ∧ Up O key ω n pk s' e ∧ Moved n s s' [] := by
  refine h.stepped (did_move.1 d) (d.reach h.reach).1 (fun y => step_eq ?_) h.deals
  unfold stepOf stepPlan
  rw [hn]
  exact if_neg (by simp [procOf])
theorem Up.sendList {x k v} (hn : nodeOf O key ω pk e = .list x k) (own) (d : Did g ω T (move (.send (.inl n))) s v s') :
    v = [x.map (·.1)] ∧ Up O key ω n pk s' { e with own := own } ∧ Moved n s s' [] := by
  refine h.stepped (did_move.1 d) (d.reach h.reach).1 (fun y => step_eq ?_) h.deals
  unfold stepOf stepPlan
  rw [hn]
  exact if_neg (by simp [procOf])
theorem Up.deal {r a k v} (hn : nodeOf O key ω pk e = .deal r a k)
    (d : Did g ω T (move (.deal (.inl n) (e.named O key e.y.counts.length true))) s v s') :
    let e' := { e with y := { e.y.after [.dealt] with counts := e.y.counts ++ [⟨r, a⟩] } }
    v = (List.finRange c.M).map (Deal.sent c.g ⟨r, a⟩ ((procOf O key e' pk).streams ω (.inl (e.t, e.ns)) e.y.counts.length) e.j) ∧
      Up O key ω n pk s' e' ∧ Moved n s s' [] := by
  refine h.stepped (did_move.1 d) (d.reach h.reach).1 (fun y => step_eq ?_) ?_
  · unfold stepOf stepPlan
    rw [hn]
    simp only [procOf, Helper.after, List.length_append, List.length_singleton, List.range_succ, List.map_append, List.map_singleton,
      List.length_map, List.length_range]
    rfl
  · simp [Helper.after, dealsOf_snoc, h.deals]
end Refine.GyreHelpedBatch.Play
