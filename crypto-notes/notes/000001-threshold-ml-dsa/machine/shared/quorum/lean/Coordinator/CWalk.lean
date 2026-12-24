import Coordinator.CHall
import Coordinator.JRun
/-! The stage of a dispute follows its specification. -/
namespace Threshold.Moulin.Out.C
open Skel E2E E2E.RO Spec Classical Lang
variable {R : Coordinator} {Rep : Option (Case × DisputeCoord) → Store → Prop} {O : Oracle} {o : Ops} {w : Nat} {hon : Nat → Prop}
  {serve : Unit → Nat → Bytes → Orc (Bytes × Unit × Bool)} {ans : Nat → Bytes → Bytes} {c : Case} {s : Stage Unit} {t : Hall}

structure CTie (Rep : Option (Case × DisputeCoord) → Store → Prop) (c : Case) (s : Stage Unit) (t : Hall) : Prop where
  phaseCoord : Rep (some (c, t.D)) s.phaseCoord
  eqs : s.queue = t.queue ∧ s.good = t.good ∧ s.told = t.told ∧ s.lates = t.lates ∧ s.flag = false
  calls : ∀ k, ∀ q ∈ t.queue k, k < 128 ∧ IsBytes q ∧ q.head? = some 13
/-- Without a case. -/
structure CDead (Rep : Option (Case × DisputeCoord) → Store → Prop) (s : Stage Unit) : Prop where
  phaseCoord : Rep none s.phaseCoord
  eqs : (∀ k, s.queue k = []) ∧ s.flag = false ∧ (s.told = [] ∧ s.lates = 0 ∨ s.told = [0, 0, 1])
theorem cw_byte (h : Octets) (k : Nat) : h.nat.getD k 0 < 256 ∧ h.nat.headD 0 < 256 := by
  have g : ∀ k, h.nat.getD k 0 < 256 := fun k => by
    rw [List.getD_eq_getElem?_getD]
    cases e : h.nat[k]? with
    | none => decide
    | some v => exact st_isBytes_nat h v (List.mem_of_getElem? e)
  refine ⟨g k, ?_⟩
  have := g 0
  revert this
  cases h.nat <;> exact id
theorem cw_run {q : Lang.Proc} {a b r : Bytes} {Q : Store → Prop} (h : Did s.phaseCoord (marks O q [s.phaseCoord.1, s.phaseCoord.2, a, b, [], []]) r Q)
    {p : Bytes × Stage Unit → Prop} (k : ∀ z, Q z → p (r, { s with phaseCoord := z })) : Always O p (s.run q a b) :=
  let ⟨z, u, v⟩ := run_gives h; .of_gives v (k z u)
theorem cw_hand (hS : Sits R Rep) (T : Tied O o) {x k a} (h : Rep x s.phaseCoord) (hk : k < 128) (ba : IsBytes a) {p : Stage Unit → Prop}
    (g : ∀ z, Rep (x.map fun x => (x.1, x.2.take o x.1 k a)) z → p { s with phaseCoord := z }) : Always O p ((s.run R.take a [k % 256]).map (·.2)) := by
  rw [Nat.mod_eq_of_lt (by omega)]
  exact Always.map (cw_run (hS.take O o T x _ a k h ba hk) g)
theorem cw_fold {σ σ' : Type} {f : σ → Nat → Orc σ} {g : σ' → Nat → σ'} {I : σ → σ' → Prop}
    (h : ∀ s t k, k < 128 → I s t → Always O (I · (g t k)) (f s k)) :
    ∀ (l : List Nat), (∀ k ∈ l, k < 128) → ∀ s t, I s t → Always O (I · (l.foldl g t)) (l.foldlM f s)
  | [], _, _, _, i => i
  | k :: l, m, s, t, i => Always.bind ((h s t k (m k List.mem_cons_self) i).mono fun s' j =>
      cw_fold h l (fun u z => m u (List.mem_cons_of_mem _ z)) s' _ j)
theorem cw_head (D : DisputeCoord) (k : Nat) : (D.dial c k).2 = [] ∨ (D.dial c k).2.head? = some 13 := by
  by_cases e : ¬ D.out k = true
  · exact .inl (if_pos e)
  · exact .inr (congrArg List.head? (if_neg e))
theorem cw_upd {p : Nat → Bytes → Prop} {Q : Nat → List Bytes} (h : ∀ k, ∀ q ∈ Q k, p k q) {k : Nat} {l : List Bytes} (g : ∀ q ∈ l, p k q) :
    ∀ u, ∀ q ∈ E2E.upd Q k l u, p u q := fun u q m => by
  unfold E2E.upd at m
  split at m
  · next e => exact e ▸ g q m
  · exact h u q m
theorem ctie_move (hS : Sits R Rep) (T : Tied O o) (hw : w ≤ 128)
    (hs : ∀ k a, IsBytes a → a.head? = some 13 → Gives O (serve () k a) (ans k a.tail, (), false) ∧ IsBytes (ans k a.tail))
    (h : CTie Rep c s t) (m : Move) : Always O (fun r => CTie Rep c r.2 (t.move o c ans w hon m)) (move R serve w hon s m) := by
  obtain ⟨dk, ⟨⟩, q, gd, fl, td, fu, la⟩ := s
  obtain ⟨D, q', gd', td', la'⟩ := t
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : q = q' ∧ gd = gd' ∧ td = td' ∧ la = la' ∧ fl = false := h.eqs
  have tl := fun k => cw_upd h.calls (k := k) (l := (q k).tail) fun u z => h.calls k u (List.mem_of_mem_tail z)
  cases m with
  | xof p => exact h
  | hand k a =>
    refine Always.map ?_
    dsimp only [Hall.move]
    split
    · next e => exact cw_hand hS T h.phaseCoord (by omega) (st_isBytes_nat a) fun z r => ⟨r, h.eqs, h.calls⟩
    · exact h
  | take k =>
    refine Always.map ?_
    dsimp only [Hall.move]
    cases e : (q k).head? with
    | none => exact h
    | some a =>
      obtain ⟨a1, a2, a3⟩ := h.calls k a (List.mem_of_mem_head? e)
      dsimp only
      split
      · refine Always.bind (.of_gives (hs k a a2 a3).1 ?_)
        refine cw_hand (x := some (c, D)) hS T (by exact h.phaseCoord) a1 (hs k a a2 a3).2 fun z r => ⟨r, ⟨rfl, ?_, rfl, rfl, rfl⟩, tl k⟩
        exact List.filter_eq_self.2 fun u _ => decide_eq_true fun y => nomatch a3.symm.trans y.2.1
      · exact h
  | skip k =>
    refine Always.map ?_
    dsimp only [Hall.move]
    split
    · next e =>
      obtain ⟨a, ma⟩ := List.exists_mem_of_ne_nil _ e
      exact cw_hand (x := some (c, D)) (a := []) hS T (by exact h.phaseCoord) (h.calls k a ma).1 nofun fun z r => ⟨r, ⟨rfl, rfl, rfl, rfl, rfl⟩, tl k⟩
    · exact h
  | drop k => exact ⟨h.phaseCoord, ⟨rfl, rfl, rfl, rfl, rfl⟩, h.calls⟩
  | next u =>
    refine Always.map (Always.bind (cw_run (hS.next O _ _ _ h.phaseCoord (cw_byte u 0).2) fun z r => ?_))
    refine cw_fold (I := CTie Rep c) (fun s t k hk i => Always.map (cw_run (hS.call O _ _ k _ i.phaseCoord hk (cw_byte u (k + 1)).1) fun z r => ?_)) _
      (fun k m => Nat.lt_of_lt_of_le (List.mem_range.1 m) hw) _ _ ⟨r, ⟨rfl, rfl, rfl, rfl, rfl⟩, h.calls⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := i.eqs
    refine ⟨r, ⟨by rw [e1]; rfl, e2, e3, e4, ?_⟩, cw_upd i.calls fun v m => (List.mem_append.1 m).elim (i.calls k v) fun m => ?_⟩
    · refine Bool.or_eq_false_iff.2 ⟨e5, decide_eq_false fun y => ?_⟩
      replace y : (t.D.dial c k).2.head? = some 7 := y
      rcases cw_head (c := c) t.D k with v | v <;> rw [v] at y <;> cases y
    · obtain ⟨m1, m2⟩ := List.mem_filter.1 m
      obtain rfl := List.mem_singleton.1 m1
      exact ⟨hk, hS.bytes _ _ i.phaseCoord k hk, (cw_head t.D k).resolve_left (of_decide_eq_true m2)⟩
theorem cdead_move (hS : Sits R Rep) (T : Tied O o) (hw : w ≤ 128) (h : CDead Rep s) (m : Move) :
    Always O (fun r => CDead Rep r.2 ∧ r.2.good ⊆ s.good) (move R serve w hon s m) := by
  have same' : CDead Rep s ∧ s.good ⊆ s.good := ⟨h, List.Subset.refl _⟩
  cases m with
  | xof p => exact same'
  | hand k a =>
    refine Always.map ?_
    dsimp only
    split
    · next e => exact cw_hand hS T h.phaseCoord (by omega) (st_isBytes_nat a) fun z r => ⟨⟨r, h.eqs⟩, same'.2⟩
    · exact same'
  | take k =>
    refine Always.map ?_
    dsimp only
    rw [h.eqs.1 k]
    exact same'
  | skip k =>
    refine Always.map ?_
    dsimp only
    rw [if_neg (not_not_intro (h.eqs.1 k))]
    exact same'
  | drop k => exact ⟨⟨h.phaseCoord, h.eqs⟩, List.filter_sublist.subset⟩
  | next u =>
    refine Always.map (Always.bind (cw_run (hS.next O _ _ _ h.phaseCoord (cw_byte u 0).2) fun z r => ?_))
    refine cw_fold (g := fun (t : Unit) _ => t) (I := fun s' _ => CDead Rep s' ∧ s'.good ⊆ s.good)
      (fun s' _ k hk i => Always.map (cw_run (hS.call O _ _ k _ i.1.phaseCoord hk (cw_byte u (k + 1)).1) fun z r => ?_)) _
      (fun k m => Nat.lt_of_lt_of_le (List.mem_range.1 m) hw) _ () ⟨⟨r, h.eqs.1, h.eqs.2.1, .inr rfl⟩, List.filter_sublist.subset⟩
    refine ⟨⟨r, fun v => ?_, Bool.or_eq_false_iff.2 ⟨i.1.eqs.2.1, rfl⟩, i.1.eqs.2.2⟩, i.2⟩
    show (if v = k then s'.queue k ++ [] else s'.queue v) = []
    rw [i.1.eqs.1, i.1.eqs.1]; exact ite_self _
end Threshold.Moulin.Out.C
