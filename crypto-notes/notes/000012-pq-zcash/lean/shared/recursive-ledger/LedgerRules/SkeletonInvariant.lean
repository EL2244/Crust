import LedgerRules.PassiveSkeleton
/-! SOk is kept by every passive event; what is named stays named. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PassiveNames
open LedgerRules.AllowedLeakage LedgerRules.CoreLeakView LedgerRules.Priv.PlanLayout
def SLe (s u : CoreLeakView.S) : Prop := ∀ k, k < s.t.plans.length → let x := s.t.plan k; let y := u.t.plan k
  y.no = x.no ∧ y.part = x.part ∧ y.p = x.p ∧ ax u k = ax s k ∧ y.q = { x.q with ord := y.q.ord } ∧ (x.no = 0 → x.closed = true → y.closed = true ∧ y.q = x.q)
variable {g : Dial} {s u : CoreLeakView.S}
theorem ref_mono (h : SOk s) (l : SLe s u) (gt : s.t.got <+: u.t.got) {i m} (e : ref s i = (m, true)) : ref u i = (m, true) := by
  cases i with
  | out k i =>
    obtain ⟨a, b, _, d, _⟩ := l k (no_lt ((ref_outO h).1 e).1)
    simp only [ref, a, b] at e ⊢; rw [show u.aux.getD k default = _ from d]; exact e
  | chg k f =>
    simp only [ref, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at e ⊢
    obtain ⟨a, _, _, _, _, z⟩ := l k (no_lt e.2.1); have := z e.2.1 e.2.2
    exact ⟨this.2 ▸ e.1, a ▸ e.2.1, this.1⟩
  | got k =>
    obtain ⟨y, a, b⟩ := ref_got.1 e; obtain ⟨_, z⟩ := gt
    exact ref_got.2 ⟨y, by rw [← z, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a, b⟩
theorem sc_mono (h : SOk s) (l : SLe s u) (gt : s.t.got <+: u.t.got) {m} (c : scK s m) : scK u m :=
  c.imp (fun ⟨i, e⟩ => ⟨i, ref_mono h l gt e⟩) fun ⟨r, f, n, e⟩ => by
    obtain ⟨a, _, _, _, z, _⟩ := l _ (no_lt n.2); exact ⟨r, f, ⟨n.1, a ▸ n.2⟩, by rw [e, cfK, cfK, z]; rfl⟩
theorem POkO.mono (h : SOk s) (l : SLe s u) (gt : s.t.got <+: u.t.got) {k x a} (p : POkO s k x a) : POkO u k x a :=
  ⟨p.q, p.f, p.chg, p.cap, p.slot, fun i y e => let ⟨a, b, c, d, z⟩ := p.act i y e; ⟨a, b, c, fun k => ⟨sc_mono h l gt (d k).1, (d k).2⟩, z⟩, p.ord⟩
/-- plans, aux, got, credits and the number of events -/
def Fr (s u : CoreLeakView.S) (n : Nat) : Prop := u.t.plans = s.t.plans ∧ u.aux = s.aux ∧ u.t.got = s.t.got ∧ u.t.credits = s.t.credits ∧
  u.t.out.length = s.t.out.length + n ∧ u.seeds = s.seeds
theorem fr_put (h : Fr s u 0) (x e o) : Fr s (put u x e o) 1 := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, congrArg (· + 1) h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem fr_put? (h : Fr s u 0) (k x n e o) : Fr s (put? u k x n e o) 1 := by unfold put?; split <;> exact fr_put h ..
def idle : Ev → Bool | .plan .. | .join .. | .press .. | .deliver .. | .credit .. => false | _ => true
theorem fr_idle {e} (i : idle e = true) : Fr s (CoreLeakView.lowerEv g s e) 1 := by
  cases e <;> first | cases i; done | skip
  all_goals (unfold CoreLeakView.lowerEv; try dsimp only)
  all_goals repeat' first | apply fr_put | apply fr_put? | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | split
theorem le_of_eq (a : u.t.plans = s.t.plans) (b : u.aux = s.aux) : SLe s u := fun k _ => by
  simp only [Tab.plan, ax, a, b]; exact ⟨trivial, trivial, trivial, trivial, trivial, fun _ c => ⟨c, trivial⟩⟩
theorem ok_got (h : SOk s) (l : SLe s u) (a : u.aux.length = u.t.plans.length) (b : s.t.got <+: u.t.got ∧ GotN u) (c : ∀ x ∈ u.t.plans, tapeOf x.src < u.t.out.length + 2)
    (d : ∀ k, (u.t.plan k).no = 0 → POkO s k (u.t.plan k) (ax u k)) (e : ∀ y ∈ u.t.credits, y ∈ s.t.credits ∨ ∃ m, scK s m ∧ m.id = y.2.1 ∧ m.key = some y.1) : SOk u :=
  ⟨a, b.2, c, fun k n => (d k n).mono h l b.1, fun y m => let ⟨n, p, q⟩ := (e y m).elim (h.cred y) id; ⟨n, sc_mono h l b.1 p, q⟩⟩
theorem ok_of (h : SOk s) (l : SLe s u) (a : u.aux.length = u.t.plans.length) (b : u.t.got = s.t.got) (c : ∀ x ∈ u.t.plans, tapeOf x.src < u.t.out.length + 2)
    (d : ∀ k, (u.t.plan k).no = 0 → POkO s k (u.t.plan k) (ax u k)) (e : ∀ y ∈ u.t.credits, y ∈ s.t.credits ∨ ∃ m, scK s m ∧ m.id = y.2.1 ∧ m.key = some y.1) : SOk u :=
  ok_got h l a ⟨b ▸ List.prefix_refl _, by unfold GotN; rw [b]; exact h.got⟩ c d e
theorem low_out (e) : ∃ z, (CoreLeakView.lowerEv g s e).t.out = z :: s.t.out ∧ ((CoreLeakView.lowerEv g s e).t.got = s.t.got ∨
    ∃ a n t, e = .deliver a n t ∧ z = .notes [ext s n] ∧ (CoreLeakView.lowerEv g s e).t.got = s.t.got ++ [(n, ext s n)]) := by
  have p : ∀ (v : CoreLeakView.S) k x n e o (Q : LEv → Prop), v.t.out = s.t.out → v.t.got = s.t.got → ∃ z, (put? v k x n e o).t.out = z :: s.t.out ∧ ((put? v k x n e o).t.got = s.t.got ∨ Q z) :=
    fun v k x n e o Q a b => by unfold put?; split <;> exact ⟨_, congrArg _ a, .inl b⟩
  cases e
  case deliver => exact ⟨_, rfl, .inr ⟨_, _, _, rfl, rfl, rfl⟩⟩
  all_goals (simp only [reduceCtorEq, false_and, exists_false]; unfold CoreLeakView.lowerEv; try dsimp only)
  all_goals repeat' first | exact ⟨_, rfl, .inl rfl⟩ | exact p _ _ _ _ _ _ (fun _ => False) rfl rfl | split
theorem low_got {e} (n : ∀ a b c, e ≠ .deliver a b c) : (CoreLeakView.lowerEv g s e).t.got = s.t.got :=
  let ⟨_, _, z⟩ := low_out (g := g) (s := s) e; z.resolve_right fun ⟨_, _, _, q, _⟩ => n _ _ _ q
/-- every delivery was shown; no deliver event, no delivery -/
theorem got_out (x : List Ev) : (∀ y ∈ (CoreLeakView.run g x).t.got, .notes [y.2] ∈ (CoreLeakView.run g x).t.out) ∧ ((∀ a b c, .deliver a b c ∉ x) → (CoreLeakView.run g x).t.got = []) := by
  suffices ∀ s : CoreLeakView.S, (∀ y ∈ s.t.got, .notes [y.2] ∈ s.t.out) → (∀ y ∈ (x.foldl (CoreLeakView.lowerEv g) s).t.got, .notes [y.2] ∈ (x.foldl (CoreLeakView.lowerEv g) s).t.out) ∧
    ((∀ a b c, .deliver a b c ∉ x) → (x.foldl (CoreLeakView.lowerEv g) s).t.got = s.t.got) from this {} fun _ m => absurd m List.not_mem_nil
  induction x with
  | nil => exact fun s a => ⟨a, fun _ => rfl⟩
  | cons e l ih =>
    intro s a; obtain ⟨z, p, q⟩ := low_out (g := g) (s := s) e
    have := ih (CoreLeakView.lowerEv g s e) fun y m => by
      rw [p]; rcases q with q | ⟨_, _, _, _, rfl, q⟩ <;> rw [q] at m
      · exact .tail _ (a y m)
      · exact (List.mem_append.1 m).elim (fun m => .tail _ (a y m)) fun m => List.mem_singleton.1 m ▸ .head _
    exact ⟨this.1, fun n => (this.2 fun a b c m => n a b c (.tail _ m)).trans (low_got fun a b c q => n a b c (q ▸ .head _))⟩
theorem plan_set (r k) (x : PlanR) (a : u.t.plans = s.t.plans.set r x) : u.t.plan k = if r = k ∧ r < s.t.plans.length then x else s.t.plan k := by
  simp only [Tab.plan, a, List.getElem?_set]; by_cases e : r = k <;> by_cases l : r < s.t.plans.length <;> simp [e, l] <;> (subst e; simp [l])
theorem plan_app (h : SOk s) {x a} (p : u.t.plans = s.t.plans ++ [x]) (q : u.aux = s.aux ++ [a]) (k) :
    (u.t.plan k, ax u k) = if k = s.t.plans.length then (x, a) else (s.t.plan k, ax s k) := by
  have := h.len
  simp only [Tab.plan, ax, p, q, List.getD_eq_getElem?_getD, List.getElem?_append]
  rcases Nat.lt_trichotomy k s.t.plans.length with l | l | l
  · simp [l, this, Nat.ne_of_lt l]
  · simp [l, this]
  · simp [this, Nat.ne_of_gt l, Nat.not_lt.2 (Nat.le_of_lt l), List.getElem?_eq_none (Nat.le_of_lt l), List.getElem?_eq_none (this ▸ Nat.le_of_lt l : s.aux.length ≤ k),
      List.getElem?_cons, Nat.sub_ne_zero_of_lt l]
def outN (k : Nat) (hk : List Nat) (y : (Option Acct × Nat × Nat) × Nat) : Note :=
  mkNote y.1.1 y.1.2.1 (4 * cp (2 * k) y.2 + 1) (4 * cp (2 * k) y.2 + 1) 0 (hk.getD y.2 0)
def addPlan (s : CoreLeakView.S) (x : PlanR) (a : Aux) (sd : List (Note × Nat)) : CoreLeakView.S := { s with t.plans := s.t.plans ++ [x], aux := s.aux ++ [a], seeds := sd }
/-- a fresh request with own = false -/
theorem plan_new (h : SOk s) (ow : g.own = false) (r p tip ins outs pub cap chg memo len ext hk ok) :
    let u := CoreLeakView.lowerEv g s (.plan r p tip ins outs pub cap chg memo len ext hk 0 ok); let k := s.t.plans.length
    ∃ q src no, u = put (addPlan s { p, q, part := q, src, no }
        ⟨cap, (ht s tip - 1) / g.E, (List.range (ins.length + outs.length)).map some, ins.length, ext.till != 0⟩ u.seeds) .hid .nil (some (no == 0)) ∧
      u.seeds = s.seeds ++ (outs.zipIdx.map fun y => (outN k hk y, y.1.2.2)).filter (fun y => no = 0 && y.2 > 0) ∧ tapeOf src = s.t.out.length + 2 ∧
      q = ⟨((ins.map fun x => (true, (ref s x.2).1)) ++ outs.zipIdx.map fun y => (false, outN k hk y)).zipIdx.map fun y => ⟨2 * k, y.2, y.1.1, y.1.2⟩,
        2 * k, q.cap, pub, if len = 0 then 0 else memo, len, ext, mkNote chg q.cap (4 * (2 * k) + 2) (4 * (2 * k) + 2) 1 (hk.getD outs.length 0), 2 * k, []⟩ ∧
      (no = 0 → (∀ x ∈ ins, s.t.credited tip x.1 (ref s x.2) = true) ∧ q.cap = cap ∧ cap ≤ g.MAX ∧ (∀ o ∈ outs, o.2.1 ≤ g.MAX) ∧ 0 < ins.length + outs.length) := by
  intro u k
  have fi : ∀ e : Option Ev, tapeOf e = s.t.out.length + 2 → (s.t.plans.findIdx fun y => decide (y.src = e) && decide (y.no = 0)) = k := fun e z =>
    List.findIdx_eq_length.2 fun x m => by have := h.src x m; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact .inl fun c => by rw [c] at this; omega
  have ft : ∀ {α : Type} (l : List α), l.filter (fun _ => true) = l := by simp
  have sl : (List.range ins.length).map some ++ (List.range outs.length).map (fun i => some (ins.length + i)) = (List.range (ins.length + outs.length)).map some := by
    simp [List.range_add]
  have sm : ∀ (l : List (Option Acct × Nat × Nat)) j, ((l.zipIdx j).map fun y => (y.1.2.1 : Int)).sum = ((l.map (·.2.1)).sum : Nat) := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => intro j; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]; omega
  simp only [u, CoreLeakView.lowerEv, ow, Bool.false_and, Bool.not_false, ft, if_true, Bool.false_eq_true, if_false, List.length_range, sl, addPlan]
  rw [fi _ rfl]
  refine ⟨_, _, _, Eq.refl _, ?_, ?_, ?_, fun n => ?_⟩
  · rfl
  · rfl
  · simp only [List.map_map]; rfl
  simp only [why, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.foldl_nil, Nat.or_zero, Nat.add_eq_zero_iff, ite_eq_left_iff, Bool.not_eq_true,
    Bool.and_eq_true, List.map_map, Function.comp_def, mkNote, sm, Nat.succ_ne_zero, imp_false, Bool.not_eq_false, Decidable.not_not, decide_eq_true_eq, List.all_eq_true] at n ⊢
  obtain ⟨a, _, ⟨⟨⟨⟨⟨⟨b, c⟩, _⟩, d⟩, e⟩, _⟩, _⟩, _⟩ := n
  refine ⟨a, by omega, by omega, fun o m => ?_, ?_⟩
  · obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
    exact d _ (List.mem_map_of_mem (a := (outs[i], i)) (by simp [List.mem_zipIdx_iff_getElem?, l]))
  · cases ins <;> cases outs <;> simp at e ⊢ <;> omega
def totK (s : CoreLeakView.S) (ins : List (Acct × NRef)) (pub : Int) : Int := ((ins.map fun x => (ref s x.2).1).map (·.v)).sum - pub
def toChg (outs : List (Option Acct × Nat × Nat)) (chg : Option Acct) (hk : List Nat) (i : Nat) : Bool := (outs[i]?).any (·.1 = chg) && hk.getD i 0 = hk.getD outs.length 0
def slotK (fold : Nat → Bool) (k n : Nat) : List (Option Nat) :=
  (List.range k).map some ++ (List.range n).map fun i => if fold i then none else some (k + ((List.range i).filter (!fold ·)).length)
theorem slotK_fm (fold k) : ∀ n, (slotK fold k n).filterMap id = List.range (k + ((List.range n).filter (!fold ·)).length)
  | 0 => by simp [slotK, List.filterMap_map]
  | n + 1 => by
    have := slotK_fm fold k n; unfold slotK at this ⊢
    rw [List.range_succ, List.map_append, ← List.append_assoc, List.filterMap_append, this, List.filter_append, List.length_append]
    cases e : fold n <;> simp [e, ← Nat.add_assoc, List.range_succ]
theorem slotK_get (fold k n) (i : Nat) : ((slotK fold k n)[i]?.join).isSome = decide (i < k ∨ i - k < n ∧ fold (i - k) = false) ∧ (i < k → (slotK fold k n)[i]?.join = some i) := by
  unfold slotK; by_cases c : i < k
  · rw [List.getElem?_append_left (by simpa using c)]; simp [c]
  · rw [List.getElem?_append_right (by simpa using c)]; by_cases d : i - k < n <;> simp [c, d]; cases fold (i - k) <;> simp
/-- the requested actions by name; none: folded -/
def optK (s : CoreLeakView.S) (fold : Nat → Bool) (ins : List (Acct × NRef)) (outs : List (Option Acct × Nat × Nat)) (hk : List Nat) : List (Option (Bool × Note)) :=
  (ins.map fun x => some (true, (ref s x.2).1)) ++ outs.zipIdx.map fun y => if fold y.2 then none else some (false, outN s.t.plans.length hk y)
theorem optK_get (fold ins outs hk) (i : Nat) : (optK s fold ins outs hk)[i]?.join = if i < ins.length then (ins[i]?).map fun x => (true, (ref s x.2).1) else
    (outs[i - ins.length]?).bind fun o => if fold (i - ins.length) then none else some (false, outN s.t.plans.length hk (o, i - ins.length)) := by
  unfold optK; split <;> rename_i c
  · rw [List.getElem?_append_left (by simpa using c)]; simp [c]
  · rw [List.getElem?_append_right (by simpa using c), List.length_map, List.getElem?_map, List.getElem?_zipIdx]; cases outs[i - ins.length]? <;> simp
theorem optK_at {fold ins outs hk} {i j : Nat} (e : (slotK fold ins.length outs.length)[i]?.join = some j) :
    ((optK s fold ins outs hk).filterMap id)[j]? = (optK s fold ins outs hk)[i]?.join :=
  (cmp_get _ _ 0 _ (fun i => by
    rw [(slotK_get ..).1, optK_get]; split <;> rename_i c
    · simp [c]
    · by_cases d : i - ins.length < outs.length <;> simp [c, d]; cases fold (i - ins.length) <;> simp) (List.range_eq_range' ▸ slotK_fm ..) i j e).2
/-- a fresh request in any layout -/
theorem plan_newO (h : SOk s) (r p tip ins outs pub cap chg memo len ext hk ok) :
    let u := CoreLeakView.lowerEv g s (.plan r p tip ins outs pub cap chg memo len ext hk 0 ok); let k := s.t.plans.length
    let fold i := g.own && decide (totK s ins pub ≤ g.MAX) && toChg outs chg hk i && !(ins.isEmpty && (List.range outs.length).all (toChg outs chg hk))
    ∃ q src no, u = put (addPlan s { p, q, part := q, src, no } ⟨cap, (ht s tip - 1) / g.E, slotK fold ins.length outs.length, ins.length, ext.till != 0⟩ u.seeds) .hid .nil (some (no == 0)) ∧
      u.seeds = s.seeds ++ ((outs.zipIdx.filter (!fold ·.2)).map fun y => (outN k hk y, y.1.2.2)).filter (fun y => no = 0 && y.2 > 0) ∧ tapeOf src = s.t.out.length + 2 ∧
      q = ⟨((optK s fold ins outs hk).filterMap id).zipIdx.map fun y => ⟨2 * k, y.2, y.1.1, y.1.2⟩,
        2 * k, q.cap, pub, if len = 0 then 0 else memo, len, ext, mkNote chg q.cap (4 * (2 * k) + 2) (4 * (2 * k) + 2) 1 (hk.getD outs.length 0), 2 * k, []⟩ ∧
      q.acts.length = ins.length + ((List.range outs.length).filter (!fold ·)).length ∧
      q.cap = (totK s ins pub - ((outs.zipIdx.filter (!fold ·.2)).map fun y => (y.1.2.1 : Int)).sum).toNat ∧
      (no = 0 → (∀ x ∈ ins, s.t.credited tip x.1 (ref s x.2) = true) ∧ cap ≤ q.cap ∧ q.cap ≤ g.MAX ∧ (∀ y ∈ outs.zipIdx, fold y.2 = false → y.1.2.1 ≤ g.MAX) ∧ 0 < q.acts.length) := by
  intro u k fold
  have fi : ∀ e : Option Ev, tapeOf e = s.t.out.length + 2 → (s.t.plans.findIdx fun y => decide (y.src = e) && decide (y.no = 0)) = k := fun e z =>
    List.findIdx_eq_length.2 fun x m => by have := h.src x m; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact .inl fun c => by rw [c] at this; omega
  have fm : ∀ {α β : Type} (p : α → Bool) (f : α → β) (l : List α), (l.map fun y => if p y then none else some (f y)).filterMap id = (l.filter (!p ·)).map f := fun p f l => by
    induction l with | nil => rfl | cons a l ih => cases e : p a <;> simp [e, ← ih]
  have sm : ∀ (l : List (Option Acct × Nat × Nat)) j, (((l.zipIdx j).filter (!fold ·.2)).map fun y => (y.1.2.1 : Int)).sum ≤ ((l.map (·.2.1)).sum : Nat) := fun l => by
    induction l with
    | nil => exact fun _ => Int.le_refl _
    | cons a l ih => intro j; have := ih (j + 1); rw [List.zipIdx_cons, List.filter_cons]; split <;> simp only [List.map_cons, List.sum_cons] <;> omega
  have ac : (optK s fold ins outs hk).filterMap id = (ins.map fun x => (ref s x.2).1).map (true, ·) ++
      ((outs.zipIdx.filter (!fold ·.2)).map fun y => (outN k hk y, y.1.2.2)).map (false, ·.1) := by
    rw [optK, List.filterMap_append, fm (fun y : _ × Nat => fold y.2)]; simp [List.filterMap_map, Function.comp_def, k]
  have cq : (((outs.zipIdx.filter (!fold ·.2)).map fun y => (outN k hk y, y.1.2.2)).map fun y => (y.1.v : Int)).sum =
      ((outs.zipIdx.filter (!fold ·.2)).map fun y => (y.1.2.1 : Int)).sum := by rw [List.map_map]; rfl
  simp only [u, CoreLeakView.lowerEv, if_true, addPlan, ac]
  rw [fi _ rfl]
  refine ⟨_, _, _, Eq.refl _, rfl, rfl, rfl, ?_, congrArg (fun z => (totK s ins pub - z).toNat) cq, fun n => ?_⟩
  · have := congrArg (fun l => (l.filter (!fold ·)).length) (List.zipIdx_map_snd 0 outs)
    simp only [List.filter_map, List.length_map, ← List.range_eq_range', List.length_zipIdx, List.length_append] at this ⊢; exact congrArg _ this
  simp only [why, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.foldl_nil, Nat.or_zero, Nat.add_eq_zero_iff, ite_eq_left_iff, Bool.not_eq_true,
    Bool.and_eq_true, Nat.succ_ne_zero, imp_false, Bool.not_eq_false, Decidable.not_not, decide_eq_true_eq, List.all_eq_true] at n
  obtain ⟨a, _, ⟨⟨⟨⟨⟨⟨b, c⟩, _⟩, d⟩, e⟩, _⟩, _⟩, _⟩ := n
  have z := sm outs 0
  refine ⟨a, ?_, Int.toNat_le.2 c, fun y m f => d _ (List.mem_map_of_mem (List.mem_filter.2 ⟨m, (Bool.not_eq_true' _).mpr f⟩)), List.length_pos_iff.2 fun z => ?_⟩
  · have b : _ = totK s ins pub := b
    exact Nat.le_trans (by omega) (Nat.le_of_eq (congrArg (fun z => (totK s ins pub - z).toNat) cq).symm)
  · rw [show List.map _ _ = _ from z] at e; cases e
def EvK (s : CoreLeakView.S) : Ev → Prop
  | .plan _ _ _ _ _ _ _ _ _ _ _ _ tape _ => tape = 0
  | .join r _ _ ord _ => (s.t.plan r).no = 0 → (s.t.plan r).closed = false ∧ ord.Perm (List.range (ax s r).slot.length)
  | .deliver .. => False | _ => True
theorem set_ok (h : SOk s) {r x v} (a : v.t.plans = s.t.plans.set r x) (b : v.aux = s.aux) (c : v.t.got = s.t.got) (d : v.t.credits = s.t.credits)
    (e : s.t.out.length ≤ v.t.out.length) (z : let y := s.t.plan r; x.no = y.no ∧ x.part = y.part ∧ x.p = y.p ∧ x.src = y.src ∧ x.q = { y.q with ord := x.q.ord } ∧
      (y.no = 0 → (y.closed = true → x.closed = true ∧ x.q = y.q) ∧ if x.closed then x.q.ord.Perm (List.range y.q.acts.length) else x.q.ord = [])) : SOk v ∧ SLe s v := by
  have ax' : ∀ k, ax v k = ax s k := fun k => by simp only [ax, b]
  have l : SLe s v := fun k _ => by
    dsimp only; rw [plan_set r k x a]; split
    · rename_i q; rw [← q.1]; exact ⟨z.1, z.2.1, z.2.2.1, ax' _, z.2.2.2.2.1, fun n => (z.2.2.2.2.2 n).1⟩
    · exact ⟨rfl, rfl, rfl, ax' _, rfl, fun _ c => ⟨c, rfl⟩⟩
  refine ⟨ok_of h l (by rw [a, b, List.length_set, h.len]) c (fun y m => ?_) (fun k => ?_) fun y m => .inl (d ▸ m), l⟩
  · rw [a] at m; by_cases q : r < s.t.plans.length
    · rcases List.mem_or_eq_of_mem_set m with m | rfl
      · have := h.src y m; omega
      · have := h.src (s.t.plan r) (by simp [Tab.plan, q]); rw [z.2.2.2.1]; omega
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt q)] at m; have := h.src y m; omega
  · rw [plan_set r k x a, ax']; split
    · rename_i q; rw [← q.1]; intro n; have p := h.plan r (z.1 ▸ n); have w := z.2.2.2.2.1
      have ea : x.q.acts = (s.t.plan r).q.acts := by rw [w]
      exact ⟨by rw [w, z.2.1, p.q], by rw [w]; exact p.f, by rw [w]; exact p.chg, by rw [w]; exact p.cap, ea ▸ p.slot, ea ▸ p.act, ea ▸ (z.2.2.2.2.2 (z.1 ▸ n)).2⟩
    · exact h.plan k
theorem step_ok (mx : g.MAX < 2 ^ 64) (h : SOk s) {e} (k : EvK s e) : SOk (CoreLeakView.lowerEv g s e) ∧ SLe s (CoreLeakView.lowerEv g s e) := by
  by_cases i : idle e = true
  · obtain ⟨a, b, c, d, f, _⟩ := fr_idle (g := g) (s := s) i; have l := le_of_eq a b
    exact ⟨ok_of h l (by rw [a, b, h.len]) c (fun x m => by have := h.src x (a ▸ m); omega) (fun k => by simp only [Tab.plan, ax, a, b]; exact h.plan k)
      fun y m => .inl (d ▸ m), l⟩
  cases e <;> first | exact absurd rfl i | skip
  case plan r p tip ins outs pub cap chg memo len ext hk tape ok =>
    obtain rfl : tape = 0 := k
    obtain ⟨q, src, no, e, _, tp, eq, ln, _, f⟩ := plan_newO (g := g) h r p tip ins outs pub cap chg memo len ext hk ok
    generalize CoreLeakView.lowerEv g s _ = v at e ⊢
    have pa := plan_app (u := v) h (by rw [e]; rfl) (by rw [e]; rfl)
    have l : SLe s v := fun k n => by
      have := pa k; rw [if_neg (Nat.ne_of_lt n)] at this; injection this with a b
      dsimp only; rw [a, b]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ c => ⟨c, rfl⟩⟩
    refine ⟨ok_of h l (by rw [e]; simp [put, addPlan, Tab.emit, h.len]) (by rw [e]; rfl) (fun x m => ?_) (fun k => ?_) fun y m => .inl (by rw [e] at m; exact m), l⟩
    · rw [e] at m ⊢; show _ < s.t.out.length + 1 + 2
      rcases List.mem_append.1 m with m | m
      · have := h.src x m; omega
      · rw [List.mem_singleton.1 m]; dsimp only; omega
    · have := pa k; split at this <;> injection this with a b <;> rw [a, b]
      case isFalse => exact h.plan k
      rename_i z; subst z; intro n; obtain ⟨f1, f2, f3, f4, f5⟩ := f n
      have sf := ln ▸ slotK_fm _ ins.length outs.length
      refine ⟨rfl, by rw [eq]; exact ⟨rfl, rfl⟩, ⟨chg, _, by rw [eq]⟩, ⟨f2, by dsimp only; omega⟩, ⟨⟨sf, fun i l => (slotK_get ..).2 l⟩, by dsimp only; omega, f5⟩,
        fun i y w => ?_, by rw [eq]; rfl⟩
      obtain ⟨_, mo, rfl⟩ := List.mem_filterMap.1 (sf ▸ List.mem_range.2 (List.getElem?_eq_some_iff.1 w).1); obtain ⟨i0, z0⟩ := List.getElem?_of_mem mo
      replace z0 := Option.join_eq_some_iff.2 z0
      dsimp only at w ⊢; rw [eq] at w
      simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff, Function.comp, Nat.zero_add] at w
      obtain ⟨z, w, rfl⟩ := w; rw [optK_at z0, optK_get] at w
      by_cases c : i0 < ins.length
      · obtain rfl : i = i0 := Option.some.inj (z0.symm.trans ((slotK_get ..).2 c))
        simp [c] at w; subst w
        have cr := f1 _ (List.getElem_mem c); simp only [Tab.credited, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at cr
        obtain ⟨v1, y, my, ⟨y1, y2⟩, _⟩ := cr; have sn := ref_sc h (Prod.ext rfl v1 : ref s ins[i].2 = (_, true))
        obtain ⟨m, a1, a2, a3⟩ := h.cred y my
        exact ⟨rfl, rfl, by simp [c], fun _ => ⟨sn, by rw [← (id_key h a1 sn (a2.trans y2)).2.2.1, a3]; rfl⟩, fun z => by omega⟩
      · rw [if_neg c] at w; obtain ⟨o, w', v⟩ := Option.bind_eq_some_iff.1 w; split at v <;> cases v
        have := f4 (o, _) (List.mem_zipIdx_iff_getElem?.2 w') (Bool.eq_false_iff.2 ‹_›)
        have ge : ¬i < ins.length := fun l => c (sl_inj (a := ⟨0, 0, _, 0, false⟩) sf ((slotK_get ..).2 l) z0 ▸ l)
        exact ⟨rfl, rfl, by simp [ge], fun z => absurd z ge, fun _ => ⟨_, _, _, _, by rw [Nat.add_sub_cancel' (Nat.le_of_not_lt c)]; exact z0, rfl,
          by dsimp only at this ⊢; omega⟩⟩
  case join r _ _ ord _ =>
    exact set_ok h (r := r) rfl rfl rfl rfl (Nat.le_succ _) ⟨rfl, rfl, rfl, rfl, rfl, fun n => ⟨fun c => by simp [(k n).1] at c,
      ((k n).2.filterMap (sl (ax s r))).trans (.of_eq ((sl_range _).trans (h.plan r n).slot.1.1))⟩⟩
  case press r to _ =>
    obtain ⟨a, b, c, d, f, _⟩ : Fr { s with t.plans := s.t.plans.set r { s.t.plan r with signed := (s.t.plan r).closed.toNat } } (CoreLeakView.lowerEv g s (.press r to ‹_›)) 1 :=
      fr_put? ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ..
    exact set_ok h a b c d (f ▸ Nat.le_succ _) ⟨rfl, rfl, rfl, rfl, rfl, fun n => ⟨fun c => ⟨c, rfl⟩, (h.plan r n).ord⟩⟩
  case deliver => exact k.elim
  case credit a n tip _ =>
    unfold CoreLeakView.lowerEv; dsimp only
    have l : ∀ {v : CoreLeakView.S}, v.t.plans = s.t.plans → v.aux = s.aux → v.t.got = s.t.got → v.t.out.length = s.t.out.length + 1 →
        (∀ y ∈ v.t.credits, y ∈ s.t.credits ∨ ∃ m, scK s m ∧ m.id = y.2.1 ∧ m.key = some y.1) → SOk v ∧ SLe s v := fun a b c f d =>
      ⟨ok_of h (le_of_eq a b) (by rw [a, b, h.len]) c (fun x m => by have := h.src x (a ▸ m); omega)
        (fun k => by simp only [Tab.plan, ax, a, b]; exact h.plan k) d, le_of_eq a b⟩
    split
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      exact l rfl rfl rfl rfl fun y m => (List.mem_cons.1 m).elim (fun e => .inr ⟨_, ref_sc h (Prod.ext rfl c.1.1.1.1), by rw [e], by rw [e]; exact c.1.1.2⟩) .inl
    · exact l rfl rfl rfl rfl fun y m => .inl m
theorem ok_start : SOk {} := ⟨rfl, fun _ m => absurd m List.not_mem_nil, fun _ m => absurd m List.not_mem_nil, fun k n => absurd (no_lt n) (Nat.not_lt_zero _), fun _ m => absurd m List.not_mem_nil⟩
end LedgerRules.Priv.PassiveNames
