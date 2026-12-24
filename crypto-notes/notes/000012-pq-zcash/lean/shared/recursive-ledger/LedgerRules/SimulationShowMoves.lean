import LedgerRules.SimulationFrameLemmas
/-! The simulation proof: moves that only show something. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial}
  {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {accts roles}
theorem nodup_erase {α} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  generalize e : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | _ n ih => cases l with
    | nil => simp
    | cons a r =>
      rw [List.eraseDups_cons, List.nodup_cons]
      exact ⟨by simp, ih _ (by have := List.length_filter_le (fun b => !b == a) r; simp at e; omega) _ rfl⟩
theorem why_zero {l up} : why l up = 0 ↔ (∀ x ∈ l, x.1 = true ∨ x.2 = 0) ∧ ∀ u ∈ up, u = 0 := by
  have a : ∀ (up : List Nat) a, up.foldl (· ||| ·) a = 0 ↔ a = 0 ∧ ∀ u ∈ up, u = 0 := fun up => by
    induction up with | nil => simp | cons u r ih => intro a; simp [ih, Nat.or_eq_zero_iff, and_assoc]
  have b : ∀ l : List (Bool × Nat), (l.map fun x => if x.1 then 0 else x.2).sum = 0 ↔ ∀ x ∈ l, x.1 = true ∨ x.2 = 0 := fun l => by
    induction l with | nil => simp | cons u r ih => rcases u with ⟨_ | _, k⟩ <;> simp [ih]
  simp only [why, Nat.or_eq_zero_iff, a, b, true_and]
theorem all2_l {R : α → β → Prop} {l m} (h : All2 R l m) : ∀ a ∈ l, ∃ b ∈ m, R a b := by
  induction h with
  | nil => nofun
  | cons p _ ih => intro a k; rcases List.mem_cons.1 k with rfl | k; exact ⟨_, by simp, p⟩; obtain ⟨b, u, q⟩ := ih a k; exact ⟨b, by simp [u], q⟩
theorem all2_r {R : α → β → Prop} {l m} (h : All2 R l m) : ∀ b ∈ m, ∃ a ∈ l, R a b := by
  induction h with
  | nil => nofun
  | cons p _ ih => intro a k; rcases List.mem_cons.1 k with rfl | k; exact ⟨_, by simp, p⟩; obtain ⟨b, u, q⟩ := ih a k; exact ⟨b, by simp [u], q⟩
theorem nb_of_mem (u : Uq E w s) {ns ms} (a : ns.Nodup) (b : ms.Nodup) (p : ∀ n ∈ ns, ∃ m ∈ ms, NM w s n m) (q : ∀ m ∈ ms, ∃ n ∈ ns, NM w s n m) :
    NB w s ns ms := by
  have : ∀ ns : List Nt, ns.Nodup → (∀ n ∈ ns, ∃ m, NM w s n m) → ∃ l, All2 (NM w s) ns l ∧ l.Nodup := fun ns => by
    induction ns with
    | nil => exact fun _ _ => ⟨[], .nil, .nil⟩
    | cons n r ih =>
      intro a p; rw [List.nodup_cons] at a
      obtain ⟨l, k, d⟩ := ih a.2 fun x m => p x (by simp [m]); obtain ⟨m, f⟩ := p n (by simp)
      exact ⟨m :: l, .cons f k, List.nodup_cons.2 ⟨fun z => by obtain ⟨n', y, f'⟩ := all2_r k m z; exact a.1 ((u.nm _ _ _ _ f f').2 rfl ▸ y), d⟩⟩
  obtain ⟨l, k, d⟩ := this ns a fun n m => let ⟨x, _, f⟩ := p n m; ⟨x, f⟩
  refine ⟨l, k, (List.perm_ext_iff_of_nodup d b).2 fun m => ⟨fun z => ?_, fun z => ?_⟩⟩
  · obtain ⟨n, y, f⟩ := all2_r k m z; obtain ⟨m', y', f'⟩ := p n y; exact (u.nm _ _ _ _ f f').1 rfl ▸ y'
  · obtain ⟨n, y, f⟩ := q m z; obtain ⟨m', y', f'⟩ := all2_l k n y; exact (u.nm _ _ _ _ f f').1 rfl ▸ y'
theorem cl_iff (p : SimP E w s) (r) : why [((s.t.plan r).closed, 1)] [(s.t.plan r).no] = 0 ↔ ∃ x, Cl w r x := by
  simp only [why_zero, List.mem_singleton, forall_eq, Cl]
  cases e : w.plan? r with
  | none => simp [p.no r e]
  | some x => have := (p.yes r x e).st; simp [this.1, this.2.2.1]
theorem cl_filter {r x} : (w.plan? r).filter (·.closed) = some x ↔ Cl w r x := by simp [Cl, Option.filter_eq_some_iff]
macro "shows " h:ident : tactic => `(tactic| refine post_show ($h).sim ($h).eq rfl rfl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
  ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (by first | exact ($h).sim.p.bad | exact congrArg _ ($h).sim.p.bad) (fun _ => .inl) ?_)
/-- the same through put? -/
theorem post_put {e k z no ex ok d} (h : Sim E g w s τ) (q : s = CoreLeakView.run g w.ev.reverse) (ev : v.ev = e :: w.ev) (hs : CoreLeakView.lowerEv g s e = CoreLeakView.put? s k z no ex ok)
    (p : v.plans = w.plans ∧ v.got = w.got ∧ v.bad = w.bad ∧ v.hkeys = w.hkeys) (a : v.t = w.t + 1 ∧ v.taint = w.taint ∧ v.packs = w.packs ∧ v.nodes = w.nodes ∧ v.inbox = w.inbox)
    (vw : v.view = d :: w.view) (k : if no = 0 then Show E g w s τ z ex d else Show E g w s τ (.no z.to) (.why k) d) : Post E g w s τ v := by
  unfold CoreLeakView.put? at hs; split at hs <;> rename_i n <;> simp only [n, if_true, if_false] at k <;>
    exact post_show h q ev hs.symm ⟨⟨p.1, p.2.1⟩, ⟨rfl, rfl, rfl⟩, p.2.2.2, rfl⟩ a vw ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (h.p.bad.trans p.2.2.1.symm) (fun _ => .inl) k
theorem post_nop (h : Pre g w s accts roles τ .nop v) : Post (symEnv accts roles lt) g w s τ v := by
  cases h.step; shows h; exact .hid
theorem post_reveal {x} (h : Pre g w s accts roles τ (.reveal x) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step] at st; split at st; · cases st
  rename_i ok; rw [Bool.not_eq_true', Bool.not_eq_false] at ok
  cases x <;> simp only [Option.some.injEq] at st
  case pk a => cases st; shows h; exact .pk (by simpa [revOk] using ok)
  case pak a => cases st; shows h; exact .pak (by simpa [revOk] using ok)
  case host a => cases st; shows h; exact .host (by simpa [revOk] using ok)
  case nseed k => cases st; shows h; exact .nseed k
  case disk p d => cases st; have := h.pas.1; simp [pasv, World.emit] at this
  case seed p =>
    cases st; shows h
    obtain ⟨l, a, q⟩ := h.sim.k.box
    have me : ∀ (l : List (cD lt P two Kc).Note) a, a ∈ l.eraseDups ↔ a ∈ l := fun _ _ => List.mem_eraseDups
    refine .seed p (nb_of_mem h.uq (nodup_erase _) (nodup_erase (α := (cD lt P two Kc).Note) _) (fun n m => ?_) fun n m => ?_) <;>
      simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, List.mem_filterMap, decide_eq_true_eq] at m ⊢
    · obtain ⟨y, ⟨m, e⟩, rfl⟩ := m; obtain ⟨z, u, k⟩ := all2_l a y m
      exact ⟨z.2.1, (me _ _).2 (List.mem_filterMap.2 ⟨z, q.mem_iff.1 u, by simp [← k.1, e]⟩), k.2⟩
    · obtain ⟨z, m, e⟩ := List.mem_filterMap.1 ((me _ _).1 m); obtain ⟨y, u, k⟩ := all2_r a z (q.mem_iff.2 m)
      split at e <;> cases e; exact ⟨y.2.1, ⟨y, ⟨u, by simpa [k.1] using ‹(z.1.1 == p) = true›⟩, rfl⟩, k.2⟩
  case note i =>
    cases st; refine post_put h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
    have := h.sim.p.ref i
    cases e : noteAt w i <;> simp only [e, Option.isSome] at this <;> simp only [why_zero, this] <;> simp
    · exact .no4
    · exact .note ⟨i, Prod.ext rfl this, e⟩
  case plan r =>
    split at st <;> rename_i e <;> cases st <;> refine post_put h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
    · rw [if_neg fun z => by obtain ⟨x, c⟩ := (cl_iff h.sim.p r).1 z; rw [cl_filter.2 c] at e; cases e]; exact .no4
    · rename_i y; have c := cl_filter.1 e; have m := h.sim.p.yes r y c.1
      rw [if_pos ((cl_iff h.sim.p r).2 ⟨_, c⟩), show decide ((s.t.plan r).signed > 0) = y.txid.isSome by simp [m.st.2.2.2.1]]
      refine .plan c ?_
      have := m.sg; cases t : y.txid <;> simp only [t] at this ⊢
      · exact this
      · exact this.2.2
theorem post_credit {a i d tip} (h : Pre g w s accts roles τ (.credit a i d tip) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step] at st; obtain ⟨n, hn, st⟩ := bind_some st
  generalize hk : Option.getD _ _ = k at st; obtain ⟨ok, dk⟩ := k; simp only [pure, Option.some.injEq] at st
  have sh : Show (symEnv accts roles lt) g w s τ (match i with | .got _ => .credit false | _ => .hid) .nil (match i with | .got _ => .n 0 | _ => .nil) := by
    cases i <;> constructor
  have rf : ∀ k, CoreLeakView.ref s (.got k) = (default, false) ∧ noteAt w (.got k) = none := fun k => by simp [CoreLeakView.ref, Tab.ref, noteAt, pre_nil h]
  refine post_show (e := .credit a i tip ok) h.sim h.eq (by cases st; cases ok <;> rfl) rfl ⟨by cases st; cases ok <;> exact ⟨rfl, rfl⟩, ?_, by cases st; cases ok <;> rfl, by simp only [CoreLeakView.lowerEv]; split <;> rfl⟩
    (by cases st; cases ok <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_ ?_ ?_ ?_ ?_ sh
  case refine_2 =>
    cases i <;> (try simp only [(rf _).2, Option.filter_none, Option.map_none, Option.getD_none, Prod.mk.injEq] at hk st) <;> cases st
    · cases ok <;> rfl
    · cases ok <;> rfl
    · cases hk.1; rfl
  case refine_5 => cases st; simp only [CoreLeakView.lowerEv]; split <;> cases ok <;> exact h.sim.p.bad
  case refine_6 =>
    simp only [CoreLeakView.lowerEv]; split <;> rename_i k
    · intro y m; rcases List.mem_cons.1 m with rfl | m
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at k
        exact .inr ⟨_, PassiveNames.ref_sc h.sim.p.ok (i := i) (Prod.ext rfl k.1.1.1.1), rfl, k.1.1.2⟩
      · exact .inl m
    · exact fun _ => .inl
  case refine_3 =>
    simp only [CoreLeakView.lowerEv]; cases i <;> (try simp only [(rf _).1, Tab.credited, Bool.false_and]) <;> (try split) <;> first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | contradiction
  all_goals simp only [CoreLeakView.lowerEv]; split <;> first | rfl | exact ⟨rfl, rfl, rfl⟩
end LedgerRules.Priv.DeliverySim
