import LedgerRules.CalmStepWords
import LedgerRules.AccountWordWrites
/-! Words of packs and the psi, rcm of made notes are no key words; so a known payment key comes from ordered words. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.PaymentKeys
open LedgerRules.ChainCircuits LedgerRules.Criterion.AccountWord
def tags : List Nat := [DomainTagNumber.pk, DomainTagNumber.ow, DomainTagNumber.nk, DomainTagNumber.key, 0]
def Inert : Term → Prop | .seed _ => False | .h g _ => g ∉ tags | _ => True
/-- seeds, numbers and what the key schedule makes of them -/
inductive Ky : Term → Prop
  | seed (p) : Ky (.seed p) | num (k) : Ky (.num k)
  | h {g l} : g ∈ tags → (∀ x ∈ l, Ky x) → Ky (.h g (.ofList l))
def Qo (O : Term → Prop) (x : Term) : Prop := Ky x → Der O x
variable {O A : Term → Prop}
theorem Inert.qo {x} (h : Inert x) : Qo O x := fun k => by
  cases k with | seed => exact h.elim | num => exact .num _ | h t => exact absurd t h
theorem qo_der (a : ∀ x, A x → Qo O x) {x} (d : Der A x) : Qo O x := fun k => by
  induction k with
  | seed p => exact a _ d.seed (.seed p)
  | num => exact .num _
  | h t l ih => exact d.hash.elim (fun s => a _ s (.h t l)) fun s => .h _ fun x m => ih x m (s x (args_list _ ▸ m))
theorem pk_ind {lt P} {Q : Term → Prop} (H : ∀ g l, g ∈ tags → (∀ x ∈ l, Q x) → Q (.h g (.ofList l))) (n : ∀ k, Q (.num k)) {sd} (s : Q sd) (j) :
    Q ((pak (symOps lt) box sd j).pk (symOps lt) P) := by
  have k : ∀ {x} r j, Q x → Q (key (symOps lt) x r j) := fun r j q => H _ _ (by decide) (by simp only [List.forall_mem_cons]; exact ⟨q, n _, n _, nofun⟩)
  refine H _ _ (by decide) (List.forall_mem_cons.2 ⟨q_ite (n _) (H _ _ (by decide) (List.forall_mem_cons.2 ⟨H _ _ (by decide) (all_one
    (H _ _ (by decide) (all_one s))), all_one (k _ _ (k _ _ s))⟩)), all_one (H _ _ (by decide) (all_one (k _ _ (k _ _ s))))⟩)
variable {lt : Term → Term → Bool} {P : Par}
theorem ih {t a} (h : t ∉ tags := by decide) : Inert (.h t a) := h
theorem Ky.ne {x} (k : Ky x) (l) : x ≠ .h DomainTagNumber.an l := fun e => by cases k <;> cases e; contradiction
def IA (a : Act Term) : Prop := a.sp = false → Inert a.nt.psi ∧ Inert a.nt.rcm
def DI (au : Term) (d : Draft Term) : Prop := Inert d.hd.lane ∧ d.rc = none ∧ (∀ a ∈ d.acts, ∀ y, a = some y → IA y.1) ∧ (d.au = au ∨ d.acts = [])
structure PI (au : Term) (p : Plan Term) : Prop where
  dr : DI au p.dr
  hd : (dHd p.q.hd).Cl Inert
  cells : ∀ c ∈ p.q.cells, (∀ a ∈ c.acts, IA a) ∧ ∀ f, c.fee = some f → Inert f.2.1
  au : p.q.tau = none → p.au = au
theorem draft_di {live ks x q z d} (e : draft (symOps lt) P live ks x q z = some d) : DI (ks (0, 0)).au d ∧ d.hd.memo = q.memo := by
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at e
  obtain ⟨gr, e⟩ : ∃ g, _ := by
    split at e <;> exact let ⟨g, _, q⟩ := bind_some e; ⟨g, q⟩
  cases e
  refine ⟨⟨trivial, rfl, all_app (all_app (List.forall_mem_map.2 fun ⟨y, i⟩ hy _ e => ?_) (List.forall_mem_map.2 fun ⟨y, i⟩ hy _ e => ?_)) nofun, .inl rfl⟩, rfl⟩
  · cases e; exact nofun
  · cases (ite_none e).2; exact fun _ => ⟨q_ite trivial ih, ih⟩
theorem cells_of {co : Nat → Term} {rho x1 fee} : ∀ (ls : List (List (Act Term × Term × HX Term))) j s o, ∀ c ∈ mkCells P co rho x1 fee j s o ls,
    (∃ l ∈ ls, c.acts = l.map (·.1)) ∧ ∀ f, c.fee = some f → fee = some f
  | [], _, _, _ => nofun
  | l :: r, _, _, _ => List.forall_mem_cons.2 ⟨⟨⟨l, .head _, rfl⟩, fun _ e => (ite_some e).2⟩,
      fun c m => (cells_of r _ _ _ c m).imp_left fun ⟨l, a, b⟩ => ⟨l, .tail _ a, b⟩⟩
theorem close_pi {low ord p au} {d : Draft Term} (a : DI au d) (m : ∀ x ∈ d.hd.memo, Inert x) (e : d.close (symOps lt) P box low ord = some p) : PI au p := by
  replace e := bind_some e; obtain ⟨_, -, e⟩ := e
  replace e := bind_some e; obtain ⟨lk, -, e⟩ := e
  cases e
  refine ⟨a, cl_hd.2 ⟨a.1, List.forall_mem_map.2 fun _ _ => ih, m⟩, fun c mc => ?_, ?_⟩
  · obtain ⟨⟨l, ml, e⟩, f⟩ := cells_of _ _ _ _ c mc
    refine ⟨e ▸ List.forall_mem_map.2 fun y hy => ?_, fun g e => by cases f g e; rw [a.2.1]; exact ih⟩
    obtain ⟨i, _, e⟩ := List.mem_filterMap.1 (mem_chunks ml hy)
    exact a.2.2.1 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e)) y rfl
  · dsimp only; split
    · exact nofun
    · next n => exact fun _ => a.2.2.2.resolve_right fun e => n (by simp [e])
theorem PI.made {au} {p : Plan Term} (a : PI au p) (f) : ∀ n ∈ p.outs ++ (p.q.chg (symOps lt) P).toList.map (atFee · f), Inert n.psi ∧ Inert n.rcm := by
  refine all_app (fun n hn => ?_) (List.forall_mem_map.2 fun n hn => ?_)
  · unfold Plan.outs at hn
    split at hn
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
      obtain ⟨c, mc, mx⟩ := List.mem_flatMap.1 (List.mem_filter.1 hx).1
      exact (a.cells c mc).1 x mx (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (List.mem_filter.1 hx).2).2)
    · obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hn
      obtain ⟨y, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      cases (ite_none e2).2
      exact a.dr.2.2.1 x hx y e1 (Bool.or_eq_false_iff.1 (ite_none e2).1).1
  · obtain ⟨f, e, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hn)
    obtain ⟨c, p, s⟩ := Option.bind_eq_some_iff.1 e
    exact ⟨q_ite trivial (q_getD (cl_hd.1 a.hd).2.1 trivial), (a.cells c (List.mem_of_getLast? p)).2 f s⟩
variable {two : Bool} {R : Nat}
theorem PI.prove (hv : P.vt.on = false) {au X} {p : Plan Term} (a : PI au p) {ar : Arch Term X} {nk sig fee n z}
    (e : prove (symOps lt) P (hGap P two R) ar nk p sig fee n = some z) : (dPack z.1).Cl Inert := by
  obtain ⟨an, -, e⟩ := Option.bind_eq_some_iff.1 e
  iterate 3 (replace e := bind_some e; obtain ⟨_, -, e⟩ := e)
  cases e
  refine cl_pack.2 (all_one ⟨cl_body.2 ⟨a.hd, q_opt (fun y e => ?_) trivial, fun g hg => ?_⟩, ih⟩)
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; exact ih
  · obtain ⟨w, mw, m⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hg)
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    cases s : y.sp <;> simp only [Pos.g0, Pos.g1, Pos.key, Pos.isV, Pos.y, hv, val, s, Bool.false_eq_true, ite_false, Bool.false_and, Bool.or_false, ite_true] <;>
      exact ⟨ih, ih⟩
theorem fl_K : Fl (design P two R Term (symOps lt)) := by
  have nt : ∀ x, flat (dNote x : Doc Term) := fun x => by simp [dNote, Doc.ws, flat_list, flat, dn]
  have rw : ∀ x, flat (dRow x : Doc Term) := fun x => by
    simp only [dRow, dPath, dl, Doc.ws, flat_list, flat, dn, db, List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_self]
  have lk : ∀ x, flat (dLink x : Doc Term) := fun x => by simp [dLink, dl, Doc.ws, flat_list, flat, dn, db]
  have hd : ∀ x, flat (dHd x : Doc Term) := fun x => by simp [dHd, dl, Doc.ws, flat_list, flat, dn]
  have ac : ∀ x, flat (dAct x : Doc Term) := fun x => by simp [dAct, dl, flat_list, flat, db, nt, rw]
  have sr : ∀ x, flat (dSReq x : Doc Term) := fun x => by
    simp only [dSReq, dCell, dl, Doc.ws, flat_list, flat, dn, db, nt, lk, hd, ac, List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_self]
  refine ⟨rfl, ⟨sr, fun x => ?_, fun _ => flat_list.2 (List.forall_mem_map.2 fun _ _ => trivial), fun _ => flat_list.2 (List.forall_mem_map.2 fun _ _ => trivial),
    fun _ => flat_list.2 (List.forall_mem_map.2 fun _ _ => trivial), nt⟩, fun _ _ _ _ _ _ => ⟨flat_list.2 (List.forall_mem_map.2 fun s _ => ?_), rfl⟩,
    fun _ ks => cl_map.2 fun k m x q => ⟨k, List.mem_mergeSort.1 m, q⟩⟩
  · show flat (dPlan x)
    simp only [dPlan, dDraft, dHX, dl, Doc.ws, flat_list, flat, dn, db, lk, hd, ac, sr, List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_self]
  · split
    · simp only [dJob, dFact, dVW, dPos, dPath, Doc.tup, dl, Doc.ws, flat_list, flat, dn, db, lk, rw, List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil,
        false_imp_iff, implies_true, and_self]
    · trivial
end LedgerRules.Criterion.PaymentKeys
