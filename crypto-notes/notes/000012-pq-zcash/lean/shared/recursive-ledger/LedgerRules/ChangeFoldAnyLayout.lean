import LedgerRules.UnfoldedDraft
/-! Any layout: outputs to the change key may be folded into the fee note. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {P : Par} {lt : Term → Term → Bool}
def foldR (P : Par) (q : Req (Note Term) Term) (k : Term) : Bool :=
  P.own && decide (sumV (q.ins.map (·.2)) - q.pub ≤ P.MAX.toNat) && k == q.chg && !(q.ins.isEmpty && q.outs.all (·.1 == q.chg))
def wR (P : Par) (q : Req (Note Term) Term) : Int := sumV (q.ins.map (·.2)) - q.pub - ((q.outs.filter (!foldR P q ·.1)).map fun y => (y.2.1 : Int)).sum
structure DraftO (P : Par) (lt) (ks : Acct → PK Term) (q : Req (Note Term) Term) (d : Draft Term) : Prop where
  acts : d.acts = (q.ins.zipIdx.map fun y => some (spI lt ks d y.1 y.2)) ++ q.outs.zipIdx.map fun y => if foldR P q y.1.1 then none else some (ouI d y.1 y.2)
  w : d.w = uu (wR P q).toNat ∧ d.cap = uu q.cap ∧ q.cap ≤ wR P q ∧ wR P q ≤ P.MAX.toNat
  v : ∀ y ∈ q.outs, foldR P q y.1 = false → y.2.1 ≤ P.MAX.toNat
  gr : q.ext.coin = 0 → q.ins.head?.map (·.2.cm (symOps lt)) = some d.gr
theorem draft_O (on : ∀ c, P.off c = false) {live ks x q z ln d} (h : draft (symOps lt) P live ks x q z [] none ln = some d) : DraftO P lt ks q d := by
  simp only [draft, bind, Option.bind_eq_some_iff, guard, pure, u, on, Bool.false_eq_true, if_false, List.map_nil, List.append_nil,
    List.length_nil, Nat.add_zero, Option.isSome_none] at h
  obtain ⟨_, g, h⟩ := h
  have g := guard_some g
  simp only [Bool.and_eq_true (_ && _), Bool.and_eq_true (_ == _), beq_iff_eq, decide_eq_true_eq] at g
  have g1 := g.1.1.1.1.1.1.1.1.1.1.1; have g2 : wR P q ≤ P.MAX.toNat := g.1.1.1.1.1.1.1.1.1.1.2
  have g3 : ∀ y ∈ q.outs, foldR P q y.1 = false → y.2.1 ≤ P.MAX.toNat := fun y m f =>
    of_decide_eq_true (List.all_eq_true.1 g.1.1.1.1.1.1.2 y (List.mem_filter.2 ⟨m, (Bool.not_eq_true' _).mpr f⟩))
  have sm : ∀ l : List (Term × Nat × Term), ((l.filter (!foldR P q ·.1)).map fun y => (y.2.1 : Int)).sum ≤ (l.map fun y => (y.2.1 : Int)).sum := fun l => by
    induction l with | nil => exact Int.le_refl _ | cons a l ih => rw [List.filter_cons]; split <;> simp only [List.map_cons, List.sum_cons] <;> omega
  have e : q.cap ≤ wR P q := by have := sm q.outs; unfold wR; omega
  have m := P.MAX.toNat_lt
  have o : ofInt (wR P q) = uu (wR P q).toNat := by unfold ofInt; congr 1; omega
  rcases ite_some h with ⟨c, h⟩ | ⟨c, h⟩ <;> simp only [Option.bind_eq_some_iff, Option.bind_some, Option.some.injEq] at h
  · obtain ⟨gr, k, rfl⟩ := h; exact ⟨rfl, ⟨o, rfl, e, g2⟩, g3, fun _ => k⟩
  · subst h; exact ⟨rfl, ⟨o, rfl, e, g2⟩, g3, fun k => absurd k c⟩
variable {ks : Acct → PK Term} {q : Req (Note Term) Term} {d : Draft Term} (D : DraftO P lt ks q d)
include D
theorem DraftO.inp {i : Nat} {y} (e : q.ins[i]? = some y) : d.acts[i]?.join = some (spI lt ks d y i) := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e; rw [D.acts, List.getElem?_append_left (by simpa using l)]; simp [l]
theorem DraftO.out (j : Nat) : d.acts[q.ins.length + j]?.join = (q.outs[j]?).bind fun y => if foldR P q y.1 then none else some (ouI d y j) := by
  rw [D.acts, List.getElem?_append_right (by simp), List.getElem?_map, List.getElem?_zipIdx]; simp only [List.length_map, List.length_zipIdx, Nat.add_sub_cancel_left]
  cases q.outs[j]? <;> simp
theorem DraftO.net : ((d.acts.filterMap id).map fun y => if y.1.sp then (y.1.nt.v.toNat : Int) else -y.1.nt.v.toNat).sum = wR P q + q.pub := by
  have m := P.MAX.toNat_lt
  have a : ∀ (l : List (Acct × Note Term)) k, ((l.zipIdx k).map fun y => (y.1.2.v.toNat : Int)).sum = sumV (l.map (·.2)) := fun l => by
    induction l with | nil => exact fun _ => rfl | cons x l ih => intro k; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, sumV]
  have c : ∀ (l : List (Term × Nat × Term)) k, (∀ y ∈ l, foldR P q y.1 = false → y.2.1 ≤ P.MAX.toNat) →
      ((((l.zipIdx k).map fun y => if foldR P q y.1.1 then none else some (ouI d y.1 y.2)).filterMap id).map fun y : Itm =>
        if y.1.sp then (y.1.nt.v.toNat : Int) else -y.1.nt.v.toNat).sum = -((l.filter (!foldR P q ·.1)).map fun y => (y.2.1 : Int)).sum := fun l => by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons x l ih =>
      intro k b; have i := ih (k + 1) fun y m => b y (by simp [m]); have := b x (by simp)
      rw [List.zipIdx_cons, List.map_cons, List.filter_cons]; cases f : foldR P q x.1
      · have e : (uu x.2.1).toNat = x.2.1 := by have := this f; simp only [uu, UInt64.toNat_ofNat']; omega
        show -((uu x.2.1).toNat : Int) + List.sum _ = -((x.2.1 : Int) + List.sum _); rw [i, e]; omega
      · exact i
  rw [D.acts, List.filterMap_append, List.map_append, List.sum_append, c _ _ D.v]
  simp only [List.filterMap_map, Function.comp_def, id, List.filterMap_eq_map', List.map_map, spI, if_true, a, wR]; omega
omit D
theorem align_fold {W : Type} [DecidableEq W] {c : Core W} (F : W → Bool) (g : (W × Nat × W) × Nat → c.Note) (o : ∀ y, c.owner (g y) = y.1.1) :
    ∀ (l : List (W × Nat × W)) (k), (∀ y ∈ l, F y.1 = false → ∀ i, c.value (g (y, i)) = y.2.1) →
    align ((l.zipIdx k).filterMap fun y => if F y.1.1 then none else some (g y)) l = (l.zipIdx k).map fun y => if F y.1.1 then none else some (g y)
  | [], _, _ => rfl
  | a :: l, k, b => by
    have ih := align_fold F g o l (k + 1) fun y m => b y (by simp [m])
    rw [List.zipIdx_cons, List.map_cons, List.filterMap_cons]; cases f : F a.1
    · simp only [Bool.false_eq_true, if_false]
      rw [align, List.find?_cons_of_pos (by simp [o, b a (by simp) f k])]; simp only [List.erase_cons_head]; rw [ih]
    · simp only [if_true]
      rw [align, List.find?_eq_none.2 fun m z => by
        obtain ⟨y, _, z⟩ := List.mem_filterMap.1 z; split at z <;> cases z
        simp only [o, Bool.and_eq_true, beq_iff_eq, not_and]; intro e; exact absurd (e ▸ f) ‹_›, ih]
variable {Hs : Hist} {low : Term → U}
theorem from_O (hP : P.Ok) {x : PlanRec (cK lt P Hs low)} {t d ord} (f : From x t d ord) : DraftO P lt (keysOf lt x.p) x.req d ∧
    ∀ j : Nat, (x.outs[j]?).join = (d.acts[x.req.ins.length + j]?.join).map (·.1.nt) := by
  obtain ⟨_, e, c⟩ := f.call; have D := draft_O hP.on c; have m := P.MAX.toNat_lt
  refine ⟨D, fun j => ?_⟩
  have : d.outs = x.req.outs.zipIdx.filterMap fun y => if foldR P x.req y.1.1 then none else some (ouI d y.1 y.2).1.nt := by
    rw [Draft.outs, D.acts]; simp only [List.filterMap_append, List.filterMap_map, Function.comp_def, spI, Option.bind_some, Bool.true_or, if_true]
    rw [List.filterMap_eq_nil_iff.2 fun _ _ => rfl]; exact congrArg (List.filterMap · _) (funext fun y => by split <;> rfl)
  have z : (x.outs : List (Option (Note Term))) = x.req.outs.zipIdx.map fun y => if foldR P x.req y.1.1 then none else some (ouI d y.1 y.2).1.nt := by
    rw [f.outs, this]; exact align_fold (c := cK lt P Hs low) _ (fun y => (ouI d y.1 y.2).1.nt) (fun _ => rfl) _ _ fun y k f i => by
      have := D.v y k f; show (uu y.2.1).toNat = _; simp only [uu, UInt64.toNat_ofNat']; omega
  refine (congrArg (fun l : List (Option (Note Term)) => (l[j]?).join) z).trans ((?_ : _ = _).trans (congrArg (Option.map _) (D.out j)).symm)
  rw [List.getElem?_map, List.getElem?_zipIdx]; cases x.req.outs[j]? <;> simp; split <;> rfl
end LedgerRules.Priv.PlanLayout
