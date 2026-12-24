import LedgerRules.WalletMachineJoin
/-! The layout without folding: the draft lists the request, and the machine's outputs are the draft's. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {P : Par} {lt : Term → Term → Bool}
def items (lt : Term → Term → Bool) (ks : Acct → PK Term) (q : Req (Note Term) Term) (d : Draft Term) : List Itm :=
  (q.ins.zipIdx.map fun y => spI lt ks d y.1 y.2) ++ q.outs.zipIdx.map fun y => ouI d y.1 y.2
structure DraftT (P : Par) (lt) (ks : Acct → PK Term) (x : Nat) (q : Req (Note Term) Term) (d : Draft Term) : Prop where
  acts : d.acts = (items lt ks q d).map some
  w : d.w = uu q.cap ∧ d.cap = uu q.cap ∧ q.cap ≤ P.MAX.toNat
  v : ∀ y ∈ q.outs, y.2.1 ≤ P.MAX.toNat
  sum : q.cap + (q.outs.map fun y => (y.2.1 : Int)).sum = sumV (q.ins.map (·.2)) - q.pub
  gr : q.ext.coin = 0 → q.ins.head?.map (·.2.cm (symOps lt)) = some d.gr
  x1 : d.x1 = if P.win = 0 ∨ uu q.ext.till ≠ 0 then 0 - 1 else uu x + P.win
theorem draft_U (on : ∀ c, P.off c = false) (ow : P.own = false) {live ks x q z ln d} (h : draft (symOps lt) P live ks x q z [] none ln = some d) :
    DraftT P lt ks x q d := by
  have ft : q.outs.filter (fun _ => true) = q.outs := by simp
  simp only [draft, bind, Option.bind_eq_some_iff, guard, pure, u, on, ow, Bool.false_eq_true, if_false, List.map_nil, List.append_nil,
    List.length_nil, Nat.add_zero, Bool.false_and, Bool.not_false, ft, Option.isSome_none] at h
  obtain ⟨_, g, h⟩ := h
  have g := guard_some g
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at g
  have g1 := g.1.1.1.1.1.1.1.1.1.1.1; have g2 := g.1.1.1.1.1.1.1.1.1.1.2; have g3 := g.1.1.1.1.1.1.2
  have e : sumV (q.ins.map (·.2)) - q.pub - (q.outs.map fun y => (y.2.1 : Int)).sum = q.cap := by omega
  have m := P.MAX.toNat_lt
  have o : ofInt (q.cap : Int) = uu q.cap := by unfold ofInt; congr 1; omega
  rw [e] at g2 h; rw [o] at h
  rcases ite_some h with ⟨c, h⟩ | ⟨c, h⟩ <;> simp only [Option.bind_eq_some_iff, Option.bind_some, Option.some.injEq] at h
  · obtain ⟨gr, e, rfl⟩ := h
    exact ⟨by simp only [items, List.map_append, List.map_map]; rfl, ⟨rfl, rfl, by omega⟩, g3, g1, fun _ => e, rfl⟩
  · subst h
    exact ⟨by simp only [items, List.map_append, List.map_map]; rfl, ⟨rfl, rfl, by omega⟩, g3, g1, fun k => absurd k c, rfl⟩
variable {Hs : Hist} {low : Term → U}
theorem align_eq {W : Type} [DecidableEq W] {c : Core W} (g : (W × Nat × W) × Nat → c.Note) : ∀ (l : List (W × Nat × W)) (k),
    (∀ y ∈ l, ∀ i, c.owner (g (y, i)) = y.1 ∧ c.value (g (y, i)) = y.2.1) → align ((l.zipIdx k).map g) l = (l.zipIdx k).map fun y => some (g y)
  | [], _, _ => rfl
  | a :: l, k, b => by
    rw [List.zipIdx_cons, List.map_cons, align, List.find?_cons_of_pos (by simp [b a (by simp) k])]
    simp only [List.erase_cons_head, List.map_cons]
    rw [align_eq g l (k + 1) fun y m => b y (by simp [m])]
theorem from_U (hP : P.Ok) (ow : P.own = false) {x : PlanRec (cK lt P Hs low)} {t d ord} (f : From x t d ord) :
    (∃ e, DraftT P lt (keysOf lt x.p) e x.req d) ∧ x.outs = (x.req.outs.zipIdx.map fun y => some (ouI d y.1 y.2).1.nt) ∧
    wire d ord = ord.filterMap ((items lt (keysOf lt x.p) x.req d)[·]?) := by
  obtain ⟨_, e, c⟩ := f.call; have D := draft_U hP.on ow c; have m := P.MAX.toNat_lt
  refine ⟨⟨e, D⟩, ?_, ?_⟩
  · have : d.outs = x.req.outs.zipIdx.map fun y => (ouI d y.1 y.2).1.nt := by
      rw [Draft.outs, D.acts]; simp [items, List.filterMap_append, List.filterMap_map, Function.comp_def, spI, ouI]
    rw [f.outs, this]; exact align_eq (c := cK lt P Hs low) (fun y => (ouI d y.1 y.2).1.nt) _ _ fun y k i => ⟨rfl, by
      have := D.v y k; show (uu y.2.1).toNat = _; simp only [uu, UInt64.toNat_ofNat']; omega⟩
  · unfold wire; rw [D.acts]; congr 1; funext i; rw [List.getElem?_map]; cases (items lt (keysOf lt x.p) x.req d)[i]? <;> rfl
theorem from_x1 {x : PlanRec (cK lt P Hs low)} {t d ord} (f : From x t d ord) : x.plan.dr.x1 = d.x1 := by
  cases c : x.closed
  · rw [(f.opn c).2]
  · rw [f.shut c]
theorem draft_x1 {live ks x q z vs ca ln d} (h : draft (symOps lt) P live ks x q z vs ca ln = some d) : d.x1 = if P.win = 0 ∨ uu q.ext.till ≠ 0 then 0 - 1 else uu x + P.win := by
  simp only [draft, bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨_, _, h⟩ := h
  rcases ite_some h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h; rfl
  rcases ite_some h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; rfl
  · cases h; rfl
theorem draft_till {live ks x q z vs ca ln d} (h : draft (symOps lt) P live ks x q z vs ca ln = some d) : uu q.ext.till ≠ 0 ↔ q.ext.till ≠ 0 := by
  simp only [draft, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, g, _⟩ := h
  have := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (guard_some g)).1).2
  simp only [uu, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNat', UInt64.toNat_zero]; omega
theorem born_x1 {E G} {w : World (cK lt P Hs low)} (i : Inv E w G) {r x} (h : w.plan? r = some x) (c : x.closed = false) :
    ∃ n, w.nodes[x.tip]? = some n ∧ x.plan.dr.x1 = if P.win = 0 ∨ x.req.ext.till ≠ 0 then 0 - 1 else uu ((n.chain.length - 1) / P.E) + P.win := by
  obtain ⟨b, mb, _, k⟩ := i.plan r x h; obtain ⟨n, _, _, hn, _, pt⟩ := (i.born b mb).made
  obtain ⟨_, g, e⟩ := Option.map_eq_some_iff.1 pt; obtain ⟨d, a, z⟩ := Option.bind_eq_some_iff.1 g
  injection e with e; subst e; rw [k.opn c]
  exact ⟨n, hn, by rw [(close_lay P lt z).2.1]; exact (draft_x1 a).trans (by simp only [draft_till a]; rfl)⟩
end LedgerRules.Priv.PlanLayout
