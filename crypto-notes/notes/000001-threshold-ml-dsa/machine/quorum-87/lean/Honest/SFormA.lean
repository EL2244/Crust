import Honest.Coordinator
import Model.PP.Lay
import Model.PP.FactsPass
import Model.PE.KeygenWhere
import Model.PR.Peers
import Moulin.ValLog
import Model.SR.LocalA
/-! The lengths of the messages of the engines. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
namespace SF
theorem ltab {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
theorem lcons {α : Type} (a : α) (l : List α) : (a :: l).length = l.length + 1 := by rw [List.length_cons]
theorem lpad {F : Type} [Lean.Grind.Field F] (st l G i) (v : List F) : (addPad st l G i v).length = v.length := by simp [addPad]
theorem c8 (e : EP) : (coords XP e).length = 12 := (ltab _ _).trans spec_fields.1.1
theorem c16 (e : EQ) : (coords MM.XQ e).length = 32 := (ltab _ _).trans spec_fields.2.1.1
theorem c16' (e : EP') : (coords XP' e).length = 16 := (ltab _ _).trans PR.dimP
theorem c32 (e : EQ') : (coords XQ' e).length = 32 := (ltab _ _).trans PR.dimQ
theorem lflat {α β : Type} (l : List α) (f : α → List β) (c : Nat) (h : ∀ a, (f a).length = c) : (l.flatMap f).length = c * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons, Nat.mul_succ, Nat.add_comm]
theorem lcorrs {F : Type} [Lean.Grind.Field F] (pt : Place → F) (G dg wd cnt st i) :
    (corrs pt G dg wd cnt st i).length = (corrIx G dg wd cnt i).length := by
  simp only [corrs, corrIx, List.length_flatMap, List.length_map]
theorem lf8 {α : Type} (l : List α) (f : α → EP) : (l.flatMap fun e => coords XP (f e)).length = 12 * l.length := lflat _ _ 12 fun _ => c8 _
/-- The lengths of a message. -/
def MFits (F : Form) (m : Msg) : Prop := m.sum.Len F.sum ∧ m.ent.Len F.ent ∧ m.tell.Len F.tell ∧ m.give.Len F.give ∧
  (∀ j, (m.plain j).Len (F.plain j) ∧ (m.kept j).Len (F.kept j)) ∧ m.encResps = []
theorem z : Vec.nil.Len (0, 0) := ⟨rfl, rfl⟩
variable {R : Par}
theorem piece_zero {r : Nat} (h : r ≠ 0 ∨ R.pk) (j i : Place) (b : Bool) : piecePlan R j r b i = (0, 0) :=
  if_neg fun x => h.elim (fun a => a x.1) x.2.1
theorem deal_len (np : ¬ R.pk) (v : View) (i j : Place) :
    ((R.dealMsg v i).plain j).Len (piecePlan R j 0 false i) ∧ ((R.dealMsg v i).kept j).Len (piecePlan R j 0 true i) := by
  unfold Par.dealMsg Par.piece piecePlan
  dsimp only
  constructor
  · by_cases s : R.Sends false i j
    · rw [if_pos s, if_pos s, if_pos ⟨rfl, np, s⟩]; exact ⟨ltab _ _, ltab _ _⟩
    · rw [if_neg s, if_neg s, if_neg fun x => s x.2.2]; exact ⟨rfl, rfl⟩
  · by_cases s : R.Sends true i j
    · rw [if_pos s, if_pos s, if_pos ⟨rfl, np, s⟩]; exact ⟨ltab _ _, ltab _ _⟩
    · rw [if_neg s, if_neg s, if_neg fun x => s x.2.2]; exact ⟨rfl, rfl⟩
section
attribute [local irreducible] Par.task Par.lay Par.opening
theorem pDeal_len (v : View) (i : Place) : (R.pDeal v i).Len
    (len0 R i + len1 R i + Packed.Lay.nD R.task * (R.kap - 1), (corrIx R.S R.f R.task.wd R.task.n2 i).length) := by
  unfold Par.pDeal len0 len1
  refine ⟨?_, lcorrs ..⟩
  dsimp only
  rw [List.length_append, List.length_append, lcorrs, lcorrs, lflat _ _ (R.kap - 1) fun _ => ltab _ _, List.length_finRange, Nat.mul_comm]
theorem gives_len (v : View) (i : Place) (tr : List Reply) : (R.gives v i tr).length = R.task.cnt (tr.length + 2) := ltab _ _
theorem fold_len (cs i a b d) : (R.foldTerm cs i a b d).length = 12 := c8 _
theorem lff {α : Type} (cs i) (l : List α) (a b d : α → EP) : (l.flatMap fun e => R.foldTerm cs i (a e) (b e) (d e)).length = 12 * l.length :=
  lflat _ _ 12 fun _ => fold_len ..
theorem chalIxP_len (i : Place) (c : List Common) (a b : Nat → FP) (u : Nat → Fq) :
    (R.gateP i c a b u).Len (if i ∈ R.S then (84, 32) else (36, 0)) := by
  unfold Par.gateP Vec.Len
  by_cases h : i ∈ R.S <;> simp only [h, if_true, if_false, List.length_append, c8, c16, List.length_nil, and_self]
attribute [local irreducible] Par.pDeal Par.gives Par.foldTerm Par.gateP
theorem fitsP (ok : R.Ok) (k : R.pk) (v : View) {i : Place} (hi : i ∈ R.places) {tr : List Reply} {r : Nat} (hr : tr.length = r) (h17 : r < 17) :
    MFits (runForm R r i) (R.sendP v i tr) := by
  have nr := PP.not_reshare k
  have m2 : 1 ≤ R.task.M2 := by
    have : R.task.M1 = 972 := rfl
    have := (PP.M_facts ok k)
    omega
  have gl := gives_len (R := R) v i tr
  have pz : ∀ j b, piecePlan R j r b i = (0, 0) := fun j b => piece_zero (.inr k) j i b
  have g1 := fun c a b u => (chalIxP_len (R := R) i c a b u).1
  have g2 := fun c a b u => (chalIxP_len (R := R) i c a b u).2
  have pd := pDeal_len (R := R) v i
  unfold MFits runForm Par.sendP Par.sumLen
  dsimp only
  rw [PP.lst_eq k, hr] at *
  unfold Par.lstP
  simp only [pz, if_neg nr, if_pos k]
  have c : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨
    r = 15 ∨ r = 16 := by omega
  by_cases d : i ∈ R.D <;> by_cases s : i ∈ R.S <;>
  rcases c with c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c | c <;> subst c <;>
  simp only [k, d, s, hi, gl, g1, g2, pd.1, pd.2, lff, Vec.Len, Vec.nil, List.length_nil, List.length_append, lcons, lpad, ltab, c8, c16, c16', c32, lf8, on, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, Nat.lt_irrefl, Nat.le_refl, if_true, if_false,
    true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, false_or, or_false, or_true, true_or, or_self, and_self,
    implies_true, ite_self, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] <;> omega
end
section
attribute [local irreducible] Par.rounds Par.log Par.zp Par.dealMsg Par.layout
theorem fitsK (ok : R.Ok) (hk : R.kind = .keygen) (v : View) {i : Place} (hi : i ∈ R.S) {tr : List Reply} {r : Nat} (hr : tr.length = r)
    (h22 : r < 22) : MFits (runForm R r i) (R.sendKB v i tr) := by
  have np : ¬ R.pk := PE.npk_of (by rw [hk]; decide)
  have nr : ¬ R.kind = .reshare := by rw [hk]; decide
  have nb : ¬ R.kind = .batch := by rw [hk]; decide
  have k := PE.k_kg hk
  have hp : i ∈ R.places := List.mem_append_left _ hi
  have rv : ∀ s, (R.reveal v i (tr.map (·.com)) s).length = R.lens.getD (r - 1) 0 := fun s => by
    rw [← Val.lens_eq (tr.map (·.com)) (.inl hk) ok, Par.reveal, lpad, List.length_map, List.length_map, hr]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (R.rounds (tr.map (·.com)))[r - 1]? <;> rfl
  have ga : ∀ cs s u, (R.gate i cs s u).Len (if i ∈ R.D then 60 else 12, 32) := fun cs s u => by
    unfold Par.gate
    refine ⟨?_, c16 _⟩
    dsimp only
    by_cases c : i ∈ R.D
    · simp only [if_pos c, List.length_append, c8]
    · simp only [if_neg c, List.length_append, c8, List.length_nil]
  have dl := deal_len np v i
  have de : (R.dealMsg v i).sum = .nil ∧ (R.dealMsg v i).ent = .nil ∧ (R.dealMsg v i).tell = .nil ∧ (R.dealMsg v i).give = .nil ∧
      (R.dealMsg v i).encResps = [] := by unfold Par.dealMsg; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have m2 : R.M2 = 338 := rfl
  have q1 : R.pts1.length = 1942 := by rw [Par.pts1, List.length_append, ltab, ltab]
  have q2 : R.pts2.length = 676 := by rw [Par.pts2, List.length_cons, ltab, m2]
  have g1 := fun c a b => (ga c a b).1
  have g2 := fun c a b => (ga c a b).2
  unfold MFits runForm Par.sendKB Par.sumLen Par.lst
  dsimp only
  rw [hr, k]
  by_cases c0 : r = 0
  · subst c0
    simp only [np, nr, de, dl, z, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, if_true, if_false, true_and, false_and, and_true, and_false, ne_eq,
      not_true_eq_false, not_false_eq_true, false_or, or_false, or_true, true_or, or_self, and_self, implies_true, ite_self, Nat.reduceAdd]
  have pz : ∀ j b, piecePlan R j r b i = (0, 0) := fun j b => piece_zero (.inl c0) j i b
  simp only [pz, c0, np, nr, nb, if_false, false_and, not_false_eq_true, true_or, if_true]
  by_cases c15 : r < 15
  · have e1 : ¬ r = 15 + 5 := by omega
    have e2 : ¬ r = 15 := by omega
    have e3 : ¬ (r = 15 + 2 ∨ r = 15 + 4) := by omega
    have e4 : ¬ r = 15 + 6 := by omega
    have e5 : 1 ≤ r ∧ r < 15 := by omega
    simp only [e1, e2, e3, e4, e5, if_false, if_true, and_self, z, implies_true, and_true]
    refine ⟨?_, ?_⟩
    · by_cases d : i ∈ R.D
      · rw [if_pos d, if_pos d]; exact ⟨rv _, rfl⟩
      · rw [if_neg d, if_neg d]; exact z
    · by_cases c1 : r = 1
      · simp only [c1, if_true, on, ite_self, z]
      · simp only [c1, if_false, z]
  have c : r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 := by omega
  by_cases d : i ∈ R.D <;>
  rcases c with c | c | c | c | c | c | c <;> subst c <;>
  simp only [d, hi, g1, g2, q1, q2, m2, Vec.Len, Vec.nil, List.length_nil, List.length_append, List.length_cons, lpad, ltab, c8, c16, c16', c32, lf8, on, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, Nat.lt_irrefl, Nat.le_refl, if_true, if_false,
    true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, false_or, or_false, or_true, true_or, or_self, and_self,
    implies_true, ite_self, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
theorem fitsR (hk : R.kind = .reshare) (v : View) (key : Vec) {i : Place} (hi : i ∈ R.places) {tr : List Reply} {r : Nat} (hr : tr.length = r)
    (h5 : r < 5) : MFits (runForm R r i) (R.sendR v key i tr) := by
  have np : ¬ R.pk := PE.npk_of (by rw [hk]; decide)
  have eD : R.D = R.S := if_pos hk
  have dl := deal_len np v i
  have de : (R.dealMsg v i).sum = .nil ∧ (R.dealMsg v i).ent = .nil ∧ (R.dealMsg v i).tell = .nil ∧ (R.dealMsg v i).give = .nil ∧
      (R.dealMsg v i).encResps = [] := by unfold Par.dealMsg; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have d1 := fun j => (dl j).1.1
  have d2 := fun j => (dl j).1.2
  have d3 := fun j => (dl j).2.1
  have d4 := fun j => (dl j).2.2
  have pz : i ∉ R.S → ∀ j b, piecePlan R j 0 b i = (0, 0) := fun s j b => if_neg fun x => s (eD ▸ x.2.2.1)
  have p1 : ∀ r j b, piecePlan R j (r + 1) b i = (0, 0) := fun r j b => piece_zero (.inl (Nat.succ_ne_zero r)) j i b
  unfold MFits runForm Par.sendR Par.sumLen Par.lst
  dsimp only
  rw [hr, eD]
  have c : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  by_cases s : i ∈ R.S
  · rcases c with c | c | c | c | c <;> subst c <;>
    simp only [s, hi, hk, np, de, d1, d2, d3, d4, p1 0, p1 1, p1 2, p1 3, Vec.Len, Vec.nil, List.length_nil, List.length_append, List.length_cons, lpad, ltab, c8, c16, c16', c32, lf8, on, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, Nat.lt_irrefl, Nat.le_refl, if_true, if_false,
    true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, false_or, or_false, or_true, true_or, or_self, and_self,
    implies_true, ite_self, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  · rcases c with c | c | c | c | c <;> subst c <;>
    simp only [s, hi, hk, np, pz s, p1 0, p1 1, p1 2, p1 3, Vec.Len, Vec.nil, List.length_nil, List.length_append, List.length_cons, lpad, ltab, c8, c16, c16', c32, lf8, on, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceLT, Nat.lt_irrefl, Nat.le_refl, if_true, if_false,
    true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, false_or, or_false, or_true, true_or, or_self, and_self,
    implies_true, ite_self, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
end

/-- The draw of the audit. -/
theorem strike_lt (b : Nat → Nat) (n : Nat) : ∀ f pos x, strike b n f pos = some x → x.1 < n
  | 0, _, _, h => by cases h
  | f + 1, pos, x, h => by
    unfold strike at h; dsimp only at h; split at h
    · cases h; assumption
    · exact strike_lt b n f _ x h
theorem strikes_sub (b : Nat → Nat) : ∀ m L pos x, strikes b m L pos = some x → x.1.Sublist L ∧ x.1.length + m = L.length
  | 0, _, _, _, h => by cases h; exact ⟨List.Sublist.refl _, rfl⟩
  | m + 1, L, pos, x, h => by
    unfold strikes at h
    cases e : strike b L.length 1026 pos with
    | none => rw [e] at h; cases h
    | some y =>
      rw [e] at h
      have lt := strike_lt b _ _ _ _ e
      obtain ⟨s, l⟩ := strikes_sub b m _ _ x h
      rw [List.length_eraseIdx_of_lt lt] at l
      exact ⟨s.trans (List.eraseIdx_sublist ..), by omega⟩
theorem audit_ok (salt : Bytes) (b : Nat → Nat) (h : auditOf R.task.Ka R.task.Kc salt b ≠ .none) : R.WordP 1 (auditOf R.task.Ka R.task.Kc salt b) := by
  unfold auditOf at *
  cases e : strikes b R.task.Ka (List.range R.task.Kc) 0 with
  | none => rw [e] at h; exact absurd rfl h
  | some x =>
    obtain ⟨s, l⟩ := strikes_sub b _ _ _ _ e
    obtain ⟨L, pos⟩ := x
    refine ⟨rfl, List.pairwise_lt_range.filter _, ?_, fun c hc => List.mem_range.1 (List.mem_filter.1 hc).1, ltab _ _, fun r hr => ?_⟩
    · have nd : L.Nodup := List.nodup_range.sublist s
      have p : ((List.range R.task.Kc).filter fun c => decide (c ∈ L)).Perm L :=
        (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) nd).2 fun a => by
          rw [List.mem_filter, decide_eq_true_eq]; exact ⟨fun x => x.2, fun x => ⟨s.subset x, x⟩⟩
      have q := List.length_eq_countP_add_countP (fun c => decide (c ∈ L)) (l := List.range R.task.Kc)
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter, p.length_eq] at q
      have : (fun a => decide ¬ decide (a ∈ L) = true) = fun a => decide (a ∉ L) := funext fun a => by simp
      rw [this] at q
      dsimp only at l
      omega
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
      exact ltab _ _
end SF
end
end Threshold.Moulin.Hon
