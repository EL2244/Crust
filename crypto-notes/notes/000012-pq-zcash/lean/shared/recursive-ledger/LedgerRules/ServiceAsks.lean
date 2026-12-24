import LedgerRules.ServiceCoreKind
import LedgerRules.EndedSlotLaws
/-! Asks to the service: order, words, size. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {Q : W → Prop} {u : Lst W} {E : Env W}
theorem runSteps_len {c : Core W} {w : World c} {K held} : ∀ {st : Steps c} {tab tb}, runSteps E w K held tab st = some tb → tb.length = st.length + tab.length
  | [], _, _, h => by cases h; simp
  | .own .. :: _, _, _, h => by
    iterate 3 obtain ⟨_, -, h⟩ := bind_some h
    rw [runSteps_len h]; simp; omega
  | .via .. :: _, _, _, h => by
    iterate 5 obtain ⟨_, -, h⟩ := bind_some h
    rw [runSteps_len h]; simp; omega
theorem so_ask (t : StrictTotal o.lt) : (u.doc o).sorted o.lt = true :=
  so_list.2 (by
    simp only [forall_mem_cons]
    exact ⟨so_dl.2 fun _ _ => rfl, rfl, rfl, Bool.and_eq_true_iff.2 ⟨rising_sortOn t _ _, so_dl.2 fun _ _ => so_dl.2 fun _ _ => rfl⟩, nofun⟩)
theorem dq_lst {q} (hq : q = u.reads ++ u.items o) (h : ∀ y ∈ q, Q y.2) : DQ Q (.cons (u.doc o) (.ws (u.reads.map (·.2)))) := by
  subst hq
  refine dq_cons.2 ⟨dq_list.2 ?_, dq_ws.2 (forall_mem_map.2 fun y m => h y (mem_append_left _ m))⟩
  simp only [forall_mem_cons]
  exact ⟨dq_dl.2 fun _ _ => dq_n, dq_n, dq_n, (dq_dl (f := dTags)).2 fun l m => dq_dl.2 fun y my => dq_cons.2 ⟨dq_n, dq_w.2
    (h y (mem_append_right _ (mem_append_right _ (mem_flatten.2 ⟨l, m, my⟩))))⟩, nofun⟩
theorem size_lst (a : u.lo < 2 ^ 64) (b : u.hi < 2 ^ 64) {l} (e : u.lists = [l]) (h : ∀ y ∈ u.reads ++ u.items o, y.1 < 2 ^ 64) :
    (u.doc o).size ≤ 4 + 2 * (u.reads ++ u.items o).length := by
  have s : u.sent o = [l] := by rw [Lst.sent, e]; exact mergeSort_singleton _
  have x : (dl (fun j : Nat => (.n j : Doc W)) ((u.reads.map (·.1 / 3)).mergeSort)).size ≤ u.reads.length := by
    rw [dl, size_list, map_map]
    refine Nat.le_trans (sum_le _ _ 1 fun j mj => ?_) (by simp)
    obtain ⟨y, my, rfl⟩ := mem_map.1 ((mergeSort_perm _ _).mem_iff.1 mj)
    have := h y (mem_append_left _ my)
    show max 1 (Doc.n _ : Doc W).size ≤ 1
    rw [size_nat (by omega)]; omega
  have y : (dTags l).size ≤ 2 * l.length := by
    rw [dTags, dl, size_list, map_map]
    refine sum_le _ _ 2 fun j mj => ?_
    have := h j (mem_append_right _ (mem_append_right _ (by simpa [s] using mj)))
    show max 1 (max 1 (Doc.n _ : Doc W).size + 1) ≤ 2
    rw [size_nat this]; omega
  rw [Lst.doc, Lst.items, s]
  show max 1 _ + (max 1 (Doc.n _ : Doc W).size + (max 1 (Doc.n _ : Doc W).size + (max 1 (max 1 (dTags l).size + 0) + 0))) ≤ _
  rw [size_nat a, size_nat b]; simp only [length_append, flatten_singleton]; omega
variable {P : Par} {Hs : Hist}
section
variable [SvOrd]
theorem oy0 {j} : o = oy o (3 * j) := by simp [oy]
theorem oy1 {j} : oy o 1 = oy o (3 * j + 1) := by simp [oy]
theorem oy2 {j} : o = oy o (3 * j + 2) := by simp [oy]
variable (o Hs) in
/-- Got and SyncLaw, with the files read in the service's order -/
def GotS (Q : W → Prop) (vs : List (View W)) (mk : W) (j : Nat) : Prop :=
  (∃ l, (j, l) ∈ Hs.store o vs ∧ Hit (oy o 1) l (Hs.Nf (val o) mk (.ofNat j))) →
    ∃ l, (j, l) ∈ Hs.store o vs ∧ Hit (oy o 1) l (Hs.Nf (val o) mk (.ofNat j)) ∧ AllQ Q l
variable (o P Hs) in
structure SyncLawS : Prop where
  kept : 2 ≤ Hs.kept ∧ Hs.kept ≤ 3
  len : ∀ {vs s}, Run o P Hs vs s → (∀ y ∈ Hs.store o vs, y.2.length ≤ 4 * P.dH + 14) ∧ ∀ j, (Hs.pub o vs j).length ≤ 11
  asks : ∀ lo hi, (Hs.asks lo hi).length ≤ hi - lo ∧ ∀ j ∈ Hs.asks lo hi, j < hi
  rows : ∀ {Q}, Closed o Q → ∀ {vs s ps rows mk} {b : U} {n}, Run o P Hs vs s → (∀ d ∈ shown (acts vs), d.2 ≠ zero o) →
    Hs.build o vs ps = some rows → (∀ p ∈ ps, p.1 = true → p.2 = (mk, b)) → Q mk →
    (b.toNat < P.x vs.length → n ≤ vs.length ∧ (∀ j ∈ Hs.asks b.toNat (P.x n), GotS o Hs Q (vs.take n) mk j) ∧
      (P.x n ≠ P.x vs.length → ∀ j ∈ Hs.asks (P.x n + 2 - Hs.kept) (P.x vs.length), GotS o Hs Q vs mk j) ∧
      ∀ j, b.toNat ≤ j → j < P.x vs.length → AllQ Q (Hs.pub o (if j < P.x n then vs.take n else vs) j)) → RowsQ Q rows
end
theorem SyncLaw.plain (l : SyncLaw o P Hs) : SyncLawS o P Hs := ⟨l.kept, l.len, l.asks, l.rows⟩
/-- the service of a slot read with ends reads with ends -/
@[reducible] def endOrd : SvOrd := ⟨fun o => (oE o).lt⟩
theorem SyncLaw.ended (l : SyncLaw (oE o) P Hs) : @SyncLawS _ _ o P Hs.ended endOrd :=
  @SyncLawS.mk _ _ o P Hs.ended endOrd l.kept (fun r => l.len r.dn) l.asks fun q _ _ _ _ _ _ _ r => l.rows ⟨q.H, q.num⟩ r.dn
end LedgerRules.ChainCircuits
