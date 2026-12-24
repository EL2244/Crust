import LedgerRules.LiveTreeNode
import LedgerRules.FaithfulPayGames
import LedgerRules.RecursiveGames
/-! Game receive: what a display shows as paid is delivered and accepted. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (core o P Hs low)} {G : Ghost (core o P Hs low)} {n : Node (core o P Hs low)} {t : Nat}
  {law : Law o P Hs}

/-- a note is spent only above the block that made it -/
theorem born_below (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) {ls j} (h : Wch E w ls j n) :
    ∀ y ∈ n.exec, ∀ m ∈ y.mv.ins, ∃ x ∈ n.exec, x.node < y.node ∧ sv m ∈ x.made := by
  induction h with
  | nil => nofun
  | @cons _ _ n l _ _ _ _ h lt _ ap cv g _ _ _ nd ih =>
    intro y my m mm
    rcases mem_append.1 my with my | my
    · exact let ⟨x, a, b⟩ := ih y my m mm; ⟨x, mem_append_left _ a, b⟩
    · obtain ⟨_, mb, rfl⟩ := mem_map.1 my
      obtain ⟨e, me, rfl⟩ := mem_map.1 mb
      have A := at_node (N := N) c i k h.node
      obtain ⟨s, q, r⟩ := Option.map_eq_some_iff.1 ap
      cases r
      obtain ⟨tb, re⟩ := cv.restrict fun _ => id
      have tq : tb = l.tab := ext_getElem? fun j => by
        have e := congrArg (·[j]?) ((restrict_fst re).trans cv.1.symm)
        simp only [getElem?_map] at e
        cases u : tb[j]? <;> cases v : l.tab[j]? <;> simp only [u, v, Option.map_some, Option.map_none, Option.some.injEq] at e
        · rfl
        · cases e
        · cases e
        · exact congrArg some (Prod.ext e (Option.some.inj
            ((restrict_look re _ (mem_of_getElem? u)).symm.trans (e ▸ cv.2 _ (mem_of_getElem? v)))))
      obtain ⟨b, an, mv⟩ := zIn_ok c i k A (tq ▸ re) (fun y m => (g y m).1)
        (hd_in fun _ u => k (mem_append_left _ (mem_flatMap.2 ⟨_, mem_of_getElem? nd, u⟩)))
        ((archOk c.ok N.toSound n.chain).spec.apply_inv c.ok N.toSound (A.st ▸ toOption_ok q)).1 me
      obtain ⟨a, ma, rfl⟩ := mem_map.1 (mv ▸ (show m ∈ (moves o P l.blk (LedgerRules.look l.tab) e.1).ins from mm))
      obtain ⟨x, mx, u⟩ := mem_flatMap.1 (A.birth b an ma)
      exact ⟨x, mem_append_left _ mx, Nat.lt_of_le_of_lt (h.le.1 x mx) lt,
        (show sv (c := core o P Hs low) (a.note o P) = (a.cm o P, a.p.v.toNat) from Prod.ext (note_cm (mem_filter.1 ma).2) rfl).symm ▸ u⟩
theorem flat_inj {α β} {l : List α} {f : α → List β} (h : (l.flatMap f).Nodup) {x y s} (a : x ∈ l) (b : y ∈ l) (p : s ∈ f x)
    (q : s ∈ f y) : x = y := by
  induction l with
  | nil => cases a
  | cons z r ih =>
    obtain ⟨_, h2, h3⟩ := nodup_append.1 h
    rcases mem_cons.1 a with rfl | a' <;> rcases mem_cons.1 b with rfl | b'
    · rfl
    · exact (h3 _ p _ (mem_flatMap.2 ⟨_, b', q⟩) rfl).elim
    · exact (h3 _ q _ (mem_flatMap.2 ⟨_, a', p⟩) rfl).elim
    · exact ih h2 a' b'
variable (E w) in
/-- the calls of opening what displays and plans pay in the transactions below n -/
def recvC (S : SC o P Hs) (n : Node (core o P Hs low)) : List (Safe.Call W) := n.exec.flatMap fun x =>
  (w.presses.flatMap fun y => (y.2.outs ++ y.2.chg.toList.map ((core o P Hs low).atFee · x.head.fee)).flatMap fun m =>
    E.accts.flatMap fun a => heldC S (kOfA o E a) m (P.x n.chain.length)) ++
  (madeBy w x.head).flatMap fun m => [ChainCircuits.noteC o m, (DomainTagNumber.k, [Note.rcm m, Note.pk m])]
theorem no_receive (c : Cx o P D) {ms} (r : run E (World.start (core o P Hs low)) ms = some w)
    (k : runB N.sc E w (ghost E ms) ++ (wits w).flatMap (witC N.sc) ⊆ D) (hn : w.nodes[t]? = some n) (k2 : recvC E w N.sc n ⊆ D) :
    winAt E w t n .receive = false := by
  have i := run_inv r
  have k1 : baseC N.sc w ⊆ D := fun _ m => k ((mem_append.1 m).elim
    (fun m => mem_append_left _ (mem_append_left _ (mem_append_left _ m))) (mem_append_right _))
  have A := at_node (N := N) c i k1 hn
  obtain ⟨ls, wc⟩ := i.node t n hn
  refine Bool.eq_false_iff.2 fun h => ?_
  simp only [winAt, any_eq_true, Bool.and_eq_true, Option.any_eq_true, all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    contains_iff_mem] at h
  obtain ⟨x, mx, y, my, _, m, mm, ⟨⟨⟨md, af⟩, _⟩, _⟩, a, ha, h⟩ := h
  obtain ⟨ac, pk, _⟩ := honestAcct_some ha
  have d : heldC N.sc (kOfA o E a) m (P.x n.chain.length) ⊆ D := fun _ q => k2 (mem_flatMap.2 ⟨x, mx, mem_append_left _
    (mem_flatMap.2 ⟨y, my, mem_flatMap.2 ⟨m, mm, mem_flatMap.2 ⟨a, ac, q⟩⟩⟩)⟩)
  rcases h with ⟨pl, h⟩ | h
  · obtain ⟨l, ml, xl⟩ := wc.mem_exec.1 mx
    have pa : x.node ∈ n.path := by rw [wc.path_eq, (Link.mem_exec xl).1]; exact mem_append_left _ (mem_map_of_mem ml)
    obtain ⟨_, b, _, wb, _, eb, _⟩ := wc.anc pa
    obtain ⟨u, _, iu, le, _, _, _, mail⟩ := run_then r wb.node
    obtain ⟨e, mail⟩ := mail x (eb ▸ mem_filter.2 ⟨mx, by simp⟩) rfl
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (e ▸ pl)
    obtain ⟨z, hz, id⟩ := planOf_some hj
    obtain ⟨_, _, hz'⟩ := le.closed j z hz (iu.closed hz id)
    obtain ⟨_, p1, p2⟩ := planMatch c (fun _ q => k (mem_append_left _ (mem_append_left _ (mem_append_right _ q)))) i
      (linked c k i) n wc.mem x mx j _ hz' id
    obtain ⟨m', q, e⟩ := mem_map.1 (map_append ▸ (p1.append p2).subset md)
    have oc := (append_subset.1 d).1
    cases note_inj c.nc c.num (fun _ g => k2 (mem_flatMap.2 ⟨x, mx, mem_append_right _
        (mem_flatMap.2 ⟨m', mem_madeBy.2 ⟨j, _, hz', id, q⟩, g⟩)⟩))
      (n := m') (m := m) (fun _ g => oc ((sublist_append_left _ _).subset g)) (congrArg Prod.fst e)
    have := le.inbox.subset (mail m (mem_madeBy.2 ⟨j, z, hz, id, q⟩) a (Option.filter_eq_some_iff.1 ha).1)
    exact absurd (contains_iff_mem.2 (mem_inboxAt.2 ⟨rfl, _, pa, this⟩)) (Bool.eq_false_iff.1 h)
  · refine absurd (((archOk c.ok N.toSound _).accept_iff c.ok A.guard (A.len.symm ▸ d)).2
      ⟨pk.symm, A.made _ (mem_flatMap.2 ⟨x, mx, md⟩), fun ⟨z, mz, q⟩ => ?_⟩) (Bool.eq_false_iff.1 h)
    obtain ⟨x', mx', lt, md'⟩ := born_below c i k1 wc z mz m q
    cases flat_inj (Nodup.of_map _ A.led.mN) mx mx' md md'
    exact Bool.eq_false_iff.1 (af z (mem_filter.2 ⟨mz, by simpa using lt⟩)) ((contains_iff_mem (α := (core o P Hs low).Note)).2 q)
end LedgerRules.ChainCircuits
