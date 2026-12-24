import LedgerRules.CoalitionPaymentKeys
import LedgerRules.ViewPlaces
/-! One calm step: where each word of the new entry sits. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.PaymentKeys
variable {W : Type} [DecidableEq W] {c : Core W} (E : Env W) (u : World c)
theorem ow_flat {α} : ∀ {d : Doc α}, flat d → ow d = d.words
  | .w _, _ | .n _, _ | .nil, _ => rfl | .cons .., h => by rw [ow, Doc.words, ow_flat h.1, ow_flat h.2]
structure Fl (c : Core W) : Prop where
  j : c.joint = false
  s : (∀ x, flat (c.docSReq x)) ∧ (∀ x, flat (c.docPlan x)) ∧ (∀ x, flat (c.docAsk x)) ∧ (∀ x, flat (c.docPK x)) ∧
    (∀ x, flat (c.docPak x)) ∧ ∀ x, flat (c.docNote x)
  job : ∀ ks ch pl ss f d, flat (c.job ks ch pl ss f d).1 ∧ (c.job ks ch pl ss f d).2 = []
  blk : ∀ ch ks x, x ∈ (c.docBlk (c.mkBlk ch ks)).words → ∃ k ∈ ks, x ∈ (c.docPack k).words
/-- words inside sets, and words of sends and blocks -/
inductive Low (e : Ev) (d : Doc W) (x : W) : Prop
  | rel (a b) : x = E.memo a b → Low e d x
  | pack {k} : some k ∈ u.packs → x ∈ (c.docPack k.pack).words → Low e d x
  | owed {n h} : n ∈ madeBy u h → hostileKey E u n = true → x ∈ (c.docNote n).words → Low e d x
  | box {y} : y ∈ u.inbox → ordEv e = true → E.seed y.1.1 ∈ ow d → x ∈ (c.docNote y.2.1).words → Low e d x
  | sig {r y} : u.plan? r = some y → ordEv e = true → (c.docPlan y.plan).words ⊆ ow d → x ∈ (docSigs y.sigs).words → Low e d x
structure Cs (v : World c) (i : Doc W) (e : Ev) (d : Doc W) : Prop where
  hk : noHk [e] = true → u.hkeys = [] → v.hkeys = [] := by exact fun _ h => h
  bad : ∀ p ∈ v.bad, p ∈ u.bad ∨ ordEv e = true ∧ E.seed p ∈ ow d := by exact fun _ => .inl
  inbox : ∀ y ∈ v.inbox, y ∈ u.inbox ∨ (∃ h, y.2.1 ∈ madeBy u h) ∧ acctOf c E (c.owner y.2.1) = some y.1 := by exact fun _ => .inl
  words : ∀ x ∈ d.words, (ordEv e = true ∧ x ∈ ow d) ∨ Low E u e d x := by exact nofun
  inp : ∃ l, i = .ws l ∧ (noHk [e] = true → ∀ x ∈ l, (acctOf c E x).isSome = true) := by exact ⟨[], rfl, fun _ => nofun⟩
def Ct (v : World c) (i : Doc W) : Prop := ∃ w e d, v = World.emit w e d ∧ (calm [e] = true → Cs E u w i e d)
variable {E u} {v : World c}
theorem Ct.mk {w e d i} (h : Cs E u w i e d) : Ct E u (World.emit w e d) i := ⟨w, e, d, rfl, fun _ => h⟩
theorem Ct.no {w e d i} (h : calm [e] = false := by rfl) : Ct E u (World.emit w e d) i := ⟨w, e, d, rfl, fun g => nomatch h.symm.trans g⟩
theorem rl_words (l : List Role) : (Doc.list (l.map Role.doc) : Doc W).words = [] := by
  induction l with | nil => rfl | cons a r ih => cases a <;> exact ih
theorem w_flat {e d} (o : ordEv e = true) (f : flat d) : ∀ x ∈ d.words, (ordEv e = true ∧ x ∈ ow d) ∨ Low E u e d x :=
  fun _ m => .inl ⟨o, ow_flat f ▸ m⟩
theorem w_shown {e to d} (o : ordEv e = true) (f : ow d = d.words) : ∀ x ∈ (shown E to d).words, (ordEv e = true ∧ x ∈ ow (shown E to d)) ∨ Low E u e (shown E to d) x := by
  unfold shown; split
  · intro x m; rw [Doc.words, rl_words] at m; exact .inl ⟨o, List.mem_append_right _ (f ▸ m)⟩
  · exact nofun
theorem w_owed {w : World c} {e d ts x} (a : w.plans = u.plans) (b : w.hkeys = u.hkeys) (g : w.bad = u.bad)
    (m : x ∈ (Doc.bag ((owed E w ts).map c.docNote)).words) : Low E u e d x := by
  have : Doc.Cl (Low E u e d) (Doc.bag ((owed E w ts).map c.docNote)) := cl_map.2 fun n hn y hy => by
    obtain ⟨h, q⟩ := owed_ok w a ts n hn
    obtain ⟨_, _, hn⟩ := List.mem_flatMap.1 hn
    exact .owed q (by have := (List.mem_filter.1 hn).2; unfold hostileKey at this ⊢; rwa [b, g] at this) hy
  exact this x m
theorem ct_block (F : Fl c) {tip ch tab held packs i} {ks : List (PackRec c)} (g : ∀ k ∈ ks, some k ∈ u.packs) (z : i = .ws []) :
    Ct E u (addBlock E u tip (c.mkBlk ch (ks.map (·.pack))) tab held packs true) i := by
  subst z; unfold addBlock
  split
  · exact .mk {}
  extract_lets id xs mail w1 w2 fm w3 w4
  obtain ⟨ns, e⟩ : ∃ ns, w1 = { u with names := ns } := chg_names u _
  clear_value w1
  subst e
  refine .mk { inbox := fun y hy => (List.mem_append.1 hy).imp_right fun hy => ?_, words := fun x m => .inr ?_ }
  · obtain ⟨_, _, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨m, hm, hy⟩ := List.mem_filterMap.1 hy
    obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨⟨_, hm⟩, a⟩
  · revert x m
    refine cl_list.2 (List.forall_mem_cons.2 ⟨cl_n, List.forall_mem_cons.2 ⟨cl_list.2 fun d hd => ?_, List.forall_mem_cons.2 ⟨fun x m => ?_,
      all_one fun x m => w_owed (w := w4) rfl rfl rfl m⟩⟩⟩)
    · obtain ⟨_, _, e⟩ := List.mem_filterMap.1 hd
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
      exact cl_w.2 (.rel _ _ rfl)
    · obtain ⟨_, k, m⟩ := F.blk _ _ x m
      obtain ⟨y, k', rfl⟩ := List.mem_map.1 k
      exact .pack (g y k') m
theorem ct_plan {p d tip q tape} (h : step E u (.plan p d tip q tape) = some v) : Ct E u v (Move.plan (c := c) p d tip q tape).input := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
  have key : ∀ {w : World c} {f : W → Nat} {a b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 t ok}, w.hkeys = (u.hkeys ++ (outs.map Prod.fst ++ [chg]).filter fun k => (acctOf c E k).isNone).eraseDups →
      w.bad = u.bad → w.inbox = u.inbox → Ct E u (w.emit (.plan a b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
        ((outs.map Prod.fst ++ [chg]).map fun k => if (acctOf c E k).isSome then 0 else f k + 1) t ok)) (Move.plan (c := c) p d tip q tape).input := by
    intro w f _ _ _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3
    have all : ((outs.map Prod.fst ++ [chg]).map fun k => if (acctOf c E k).isSome then 0 else f k + 1).all (· == 0) = true →
        ∀ k ∈ outs.map Prod.fst ++ [chg], (acctOf c E k).isSome = true := fun z k m => by
      have := List.all_eq_true.1 z _ (List.mem_map_of_mem m)
      split at this; assumption; simp at this
    refine .mk { hk := fun z y => ?_, bad := fun _ m => .inl (e2 ▸ m), inbox := fun _ m => .inl (e3 ▸ m), inp := ⟨(q.outs.map (·.1) ++ [q.chg]).filterMap
      fun | .word x => some x | _ => none, ?_, fun z x m => all (Bool.and_eq_true_iff.1 z).1 x ?_⟩ }
    · rw [e1, y, List.filter_eq_nil_iff.2 fun k m => by simp [Option.isSome_iff_ne_none.1 (all (Bool.and_eq_true_iff.1 z).1 k m)]]; rfl
    · simp only [Move.input, Doc.ws, List.map_filterMap]; congr 2; funext y; cases y <;> rfl
    · obtain ⟨y, my, e⟩ := List.mem_filterMap.1 m
      have pw : ∀ {k}, payee E u y = some k → k = x := fun g => by
        cases y with
        | acct => cases e
        | word => cases e; exact (Option.some.inj (ite_some g).2).symm
      rcases List.mem_append.1 my with my | my
      · obtain ⟨o, mo, rfl⟩ := List.mem_map.1 my
        obtain ⟨i, mi⟩ := List.mem_iff_getElem?.1 mo
        obtain ⟨z, mz, g⟩ := mapM_all ho (o, i) (List.mem_zipIdx_iff_getElem?.2 mi)
        obtain ⟨k, g', rfl⟩ := Option.map_eq_some_iff.1 g
        exact List.mem_append_left _ (List.mem_map.2 ⟨_, mz, pw g'⟩)
      · cases List.mem_singleton.1 my; exact List.mem_append_right _ (pw hc ▸ .head _)
  dsimp only at h
  split at h
  · cases h; exact key rfl rfl rfl
  split at h
  · cases h; exact key rfl rfl rfl
  generalize hw : List.foldl _ _ (List.zipIdx _) = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { u with names := ns, hkeys := _ } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
  cases h; exact key rfl rfl rfl
theorem ct_reveal (F : Fl c) {x} (h : step E u (.reveal x) = some v) : Ct E u v .nil := by
  obtain ⟨g, h⟩ := ite_none h
  cases x with
  | pk a => cases h; exact .mk { words := w_flat rfl trivial }
  | pak a => cases h; exact .mk { words := w_flat rfl (F.s.2.2.2.2.1 _) }
  | host a => cases h; exact .mk { words := w_flat rfl (F.s.2.2.2.1 _) }
  | nseed k => cases h; exact .mk { words := w_flat rfl trivial }
  | disk p d => cases h; exact .no
  | note j => cases h; exact .mk { words := w_flat rfl (by cases noteAt u j; trivial; exact F.s.2.2.2.2.2 _) }
  | seed p =>
    cases h
    refine .mk { bad := List.forall_mem_cons.2 ⟨.inr ⟨rfl, .head _⟩, fun _ => .inl⟩,
                 words := cl_cons.2 ⟨cl_w.2 (.inl ⟨rfl, .head _⟩), cl_map.2 fun m hm x hx => .inr ?_⟩ }
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 hm)
    obtain ⟨a, b⟩ := ite_some e; cases b
    exact .box hy rfl (beq_iff_eq.1 a ▸ .head _) hx
  | plan r =>
    cases h
    split
    · exact .mk {}
    · rename_i y hy
      have s : (c.docPlan y.plan).words ⊆ ow (.list [.n (if y.txid.isSome then 1 else 0), c.docPlan y.plan, docSigs y.sigs]) :=
        fun _ m => List.mem_append_right _ (List.mem_append_left _ (ow_flat (F.s.2.1 _) ▸ m))
      exact .mk { words := cl_cons.2 ⟨cl_n, cl_cons.2 ⟨fun x m => .inl ⟨rfl, s m⟩, cl_cons.2 ⟨fun x m =>
        .inr (.sig (Option.filter_eq_some_iff.1 hy).1 rfl s m), cl_nil⟩⟩⟩ }
theorem step_ct (F : Fl c) {m} (h : step E u m = some v) : Ct E u v m.input := by
  cases m with
  | plan => exact ct_plan h
  | reveal => exact ct_reveal F h
  | nop => cases h; exact .mk {}
  | part => have := (ite_none h).1; rw [F.j] at this; cases this
  | join r hon hos =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true] at g
    obtain ⟨rfl, rfl⟩ := alone_of F.j g.1.1.2
    dsimp only at h
    generalize hw : List.foldl _ u _ = w1 at h
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { u with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ u
    cases h; exact .mk {}
  | press r to =>
    cases (ite_none h).2
    split
    · exact .mk { words := w_shown rfl rfl }
    dsimp only
    split <;> exact .mk { words := w_shown rfl (ow_flat (F.s.1 _)) }
  | pressX p s =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    split at h <;> cases h <;> exact .no
  | prove =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨an, -, h⟩ := h
    replace h := bind_some h; obtain ⟨na, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    dsimp only at h
    generalize e : (Option.filter _ _ >>= _ : Option (World c × PackRec c)) = res at h
    cases h
    cases res with
    | none => exact .mk {}
    | some y =>
      iterate 5 (replace e := bind_some e; obtain ⟨_, -, e⟩ := e)
      cases e; exact .mk {}
  | job r tip fee depth to =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    have p : ∀ (b : Bool) s l e d, (∀ x ∈ Doc.words d, (ordEv e = true ∧ x ∈ ow d) ∨ Low E u e d x) →
        Cs E u (if b then { u with KS := s, paks := l } else u) .nil e d := fun b _ _ _ _ w => by cases b <;> exact { words := w }
    refine .mk (p _ _ _ _ _ (w_shown rfl ?_))
    cases (u.plan? r).filter (·.closed) with
    | none => rfl
    | some x => simp only [Option.map_some, (F.job ..).2, ow, Doc.words, ow_flat (F.job ..).1]; rfl
  | send i to =>
    cases ite_none' h
    generalize (if sees E to then [i] else []) ++ u.sent = l
    split
    · refine .mk { words := fun x m => ?_ }
      unfold shown at m; split at m
      · rw [Doc.words, rl_words] at m; cases m
      · cases m
    · unfold shown
      cases sees E to
      · exact .mk {}
      · refine .mk { words := cl_cons.2 ⟨fun x m => (by rw [rl_words] at m; cases m), cl_cons.2 ⟨cl_n, cl_cons.2 ⟨cl_w.2 (.inr (.rel _ _ rfl)),
          cl_cons.2 ⟨fun x m => .inr (.pack (pack?_mem (w := { u with sent := l }) ‹_›) m), cl_cons.2 ⟨fun x m => .inr ?_, cl_nil⟩⟩⟩⟩⟩ }
        exact w_owed (w := { u with sent := l }) rfl rfl rfl m
  | agg =>
    iterate 2 (replace h := bind_some h; obtain ⟨_, -, h⟩ := h)
    cases h; exact .mk {}
  | ask a i d tip pol to =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    dsimp only at h
    generalize Option.bind (Option.filter _ _) _ = res at h
    cases h
    exact .mk { words := w_shown rfl (by cases res; rfl; exact ow_flat (F.s.2.2.1 _)) }
  | serve =>
    iterate 2 (replace h := bind_some h; obtain ⟨_, -, h⟩ := h)
    cases h; exact .mk {}
  | answer =>
    iterate 5 (replace h := bind_some h; obtain ⟨_, -, h⟩ := h)
    cases h; exact .no
  | mine =>
    iterate 2 (replace h := bind_some h; obtain ⟨_, -, h⟩ := h)
    split at h <;> cases h
    · exact .mk {}
    · exact ct_block F (mapM_pack ‹_›) rfl
  | forge =>
    iterate 2 (replace h := bind_some h; obtain ⟨_, -, h⟩ := h)
    cases h; unfold addBlock; split <;> exact .no
  | offer =>
    iterate 2 (replace h := bind_some h; obtain ⟨_, -, h⟩ := h)
    cases h; exact .no
  | deliver =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h; exact .no
  | credit a i d tip =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    cases h
    have p : ∀ (b b' : Bool) l p d t e k, Cs E u (World.save (if b then { u with credits := l } else u) p d t) .nil e (if b' then .n k else .nil) :=
      fun b b' _ _ _ _ _ _ => by cases b <;> cases b' <;> exact {}
    exact .mk (p ..)
end LedgerRules.Criterion.PaymentKeys
