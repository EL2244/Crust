import LedgerRules.LikeAuthority
import LedgerRules.RecursiveGames
import LedgerRules.PackProfiles
import LedgerRules.WireOrder
/-! Designs like the recursive design in the games; instances: the recursive design with any faithful archive, profile W, the pool profiles over either. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ext o P Hs} {N : Slot o P Hs} {D : List (Call W)}
  {E : Env W} {w : World (coreX X)} {G : Ghost (coreX X)} {n : Node (coreX X)}
/-- the clear calls of a run: chains, devices, keys, named notes, Scan -/
def runB (N : SC o P Hs) (E : Env W) (w : World (coreX X)) (G : Ghost (coreX X)) : List (Call W) := w.nodes.flatMap (fun n => chainC N (X.chs n.chain)) ++ (clearC E w G N ++ plansC w G) ++
  w.credits.flatMap fun y => (DomainTagNumber.dig, [y.2.1.rcm, y.2.1.psi]) :: openC o (keys (coreX X) E y.1.1 y.1) y.2.1

variable (lx : Like X) (c : Cx o P D) (k : runB N.sc E w G ++ (wits w).flatMap (X.wit N.sc) ⊆ D) (I : Inv E w G)
include lx c k I
/-- every node is a witnessed chain -/
theorem node_ok (m : n ∈ w.nodes) : ∃ Z pl, COk box N (SgX E w G) D (leaves o P (X.chs n.chain)) (views o P (X.chs n.chain)) Z ∧
    n.exec = Z.map (ex X pl) ∧ Chain o P Hs (X.chs n.chain) n.st := by
  obtain ⟨i, ls, h⟩ := I.wch m
  simp only [runB, append_subset] at k
  exact wch_ok c lx h (fun _ q => k.1.1.1 (mem_flatMap.2 ⟨n, m, q⟩)) (wch_wd lx c (logX c k.1.1.2.1 lx) (boxX c k.1.1.2.1 lx I) k.2 h)
theorem leds : Leds w := fun _ m => let ⟨_, _, H, e, _⟩ := node_ok lx c k I m; e ▸ led c H
theorem linked : Linked N D E w G := fun n m x mx => by
  obtain ⟨Z, pl, H, e, _⟩ := node_ok lx c k I m
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (e ▸ mx)
  exact ⟨z, (H.body z mz).1, rfl, rfl, H.age z mz⟩
omit lx c I in
theorem credit_calls {y} (m : y ∈ w.credits) : (DomainTagNumber.dig, [y.2.1.rcm, y.2.1.psi]) ∈ D ∧ openC o (keys (coreX X) E y.1.1 y.1) y.2.1 ⊆ D :=
  cons_subset.1 fun _ q => k (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩)))
/-- Scan is sound -/
theorem creditSound : CreditSound E w := fun y my n e => by
  obtain ⟨_, n', _, _, e', _, a, _⟩ := I.credit y my
  cases e.symm.trans e'
  obtain ⟨Z, pl, H, ex', ch⟩ := node_ok lx c k I (mem_of_getElem? e)
  have oc := (credit_calls k my).2
  change accept o P Hs (X.ar (X.chs n.chain)) _ _ = true at a
  simp only [accept, Arch.live, c.ok.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem, all_eq_true,
    (lx.ar _ _ ch).1, (lx.ar _ _ ch).2] at a
  obtain ⟨⟨pk, l, ml, m⟩, u⟩ := a
  obtain ⟨z, mz, x, mx, e1, _, e2, _⟩ := H.leaf_made c oc ml m
  refine ⟨pk, ex' ▸ mem_flatMap.2 ⟨_, mem_map_of_mem mz, (ex_reads c (H.body z mz).1).2 ▸ mem_map.2 ⟨x, mx, by rw [e1, e2]; rfl⟩⟩, fun q => ?_⟩
  obtain ⟨t, q, e3⟩ := mem_map.1 q
  obtain ⟨_, q1, q⟩ := mem_flatMap.1 q
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (ex' ▸ q1)
  obtain ⟨a, ma, rfl⟩ := mem_map.1 q
  obtain ⟨g, mg, le, e4⟩ := H.spent_shows c oc pk mz ma ((note_cm (mem_filter.1 ma).2).symm.trans e3)
  obtain ⟨v, mv, mg⟩ := mem_flatMap.1 mg
  have := u v mv g mg
  rw [getElem?_map, getElem?_range (by omega), e4] at this
  simp at this
/-- credited notes of one class are one note -/
theorem clsInj : ClsInj w := fun n m x mx y my px py _ e => by
  obtain ⟨Z, pl, H, ex', _⟩ := node_ok lx c k I m
  have born : ∀ x ∈ w.credits, x.2.2 ∈ n.path → ∃ z ∈ Z, ∃ b ∈ z.mks o P, b.cm o = Note.cm o x.2.1 ∧ b.psi = x.2.1.psi := by
    intro x mx px
    obtain ⟨n', e', a⟩ := I.tree.anc n m _ px
    have : sv x.2.1 ∈ made n.exec := by rw [a, made_append]; exact mem_append_left _ (creditSound lx c k I x mx n' e').2.1
    obtain ⟨_, q1, q⟩ := mem_flatMap.1 this
    obtain ⟨z, mz, rfl⟩ := mem_map.1 (ex' ▸ q1)
    obtain ⟨b, mb, q⟩ := mem_map.1 ((ex_reads c (H.body z mz).1).2 ▸ q)
    have q : b.cm o = Note.cm o x.2.1 := congrArg Prod.fst q
    exact ⟨z, mz, b, mb, q, (c.cm ((H.body z mz).1.made c mb).1 ((credit_calls k mx).2 (.head _)) q).2.1⟩
  obtain ⟨z, mz, b, mb, e1, e2⟩ := born x mx px
  obtain ⟨z', mz', b', mb', e1', e2'⟩ := born y my py
  cases H.psi c mz mz' mb mb' (by rw [e2, e2', (c.two (credit_calls k mx).1 (credit_calls k my).1 e).2])
  exact nidInj (E := E) (G := G) (N := N) c (fun _ q => k (by simp [runB, q])) _ (I.creditIn x mx) _ (I.creditIn y my) (e1.symm.trans e1')
theorem sound (ev : EnvOk o E) : LedgerRules.Sound E w :=
  have k' : clearC E w G N.sc ⊆ D := fun _ q => k (by simp [runB, q])
  ⟨leds lx c k I, creditSound lx c k I, nidInj c k', clsInj lx c k I, sameId c (linked lx c k I), planMatch c k' lx I (linked lx c k I),
    covered c k' lx I (linked lx c k I) (leds lx c k I) (keys_ok c k' ev.pub ev.seed)⟩
theorem no_win (ev : EnvOk o E) (mde) : ∀ g ∈ .graft :: integrity, win mde E w g = false :=
  have k' : clearC E w G N.sc ⊆ D := fun _ q => k (by simp [runB, q])
  forall_mem_cons.2 ⟨no_graft_K c k' lx I (linked lx c k I) (keys_ok c k' ev.pub ev.seed) fun _ q => k (by simp [runB, q]),
    I.no_win (sound lx c k I ev)⟩
omit c k I
/-- GAMES, any design like the recursive design: graft and the eight integrity games are not won, up to the finder on the clear calls and two witnesses. -/
theorem integrity_X (hP : P.Ok) (ev : EnvOk o E) (N : Slot o P Hs) {ms} (r : run E (World.start (coreX X)) ms = some w) :
    OrBad o.H (zero o) (runB N.sc E w (ghost E ms)) (wits w) (X.wit N.sc) (∀ mde, ∀ g ∈ .graft :: integrity, win mde E w g = false) :=
  orBad fun nc => no_win lx ⟨nc, ev.num, hP⟩ (Subset.refl _) (run_inv r) ev
omit lx
abbrev Kind (P : Par) (Hs : Hist) := (W : Type) → [DecidableEq W] → (o : Ops W) → Ext o P Hs
def Kind.design (Y : Kind P Hs) : Design := fun W _ o => coreX (Y W o)
/-- the finder's list, a program; sc: the slots' call lists -/
def Kind.callsBy (Y : Kind P Hs) (sc : (W : Type) → [DecidableEq W] → (o : Ops W) → SC o P Hs) (W : Type) [DecidableEq W] (o : Ops W) (E : Env W)
    (ms : List (Move (Y.design W o))) : List (Call W) := match run E (World.start (Y.design W o)) ms with
  | none => []
  | some w => runB (sc W o) E w (ghost E ms) ++ (wits w).flatMap ((Y W o).wit (sc W o))
def Kind.calls {two K} (Y : Kind P (hGap P two K)) := Y.callsBy fun _ _ o => hGapsc o P two K
/-- any history and virtual slot that meet their duties for every hash -/
theorem meets_By (hP : P.Ok) (Y : Kind P Hs) (ly : ∀ W [DecidableEq W] o, Like (Y W o)) {sc}
    (hs : ∀ W [DecidableEq W] (o : Ops W), NumInj o → Gap.Ord o.lt → ∃ N : Slot o P Hs, sc W o = N.sc) (mde) :
    ∀ g ∈ .graft :: integrity, MeetsNC Y.design mde g (Y.callsBy sc) := fun g hg W _ o E ev ms w r nc => by
  obtain ⟨N, e⟩ := hs W o ev.num (ord_of ev.ord)
  simp only [Kind.callsBy, r, e] at nc
  exact no_win (N := N) (ly W o) ⟨nc, ev.num, hP⟩ (Subset.refl _) (run_inv r) ev mde g hg
theorem meets_X (hP : P.Ok) (hv : P.vt.on = false) {two} (hl : two = true → P.lag = 0) {K} (Y : Kind P (hGap P two K))
    (ly : ∀ W [DecidableEq W] o, Like (Y W o)) (mde) : ∀ g ∈ .graft :: integrity, MeetsNC Y.design mde g Y.calls :=
  meets_By hP Y ly (fun _ _ o n r => ⟨.plain (hGap_sound o two hP K r n hl) hv, rfl⟩) mde

/-! Instances. -/
section
variable (o P Hs) (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W))
def extK : Ext o P Hs := let c := coreAt o P Hs low ar
  ⟨low, ar, c.Blk, c.Pack, c.Fact, c.Wit, c.Op, c.Ask, c.docAsk, c.want, c.ask, c.dF, c.docBlk, c.docPack, c.docWit, c.docOp, c.docFact, c.apply, c.R, c.postF,
    c.post, c.moves, c.sign, c.prove, c.job, c.serve, c.store, c.rowKey, c.absorb, c.packTxs, c.claims, c.agg, c.mkBlk,
    id, id, fun _ => id, SReq.msg o P, fun _ => [], witC, c.bare, .id⟩
def extW (full ride : Bool) : Ext o P Hs := let c := coreW o P Hs low ar full ride
  ⟨low, ar, c.Blk, c.Pack, c.Fact, c.Wit, c.Op, c.Ask, c.docAsk, c.want, c.ask, c.dF, c.docBlk, c.docPack, c.docWit, c.docOp, c.docFact, c.apply, c.R, c.postF,
    c.post, c.moves, c.sign, c.prove, c.job, c.serve, c.store, c.rowKey, c.absorb, c.packTxs, c.claims, c.agg, c.mkBlk,
    id, id, fun _ => lkW o P, msgW o P, sigW o P, witW, c.bare, .id⟩
/-- an S fact is read at the first L fact that the block asks for it -/
def unkey (fs : List (FactW W)) (look : FactW W → Option (WitW W)) : FactW W → Option (WitW W)
  | .k (.s x) => (fs.find? fun | .l y _ => y == x | _ => false).bind look
  | f => look f
def extKw (full : Bool) : Ext o P Hs := let c := coreKw o P Hs low ar full
  ⟨low, ar, c.Blk, c.Pack, c.Fact, c.Wit, c.Op, c.Ask, c.docAsk, c.want, c.ask, c.dF, c.docBlk, c.docPack, c.docWit, c.docOp, c.docFact, c.apply, c.R, c.postF,
    c.post, c.moves, c.sign, c.prove, c.job, c.serve, c.store, c.rowKey, c.absorb, c.packTxs, c.claims, c.agg, c.mkBlk,
    (·.1), map (·.1), fun b l => lkW o P (unkey ((keyed ((b.1.flatMap (Pack.facts o P)).map .k) b.2).getD []) l), msgW o P, sigW o P, witW, c.bare, .id⟩
def extS : Ext o P Hs := let c := coreS o P Hs low ar
  { extK o P Hs low ar with docPack := c.docPack, docBlk := c.docBlk, agg := c.agg, mkBlk := c.mkBlk }
theorem extS_core : coreX (extS o P Hs low ar) = coreS o P Hs low ar := rfl
theorem extK_core : coreX (extK o P Hs low ar) = coreAt o P Hs low ar := rfl
theorem extW_core (full ride) : coreX (extW o P Hs low ar full ride) = coreW o P Hs low ar full ride := rfl
theorem extKw_core (full) : coreX (extKw o P Hs low ar full) = coreKw o P Hs low ar full := rfl
/-- the archive shows the chain's views and leaves -/
def Faithful : Prop := ∀ ch s, Chain o P Hs ch s → (ar ch).views = views o P ch ∧ (ar ch).leaves = leaves o P ch
theorem arch_faithful : Faithful o P Hs (arch o P Hs) := fun _ _ h => h.arch.2
end
def Ext.prof (X : Ext o P Hs) (cap : Option Nat) : Ext o P Hs := let c := ChainCircuits.prof o (coreX X) cap; let low := X.low; let ar := X.ar
  ⟨low, ar, c.Blk, c.Pack, c.Fact, c.Wit, c.Op, c.Ask, c.docAsk, c.want, c.ask, c.dF, c.docBlk, c.docPack, c.docWit, c.docOp, c.docFact, c.apply, c.R, c.postF,
    c.post, c.moves, X.sign, c.prove, c.job, c.serve, c.store, c.rowKey, c.absorb, c.packTxs, c.claims, c.agg, c.mkBlk,
    X.blk, X.chs, X.lk, X.msg, X.sigC, X.wit, c.bare, X.rq⟩
theorem prof_core (cap) : coreX (X.prof cap) = ChainCircuits.prof o (coreX X) cap := rfl
theorem Like.prof (l : Like X) (cap) : Like (X.prof cap) := ⟨l.ar, l.chs, l.apply, l.moves, l.sign, l.wd⟩
theorem keyed_ok {l : List (Fact W)} {r fs} (h : keyed (l.map .k) r = some fs) : (∀ x v, .l x v ∈ fs → .row x v ∈ fs) ∧
    ∀ f ∈ l, (∃ x v, f = .s x ∧ .l x v ∈ fs) ∨ (∀ x, f ≠ .s x) ∧ .k f ∈ fs := by
  induction l generalizing r fs with
  | nil => simp only [map_nil, keyed, Option.ite_none_right_eq_some, Option.some.injEq] at h; simp [← h.2]
  | cons f l ih =>
    cases f <;> cases r <;> simp only [map_cons, keyed, Option.map_eq_some_iff, reduceCtorEq] at h
    all_goals obtain ⟨g, h, rfl⟩ := h; have := ih h; grind
variable {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
theorem applyK {s b r} (h : (coreAt o P Hs low ar).apply s b = some r) : ChainCircuits.apply o P Hs s b = .ok r.1 ∧ r.2.1 = List.flatMap (Pack.facts o P) b := by
  obtain ⟨s, a, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨toOption_ok a, rfl⟩
theorem applyV {em s b r} (h : (coreV o P em Hs low ar).apply s b = some r) : (coreAt o P Hs low ar).apply s b = some r :=
  (Option.ite_none_right_eq_some.1 h).2
theorem mem_blk {b : Blk W} {y f} (my : y ∈ b.flatten) (mf : f ∈ y.1.facts o P y.2.2) : f ∈ b.flatMap (Pack.facts o P) :=
  let ⟨p, mp, my⟩ := mem_flatten.1 my; mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨y, my, mf⟩⟩
variable (a : Faithful o P Hs ar)
include a
theorem likeK : Like (extK o P Hs low ar) where
  ar := a
  chs _ := (map_id _).symm
  apply h := (applyK (low := low) (ar := ar) h).1
  moves _ _ _ := rfl
  sign h := ⟨_, _, h, fun y m => ⟨y, m, rfl, id⟩⟩
  wd c _ h t _ y my f mf := by
    obtain ⟨w, e, sg, r, ok, cs⟩ := t f ((applyK (low := low) (ar := ar) h).2 ▸ mem_blk my mf)
    refine ⟨w, e, Option.isSome_iff_exists.2 ⟨sg, r⟩, cs, fun a b e1 e2 => ok _ ?_⟩
    change R o P Hs box f w = _ at r
    rw [e1, e2] at r
    simp only [R, c.ok.on, Option.ite_none_right_eq_some, Option.some.injEq] at r
    rw [← r.2]; exact .head _
theorem likeS : Like (extS o P Hs low ar) := have l := likeK (low := low) a; ⟨l.ar, l.chs, l.apply, l.moves, l.sign, l.wd⟩
theorem likeW (full ride) : Like (extW o P Hs low ar full ride) where
  ar := a
  chs _ := (map_id _).symm
  apply h := by obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 h; exact (applyK (low := low) (ar := ar) (applyV a)).1
  moves _ _ _ := rfl
  sign h := by
    obtain ⟨⟨_, ss⟩, a, e⟩ := Option.map_eq_some_iff.1 h; cases e
    exact ⟨_, ss, a, fun y m => let ⟨z, m, e⟩ := mem_map.1 m; ⟨z, m, e ▸ rfl, fun _ => e ▸ rfl⟩⟩
  wd c L h t _ y my f mf := by
    obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (refine_W c (fun f mf => t _ (mem_map_of_mem ((applyK (low := low) (ar := ar) (applyV a)).2 ▸ mem_blk my mf))) f mf).weak fun _ => Via.box L
theorem likeKw (full) : Like (extKw o P Hs low ar full) where
  ar := a
  chs _ := rfl
  apply h := by
    obtain ⟨_, b, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ((likeW (low := low) a full true).apply b :)
  moves _ _ _ := rfl
  sign := (likeW (low := low) a full true).sign
  wd c L h t _ y my f mf := by
    obtain ⟨_, b, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨fs, k, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨_, b0, rfl⟩ := Option.map_eq_some_iff.1 b
    rw [(applyK (low := low) (ar := ar) (applyV b0)).2] at k
    refine (refine_W c (fun f mf => ?_) f mf).weak fun _ => Via.box L
    erw [k]
    obtain ⟨x, v, rfl, m⟩ | ⟨n, m⟩ := (keyed_ok k).2 f (mem_blk my mf)
    · obtain ⟨g, e⟩ := Option.isSome_iff_exists.1 (find?_isSome (p := fun | .l y _ => y == x | _ => false).2 ⟨_, m, by simp⟩)
      have q := find?_some e; have m := mem_of_find?_eq_some e
      split at q; rotate_left; · cases q
      cases beq_iff_eq.1 q
      obtain ⟨w, e1, p⟩ := t _ m; obtain ⟨_, _, q⟩ := t _ ((keyed_ok k).1 _ _ m)
      exact ⟨w, by simp only [unkey]; erw [e]; exact e1, TW.strip c.nc p q⟩
    · cases f with
      | s => exact (n _ rfl).elim
      | _ => exact t _ m
omit a

variable (P) (two : Bool) (K : Nat)
def kindK : Kind P (hGap P two K) := fun _ _ o => extK o P _ (fun _ => 0) (arch o P _)
def kindS : Kind P (hGap P two K) := fun _ _ o => extS o P _ (fun _ => 0) (arch o P _)
def kindW (full : Bool) (ride := false) : Kind P (hGap P two K) := fun _ _ o => extW o P _ (fun _ => 0) (arch o P _) full ride
def kindKw (full : Bool) : Kind P (hGap P two K) := fun _ _ o => extKw o P _ (fun _ => 0) (arch o P _) full
variable {P two}
def Kind.prof (Y : Kind P Hs) (cap : Option Nat) : Kind P Hs := fun W _ o => (Y W o).prof cap
variable (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) (K : Nat)
include hP hv hl
theorem meets_KGraft (mde) : ∀ g ∈ .graft :: integrity, MeetsNC (design P two K) mde g (kindK P two K).calls :=
  meets_X hP hv hl (kindK P two K) (fun _ _ o => likeK (arch_faithful o P _)) mde
theorem meets_S (mde) : ∀ g ∈ .graft :: integrity, MeetsNC (designS P two K) mde g (kindS P two K).calls :=
  meets_X hP hv hl (kindS P two K) (fun _ _ o => likeS (arch_faithful o P _)) mde
theorem meets_W (full mde) : ∀ g ∈ .graft :: integrity, MeetsNC (designW P two K full) mde g (kindW P two K full).calls :=
  meets_X hP hv hl (kindW P two K full) (fun _ _ o => likeW (arch_faithful o P _) full _) mde
/-- the three forms of W -/
theorem meets_Wf (full mde) : ∀ g ∈ .graft :: integrity, MeetsNC (designWf P two K full 0) mde g (kindW P two K full).calls ∧
    MeetsNC (designWf P two K full 1) mde g (kindW P two K full true).calls ∧ MeetsNC (designWf P two K full 2) mde g (kindKw P two K full).calls :=
  fun g m => ⟨meets_W hP hv hl K full mde g m, meets_X hP hv hl (kindW P two K full true) (fun _ _ o => likeW (arch_faithful o P _) full _) mde g m,
    meets_X hP hv hl (kindKw P two K full) (fun _ _ o => likeKw (arch_faithful o P _) full) mde g m⟩
theorem meets_P (cap mde) : ∀ g ∈ .graft :: integrity, MeetsNC (designP P two K cap) mde g ((kindK P two K).prof cap).calls :=
  meets_X hP hv hl ((kindK P two K).prof cap) (fun _ _ o => (likeK (arch_faithful o P _)).prof cap) mde
theorem meets_WP (full cap mde) : ∀ g ∈ .graft :: integrity,
    MeetsNC (fun W _ o => ChainCircuits.prof o (designW P two K full W o) cap) mde g ((kindW P two K full).prof cap).calls :=
  meets_X hP hv hl ((kindW P two K full).prof cap) (fun _ _ o => (likeW (arch_faithful o P _) full _).prof cap) mde
end LedgerRules.Safe.X
#print axioms LedgerRules.Safe.X.integrity_X
#print axioms LedgerRules.Safe.X.meets_KGraft
#print axioms LedgerRules.Safe.X.meets_Wf
#print axioms LedgerRules.Safe.X.meets_S
#print axioms LedgerRules.Safe.X.meets_P
#print axioms LedgerRules.Safe.X.meets_WP
