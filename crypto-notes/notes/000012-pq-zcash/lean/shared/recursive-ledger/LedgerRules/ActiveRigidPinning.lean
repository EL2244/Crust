import LedgerRules.RecursiveGames
import LedgerRules.HonestPackSources
import LedgerRules.ActiveSlotNames
import LedgerRules.ActiveWorldTransfer
import LedgerRules.ActiveAdmissibility
import LedgerRules.ActivePublicWorld
import LedgerRules.ActiveRunsInStep
import LedgerRules.ActivePublicCorrespond
import LedgerRules.ActiveWordMaps
/-! One world on the quad history slot (BuiltQuadSlot): on rigid runs every entry of the view is pinned. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.ActiveSlot
open LedgerRules.BuiltQuadSlot _root_.QuadSlotNames _root_.QuadSlotNames.LedgerRules.Criterion
variable [Dm]
open LedgerRules.ChainCircuits
/-- honest code neither sends nor aggregates an offer (newest event first) -/
def clean : List Ev → Bool
  | [] => true | e :: r => (match e with | .send u _ => [u] | .agg _ _ _ _ a _ => a | _ => []).all (fun u => !r.any (offE u)) && clean r
theorem run_back {W} [DecidableEq W] {c : Core W} {E : Env W} {I : World c → Prop} (z : I (World.start c))
    (s : ∀ ms w m v, run E (World.start c) ms = some w → run E (World.start c) (ms ++ [m]) = some v → step E w m = some v → I w → I v) :
    ∀ n {ms w}, ms.length = n → run E (World.start c) ms = some w → I w := by
  intro n; induction n <;> intro ms w l r <;> rcases ms.eq_nil_or_concat with rfl | ⟨a, m, rfl⟩
  · cases r; exact z
  · simp at l
  · cases l
  · next ih =>
    rw [List.concat_eq_append] at r; obtain ⟨x, r0, t⟩ := run_split r; obtain ⟨_, t, e⟩ := run_cons t; cases e
    exact s a x m _ r0 r t (ih (by simpa using l) r0)
theorem nd_sub {a b : List Ev} (q : a <:+ b) (k : noDisk b.reverse = true) : noDisk a.reverse = true :=
  List.all_eq_true.2 fun y m => List.all_eq_true.1 k y (List.mem_reverse.2 (q.subset (List.mem_reverse.1 m)))
theorem words_dl {α γ} {f : γ → Doc α} {l x} : x ∈ (dl f l).words ↔ ∃ a ∈ l, x ∈ (f a).words := by
  rw [dl, Doc.list_words, List.flatMap_map, List.mem_flatMap]
theorem words_pack {α} {k : Pack α} {x} : x ∈ (dPack k).words ↔ ∃ y ∈ k, x ∈ (dBody y.1).words ∨ x = y.2.2 :=
  (words_dl (f := dEnt)).trans (by simp [dEnt, Doc.list, Doc.words])
theorem words_blk {α} {b : Blk α} {x} : x ∈ (dl dPack b).words ↔ x ∈ (dPack b.flatten).words := by
  simp only [words_dl, words_pack, List.mem_flatten]
  exact ⟨fun ⟨k, a, y, b, c⟩ => ⟨y, ⟨k, a, b⟩, c⟩, fun ⟨y, ⟨k, a, b⟩, c⟩ => ⟨k, a, y, b, c⟩⟩
theorem body_has {α} [DecidableEq α] {b : Body α} : b.cmF ∈ (dBody b).words ∧ ∀ g ∈ b.pairs, g.1 ∈ (dBody b).words :=
  (AccountWord.cl_body.1 (show (dBody b).Cl (· ∈ (dBody b).words) from fun _ => id)).2.imp_right fun k g m => (k g m).1
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low ar} {E : Env W} {w v : World (coreAt o P Hs low ar)} {m e d}
theorem moves_words {b look} {t : Body W} : ∀ s ∈ (moves o P b look t).outs ++ (moves o P b look t).chg, s.1 ∈ (dBody t).words ∨ s.1 = zero o := by
  have vp : ∀ {a y}, y ∈ ((List.range t.As.length).filterMap fun k => match look (Fact.v (t.vpub o P a k)) with
      | some (Wit.v _ w) => some (t.vpub o P a k, w) | _ => none) → ∃ k, y.1 = t.vpub o P a k := fun q => by
    obtain ⟨k, _, q⟩ := List.mem_filterMap.1 q; split at q <;> cases q; exact ⟨k, rfl⟩
  refine all_app (fun s q => ?_) fun s q => ?_
  · obtain ⟨⟨g, _, p⟩, q1, e⟩ := List.mem_filterMap.1 q
    cases (ite_none e).2
    obtain ⟨⟨x, y⟩, a, q2⟩ := List.mem_flatMap.1 q1; obtain ⟨z, q3, e⟩ := List.mem_filterMap.1 q2
    cases (ite_some e).2; obtain ⟨k, rfl⟩ : ∃ k, x = _ := vp a
    obtain ⟨i, _, e⟩ := List.mem_map.1 (List.of_mem_zip q3).1
    rw [← e]; split
    · exact .inl (body_has.2 _ (List.mem_of_getElem? ‹_›))
    · exact .inr rfl
  · obtain ⟨⟨x, y⟩, a, e⟩ := List.mem_filterMap.1 q
    cases (ite_some e).2; obtain ⟨k, rfl⟩ : ∃ k, x = _ := vp a
    exact AccountWord.q_ite (Q := fun x => x ∈ _ ∨ x = _) (.inl body_has.1) (.inr rfl)
variable (h : Cs E w v m e d)
include h
theorem _root_.QuadSlotNames.LedgerRules.Criterion.Cs.idx {i k} (a : v.pack? i = some k) : w.pack? i = some k ∨ Fresh w e k ∨ offE i e = true := by
  have more : ∀ {x}, v.packs = w.packs ++ [x] → w.pack? i = some k ∨ i = w.packs.length ∧ x = some k := fun p => by
    have a := p ▸ pack?_iff.1 a
    by_cases l : i < w.packs.length
    · exact .inl (pack?_iff.2 (List.getElem?_append_left l ▸ a))
    · have := (List.getElem?_eq_some_iff.1 a).1
      obtain rfl : i = w.packs.length := by simp at this; omega
      exact .inr ⟨rfl, Option.some.inj (List.getElem?_concat_length.symm.trans a)⟩
  have same : v.packs = w.packs → w.pack? i = some k := fun p => pack?_iff.2 (p ▸ pack?_iff.1 a)
  cases h with
  | other _ _ _ p f => exact p.elim (.inl <| same ·) fun p => (more p).imp_right fun q => .inl (f k q.2)
  | send _ _ p | fail _ _ _ _ p => exact .inl (same p)
  | mine _ _ g | forge _ _ g => exact .inl (same g.2.2)
  | offer _ _ p => exact (more p).imp_right fun q => .inr (beq_iff_eq.2 q.1.symm)
theorem _root_.QuadSlotNames.LedgerRules.Criterion.Cs.showsQuad {i k} (q : pubE E.roles i e = true) (a : v.pack? i = some k) : (dPack k.pack).words ⊆ d.words ∨ Fresh w e k := by
  have a := pack?_iff.1 a
  cases h with
  | other _ _ _ _ f _ _ _ _ u => exact .inr (f k (Option.some.inj ((u i q).symm.trans a)))
  | send b _ p =>
    cases beq_iff_eq.1 (Bool.and_eq_true_iff.1 q).1; cases (p ▸ a).symm.trans (pack?_iff.1 b)
    exact .inl fun _ z => by simp [Doc.list, Doc.words, z]
  | mine b _ g =>
    have mk := fm_mapM PackRec.pack b ▸ List.mem_filterMap.2 ⟨i, List.contains_iff_mem.1 q, congrArg (Option.map _) (pack?_iff.2 (g.2.2 ▸ a))⟩
    exact .inl fun _ z => by simp only [Doc.list, Doc.words, List.mem_append]; exact .inr (.inr (.inl (words_dl.2 ⟨_, List.mem_mergeSort.2 mk, z⟩)))
  | offer _ _ p => cases beq_iff_eq.1 q; cases (p ▸ a).symm.trans List.getElem?_concat_length; exact .inl (List.subset_append_right ..)
  | _ => cases q
end
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt : Term → Term → Bool} {w v : World (KC P two R lt)}
structure Dl (P : Par) (two : Bool) : Prop where
  ok : P.Ok
  vt : P.vt = .empty
  lag : two = true → P.lag = 0
abbrev cmT (n : Note Term) : Term := n.cm (symOps Term.lt)
/-- ids name closed plans -/
def UqId (w : World (KC P two R lt)) : Prop := ∀ r x r' x', w.plan? r = some x → w.plan? r' = some x' → x.closed = true → x'.closed = true → x.id = x'.id → r = r'
theorem UqId.le (u : UqId v) (le : Le w v) : UqId w := fun r x r' x' a b c d e =>
  let ⟨_, _, a⟩ := le.closed r x a c; let ⟨_, _, b⟩ := le.closed r' x' b d; u r _ r' _ a b c d e
variable (D : Dl P two) (t : StrictTotal lt) {G} (i : Inv (symEnv accts roles lt) w G)
include D i
theorem hon_seal (u : UqId w) {k} (h : Hon (symEnv accts roles lt) w k) : some k ∈ w.packs →
    ∀ y ∈ ents k, ∀ m ∈ madeBy w ((KC P two R lt).head y.1), cmT m ∈ (dBody y.1).words := by
  induction h with
  | plan e =>
    intro mk y my m q
    obtain ⟨x, _, _, fee, _, _, _, _, _, hx, tx, -, -, -, pv, -⟩ := (i.pack _ mk).made _ e
    obtain ⟨⟨k', _⟩, pv, e⟩ := Option.map_eq_some_iff.1 pv
    have fe : fee < UInt64.size := by
      obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 pv
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      obtain ⟨_, g, -⟩ := bind_some e
      exact of_decide_eq_true (Bool.and_eq_true_iff.1 (guard_some.1 g)).1
    obtain ⟨an, ws, -, hw, -, e1, -⟩ := prove_inv _ P _ pv
    cases List.mem_singleton.1 (show y ∈ [_] from e1 ▸ (show k' = ents _ from congrArg Prod.fst e) ▸ my)
    obtain ⟨_, x', hx', id, q⟩ := mem_madeBy.1 q
    have id0 := i.id_of hx (plan_txid i hx tx)
    cases u _ _ _ _ hx hx' (i.closed hx id0) (i.closed hx' id) (id0.trans id.symm); cases hx.symm.trans hx'
    obtain ⟨_, _, _, _, _, _, all, f, B⟩ := plan_built D.ok i hx
    rcases List.mem_append.1 q with q | q
    · obtain ⟨a, q1, rfl⟩ := List.mem_map.1 ((B.ok.outs D.ok).mem_iff.1 q)
      have := body_has.2 _ (B.ok.pairs (Hs := LedgerRules.BuiltQuadSlot.hx P two R) D.ok hw (P.x an.n) fee ▸ List.mem_map_of_mem (List.mem_filter.1 q1).1)
      rwa [Item.pair, ite_eq_right (by simpa using (List.mem_filter.1 q1).2)] at this
    · obtain ⟨n, q1, rfl⟩ := List.mem_map.1 q
      have := body_has (b := x.plan.body (symOps lt) P (LedgerRules.BuiltQuadSlot.hx P two R) (P.x an.n) fee ws) |>.1
      erw [show (x.plan.body (symOps lt) P (LedgerRules.BuiltQuadSlot.hx P two R) (P.x an.n) fee ws).cmF = cmT (atFee n fee) from
        congrArg (fun z => (Option.map _ z).getD _) (Option.mem_toList.1 q1)] at this
      show cmT (atFee n (UInt64.ofNat fee).toNat) ∈ _
      rw [UInt64.toNat_ofNat_of_lt' fe]; exact this
  | @agg k _ _ _ _ ks mk _ _ ag _ _ ih =>
    intro _ y my
    obtain ⟨⟨k', _⟩, ag, e⟩ := Option.map_eq_some_iff.1 ag
    obtain ⟨y', m', e1, -⟩ := agg_inv ag y (List.mem_mergeSort.1 ((show Doc.sortOn lt (kS (symOps lt) P) k' = ents k from congrArg Prod.fst e) ▸ my :))
    obtain ⟨_, mp, m'⟩ := List.mem_flatten.1 m'; obtain ⟨h, mh, rfl⟩ := List.mem_map.1 mp
    exact e1 ▸ ih h mh (mk h mh) y' m'
include t
theorem mined_seal {n x m} (a : n ∈ w.nodes) (b : x ∈ n.exec) (q : m ∈ madeBy w x.head) : Der (· ∈ (dl (dl dPack) n.chain).words) (cmT m) := by
  have ev := envOk_sym (accts := accts) (roles := roles) t
  obtain ⟨_, y, hy, id, q⟩ := mem_madeBy.1 q
  obtain ⟨_, p1, p2⟩ := (Safe.sound (N := .plain (hGap_sound _ two D.ok R (Safe.ord_of t) ev.num D.lag) (D.vt ▸ rfl)) ⟨nc_sym lt _, ev.num, D.ok⟩
    (List.Subset.refl _) i ev).plan n a x b _ y hy id
  have : sv m ∈ x.mv.outs ++ x.mv.chg := (p1.append p2).mem_iff.2 (List.map_append ▸ List.mem_map_of_mem q)
  obtain ⟨_, ls, wc⟩ := i.wch a
  obtain ⟨l, ml, b1⟩ := wc.mem_exec.1 b; obtain ⟨_, b2, rfl⟩ := List.mem_map.1 b1; obtain ⟨z, b3, rfl⟩ := List.mem_map.1 b2
  refine (moves_words _ this).elim (fun k => .base ?_) fun (k : cmT m = _) => k ▸ .num _
  exact words_dl.2 ⟨l.blk, wc.chain_eq ▸ List.mem_map_of_mem ml, words_blk.2 (words_pack.2 ⟨z, b3, .inl k⟩)⟩
omit D t i
variable (roles w) in
structure Sn : Prop where
  chain : ∀ n ∈ w.nodes, (dl (dl dPack) n.chain).words ⊆ w.K
  hon : clean w.ev = true → ∀ i k, w.pack? i = some k → k.hon = true ∨ w.ev.any (offE i) = true
  old : rigid roles w.ev = true → ∀ i k, w.pack? i = some k → (∃ y : Body Term × Nat × Term, k.pack = [y]) ∧ w.ev.any (pubE roles i) = false ∨
    ∀ x ∈ (dPack k.pack).words, Der (· ∈ w.K) x
  inbox : ∀ y ∈ w.inbox, Der (· ∈ w.K) (cmT y.2.1)
theorem der_cm {O : Term → Prop} {n : Note Term} (h : ∀ x ∈ (dNote n).words, Der O x) : Der O (cmT n) := by
  obtain ⟨m, e, k⟩ := note_pr (lt := Term.lt) (pr_refl h); cases (Laws.note _ _).1 e; exact k
include D t
theorem run_sn {ms} (r : run (symEnv accts roles lt) (World.start _) ms = some w) : noDisk w.ev.reverse = true → Sn roles w := by
  refine run_back (I := fun w => noDisk w.ev.reverse = true → Sn roles w) (fun _ => ⟨all_one nofun, fun _ _ _ e => (nomatch pack?_mem e), fun _ _ _ e => (nomatch pack?_mem e), nofun⟩) ?_ _ rfl r
  intro ms w m v r r' s h nd
  have le := (step_ok (run_inv r) s).le; replace h := h (nd_sub le.ev nd)
  obtain ⟨⟨e, d, e1, e2, cs⟩, -, -, -, ib⟩ := step_nx (run_inv r) s
  have dk : d.words ⊆ v.K := fun x q => ((run_read (D.vt ▸ rfl) r' nd).K x).2 ⟨d, e2 ▸ .head _, q⟩
  have up : ∀ {x}, Der (· ∈ w.K) x → Der (· ∈ v.K) x := Der.mono fun _ q => .base (le.K.subset q)
  have ch : ∀ n ∈ v.nodes, (dl (dl dPack) n.chain).words ⊆ v.K := fun n q => by
    by_cases b : Big .blk d
    · obtain ⟨_, _, _, _, _, _, _, _, a, ⟨⟨x, g, g2, -⟩, -⟩, rfl, -⟩ := cs.blk b
      refine (List.mem_append.1 (g ▸ q)).elim (fun q => (h.chain n q).trans le.K.subset) fun q => ?_
      rw [List.mem_singleton.1 q]; erw [g2.1]
      exact List.append_subset.2 ⟨fun _ z => dk (by simp only [Doc.list, Doc.words, List.mem_append]; exact .inr (.inr (.inl z))),
        (h.chain _ (List.mem_of_getElem? a.1)).trans le.K.subset⟩
    · exact (h.chain n ((cs.small b).1 ▸ q)).trans le.K.subset
  refine ⟨ch, fun c j k a => ?_, fun c j k a => ?_, fun y q => ?_⟩ <;> try (erw [e1] at c ⊢; rw [List.any_cons]; replace c := Bool.and_eq_true_iff.1 c)
  · rw [Bool.or_eq_true]
    rcases cs.idx a with a | f | f
    · exact (h.hon c.2 j k a).imp_right .inr
    · refine .inl (f.src.elim (fun ⟨_, q⟩ => q.2.1) fun ⟨_, _, _, _, _, hs, a, _, _, q, z⟩ => q.trans (List.all_eq_true.2 fun y p => ?_))
      obtain ⟨_, _, _, _, _, _, rfl⟩ := z
      obtain ⟨u, p, a⟩ := mapM_mem a y p
      exact (h.hon c.2 u y a).resolve_right (by simpa using List.all_eq_true.1 c.1 u p)
    · exact .inr (.inl f)
  · have fr : Fresh w e k → (∃ y : Body Term × Nat × Term, k.pack = [y]) ∧ pubE roles j e = false ∨ ∀ x ∈ (dPack k.pack).words, Der (· ∈ v.K) x := fun f =>
      f.src.imp (fun ⟨y, q⟩ => ⟨⟨y, q.1⟩, q.2.2 ..⟩) fun ⟨n, mn, _, _, _, hs, a, ag, q, _⟩ x z => up <| by
        obtain ⟨y, my, z⟩ := words_pack.1 z
        obtain ⟨y', m', e1, e2⟩ := agg_inv ag y (List.mem_mergeSort.1 (q ▸ my :))
        obtain ⟨_, mp, m'⟩ := List.mem_flatten.1 m'; obtain ⟨k0, p, rfl⟩ := List.mem_map.1 mp
        obtain ⟨u, p, a⟩ := mapM_mem a k0 p
        have := (h.old c.2 u k0 a).resolve_left fun n => nomatch n.2.symm.trans (List.all_eq_true.1 c.1 u p)
        rcases z with z | rfl
        · exact this x (words_pack.2 ⟨y', m', .inl (e1 ▸ z)⟩)
        · rcases e2 with rfl | ⟨_, _, _, a, e2⟩
          · exact this _ (words_pack.2 ⟨_, m', .inr rfl⟩)
          · exact e2 ▸ arch_der (fun x q => .base (h.chain n mn q)) a
    cases q : pubE roles j e
    · by_cases l : j < w.packs.length
      · have b := List.getElem?_eq_getElem l
        exact (h.old c.2 j k (pack?_iff.2 (b.trans ((pre_get le.packs b).symm.trans (pack?_iff.1 a))))).imp_right fun f x z => up (f x z)
      · rcases cs.idx a with a | f | f
        · exact absurd (List.getElem?_eq_some_iff.1 (pack?_iff.1 a)).1 l
        · exact (fr f).imp_left fun z => ⟨z.1, Bool.eq_false_iff.2 fun z => l ((one r).pub j z).1⟩
        · cases e <;> first | cases f | cases q.symm.trans f
    · exact .inr ((cs.showsQuad q a).elim (fun f x z => .base (dk (f z))) fun f => (fr f).resolve_left fun n => nomatch n.2.symm.trans q)
  · rcases ib y q with q | q | ⟨n, a, x, b, q⟩
    · exact up (h.inbox y q)
    · exact up (der_cm fun x z => der_of_known (can_iff.1 q x z))
    · exact (mined_seal D t (run_inv r') a b q).mono fun _ z => .base (ch n a z)
omit D t in
theorem pin_sigs {O p s y ss} (e : device (KC P two R lt) (symEnv accts roles lt) p s = some (y, ss)) : Pin O (docSigs ss) := by
  obtain ⟨_, a, b⟩ := Option.map_eq_some_iff.1 ((device_eq p s).symm.trans (congrArg (Option.map (·.2)) e))
  cases (ite_some a).2; cases b; cases s.tau
  · exact .one (.flat ⟨trivial, trivial, trivial⟩)
  · exact .old nofun
omit D t in
theorem pin_packs : ∀ {b : Blk Term} {O}, (∀ k ∈ b, Pin O (dPack k)) → Pin O (dl dPack b)
  | [], _, _ => .flat trivial | _ :: _, _, h => .cons (h _ (.head _)) (pin_packs fun k m => (h k (.tail _ m)).mono fun _ => .inl)
/-- PIN. The newest entry is pinned by what the coalition held before. -/
theorem pin_step {ms m d} (r : run (symEnv accts roles lt) (World.start _) ms = some w) (s : step (symEnv accts roles lt) w m = some v)
    (nd : noDisk v.ev.reverse = true) (rg : rigid roles v.ev = true) (cl : clean v.ev = true) (u : UqId w) (vw : v.view = d :: w.view) :
    Pin (· ∈ w.K) d := by
  have i := run_inv r; have ok := step_ok i s; have h := run_sn D t r (nd_sub ok.le.ev nd)
  obtain ⟨⟨e, _, e1, e2, cs⟩, -⟩ := step_nx i s
  cases vw.symm.trans e2
  erw [e1] at rg cl; have rg1 := (Bool.and_eq_true_iff.1 rg).1; replace rg := (Bool.and_eq_true_iff.1 rg).2; replace cl := Bool.and_eq_true_iff.1 cl
  have kn : ∀ {d O}, can (symEnv accts roles lt) w.K d = true → (∀ x ∈ w.K, O x) → Pin O d := fun q m => (Pin.old fun x z => der_of_known (can_iff.1 q x z)).mono m
  have pk : ∀ {j k}, w.pack? j = some k → Pin (· ∈ w.K) (dPack k.pack) := fun a => (h.old rg _ _ a).elim (fun ⟨⟨y, e⟩, _⟩ => e ▸ .one (.flat (flat_ent y))) .old
  have fr : ∀ l, flat (rl l : Doc Term) := fun l => flat_list.2 (List.forall_mem_map.2 fun r _ => by cases r <;> flat_simpQ [Role.doc])
  have bl : ∀ {b n s z} {tip : Nat} {rs}, w.nodes[tip]? = some n → Grown w v b n s → Owes v b.flatten z → flat rs → Pin (· ∈ w.K) (dBlk b) →
      Pin (· ∈ w.K) (.list [.n tip, rs, dBlk b, .set z]) := fun a ⟨⟨x, g, g2, _, g3⟩, _⟩ ⟨ns, e, o⟩ f p => by
    refine e ▸ .cons (.flat trivial) (.cons (.flat f) (.cons (p.mono fun _ z => .inl (.inl z)) (.cons (.notes fun n q => ?_) (.flat trivial))))
    obtain ⟨y, my, q⟩ := o n q
    obtain ⟨z, mz, e⟩ := List.mem_map.1 (g3 ▸ List.mem_append_right _ (List.mem_map_of_mem my) :)
    refine (mined_seal D t ok.inv (g ▸ List.mem_append_right _ (.head _)) mz (e ▸ q)).mono fun _ k => .base ?_
    erw [g2.1] at k
    exact (List.mem_append.1 k).elim .inr fun k => .inl (.inl (.inl (h.chain _ (List.mem_of_getElem? a) k)))
  have ic := can_cl.1 (input_can s)
  cases cs with
  | send a _ _ _ o =>
    obtain ⟨ns, rfl, o⟩ := o
    refine .cons (.flat (fr _)) (.cons (.flat trivial) (.cons (.flat trivial) (.cons ((pk a).mono fun _ z => .inl (.inl (.inl z)))
      (.cons (.notes fun n q => .base (.inr ?_)) (.flat trivial)))))
    obtain ⟨y, my, q⟩ := o n q
    exact words_pack.2 ⟨y, my, .inl (hon_seal D i u ((i.pack _ (pack?_mem a)).hon ((h.hon cl.2 _ _ a).resolve_right (by simpa using cl.1))) (pack?_mem a) y my n q)⟩
  | @mine _ vs _ _ _ _ _ _ _ ks a b g o =>
    refine bl b.1 g o (by exact flat_list.2 (List.forall_mem_map.2 fun _ _ => trivial)) ?_
    by_cases l : vs.length ≤ 1
    · rw [← mapM_length a] at l
      rcases ks with _ | ⟨k, _ | _⟩
      · erw [Doc.sortOn, List.mergeSort_nil]; exact .old nofun
      · erw [Doc.sortOn, List.mergeSort_singleton]; exact let ⟨_, _, a⟩ := mapM_mem a k (.head _); .one (pk a)
      · cases Nat.le_of_succ_le_succ l
    · refine .old fun x z => ?_
      obtain ⟨_, m, z⟩ := words_dl.1 z; obtain ⟨k, q, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 m); obtain ⟨j, p, a⟩ := mapM_mem a k q
      exact (h.old rg j k a).resolve_left (fun n => nomatch n.2.symm.trans (List.all_eq_true.1 rg1 j (by simp only [argsE, l, ite_false]; exact p))) x z
  | forge _ b g o => exact bl b.1 g o trivial (kn (can_cl.2 (cl_tup.1 ic _ (.tail _ (.head _)))) fun _ => id)
  | fail => exact .cons (.flat trivial) (.cons (kn (can_cl.2 (cl_tup.1 ic _ (.tail _ (.head _)))) fun _ => .inl) (.flat trivial))
  | offer => exact .cons (.flat trivial) (kn (can_cl.2 (cl_tup.1 ic _ (.head _))) fun _ => .inl)
  | other _ _ _ _ _ nb =>
    obtain ⟨_, _, _, _, _, _, rfl, p, em⟩ := step_tr rfl (fun _ _ q => by
      subst q; cases (ite_none s).2; exact nomatch List.all_eq_true.1 nd _ (List.mem_reverse.2 (.head _))) s
    cases (List.cons.inj vw).1
    cases em with
    | send => exact absurd .snd nb.2
    | block => exact absurd .blk nb.1
    | nil | num | pk | nseed => exact .flat trivial
    | no => exact .flat ⟨fr _, trivial⟩
    | press => exact .flat ⟨fr _, flat_sreq _⟩
    | pressN => exact .flat ⟨flat_sreq _, trivial⟩
    | pressX _ _ a => exact .cons (.flat (flat_sreq _)) (pin_sigs a)
    | job0 => exact .cons (.flat (fr _)) (.old nofun)
    | job =>
      refine .cons (.flat (fr _)) (.cons (.flat (flat_list.2 (List.forall_mem_map.2 fun _ _ => ?_))) (.old nofun))
      split
      · flat_simpQ [dJob, dFact, dVW, dPos]
      · trivial
    | ask => exact .flat ⟨fr _, flat_list.2 (List.forall_mem_map.2 fun _ _ => trivial)⟩
    | answer => exact .flat (flat_facts _)
    | refused _ a => exact .cons (.flat trivial) (.cons (kn a fun _ => .inl) (.flat trivial))
    | offer _ a => exact .cons (.flat trivial) (kn a fun _ => .inl)
    | note | host => exact .flat ⟨trivial, trivial, trivial, trivial, trivial⟩
    | pak => exact .flat ⟨trivial, trivial, trivial⟩
    | seed _ a => exact .cons (.flat trivial) (.notes fun n q => let ⟨y, a, e⟩ := a n q; e ▸ (h.inbox y a).mono fun _ z => .base (Or.inl z))
    | @plan _ x a =>
      refine .cons (.flat trivial) (.cons (.flat (flat_plan _)) (.cons ?_ (.flat trivial)))
      obtain ⟨j, a⟩ := mem_plans.1 a; obtain ⟨_, _, _, po⟩ := i.plan j x a
      cases q : x.txid with
      | none => exact po.idle q ▸ .old nofun
      | some id => exact let ⟨_, _, z, _⟩ := po.press id q; pin_sigs z.sign
end LedgerRules.Criterion.ActiveSlot
