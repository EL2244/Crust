import DevicePrivacy.LedgerRules.SortTxidBlocks
import DevicePrivacy.LedgerRules.ReleaseApprovals
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Two runs in step: chains, states, offered packs and approvals correspond while inputs and entries do. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt lt' : Term → Term → Bool} {S : Term → Term → Prop}
  {w v : World (KC P two R lt)} {w' v' : World (KC P two R lt')}
abbrev dS (P : Par) (two : Bool) (R : Nat) {A : Type} (s : St A (Win A)) : Doc A := dSt (hGap P two R).doc s
theorem n_fr {A B} (f : A → B) (x : ChainCircuits.Fr A) : (mapFr f x).doc = dmap f x.doc := by
  simp only [Fr.doc, mapFr, dmap_list, List.map_map]; congr 2; funext y; cases y <;> rfl
theorem n_st {A B} (f : A → B) (s) : dS P two R (mapSt f (mapWin f) s) = dmap f (dS P two R s) := by
  simp only [dS, dSt, hGap, mapSt, mapWin, n_fr, dmap_list, dmap_ws, dmap_dl, dl_map, dmap, List.map_cons, List.map_nil, Prod.map_fst, Prod.map_snd, id]
theorem lift_st (u : BiU S) {s s'} (h : PR (C2 S) (dS P two R s) (dS P two R s')) :
    ∃ y : St (W2 S) (Win (W2 S)), s = mapSt W2.l (mapWin W2.l) y ∧ s' = mapSt W2.r (mapWin W2.r) y :=
  lift2 u (F := fun A => St A (Win A)) (fun f => mapSt f (mapWin f)) (dS P two R) n_st (Laws.st (Laws.hGapdoc P two R)) h
theorem pr_st (y : St (W2 S) (Win (W2 S))) : PR (C2 S) (dS P two R (mapSt W2.l (mapWin W2.l) y)) (dS P two R (mapSt W2.r (mapWin W2.r) y)) := by
  rw [n_st, n_st]; exact pr_dmap _
theorem PR.c2flip {d d'} (h : PR (C2 S) d d') : PR (C2 (_root_.flip S)) d' d := h.flip.mono fun _ _ _ _ => Cl.flip
theorem wire_flat {α} {l : α → α → Bool} : ∀ {d : Doc α}, flat d → d.wire l = d
  | .cons .., h => by rw [Doc.wire, wire_flat h.1, wire_flat h.2] | .w _, _ | .n _, _ | .nil, _ => rfl
theorem ext_tw {c c' : Core Term} {w : World c} {w' : World c'} {n : Node c} {n' : Node c'} {ι} {l : List ι} {f g : ι → Head Term}
    (a : n.chain.length = n'.chain.length) (b : n.exec.map (·.head.ext.coin) = n'.exec.map (·.head.ext.coin))
    (s : ∀ y, (f y).ext = (g y).ext ∧ (f y).pub = (g y).pub ∧ (f y).fee = (g y).fee) (p : ∀ y ∈ l, (g y).ext.coin % 2 = 0 ∨
      ∃ x ∈ w'.presses, (x.1 = coinOwner (g y).ext.coin ∧ x.2.txid = (g y).txid) ∧ x.2.ext = (g y).ext)
    (h : extOk w n (l.map f) = true) : extOk w' n' (l.map g) = true := by
  simp only [extOk, List.all_map, List.all_eq_true, List.filter_map, List.length_map, a, b, Function.comp_def, s, Bool.and_eq_true] at h ⊢
  refine fun y m => ⟨(h y m).1, ?_⟩
  have z := (h y m).2
  split at z
  · next q => exact (ite_eq_left q).trans z
  next q =>
  refine (ite_eq_right q).trans (Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 z).1, ?_⟩)
  simpa only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] using p y m
theorem snoc2 {α β} {Q : α → β → Prop} {l m l' m' x y} (e : l' = l ++ [x]) (f : m' = m ++ [y]) (a : l.length = m.length)
    (b : ∀ (i : Nat) a b, l[i]? = some a → m[i]? = some b → Q a b) (q : Q x y) :
    l'.length = m'.length ∧ ∀ (i : Nat) a b, l'[i]? = some a → m'[i]? = some b → Q a b := by
  subst e f
  refine ⟨by simp [a], fun i n n' s s' => ?_⟩
  by_cases k : i < l.length
  · exact b i n n' (List.getElem?_append_left k ▸ s) (List.getElem?_append_left (a ▸ k) ▸ s')
  · rw [List.getElem?_append_right (by omega)] at s s'
    cases List.mem_singleton.1 (List.mem_of_getElem? s); cases List.mem_singleton.1 (List.mem_of_getElem? s'); exact q
abbrev rw_ (t : Nat) : Term := .coin (3 * (2 * t + 1) + 1) 0
def NdR (S : Term → Term → Prop) (n : Node (KC P two R lt)) (n' : Node (KC P two R lt')) : Prop := n.chain.length = n'.chain.length ∧
  n.exec.map (·.head.ext.coin) = n'.exec.map (·.head.ext.coin) ∧ PR (C2 S) (dS P two R n.st) (dS P two R n'.st) ∧
  PR (C2 S) (dl (dl dPack) n.chain) (dl (dl dPack) n'.chain) ∧ n.path = n'.path
variable (accts roles S w w') in
structure Half : Prop where
  ord : StrictTotal lt
  one : One accts roles w
  pk : ∀ k, some k ∈ w.packs → KSrt lt P k.pack.1 ∨ ∃ k', some k' ∈ w'.packs ∧ k'.rel = k.rel ∧
    PR (C2 S) (dPack k.pack.1) (dPack k'.pack.1) ∧ C2 S (rw_ k.rel) (rw_ k.rel)
  off : ∀ u k, w.ev.any (offE u) = true → w.pack? u = some k → ∃ k', some k' ∈ w'.packs ∧ k'.rel = k.rel ∧
    PR (C2 S) (dPack k.pack.1) (dPack k'.pack.1) ∧ C2 S (rw_ k.rel) (rw_ k.rel)
  kc : rigid roles w.ev = true → ∀ (h : Hd Term) y, h.coin % 2 ≠ 0 → h.m (symOps lt) P ∈ w.KC → C2 S (h.m (symOps lt) P) y → y ∈ w'.KC
variable (accts roles S w w') in
structure Strong : Prop where
  tw : Tw accts roles S w w'
  t : w.t = w'.t
  len : w.nodes.length = w'.nodes.length
  nodes : ∀ (i : Nat) n n', w.nodes[i]? = some n → w'.nodes[i]? = some n' → NdR S n n'
  a : Half accts roles S w w'
  b : Half accts roles (flip S) w' w
variable (h : Strong accts roles S w w')
include h
theorem Strong.symm : Strong accts roles (flip S) w' w :=
  ⟨h.tw.symm, h.t.symm, h.len.symm, fun i n n' a b => let ⟨x, y, z, k, l⟩ := h.nodes i n' n b a; ⟨x.symm, y.symm, z.c2flip, k.c2flip, l.symm⟩, h.b, h.a⟩
theorem Strong.pack1 {k k'} (b : some k' ∈ w'.packs) (r : C2 S (rw_ k.rel) (rw_ k'.rel)) (a : some k ∈ w.packs) :
    KSrt lt P k.pack.1 ∨ PR (C2 S) (dPack k.pack.1) (dPack k'.pack.1) := (h.a.pk k a).imp_right fun ⟨y, m, e, p, c⟩ => by
  have := (h.tw.u _ _ _ _ r c).1 rfl
  rw [← (h.b.one.rel k' b).2 y m (by injection this; omega)]; exact p
theorem Strong.pins : ∀ {ks : List (PackRec (KC P two R lt))} {ks' : List (PackRec (KC P two R lt'))}, (∀ k ∈ ks, some k ∈ w.packs) → (∀ k ∈ ks', some k ∈ w'.packs) →
    PR (C2 S) ((Doc.list (ks.map fun k => .w (rw_ k.rel))).wire lt) ((Doc.list (ks'.map fun k => .w (rw_ k.rel))).wire lt') →
    LR (fun a b : Pack Term => PR (C2 S) (dPack a) (dPack b) ∨ KSrt lt P a ∧ KSrt lt' P b) (ks.map (·.pack.1)) (ks'.map (·.pack.1))
  | [], [], _, _, _ => lr_nil
  | k :: _, k' :: _, a, b, .cons (.w r) x => by
    refine lr_cons.2 ⟨?_, Strong.pins (fun k m => a k (.tail _ m)) (fun k m => b k (.tail _ m)) x⟩
    rcases h.pack1 (b k' (.head _)) r (a k (.head _)) with e | e
    · exact (h.symm.pack1 (a k (.head _)) r.flip (b k' (.head _))).symm.imp (·.c2flip) (⟨e, ·⟩)
    · exact .inl e
theorem Strong.apply {tip : Nat} {n s} {b : Blk (W2 S)} (a : w.nodes[tip]? = some n) (e : apply (symOps lt) P (hGap P two R) n.st (mapBlk W2.l b) = .ok s) :
    ∃ n' s', w'.nodes[tip]? = some n' ∧ NdR S n n' ∧ apply (symOps lt') P (hGap P two R) n'.st (mapBlk W2.r b) = .ok s' ∧
      PR (C2 S) (dS P two R s) (dS P two R s') := by
  have a' := List.getElem?_eq_getElem (h.len ▸ (List.getElem?_eq_some_iff.1 a).1)
  have r := h.nodes _ _ _ a a'
  obtain ⟨y, e1, e2⟩ := lift_st h.tw.u r.2.2.1
  have x := apply_nat (P := P) (oh_l h.tw.u lt) two R y b []; have x' := apply_nat (P := P) (oh_r h.tw.u h.tw.o) two R y b []
  erw [← e1] at x; erw [← e2] at x'
  cases k : ChainCircuits.apply (ops2 lt) P (hGap P two R) y b [] <;> rw [k] at x x' <;> cases e.symm.trans x
  exact ⟨_, _, a', r, x', pr_st _⟩
theorem Strong.id (y : Body (W2 S)) : C2 S ((mapB W2.l y).m (symOps lt) P) ((mapB W2.r y).m (symOps lt') P) := by
  rw [m_nat (oh_l h.tw.u lt), m_nat (oh_r h.tw.u h.tw.o)]; exact (y.m (ops2 lt) P).2
theorem Strong.hd {a b} (p : PR (C2 S) (dHd a) (dHd b)) : a.coin = b.coin ∧ C2 S (a.m (symOps lt) P) (b.m (symOps lt') P) := by
  have z : PR (C2 S) (.w (.num 0)) (.w (.num 0)) := .w (.num 0)
  obtain ⟨y, e, e'⟩ := lift_pack h.tw.u (x := [(⟨a, 0, [], 0, .num 0⟩, 0, .num 0)]) (x' := [(⟨b, 0, [], 0, .num 0⟩, 0, .num 0)])
    (.set (.cons (.cons (.cons p (.cons (.n _) (.cons (.n _) (.cons z (.cons .nil .nil))))) (.cons (.n _) (.cons z .nil))) .nil))
  cases y with | nil => cases e | cons y =>
  rw [show a = _ from congrArg (·.1.toHd) (List.cons.inj e).1, show b = _ from congrArg (·.1.toHd) (List.cons.inj e').1]
  exact ⟨rfl, h.id y.1⟩
theorem Strong.coins (c : rigid roles w.ev = true) {k : Pack (W2 S)} (a : coinsOk (c := KC P two R lt) w.KC ((k.map (mapE W2.l)).map (·.1)) = true) :
    coinsOk (c := KC P two R lt') w'.KC ((k.map (mapE W2.r)).map (·.1)) = true := coins_iff.2 (List.forall_mem_map.2 fun y m =>
  (Classical.em _).imp_right fun n => h.a.kc c _ _ n ((coins_iff.1 a _ (List.mem_map_of_mem m)).resolve_left n) (h.id y.1))
omit h in
theorem flat_blk {A B} (f : A → B) (b : Blk A) : (mapBlk f b).flatten = b.flatten.map (mapE f) := List.map_flatten.symm
/-- a block goes over, given its approvals and proofs on the other side -/
theorem Strong.acc' (on : ∀ c, P.off c = false) {tip b b' tab tab' oks oks' n s} (p : PR (C2 S) (dl dPack b) (dl dPack b'))
    (a : Acc w tip b oks tab n s) (b2 : coinsOk (c := KC P two R lt') oks' (b'.flatten.map (·.1)) = true) (ap : ∀ id ∈ oks', Ap w' id)
    (b4 : (restrict (c := KC P two R lt') tab' (b'.flatMap (Pack.facts (symOps lt') P))).isSome = true) : ∃ n' s', Acc w' tip b' oks' tab' n' s' := by
  obtain ⟨b, rfl, rfl⟩ := lift_blk h.tw.u p
  obtain ⟨a1, -, a3, -, a5⟩ := a
  obtain ⟨n', s', b1, nr, b3, -⟩ := h.apply a1 a3
  refine ⟨n', s', b1, b2, b3, b4, ?_⟩
  rw [flat_blk] at a5 b2 ⊢
  erw [List.map_map, List.map_map] at a5 ⊢
  refine ext_tw nr.1 nr.2.1 (by exact fun _ => ⟨rfl, rfl, rfl⟩) (fun y m => ?_) a5
  refine (coins_iff.1 b2 _ (List.mem_map_of_mem m)).elim .inl fun k => ?_
  obtain ⟨g, e, k⟩ := ap _ k
  rw [(m_inj on e).1, (m_inj on e).2] at k; exact k
theorem Strong.acc (on : ∀ c, P.off c = false) (c : rigid roles w.ev = true) {tip b b' tab tab' n s} (p : PR (C2 S) (dl dPack b) (dl dPack b'))
    (r : TabRel S tab tab') (a : Acc w tip b w.KC tab n s) : ∃ n' s', Acc w' tip b' w'.KC tab' n' s' := by
  refine h.acc' on p a ?_ h.b.one.kc ?_ <;> obtain ⟨b, rfl, rfl⟩ := lift_blk h.tw.u p
  · exact flat_blk W2.r b ▸ h.coins c (flat_blk W2.l b ▸ a.2.1)
  have fa : ∀ {l f}, OH (ops2 lt) (symOps l) f → (mapBlk f b).flatMap (Pack.facts (symOps l) P) = (b.flatMap (Pack.facts (ops2 lt) P)).map (mapF f) :=
    fun o => by simp only [mapBlk, List.flatMap_map, List.map_flatMap, pfacts_nat o]
  obtain ⟨_, a4⟩ := Option.isSome_iff_exists.1 a.2.2.2.1
  exact Option.isSome_iff_exists.2 (fa (oh_r h.tw.u h.tw.o) ▸ r.restrict (fa (oh_l h.tw.u lt) ▸ a4))
variable {m m' e e' d d'} (cs : Cs (symEnv accts roles lt) w v m e d) (cs' : Cs (symEnv accts roles lt') w' v' m' e' d')
  (pi : PR (C2 S) m.input m'.input) (pd : PR (C2 S) (d.wire lt) (d'.wire lt'))
include cs cs' pi pd
theorem Strong.blk (g : Big .blk d) : ∃ (b : Blk (W2 S)) (n : _) (s : _) (n' : _) (s' : _), Grown w v (mapBlk W2.l b) n s ∧ Grown w' v' (mapBlk W2.r b) n' s' ∧ NdR S n n' ∧
    PR (C2 S) (dS P two R s) (dS P two R s') := by
  obtain ⟨tip, b, _, _, n, s, _, _, a, gr, rfl, k⟩ := cs.blk g
  obtain ⟨tip', b', _, _, n', s', _, _, a', gr', rfl, k'⟩ := cs'.blk ((unwire pd).big g)
  have .cons p0 (.cons p1 (.cons p2 _)) := pd
  cases Int.natCast_inj.1 (Doc.n.inj (pr_iff.1 p0).1)
  have p : PR (C2 S) (dl dPack b) (dl dPack b') := by
    rcases k with ⟨_, rfl⟩ | ⟨t, _, x, rfl, rfl⟩ <;> rcases k' with ⟨_, rfl⟩ | ⟨t', _, x', rfl, rfl⟩
    · have .cons _ (.cons _ (.cons (.set p) _)) := pi; exact p
    · cases pi.mtag.trans t'
    · cases pi.mtag.symm.trans t
    · exact blk_pins h.tw.u h.a.ord h.b.ord h.tw.o (h.pins x x' p1) p2
  obtain ⟨b, rfl, rfl⟩ := lift_blk h.tw.u p
  obtain ⟨_, _, b1, nr, b3, p⟩ := h.apply a.1 a.2.2.1
  cases a'.1.symm.trans b1; cases a'.2.2.1.symm.trans b3
  exact ⟨b, _, _, _, _, gr, gr', nr, p⟩
theorem Strong.half (on : ∀ c, P.off c = false) (o : One accts roles v) (ev : v.ev = e :: w.ev) (le : w.packs <+: v.packs) : Half accts roles S v v' := by
  obtain ⟨x, pk, fr⟩ := cs.packs; obtain ⟨x', pk', -⟩ := cs'.packs
  have nw : ∀ k, some k ∈ v.packs → mtag m = 4 → k.rel = w.t → ∃ k', some k' ∈ v'.packs ∧ k'.rel = k.rel ∧
      PR (C2 S) (dPack k.pack.1) (dPack k'.pack.1) ∧ C2 S (rw_ k.rel) (rw_ k.rel) := fun k a t rl => by
    obtain ⟨y, _, _, rfl, -, p, r, -, rfl⟩ := cs.off (.inl t)
    obtain ⟨y', _, _, rfl, -, p', r', -, rfl⟩ := cs'.off (.inl (pi.mtag.symm.trans t))
    have .cons _ (.cons (.cons p1 _) _) := pi; have .cons (.w p2) _ := pd
    rw [(o.rel y (p ▸ List.mem_append_right _ (.head _))).2 k a (rl.trans r.symm), rl]
    exact ⟨y', p' ▸ List.mem_append_right _ (.head _), r'.trans h.t.symm, p1, by rw [← h.t] at p2; exact p2⟩
  refine ⟨h.a.ord, o, fun k a => ((pk k).1 a).elim (fun a => (h.a.pk k a).imp_right fun ⟨y, q, r⟩ => ⟨y, (pk' y).2 (.inl q), r⟩) fun q =>
    (fr k q).imp (fun f => let ⟨l, e⟩ := f.srt; e ▸ ksrt_sort h.a.ord l) fun ⟨t, rl, _⟩ => nw k a t rl, fun u k q a => ?_, fun c g y od q r => ?_⟩
  · rw [ev, List.any_cons, Bool.or_eq_true] at q
    rcases q with q | q
    · obtain ⟨y, _, _, rfl, rfl, p, r, -⟩ := cs.off (.inr (by cases e <;> first | exact ⟨_, _, rfl⟩ | cases q))
      cases beq_iff_eq.1 q; cases (p ▸ pack?_iff.1 a).symm.trans List.getElem?_concat_length
      exact nw _ (pack?_mem a) rfl r
    · obtain ⟨z, q1, q2⟩ := List.any_eq_true.1 q
      have b := List.getElem?_eq_getElem (h.a.one.pub u (List.any_eq_true.2 ⟨z, q1, by cases z <;> first | exact q2 | cases q2⟩)).1
      exact let ⟨y, q, r⟩ := h.a.off u k q (pack?_iff.2 (b.trans ((pre_get le b).symm.trans (pack?_iff.1 a)))); ⟨y, (pk' y).2 (.inl q), r⟩
  rw [ev] at c; replace c := (Bool.and_eq_true_iff.1 c).2
  have old := fun q => cs'.kc_sub (h.a.kc c g y od q r)
  by_cases b : Big .blk d
  · obtain ⟨b, _, _, _, _, g1, g2, -⟩ := h.blk cs cs' pi pd b
    refine (List.mem_append.1 (g1.2.1 ▸ q)).elim (fun q => g2.2.1 ▸ List.mem_append_left _ ?_) old
    rw [flat_blk, ids, List.map_map] at q ⊢
    obtain ⟨z, q, k⟩ := List.mem_map.1 q
    exact List.mem_map.2 ⟨z, q, (h.tw.u _ _ _ _ (h.id z.1) r).1 k⟩
  by_cases s : Big .snd d
  · obtain ⟨k, _, _, a, g1, rfl⟩ := cs.snd s
    obtain ⟨k', _, _, a', g2, rfl⟩ := cs'.snd ((unwire pd).big s)
    refine (List.mem_append.1 (g1 ▸ q)).elim (fun q => ?_) old
    obtain ⟨q, ok⟩ := List.mem_filter.1 q
    refine (h.a.one.oks c k a).elim (fun sub => old (sub (List.contains_iff_mem.1 ok))) fun ⟨co, _⟩ => g2 ▸ List.mem_append_left _ ?_
    have .cons _ (.cons p0 (.cons _ (.cons (.cons (.set φ p1 p2) _) _))) := unwire pd
    have co' := Doc.n.inj (pr_iff.1 (p0.pr trivial)).1
    obtain ⟨z, q, k⟩ := List.mem_map.1 q
    obtain ⟨z, rfl, e⟩ := lift_ent h.tw.u ((p2 _ (mem_ents.2 q)).pr (flat_ent _))
    have q' := mem_ents.1 (e ▸ p1 _ (mem_ents.2 q))
    cases (h.tw.u _ _ _ _ (h.id z.1) r).1 k
    erw [co] at co'
    have od' : z.1.coin % 2 ≠ 0 := by rw [← (m_inj on k).1] at od; exact od
    have co2 : coinsOk (c := KC P two R lt') k'.oks (List.map (·.1) k'.pack.1) = true :=
      Classical.byContradiction fun n => nomatch co'.trans (ite_eq_right n)
    exact List.mem_filter.2 ⟨List.mem_map.2 ⟨_, q', rfl⟩, List.contains_iff_mem.2 ((coins_iff.1 co2 _ q').resolve_left od')⟩
  have kc' := (cs'.small fun q => b ((unwire pd.c2flip).big q)).2 fun q => s ((unwire pd.c2flip).big q)
  cases (cs.small b).2 s with
  | same k => exact old (k ▸ q)
  | press a _ k =>
    refine (List.mem_append.1 (k ▸ q)).elim (fun q => ?_) old
    have bg := (unwire pd).big .prs
    cases kc' with
    | same _ _ n => exact absurd bg n
    | plan => cases bg
    | press a' _ k' =>
      have .cons _ (.cons p0 (.cons (.cons p1 _) _)) := pi
      cases Int.natCast_inj.1 (Doc.n.inj (pr_iff.1 p0).1)
      erw [k', (dev_id a').2, (dev_id a').1, ← (h.hd p1).1]; rw [(dev_id a).2, (dev_id a).1] at q
      split at q
      · next z => exact List.mem_append_left _ ((ite_eq_left z).symm ▸ List.mem_singleton.2 ((h.tw.u _ _ _ _ r (h.hd p1).2).1 (List.mem_singleton.1 q)))
      · cases q
  | plan a _ k =>
    refine (List.mem_append.1 (k ▸ q)).elim (fun q => ?_) old
    have bg := (unwire pd).big .pln
    cases kc' with
    | same _ n => exact absurd bg n
    | press => cases bg
    | @plan _ z a' _ k' =>
      have .cons p0 (.cons (.cons _ (.cons (.cons p1 _) _)) _) := unwire pd
      have p0 := Doc.n.inj (pr_iff.1 (p0.pr trivial)).1
      have p1 := h.hd (p1.pr (flat_ent (⟨_, 0, [], 0, .num 0⟩, 0, .num 0)).1.1)
      obtain ⟨_, i⟩ := h.a.one.inv; obtain ⟨_, i'⟩ := h.b.one.inv
      have e := (plan_appr i a (appr_mem q)).1
      rw [appr_mem q] at p0
      cases t : z.txid with
      | none => rw [t] at p0; cases p0
      | some id =>
        obtain ⟨e', -, g⟩ := plan_appr i' a' t
        rw [← p1.1, (m_inj on e).1, ← e', (h.tw.u _ _ _ _ p1.2 r).1 e] at g
        exact k' ▸ List.mem_append_left _ (g.resolve_left od)
theorem Strong.next (on : ∀ c, P.off c = false) (tw : Tw accts roles S v v') (o : One accts roles v) (o' : One accts roles v') (t : v.t = v'.t)
    (ev : v.ev = e :: w.ev) (ev' : v'.ev = e' :: w'.ev) (le : Le w v) (le' : Le w' v') : Strong accts roles S v v' := by
  suffices k : v.nodes.length = v'.nodes.length ∧ ∀ (i : Nat) n n', v.nodes[i]? = some n → v'.nodes[i]? = some n' → NdR S n n' from
    ⟨tw, t, k.1, k.2, h.half cs cs' pi pd on o ev le.packs, h.symm.half cs' cs pi.c2flip pd.c2flip on o' ev' le'.packs⟩
  by_cases b : Big .blk d
  · obtain ⟨b, _, _, _, _, ⟨⟨x, e1, e2, e3, e4⟩, -⟩, ⟨⟨x', f1, f2, f3, f4⟩, -⟩, nr, p⟩ := h.blk cs cs' pi pd b
    refine snoc2 e1 f1 h.len h.nodes ⟨by rw [e2.1, f2.1]; exact congrArg (· + 1) nr.1, ?_, e3 ▸ f3 ▸ p,
      e2.1 ▸ f2.1 ▸ .cons (by rw [n_blk, n_blk]; exact pr_dmap _) nr.2.2.2.1, e2.2.trans ((congr (congrArg _ h.len) nr.2.2.2.2).trans f2.2.symm)⟩
    replace e4 := congrArg (List.map (·.ext.coin)) e4; replace f4 := congrArg (List.map (·.ext.coin)) f4
    simp only [flat_blk, List.map_map, List.map_append] at e4 f4
    exact e4.trans ((congrArg (· ++ _) nr.2.1).trans f4.symm)
  · rw [(cs.small b).1, (cs'.small fun q => b ((unwire pd.c2flip).big q)).1]; exact ⟨h.len, h.nodes⟩
end DevicePrivacy.LedgerRules.Criterion
