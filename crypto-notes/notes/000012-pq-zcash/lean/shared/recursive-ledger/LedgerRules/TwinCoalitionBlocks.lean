import LedgerRules.ActiveRunsObey
/-! Twin blocks in runs that the coalition helps to write. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.CoalitionObjects
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim LedgerRules.Priv.DeliverySim.Mine
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G G' : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
local notation "All2" => LedgerRules.Priv.All2
def may (f k : Form) : Bool := f.chg.v == k.chg.v && (f.chg.id == k.chg.id || f.chg.id % 2 != k.chg.id % 2)
/-- blocks on parents of one class differ in a change note, or the ledger gives them one class -/
def apart (s : CoreLeakView.S) : Bool := s.t.nodes.tail.Pairwise fun a b =>
  a.sig.1 = b.sig.1 → (a.fs.all fun f => b.fs.any (may f)) = true → (b.fs.all fun f => a.fs.any (may f)) = true → a.cls = b.cls
/-- an honest block of honest packs, or an empty block of anyone -/
def pureE (s : CoreLeakView.S) : Ev → Bool
  | .block _ _ _ vs fm hon _ => hon && (vs.map fun u => (s.t.pack u).1).all (·.own.isEmpty) || fm.isEmpty | _ => false
/-- the accepted blocks of that kind (events newest first) -/
def pures (g : CoreLeakView.Dial) : List Ev → List Nat
  | [] => [] | e :: l => (match e with | .block b _ _ _ _ _ true => if pureE (CoreLeakView.run g l.reverse) e then [b] else [] | _ => []) ++ pures g l
/-- a block opens a class, or it and a block of its class are pure and exact twins -/
def twinOk (g : CoreLeakView.Dial) (l : List Ev) (s : CoreLeakView.S) : Ev → Bool
  | e@(.block b ..) => let n := (CoreLeakView.lowerEv g s e).t.node b
    n.cls == b || pureE s e && (pures g l).any fun j => CoreLeakView.cls s j == n.cls && (s.t.node j).sig.1 == n.sig.1 && exact (s.t.node j).sig.2.2 n.sig.2.2
  | _ => true
abbrev ClsInj (w : World (cD lt P two Kc)) (s : CoreLeakView.S) : Prop := ∀ a b y, anc w a = some y → anc w b = some y → CoreLeakView.cls s a = CoreLeakView.cls s b
theorem rep (K : PostAnswers.SimK w s τ) (hb : ClsInj w s) {a} (l : a < w.nodes.length) : anc w (CoreLeakView.cls s a) = anc w a ∧ CoreLeakView.cls s (CoreLeakView.cls s a) = CoreLeakView.cls s a ∧
    CoreLeakView.ht s (CoreLeakView.cls s a) = CoreLeakView.ht s a := by
  have t := List.getElem?_eq_getElem l
  have k := K.node a _ t
  obtain ⟨y, e⟩ : ∃ y, anc w a = some y := by
    rw [anc, t, Option.bind_some, List.getElem?_eq_getElem (Nat.lt_of_succ_le (Nat.le_of_eq k.2.1.len.1.symm))]; exact ⟨_, rfl⟩
  exact ⟨k.2.2.2, hb _ _ _ (k.2.2.2.trans e) e, (PostAnswers.anc_hgt K (k.2.2.2.trans e)).symm.trans (PostAnswers.anc_hgt K e)⟩
theorem node_keep (K : PostAnswers.SimK w s τ) (p : s.t.nodes <+: s'.t.nodes) {a} (l : a < w.nodes.length) : s'.t.node a = s.t.node a := by
  obtain ⟨_, z⟩ := p; rw [Tab.node, ← z, List.getElem?_append_left (K.len.2.2 ▸ l)]; rfl
variable (w s) in
def PB (sg : List (List AllowedLeakage.Nm)) (b : Blk Term) : Prop := ∃ ls, ∃ u : Blk Term, All2 (PM w s) ls u ∧ (∃ z : Blk Term, z.Perm u ∧ BSrt lt P z ∧ z.flatten.map (·.1) = b.flatten.map (·.1)) ∧
  sg = (ls.map nmL).filter (· != []) ∧ ∀ p ∈ u, (p.map (·.1)).Pairwise (leB P lt)
variable (g w s) in
structure TwI : Prop where
  par : ∀ a < w.nodes.length, ∀ p, (s.t.node a).path[1]? = some p → (s.t.node a).sig.1 = CoreLeakView.cls s p
  view : ∀ (a b : Nat) n m, w.nodes[a]? = some n → w.nodes[b]? = some m → CoreLeakView.cls s a = CoreLeakView.cls s b → DeliverySim.bodies n.chain = DeliverySim.bodies m.chain
  pb : ∀ a ∈ pures g w.ev, ∃ n b r, w.nodes[a]? = some n ∧ n.chain = b :: r ∧ PB w s (s.t.node a).sig.2.2 b
theorem twi_start : TwI g (World.start (cD lt P two Kc)) {} :=
  ⟨fun a l p e => (by cases Nat.lt_one_iff.1 l; cases e), fun a b n m x y _ => (by cases a <;> cases x; cases b <;> cases y; rfl), nofun⟩
variable (w s) in
abbrev KF : Prop := ∀ y e y' e', FM w s y e → FM w s y' e' → (y.1.e, AllowedLeakage.Nm.cm y.1.chg.id) = (y'.1.e, .cm y'.1.chg.id) → y.1 = y'.1 ∧ e.1 = e'.1
theorem low_new (b par e vs fm hon) : ∃ c fs sg, (CoreLeakView.lowerEv g s (.block b par e vs fm hon true)).t.nodes =
    s.t.nodes ++ [⟨b :: (s.t.node par).path, e, c, (CoreLeakView.cls s par, e, sg), fs, 0⟩] ∧
    if (hon && (vs.map fun u => (s.t.pack u).1).all (·.own.isEmpty)) = true then
      sg = (vs.map fun u => (s.t.pack u).1.forms.flatMap fun f => .fresh f.e :: tags f).filter (· != []) else fm = [] → sg = [] := by
  have p : ∀ (u : CoreLeakView.S) k x n e o, (CoreLeakView.put? u k x n e o).t.nodes = u.t.nodes := fun u k x n e o => by unfold CoreLeakView.put?; split <;> rfl
  cases hon
  · exact ⟨_, _, _, rfl, by rintro rfl; rfl⟩
  · refine ⟨_, _, _, p .., ?_⟩
    split
    · rw [List.map_map]; rfl
    · rintro rfl; rfl
section
variable (od : StrictTotal lt) (kf : KF w s)
include od kf
theorem pack_exact {l l'} {k k' : Pack Term} (h : PM w s l k) (h' : PM w s l' k') (o : (k.map (·.1)).Pairwise (leB P lt))
    (o' : (k'.map (·.1)).Pairwise (leB P lt)) (p : (hds (nmL l)).Perm (hds (nmL l'))) :
    k.map (·.1) = k'.map (·.1) ∧ sameSet (nmL l) (nmL l') = true := by
  rw [hds_nmL, hds_nmL] at p
  have t : ∀ {l k}, PM w s l k → BG (fun z b => ∃ y e, FM w s y e ∧ (y.1.e, AllowedLeakage.Nm.cm y.1.chg.id) = z ∧ e.1 = b)
      (l.map fun y => (y.1.e, .cm y.1.chg.id)) (k.map (·.1)) := fun h => BG.map h fun y e r => ⟨y, e, r, rfl, rfl⟩
  obtain ⟨u, a, b⟩ := bg_permL p (t h); obtain ⟨u', a', b'⟩ := t h'
  cases all2_fun (fun _ _ _ ⟨_, _, r, x, y⟩ ⟨_, _, r', x', y'⟩ => y ▸ y' ▸ (kf _ _ _ _ r r' (x.trans x'.symm)).2) a a'
  have sub : ∀ {l l' k k'}, PM w s l k → PM w s l' k' → (l.map fun y => (y.1.e, AllowedLeakage.Nm.cm y.1.chg.id)).Perm (l'.map fun y => (y.1.e, .cm y.1.chg.id)) →
      ∀ x ∈ nmL l, x ∈ nmL l' := fun h h' p x m => by
    obtain ⟨_, q, m'⟩ := List.mem_flatMap.1 m
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 q
    obtain ⟨y', my', e⟩ := List.mem_map.1 (p.subset (List.mem_map_of_mem my))
    obtain ⟨_, _, r⟩ := BG.l h y my; obtain ⟨_, _, r'⟩ := BG.l h' y' my'
    exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem my', (kf _ _ _ _ r' r e).1 ▸ m'⟩
  refine ⟨(b.symm.trans b').eq_of_pairwise (fun x y _ _ u t => (Laws.body x y).1 (Doc.cons.inj (dcmp_eq (a := kB lt P x) (b := kB lt P y) od ?_)).2) o o', ?_⟩
  · unfold leB at u t; rw [dcmp_swap od] at t
    revert u t; cases Doc.cmp lt (kB lt P x) (kB lt P y) <;> decide
  · simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
    exact ⟨sub h h' p, sub h' h p.symm⟩
theorem blk_exact {ls ls'} {b b' : Blk Term} (h : All2 (PM w s) ls b) (h' : All2 (PM w s) ls' b') (o : ∀ p ∈ b, (p.map (·.1)).Pairwise (leB P lt))
    (o' : ∀ p ∈ b', (p.map (·.1)).Pairwise (leB P lt)) (e : exact ((ls.map nmL).filter (· != [])) ((ls'.map nmL).filter (· != [])) = true) :
    Criterion.bodL b = Criterion.bodL b' ∧
    ((((ls.map nmL).filter (· != [])).zip ((ls'.map nmL).filter (· != []))).all fun x => sameSet x.1 x.2) = true := by
  have t : ∀ {ls} {b : Blk Term}, All2 (PM w s) ls b → (∀ p ∈ b, (p.map (·.1)).Pairwise (leB P lt)) → ∃ u : Blk Term, u.map (·.map (·.1)) = Criterion.bodL b ∧
      All2 (fun x (k : Pack Term) => ∃ l, PM w s l k ∧ nmL l = x ∧ (k.map (·.1)).Pairwise (leB P lt)) ((ls.map nmL).filter (· != [])) u := fun h o => by
    induction h with
    | nil => exact ⟨[], rfl, .nil⟩
    | @cons l k _ _ a _ ih =>
      obtain ⟨u, p, q⟩ := ih fun p m => o p (.tail _ m)
      cases l with
      | nil => obtain ⟨_, ⟨⟩, z⟩ := a; cases z.nil_eq; exact ⟨u, p, q⟩
      | cons y l =>
        cases k with
        | nil => obtain ⟨_, z, z'⟩ := a; cases z; cases z'.length_eq
        | cons c k => exact ⟨(c :: k) :: u, congrArg (_ :: ·) p, .cons ⟨_, a, rfl, o _ (.head _)⟩ q⟩
  obtain ⟨u, p, q⟩ := t h o; obtain ⟨u', p', q'⟩ := t h' o'
  rw [← p, ← p']
  generalize List.filter _ (ls.map nmL) = A at q e ⊢; generalize List.filter _ (ls'.map nmL) = B at q' e ⊢
  clear p p'
  induction q generalizing B u' with
  | nil => cases q' with | nil => exact ⟨rfl, rfl⟩ | cons => cases e
  | cons a _ ih =>
    cases q' with
    | nil => cases e
    | cons a' q' =>
      obtain ⟨_, a, rfl, z⟩ := a; obtain ⟨_, a', rfl, z'⟩ := a'
      simp only [exact, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, List.isPerm_iff] at e ih ⊢
      have x := pack_exact od kf a a' z z' e.2.1; have y := ih _ _ q' ⟨e.1, e.2.2⟩
      exact ⟨by rw [List.map_cons, List.map_cons, x.1, y.1], x.2, y.2⟩
variable (hP : P.Ok) (hv : P.vt = .empty ∧ (two = true → P.lag = 0)) (i : Inv (symEnv accts roles lt) w G) (iv : Inv (symEnv accts roles lt) v G') (K : PostAnswers.SimK w s τ) (sr : Srt w) (T : TwI g w s) {tip b tab held vs hon}
  (e : addBlock (symEnv accts roles lt) w tip b tab held vs hon = v) (hb : hon = true → ∃ ks, vs.mapM w.pack? = some ks ∧ List.Perm b (ks.map (·.pack)))
  {ev} (q : v.ev = ev :: w.ev) (ne : v.nodes ≠ w.nodes) (ok : twinOk g w.ev s ev = true)
include hP hv i iv K sr T e hb q ne ok
theorem twin_new : ∃ n n0 ep fm, v.nodes = w.nodes ++ [n] ∧ w.nodes[tip]? = some n0 ∧ n.chain = b :: n0.chain ∧ ev = .block w.nodes.length tip ep vs fm hon true ∧
    let N := (CoreLeakView.lowerEv g s ev).t.node w.nodes.length
    N.path = w.nodes.length :: n0.path ∧ N.sig.1 = CoreLeakView.cls s tip ∧ (pureE s ev = true → PB w s N.sig.2.2 b) ∧
    (N.cls = w.nodes.length ∨ ∃ (j : Nat), ∃ m, w.nodes[j]? = some m ∧ CoreLeakView.cls s j = N.cls ∧ DeliverySim.bodies m.chain = DeliverySim.bodies n.chain) := by
  rcases PostAnswers.block_ok i e with ⟨_, rfl⟩ | ⟨n0, _, ep, fm, n, t, _, _, ch, _, a2, bg, _, _, _, _, a1, _⟩
  · exact absurd rfl ne
  cases q.symm.trans a2
  obtain ⟨c, fs, sg, lo, sf⟩ := low_new (g := g) (s := s) w.nodes.length tip ep vs fm hon
  have nd : (CoreLeakView.lowerEv g s (.block w.nodes.length tip ep vs fm hon true)).t.node w.nodes.length = ⟨w.nodes.length :: (s.t.node tip).path, ep, c, (CoreLeakView.cls s tip, ep, sg), fs, 0⟩ := by
    rw [Tab.node, lo, DeliverySim.get_snoc, K.len.2.2, if_pos rfl]; rfl
  have nv : v.nodes[w.nodes.length]? = some n := by rw [a1, List.getElem?_concat_length]
  have du : ((List.flatten b).map (·.1.m oo P)).Nodup := by
    obtain ⟨_, W⟩ := iv.node _ _ nv
    have := (Safe.leds (N := .plain (hGap_sound _ two hP Kc (Safe.ord_of od) (numInj_sym lt) hv.2) (by rw [hv.1]; rfl)) ⟨nc_sym lt _, numInj_sym lt, hP⟩ (List.Subset.refl _) iv _ (List.mem_of_getElem? nv)).tN
    replace this : ((n.exec.map (·.head)).map (·.txid)).Nodup := by rw [List.map_map]; exact this
    rw [exec_heads W, ch] at this
    erw [List.reverse_cons, List.flatMap_append, List.map_append, List.flatMap_singleton, heads_eq, List.map_map] at this
    exact (List.nodup_append.1 this).2.1
  have pb : pureE s (.block w.nodes.length tip ep vs fm hon true) = true → PB w s sg b := fun p => by
    split at sf
    · next pu =>
      obtain ⟨h1, pu⟩ := Bool.and_eq_true_iff.1 pu; obtain ⟨ks, mk, bp⟩ := hb h1
      have bs : BSrt lt P b := by
        obtain ⟨_, _, x, _, y⟩ := iv.evs (.block w.nodes.length tip ep vs fm hon true) (by rw [q]; exact .head _) h1 rfl
        cases x.symm.trans nv; rw [ch] at y; exact Option.some.inj y ▸ bsrt_sort od _
      have A := PostAnswers.all2_and (Q := fun u => (s.t.pack u).1.own = []) (all2_mapM mk) (by simpa using pu)
      refine ⟨vs.map (CoreLeakView.ents s), _, all2_map (all2_imp A fun _ _ e => (K.yes _ _ e.1 e.2).2.1.2.2.2.2), ⟨b, bp, bs, rfl⟩, ?_, List.forall_mem_map.2 fun k m =>
        let ⟨u, _, e⟩ := all2_r A k m; leB_of od (sr u k e.1 ((K.t.2 u).2 e.2))⟩
      rw [sf, List.map_map]
      exact congrArg _ (List.map_congr_left fun u m => let ⟨_, _, e⟩ := all2_l A u m; congrArg (List.flatMap _) (K.yes _ _ e.1 e.2).2.1.1)
    · next pu =>
      cases List.isEmpty_iff.1 ((Bool.or_eq_true_iff.1 p).resolve_left pu)
      obtain ⟨_, ⟨⟩, z⟩ := bg
      exact ⟨[], [], .nil, ⟨[], .nil, .nil, congrArg _ z.nil_eq⟩, sf rfl, nofun⟩
  refine ⟨n, n0, ep, fm, a1, t, ch, rfl, ?_⟩
  simp only [twinOk, nd, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at ok
  rw [nd]
  refine ⟨congrArg _ (K.node tip n0 t).1, rfl, pb, ok.imp_right fun ⟨pu, j, mj, ⟨e1, e2⟩, e3⟩ => ?_⟩
  obtain ⟨m, b', r, u, cm, _, _, x1, ⟨_, xp, xs, x2⟩, x3, x4⟩ := T.pb j mj; obtain ⟨_, _, y1, ⟨_, yp, ys, y2⟩, y3, y4⟩ := pb pu
  refine ⟨j, m, u, e1, ?_⟩
  rw [x3, y3] at e3
  obtain ⟨_, W⟩ := i.node j m u
  have pa := (K.node j m u).1
  cases W with
  | nil => cases cm
  | cons W =>
    cases cm; rw [ch]
    exact List.cons_eq_cons.2 ⟨x2.symm.trans ((xs.bodies od ys (by have := congrArg (List.map (·.m oo P)) y2; rw [List.map_map, List.map_map] at this; exact this ▸ du)
      (((xp.map _).filter _).trans ((List.Perm.of_eq (blk_exact od kf x1 y1 x4 y4 e3).1).trans ((yp.map _).filter _).symm))).trans y2), T.view _ _ _ _ W.at t
      ((T.par _ (List.getElem?_eq_some_iff.1 u).1 _ (by rw [pa, List.getElem?_cons_succ, ← List.head?_eq_getElem?, W.head])).symm.trans e2)⟩
theorem twin_obey : anc v (CoreLeakView.cls (CoreLeakView.lowerEv g s ev) w.nodes.length) = anc v w.nodes.length := by
  obtain ⟨n, n0, _, _, a4, t, ch, _, _, _, _, p | ⟨a, m, u, p, z⟩⟩ := twin_new od kf hP hv i iv K sr T e hb q ne ok
  · exact congrArg _ p
  · rw [show CoreLeakView.cls _ _ = _ from p.symm]
    have l : m.chain.length = n.chain.length := (List.length_map _).symm.trans ((congrArg List.length z).trans (List.length_map _))
    have := (K.node a m u).2.2.2
    rw [anc, anc, u, Option.bind_some, (arch_bodies hP (node_chain i u) (node_chain iv (t := w.nodes.length) (by rw [a4, List.getElem?_concat_length])) z).2, l] at this
    rw [anc, anc, a4, List.getElem?_append_left (K.node a m u).2.2.1, List.getElem?_concat_length, this]; rfl
theorem twi_add (hs : s = CoreLeakView.run g w.ev.reverse) (x : DeliverySim.Ext w s τ v (CoreLeakView.lowerEv g s ev) τ') : TwI g v (CoreLeakView.lowerEv g s ev) := by
  obtain ⟨n, n0, _, _, a4, t, ch, ee, N1, N2, N3, kk⟩ := twin_new od kf hP hv i iv K sr T e hb q ne ok
  have kp := fun {a} l => node_keep (a := a) K (low_step (g := g) s ev).2.1 l
  have cl : ∀ {a}, a < w.nodes.length → CoreLeakView.cls (CoreLeakView.lowerEv g s ev) a = CoreLeakView.cls s a := fun l => congrArg AllowedLeakage.Node.cls (kp l)
  have mono : ∀ {sg b}, PB w s sg b → PB v (CoreLeakView.lowerEv g s ev) sg b := fun ⟨l, u, a, b⟩ => ⟨l, u, all2_imp a fun _ _ => PM.mono x, b⟩
  have nw : ∀ {a : Nat} {m}, w.nodes[a]? = some m → CoreLeakView.cls s a = CoreLeakView.cls (CoreLeakView.lowerEv g s ev) w.nodes.length → DeliverySim.bodies m.chain = DeliverySim.bodies n.chain := fun u e => by
    rcases kk with p | ⟨_, _, u', p, z⟩
    · have := (K.node _ _ u).2.2.1; rw [e] at this; exact absurd p (Nat.ne_of_lt this)
    · exact (T.view _ _ _ _ u u' (e.trans p.symm)).trans z
  refine ⟨fun a l p e => ?_, fun a b m m' p0 r0 e => ?_, fun a m => ?_⟩
  · rw [a4, List.length_append, List.length_singleton] at l
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    · have k := K.node a _ (List.getElem?_eq_getElem l)
      rw [kp l] at e ⊢; rw [cl (k.2.1.up 1 p (k.1 ▸ e)).1]; exact T.par a l p e
    · obtain ⟨_, W⟩ := i.node tip n0 t
      rw [N1, List.getElem?_cons_succ, ← List.head?_eq_getElem?, W.head] at e
      cases e; rw [N2, cl (List.getElem?_eq_some_iff.1 t).1]
  · rw [a4] at p0 r0
    rcases _root_.LedgerRules.get_snoc p0 with p | ⟨rfl, e1⟩ <;> rcases _root_.LedgerRules.get_snoc r0 with r | ⟨rfl, e2⟩
    · rw [cl (List.getElem?_eq_some_iff.1 p).1, cl (List.getElem?_eq_some_iff.1 r).1] at e; exact T.view _ _ _ _ p r e
    · rw [cl (List.getElem?_eq_some_iff.1 p).1] at e; exact e2 ▸ nw p e
    · rw [cl (List.getElem?_eq_some_iff.1 r).1] at e; exact e1 ▸ (nw r e.symm).symm
    · rw [e1, e2]
  · rw [q] at m
    rcases List.mem_append.1 m with m | m
    · rw [ee] at m; dsimp only at m; split at m
      · next pu => cases List.mem_singleton.1 m; exact ⟨n, b, _, by rw [a4, List.getElem?_concat_length], ch, mono (N3 (by rw [hs, ee]; exact pu))⟩
      · cases m
    · obtain ⟨y, b, r, u, z, pb⟩ := T.pb a m
      exact ⟨y, b, r, (x.node _ _ u).1, z, kp (List.getElem?_eq_some_iff.1 u).1 ▸ mono pb⟩
end
theorem TwI.keep (T : TwI g w s) {e} (ev : v.ev = e :: w.ev) (q : v.nodes = w.nodes) (z : s.t.nodes = (CoreLeakView.lowerEv g s e).t.nodes)
    (x : DeliverySim.Ext w s τ v (CoreLeakView.lowerEv g s e) τ') : TwI g v (CoreLeakView.lowerEv g s e) := by
  have nd : ∀ a, (CoreLeakView.lowerEv g s e).t.node a = s.t.node a := fun a => by rw [Tab.node, ← z]; rfl
  refine ⟨?_, ?_, fun a m => ?_⟩
  · simp only [CoreLeakView.cls, nd, q]; exact T.par
  · simp only [CoreLeakView.cls, nd, q]; exact T.view
  · rw [ev] at m
    rcases List.mem_append.1 m with m | m
    · split at m
      · obtain ⟨_, _, _, lo, _⟩ := low_new (g := g) (s := s) ..; rw [lo] at z; simp at z
      · cases m
    · obtain ⟨y, b, r, u, k, l, t, c, d⟩ := T.pb a m
      exact ⟨y, b, r, q ▸ u, k, nd a ▸ ⟨l, t, all2_imp c fun _ _ => PM.mono x, d⟩⟩
end LedgerRules.Criterion.CoalitionObjects
