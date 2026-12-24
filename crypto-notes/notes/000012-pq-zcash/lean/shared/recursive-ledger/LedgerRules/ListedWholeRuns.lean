import LedgerRules.ListedRefusingRuns
import LedgerRules.SortRefusingCore
import LedgerRules.ExactTwins
/-! The clauses, the count and whole runs for the recursive view with lists. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.UnseenMerges.ListView
open LedgerRules.ChainCircuits TwoOrders TwoOrders.WireForms TwoOrders.WireForms.ListedAsks List LedgerRules.Lists LedgerRules.Priv.DeliverySim LedgerRules.Priv.DeliverySim.NullifierLists
open PoolPartsShown.HonestTransfer (ext)
variable [SvOrd] {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt lt' : Term → Term → Bool} {Q : Term → Term → Prop}
/-- the epochs of a list -/
def epo (P : Par) (two : Bool) (R : Nat) (pl : Pol) : List Nat := (hGap P two R).asks (if pl.birth then pl.lo else pl.lo + 2 - (hGap P two R).kept) pl.hi
theorem epo_ok : Ep (epo P two R) := ⟨fun p q m e => by have := key_eq m e; simp only [epo, this.2.1, this.2.2.1, this.2.2.2.1],
  fun p j m => by have := mem_range.1 (mem_filter.1 m).1; omega⟩
def nums (l : List Nat) : Doc Term := dl (fun j : Nat => .n j) l
theorem nums_wire : ∀ l, (nums l).wire lt = nums l | [] => rfl | _ :: l => congrArg (Doc.cons _) (nums_wire l)
theorem nums_words : ∀ l, (nums l).words = [] | [] => rfl | _ :: l => nums_words l
theorem nums_pr : ∀ {l l'}, PR Q (nums l) (nums l') ↔ l = l'
  | [], [] => iff_of_true .nil rfl | [], _ :: _ | _ :: _, [] => iff_of_false nofun nofun
  | a :: l, b :: l' => pr_cons.trans (by
    rw [cons.injEq, ← nums_pr]; refine and_congr ⟨fun h => ?_, fun h => h ▸ .n _⟩ .rfl
    have := (pr_iff.1 h).1; simpa [Doc.skel, Int.natCast_inj] using this)
theorem sort_iff {l l' : List Nat} : l.mergeSort = l'.mergeSort ↔ l ~ l' :=
  have s : ∀ l : List Nat, l.mergeSort.Pairwise (fun a b => decide (a ≤ b) = true) := pairwise_mergeSort (by simp; omega) (by simp; omega)
  ⟨fun e => (mergeSort_perm ..).symm.trans (by rw [e]; exact mergeSort_perm ..), fun p => Perm.eq_of_pairwise (by simp; omega) (s l) (s l') ((mergeSort_perm ..).trans (p.trans (mergeSort_perm ..).symm))⟩
variable (P two R) in
def rest (p : Pol) : List Nat := if p.mode = 0 then range' p.lo (p.hi - p.lo) ++ ((if p.real then epo P two R p else []) ++ (range p.decoys).flatMap fun _ => epo P two R p) else []
variable (P two R) in
def tg (p : Pol) (k : Term) : List (Nat × Term) := (epo P two R p).map fun j => (3 * j + 1, Priv.H DomainTagNumber.nf [k, Priv.n2 0 0, Priv.n2 (.ofNat j) 0])
def keysL (a : Acct) (m : Note Term) (co : Nat → Term) (p : Pol) : List Term := if p.mode = 0 then (if p.real then [Priv.mkT a.1 a.2 m.rcm m.psi] else []) ++ (range p.decoys).map co else []
variable (P two R) in
def NF (co : Nat → Term) (St : Note Term → NRef → Prop) (d d' : Doc Term) : Option (Acct × NRef × Pol) → Prop
  | none => d' = d
  | some (a, i, p) => ∃ r B m L, St m i ∧ L ~ (keysL a m co p).map (tg P two R p) ∧ d = .cons r (nums (B ++ rest P two R p).mergeSort) ∧
      d' = .cons r (.list [nums B.mergeSort, .n (kyP p).1, .n (kyP p).2.1, .bag (L.map dTags)])
theorem nf_of (hP : P.Ok) {w : World (cV P two em R lt)} {co d d' e} (h : EN accts roles w co d d' e) (c : ∀ a i p, shownA roles e = some (a, i, p) → p.mode = 0 → p.decoys = 0 ∨ p.det = false) :
    NF P two R co (St w) d d' (shownA roles e) := by
  cases e with
  | ask _ a _ i p rs ok =>
    cases ok; exact h
    obtain ⟨b, m, s, rfl, rfl⟩ := h
    unfold shownA at c ⊢; dsimp only at c ⊢; unfold shown; rw [show sees (symEnv accts roles lt) rs = rs.any roles.contains from rfl]
    split; rotate_left; rfl
    replace c := c _ _ _ (if_pos ‹_›)
    have d1 : ∀ j, (3 * j + 1) / 3 = j := by omega
    have d2 : ∀ j, (3 * j + 2) / 3 = j := by omega
    by_cases z : p.mode = 0
    · refine ⟨_, if p.birth then [b] else [], m, _, s, sortOn_perm (lt := lt) dTags _, congrArg (fun l => Doc.cons _ (nums (mergeSort l))) ?_, congrArg (Doc.cons _) ?_⟩
      · simp only [wants, flatMap_append, flatMap_map, rest, z, epo, map_append, map_flatMap, map_map, Function.comp_def, d1, d2, map_id']; cases p.birth <;> cases p.real <;> simp
      · have mk : (keys (cV P two em R lt) (symEnv accts roles lt) a.1 a).mkk (symOps lt) P m = Priv.mkT a.1 a.2 m.rcm m.psi := by simp only [PK.mkk, mkOf, ChainCircuits.u, hP.on]; rfl
        have dc : ∀ f : Nat → Term, ((range p.decoys).map fun i => if p.det then f i else co i) = (range p.decoys).map co := fun f => by rcases c z with c | c <;> simp [c]
        simp only [listAsk, z, Lst.doc, Lst.sent, kyP, keysL, mk, Priv.PlanLayout.hGap_nf hP, dc, ite_true]
        refine congrArg (Doc.cons · _) ?_; cases p.birth <;> simp [nums]
    · refine ⟨_, (wants (symOps lt) P (hGap P two R) (keys (cV P two em R lt) (symEnv accts roles lt) a.1 a) m b p co).map (·.1 / 3), m, [], s, by simp [keysL, z], by rw [rest, if_neg z, append_nil]; rfl, ?_⟩
      simp [listAsk, z, Lst.doc, Lst.sent, kyP, Doc.sortOn, nums]
  | _ => exact h
theorem rest_eq {p q : Pol} (e : kyP p = kyP q) : rest P two R p = rest P two R q := by
  by_cases z : p.mode = 0
  · have := key_eq z e; simp only [rest, z, this, epo_ok.1 p q z e, and_self]
  · have : ¬q.mode = 0 := fun y => z (key_eq y e.symm).1; simp only [rest, z, this, false_and, and_self, ite_false]
variable {u u' : KP P two R accts roles} {v v' : VP P two R em accts roles} {p p' : SP P two R em accts roles} {g : CoreLeakView.Dial} {mde : Mode}
structure Tr (u : KP P two R accts roles) (v : VP P two R em accts roles) (p : SP P two R em accts roles) : Prop where
  a : RefuseUnsorted.Pair u v
  e : RefuseUnsorted.Ex u v
  b : Pair v p
theorem Tr.x (t : Tr u v p) : p.x = u.x := t.b.ev.1.trans t.a.ev.1
theorem vlen {D} (p : Play D accts roles) : p.w.ev.length = p.ms.length ∧ p.w.view.length = p.ms.length := by
  obtain ⟨es, ds, a, b, c, d, _⟩ := run_ev p.ok; exact ⟨by simp [a, c, World.start], by simp [b, d, World.start]⟩
theorem Tr.at (hP : P.Ok) (t : Tr u v p) (f : Fol accts roles g u.w) (li : listed g roles u.x = true) {k : Nat} {d d'} (x : v.w.view[k]? = some d) (y : p.w.view[k]? = some d') :
    ∃ e, u.w.ev[k]? = some e ∧ NF P two R (.coin (3 * (u.w.ev.length - k))) (fun m i => ∀ a q, shownA roles e = some (a, i, q) → q.mode = 0 → noteAt u.w i = some m) d d' (shownA roles e) := by
  have ev : v.w.ev = u.w.ev := reverse_inj.1 t.a.ev.1
  have z := List.getElem?_eq_getElem ((vlen v).1.trans (vlen v).2.symm ▸ (List.getElem?_eq_some_iff.1 x).1 : k < v.w.ev.length); generalize v.w.ev[k]'_ = e at z
  have c := all_eq_true.1 li e (mem_reverse.2 (ev ▸ mem_of_getElem? z))
  have := nf_of hP (t.b.ent.2 k ((e, d), _) d' (getElem?_zip_eq_some.2 ⟨getElem?_zip_eq_some.2 ⟨z, x⟩, tm_get (List.getElem?_eq_some_iff.1 z).1⟩) y) fun a i q h m => by rw [h] at c; simp [m] at c; exact c.1.1.1
  refine ⟨e, ev ▸ z, ?_⟩; dsimp only at this; rw [ev] at this
  generalize shownA roles e = o at this c; rcases o with _ | ⟨a, i, q⟩; exact this
  obtain ⟨r, B, m, L, s, h⟩ := this
  refine ⟨r, B, m, L, fun _ _ e md => ?_, h⟩; cases e; simp [md] at c
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 ((f.sim.p.ref i).symm.trans c.1.2)
  cases i with
  | out => exact s.2 n ((t.e.note _).trans hn) ▸ hn
  | _ => exact (t.e.note _).symm.trans s
abbrev sh (C : List Role) (e : Ev) : Bool := (shownA C e).isSome
open PoolPartsShown DroppedParts in
/-- the coins of a shown ask occur nowhere in the recursive design without lists -/
theorem run_no (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (t : StrictTotal lt) (pv : List Bool) : ∀ (ms : List (Move (KC P two R lt))) {w}, (∀ m ∈ ms, TwoOrders.WireForms.DroppedParts.basM m) →
    run (symEnv accts roles lt) (World.start _) ms.reverse = some w → w.ev.reverse.map (sh roles) <+: pv → Clean (No (Idle pv)) w ∧ ∀ i m, noteAt w i = some m → (dNote m).Cl (No (Idle pv)) := by
  have D : Duty (KC P two R lt) { symEnv accts roles lt with coin := fun t i => if pv.getD (t - 1) true then .num 0 else .coin (3 * t) i } (No (Idle pv)) :=
    core_duty no_closed (hGap_pub two R) (virtPub_empty hv) hP (hGap_sound _ two hP R (Safe.ord_of t) (numInj_sym lt) hl)
      (fun K x k e => no_built (fun y q => k y (by simpa using q)) x _ e)
      (fun t i => by dsimp only; split; trivial; next n => exact fun h => n (by simpa using h.2)) (fun t i h => by have := h.1; omega) (fun t h => by have := h.1; omega)
      fun p j => by simp [pak, pakV, key, box, symOps, symEnv, No, Term.ofList]
  intro ms w g r p; refine (fun c : Clean _ w => ⟨c, fun _ _ => c.note D⟩) ?_
  induction ms generalizing w with
  | nil => cases r; exact ⟨nofun, all_one nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  | cons m ms ih =>
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r
    obtain ⟨ev, _, a, _, tl⟩ := step_said s
    rw [a, reverse_cons, map_append] at p
    have ih := ih (fun m q => g m (.tail _ q)) ru ((prefix_append ..).trans p)
    by_cases k : ∃ a b c d e f, m = .ask a b c d e f
    · obtain ⟨y, _, d, _, _, _, rfl⟩ := k; clear a; nx s; nx s; cases s
      have nm : ∀ q, ((KC P two R lt).docAsk q).Cl (No (Idle pv)) := fun q x m => nomatch (nums_words _ ▸ m : x ∈ [])
      refine Clean.emit (Clean.save (by exact { ih with asks := fun _ _ q _ => nm q }) _ nofun (ih.disk D _ d).2) _ (cl_shown ?_)
      generalize Option.bind _ _ = z; cases z; exact cl_n; exact nm _
    refine step_clean D ih (m := m) (Eq.trans ?_ s) fun _ _ => trivial
    have e : pv.getD (u.t - 1) true = false := by
      obtain ⟨z, rfl⟩ := p; obtain ⟨_, _, a, _, c, _, z⟩ := run_ev ru
      have : sh roles ev = false := by
        cases ev <;> try rfl
        cases m <;> first | exact absurd ⟨_, _, _, _, _, _, rfl⟩ k | cases tl.kind
      simp [z, a, c, World.start, this]
    have g := g m (.head _)
    cases m
    case plan => cases (g : _ = 0); simp only [step, ite_true, e]; rfl
    all_goals simp only [step, Priv.Age.steps_coin, e] <;> rfl
variable (hP : P.Ok) (t : Tr u v p) (t' : Tr u' v' p') (f : Fol accts roles g u.w) (f' : Fol accts roles g u'.w) (li : listed g roles u.x = true) (li' : listed g roles u'.x = true)
include hP t t' f f' li li' in
theorem views {S S'} {G : Term → Prop} (up : ∀ a b, G a → G b → C2 S a b → C2 S' a b) (gn : ∀ a i m j, noteAt u.w i = some m ∨ noteAt u'.w i = some m → G (nfW a m j))
    (dc : ∀ (k : Nat) e i, u.w.ev[k]? = some e → sh roles e = true → C2 S' (.coin (3 * (u.w.ev.length - k)) i) (.coin (3 * (u.w.ev.length - k)) i)) (rw : Priv.All2 (RW (epo P two R) roles S u.w u'.w) u.x u'.x) :
    (PR Q (p.seen 0) (p'.seen 0) → PR Q (v.seen 0) (v'.seen 0)) ∧ (OrdPair v.lt v'.lt (C2 S') → PR (C2 S') (v.seen 0) (v'.seen 0) → PR (C2 S') (p.seen 0) (p'.seen 0)) := by
  have rw := (lr_all2 rw).rev; simp only [Play.x, reverse_reverse] at rw
  have n : ∀ {v p}, Pair (P := P) (two := two) (R := R) (em := em) (accts := accts) (roles := roles) v p → v.w.view.length = p.w.view.length := fun {v p} b => by
    rw [← b.ent.1, length_zip, length_zip, tm_len, (vlen v).1, (vlen v).2, Nat.min_self, Nat.min_self]
  have k : ∀ (j : Nat) a b a' b', v.w.view[j]? = some a → p.w.view[j]? = some b → v'.w.view[j]? = some a' → p'.w.view[j]? = some b' →
      (PR Q (b.wire v.lt) (b'.wire v'.lt) → PR Q (a.wire v.lt) (a'.wire v'.lt)) ∧ (OrdPair v.lt v'.lt (C2 S') → PR (C2 S') (a.wire v.lt) (a'.wire v'.lt) → PR (C2 S') (b.wire v.lt) (b'.wire v'.lt)) := by
    intro j a b a' b' x y x' y'
    obtain ⟨e, z, h⟩ := t.at hP f li x y; obtain ⟨e', z', h'⟩ := t'.at hP f' li' x' y'
    have r := rw.2 j _ _ z z'; unfold RW at r; have dc := fun i => dc j e i z; unfold sh at dc; rw [← rw.1] at h'
    generalize shownA roles e = o at h r dc; generalize shownA roles e' = o' at h' r
    rcases o with _ | ⟨c, i, q⟩ <;> rcases o' with _ | ⟨c', i', q'⟩ <;> try exact r.elim
    · cases (h : b = a); cases (h' : b' = a'); exact ⟨id, fun _ => id⟩
    obtain ⟨_, B, m, L, s, pm, rfl, rfl⟩ := h; obtain ⟨_, B', m', L', s', pm', rfl, rfl⟩ := h'
    have re := rest_eq (P := P) (two := two) (R := R) r.1
    simp only [Doc.wire, Doc.list, nums_wire, pr_cons, nums_pr, sort_iff, re, perm_append_right_iff, r.1]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun o h => ⟨h.1, h.2, .n _, .n _, wire_pr v'.ord o ?_, .nil⟩⟩
    suffices k : LR (fun a b => DP (C2 S') (dTags a) (dTags b)) _ _ by obtain ⟨m2, n1, n2⟩ := lr_permL pm.symm k; exact .set (dp_dl n1) ((n2.trans pm'.symm).map _)
    unfold keysL; by_cases z : q.mode = 0
    · have y := key_eq z r.1
      have dg : ∀ l : List Nat, LR (fun a b => a = b ∧ a ∈ l) l l := fun l => ⟨rfl, fun _ _ _ a b => ⟨Option.some.inj (a.symm.trans b), mem_of_getElem? a⟩⟩
      rw [if_pos z, if_pos y.1, ← y.2.2.2.2.1, ← y.2.2.2.2.2]
      refine LR.map (Q := fun a b => ∀ l ∈ epo P two R q, C2 S' (Priv.H DomainTagNumber.nf [a, Priv.n2 0 0, Priv.n2 (.ofNat l) 0]) (Priv.H DomainTagNumber.nf [b, Priv.n2 0 0, Priv.n2 (.ofNat l) 0])) (LR.app ?_ ?_) fun a b h => ?_
      · split
        · exact lr_cons.2 ⟨fun l ml => up _ _ (gn c i m l (.inl (s _ _ rfl z))) (gn c' i' m' l (.inr (s' _ _ rfl y.1))) (r.2 z ‹_› m m' (s _ _ rfl z) (s' _ _ rfl y.1) l ml), lr_nil⟩
        · exact lr_nil
      · exact (dg _).map fun _ _ ⟨e, _⟩ l _ => e ▸ .h _ (.cons (dc _ rfl) (.cons (.num _) (.cons (.num _) .nil)))
      · unfold tg; rw [← epo_ok.1 q q' z r.1]; exact dp_dl ((dg _).map fun _ _ ⟨e, l⟩ => e ▸ .cons (.n _) (.w (h _ l)))
    · rw [if_neg z, if_neg fun y => z (key_eq y r.1.symm).1]; exact lr_nil
  have g : ∀ {l s : List (Doc Term)} {j : Nat} {F : Doc Term → Doc Term} {y}, l.length = s.length → (l.map F)[j]? = some y → ∃ a b, l[j]? = some a ∧ y = F a ∧ s[j]? = some b := fun e h => by
    rw [getElem?_map] at h; obtain ⟨a, i, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨a, _, i, rfl, getElem?_eq_getElem (e ▸ (List.getElem?_eq_some_iff.1 i).1)⟩
  simp only [Play.seen, pr_cons, pr_list, t.b.inp, t'.b.inp, drop_zero, show ∀ d, Doc.wire p.lt d = Doc.wire v.lt d from fun _ => by rw [t.b.lt], show ∀ d, Doc.wire p'.lt d = Doc.wire v'.lt d from fun _ => by rw [t'.b.lt]]
  refine ⟨fun h => ⟨h.1, by simpa [n t.b, n t'.b] using h.2.1, fun j _ _ x0 x1 => ?_⟩, fun o h => ⟨h.1, by simpa [n t.b, n t'.b] using h.2.1, fun j _ _ x0 x1 => ?_⟩⟩
  · obtain ⟨a, b, x, rfl, y⟩ := g (n t.b) x0; obtain ⟨a', b', x', rfl, y'⟩ := g (n t'.b) x1
    exact (k j _ _ _ _ x y x' y').1 (h.2.2 j _ _ (get_map _ y) (get_map _ y'))
  · obtain ⟨a, b, x, rfl, y⟩ := g (n t.b).symm x0; obtain ⟨a', b', x', rfl, y'⟩ := g (n t'.b).symm x1
    exact (k j _ _ _ _ y x y' x').2 o (h.2.2 j _ _ (get_map _ y) (get_map _ y'))
theorem kv {D} (p : Play D accts roles) (j : (D Term (symOps p.lt)).joint = false) (n : noDisk p.x = true) (a) : a ∈ p.w.K ↔ ∃ d ∈ p.w.view, a ∈ d.words := by
  refine run_tr (I := fun w => a ∈ w.K ↔ ∃ d ∈ w.view, a ∈ d.words) j ?_ n inv_start (by simp [World.start]) p.ok
  rintro w G _ - i ⟨u, e, d, F, S, B, rfl, p, m⟩
  rw [mem_emit, p.K, i, ← p.view]; simp [World.emit]
include hP t f li in
theorem kk (n : noDisk u.x = true) : v.w.K ⊆ p.w.K ∧ ∀ a ∈ p.w.K, a ∈ v.w.K ∨ ∃ l, a = .h DomainTagNumber.nf l := by
  have a := kv v rfl (t.a.ev.1 ▸ n); have b := kv p rfl (t.x ▸ n)
  have ln : v.w.view.length = p.w.view.length := by rw [← t.b.ent.1, length_zip, length_zip, tm_len, (vlen v).1, (vlen v).2, Nat.min_self, Nat.min_self]
  have k : ∀ (j : Nat) d d', v.w.view[j]? = some d → p.w.view[j]? = some d' → d.words ⊆ d'.words ∧ ∀ a ∈ d'.words, a ∈ d.words ∨ ∃ l, a = .h DomainTagNumber.nf l := fun j d d' x y => by
    obtain ⟨e, _, h⟩ := t.at hP f li x y; generalize shownA roles e = o at h; rcases o with _ | ⟨c, i, q⟩
    · cases (h : d' = d); exact ⟨fun _ => id, fun _ => .inl⟩
    obtain ⟨_, B, m, L, _, pm, rfl, rfl⟩ := h
    simp only [Doc.words, Doc.list, nums_words, append_nil, nil_append, Doc.bag]
    refine ⟨subset_append_left .., fun a z => (mem_append.1 z).imp_right fun z => ?_⟩
    obtain ⟨_, z0, z⟩ := words_list.1 z; obtain ⟨_, z1, rfl⟩ := mem_map.1 z0; obtain ⟨_, _, rfl⟩ := mem_map.1 (pm.subset z1)
    obtain ⟨_, z2, z3⟩ := words_list.1 z; obtain ⟨_, z4, rfl⟩ := mem_map.1 z2; obtain ⟨_, _, rfl⟩ := mem_map.1 z4; exact ⟨_, mem_singleton.1 z3⟩
  refine ⟨fun x m => ?_, fun x m => ?_⟩
  · obtain ⟨d, y, z⟩ := (a x).1 m; obtain ⟨j, y⟩ := mem_iff_getElem?.1 y
    have w := getElem?_eq_getElem (ln ▸ (List.getElem?_eq_some_iff.1 y).1 : j < p.w.view.length)
    exact (b x).2 ⟨_, mem_of_getElem? w, (k j _ _ y w).1 z⟩
  · obtain ⟨d, y, z⟩ := (b x).1 m; obtain ⟨j, y⟩ := mem_iff_getElem?.1 y
    have w := getElem?_eq_getElem (ln ▸ (List.getElem?_eq_some_iff.1 y).1 : j < v.w.view.length)
    exact ((k j _ _ w y).2 x z).imp_left fun z => (a x).2 ⟨_, mem_of_getElem? w, z⟩
include hP t f li in
theorem sane_ext (hv : P.vt = .empty) (n : noDisk u.x = true) : Sane accts roles (ext u p.w.K) := by
  have s := sane (hv ▸ rfl) u.ok n; have r := s.read
  have ex : ∀ {Q : Doc Term → Prop}, (∀ x, ¬ Q (.w x)) → ((∃ d ∈ u.w.view, Q d) ↔ ∃ d ∈ u.w.view ++ p.w.K.map .w, Q d) := fun h =>
    ⟨fun ⟨d, x, y⟩ => ⟨d, mem_append_left _ x, y⟩, fun ⟨d, x, y⟩ => (mem_append.1 x).elim (⟨d, ·, y⟩) fun x => by obtain ⟨_, _, rfl⟩ := mem_map.1 x; exact absurd y (h _)⟩
  have kq : ∀ a ∈ u.w.K ++ p.w.K, Term.known u.w.K a = true ∨ ∃ l, a = .h DomainTagNumber.nf l := fun x m => (mem_append.1 m).elim (fun m => .inl (known_mem m (s.proper x m)))
    fun m => ((kk hP t f li n).2 x m).imp_left fun m => (t.e.kr.2 x m).elim (fun m => known_mem m (s.proper x m)) id
  have sd : ∀ x, .seed x ∈ u.w.K ++ p.w.K → x ∈ u.w.bad := fun x m => s.seed x ((kq _ m).elim (fun h => (der_of_known h).seed) nofun)
  refine ⟨⟨fun x => ?_, fun f => (r.KF f).trans (ex fun _ ⟨_, h, _⟩ => nomatch h), fun f => (r.KS f).trans (ex nofun), all_app r.au (forall_mem_map.2 fun _ _ _ h => by cases h with | sig h => cases h),
    fun x m => mem_append_left _ (r.bad x m), r.heard, ⟨fun _ _ => trivial, r.tidy.plans, r.tidy.packs, r.tidy.got, r.tidy.inbox⟩⟩,
    fun x m => (kq x m).elim known_proper fun ⟨_, e⟩ => e ▸ trivial, sd, fun x m h => ?_, s.good⟩
  · refine mem_append.trans ⟨fun h => h.elim (fun h => let ⟨d, y, z⟩ := (r.K x).1 h; ⟨d, mem_append_left _ y, z⟩) fun h => ⟨_, mem_append_right _ (mem_map_of_mem h), .head _⟩,
      fun ⟨d, y, z⟩ => (mem_append.1 y).imp (fun y => (r.K x).2 ⟨d, y, z⟩) fun y => ?_⟩
    obtain ⟨_, y', rfl⟩ := mem_map.1 y; cases mem_singleton.1 z; exact y'
  · obtain ⟨d, y, z⟩ := s.au x m (Classical.byContradiction fun no => (opaque_h (.head _) ((opaque_h (.head _) fun d => m (sd x d.seed)).secret fun d => (kq _ d).elim
      (fun k => no (known_of_der (T := (Term.known u.w.K · = true)) (fun _ => id) (.h _ (forall_mem_singleton.2 (.base k))))) fun ⟨_, e⟩ => nomatch e)).secret (fun d => (kq _ d).elim no fun ⟨_, e⟩ => nomatch e) (der_of_known h))
    exact ⟨d, mem_append_left _ y, z⟩
theorem offer_door {k st z} (s : step (symEnv accts roles p.lt) p.w (.offer k st) = some z) : RefuseUnsorted.dor p.lt P em k = true := Bool.of_not_eq_false fun n => by
  have i := (step_ok (run_inv p.ok) s).inv
  obtain ⟨_, _, s⟩ := bind_some s; obtain ⟨cl, _, s⟩ := bind_some s; cases s
  have := (i.pack _ (mem_append_right _ (.head _))).cov.1
  change _ = (ite (RefuseUnsorted.dor p.lt P em k = true) _ _ : List (Fact Term)) at this; rw [n] at this
  obtain ⟨y, u, e⟩ := mem_map.1 (this ▸ .head _ : noFact (symOps p.lt) P ∈ cl.map Prod.fst)
  obtain ⟨_, q, _⟩ := i.good y (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨_, mem_filterMap.2 ⟨_, mem_append_right _ (.head _), rfl⟩, u⟩)))
  rw [e] at q; exact nomatch (RefuseUnsorted.nb (two := two) (R := R) _).symm.trans q
include hP t t' f f' li li' in
-- A lemma on the admissibility of moves, unrelated to the tactic of the same name.
theorem admit (hv : P.vt = .empty) (dn : ∀ Q, PR Q (p.seen 0) (p'.seen 0) → PR Q (v.seen 0) (v'.seen 0)) (n : noDisk u.x = true) (n' : noDisk u'.x = true) {m0 m1}
    (nd : ∀ a d, m0 ≠ .reveal (.disk a d)) (f0 : m0.formed (symEnv accts roles p.lt) p.w = true) (f1 : m1.formed (symEnv accts roles p'.lt) p'.w = true)
    (e : OEq p.lt p'.lt (p.seen 0 [m0.input]) (p'.seen 0 [m1.input])) (h : (step (symEnv accts roles p.lt) p.w m0).isSome = true) :
    (step (symEnv accts roles p'.lt) p'.w m1).isSome = true := by
  by_cases nd' : ∃ a d, m1 = .reveal (.disk a d)
  · obtain ⟨_, _, rfl⟩ := nd'; exact f1
  obtain ⟨n0, i0, o0, y0, z0⟩ := t.b.adm m0 nd f0; obtain ⟨n1, i1, o1, y1, z1⟩ := t'.b.adm m1 (fun a d e => nd' ⟨a, d, e⟩) f1
  obtain ⟨_, z, o⟩ := oeq_iff.1 e
  have .cons i w0 := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
  generalize Z _ _ = S at z o i w0
  have lu : p.lt = u.lt := t.b.lt.trans t.a.lt; have lu' : p'.lt = u'.lt := t'.b.lt.trans t'.a.lt
  have o' : OrdPair u.lt u'.lt (C2 S) := lu ▸ lu' ▸ o
  have .cons _ w := (RefuseUnsorted.seen_tr t.a t'.a lr_nil lr_nil o').2 (dn _ (.cons (by rw [List.append_nil, List.append_nil]; exact i.init) w0))
  have t0' := tw_of (sane (hv ▸ rfl) u.ok n) (sane (hv ▸ rfl) u'.ok n') z o' w
  have wd : ∀ {u u' : KP P two R accts roles} {p q : SP P two R em accts roles} {S}, noDisk p.x = true → noDisk q.x = true →
      PR (C2 S) (.list ((p.w.view.drop 0).map (·.wire p.lt))) (.list ((q.w.view.drop 0).map (·.wire q.lt))) →
      (∀ d ∈ u.w.view, ∃ d' ∈ u'.w.view, DL (C2 S) d d') → ∀ d ∈ (ext u p.w.K).view, ∃ d' ∈ (ext u' q.w.K).view, DL (C2 S) d d' := fun a b w f =>
    all_app (fun d m => let ⟨d', x, y⟩ := f d m; ⟨d', mem_append_left _ x, y⟩) (forall_mem_map.2 fun x m => by
      obtain ⟨d, c, e⟩ := (kv _ rfl a x).1 m; obtain ⟨y, c', r⟩ := w.left x (words_list.2 ⟨_, mem_map_of_mem c, mem_wire.2 e⟩)
      obtain ⟨_, s0, e'⟩ := words_list.1 c'; obtain ⟨d', s, rfl⟩ := mem_map.1 s0
      exact ⟨_, mem_append_right _ (mem_map_of_mem ((kv _ rfl b y).2 ⟨d', s, mem_wire.1 e'⟩)), .w r⟩)
  have tw : Tw accts roles S (ext u p.w.K) (ext u' p'.w.K) := ⟨sane_ext hP t f li hv n, sane_ext hP t' f' li' hv n', z, o', wd (t.x ▸ n) (t'.x ▸ n') w0 t0'.fw, wd (t'.x ▸ n') (t.x ▸ n) w0.c2flip t0'.bw⟩
  replace i := i.last; rw [← i0, ← i1] at i
  obtain ⟨k0, a0, _, c0⟩ := t.e.adm _ _ (kk hP t f li n).1 n0 (fun k st e => by
    obtain ⟨_, rfl⟩ := o0 k st e; obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 h; exact (congrArg (RefuseUnsorted.dor · P em k) lu).symm.trans (offer_door s)) y0
  obtain ⟨k1, a1, b1, c1⟩ := t'.e.adm _ _ (kk hP t' f' li' n').1 n1 (fun k st e => RefuseUnsorted.mix4 (st := docSteps st) o' u.ord u'.ord a0 (.inr (by subst e; rw [← t'.a.lt]; exact i))) y1
  rw [z0, ← c0] at h; obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 h
  rw [z1, ← c1]; exact tw.admit hv ((RefuseUnsorted.ti2_iff o' a0 a1).2 i) b1 s
instance : Keys (nodeS P (hGap P two R) em) := ⟨fun _ _ _ => rfl, fun _ _ _ => nofun⟩
theorem Tr.good (t : Tr u v p) {B} : p.good mde B = u.good mde B := by
  rw [← t.a.good, Play.good, Play.good, t.b.ev.1, t.b.ev.2.2, taped, taped, List.reverse_inj.1 t.b.ev.1, named_same t.b.inp]
variable {A B : List Ev → Bool} (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (D : DialOk g P) (T : Twins P two R g mde A)
  (s : ∀ x, B x = true → A x = true ∧ RefuseUnsorted.uncut em x = true ∧ listed g roles x = true)
include T in
theorem qt {D'} {r : Play D' accts roles} (j : (D' Term (symOps r.lt)).joint = false) (h : r.good mde A = true) : ∀ m ∈ r.ms, quiet m := fun m q =>
  have c := T.cls _ (good_fair h).2.2.2
  quiet_of j r.ms.reverse (by rw [reverse_reverse]; exact r.ok) (PoolPartsShown.HonestTransfer.hon_all (Bool.and_eq_true_iff.2 ⟨c.2.2, c.2.1⟩))
    (fun _ _ _ _ _ q => all_eq_true.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 (good_fair h).2.2.1).2 _ (mem_reverse.1 q))) m (mem_reverse.2 q)
include hP hv hl D T s
theorem tr_of (h : p.good mde B = true) : ∃ u v, Tr u v p ∧ u.good mde A = true ∧ B u.x = true := by
  have b := (good_fair h).2.2.2; have a : p.good mde A = true := Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 h).1, (s _ b).1⟩
  obtain ⟨v, x⟩ := sim.1 p (qt T rfl a); obtain ⟨u, y, z⟩ := (RefuseUnsorted.sim2 hP hv hl accts roles).1 v (x.ev.1 ▸ (s _ b).2.1)
  have t : Tr u v p := ⟨y, z, x⟩; exact ⟨u, v, t, t.good ▸ a, t.x ▸ b⟩
theorem lift {q : SP P two R em accts roles} (h : p.good mde B = true) (h' : q.good mde B = true) (l : LeakEq (leakL g (epo P two R) roles p.x) (leakL g (epo P two R) roles q.x))
    (n : p.ms.length = q.ms.length) : RefuseUnsorted.BAt p q ∧ ∃ S, BiU S ∧ ∀ r : SP P two R em accts roles, r.act = p.act → r.good mde B = true →
      ∃ r' : SP P two R em accts roles, r'.act = q.act ∧ r'.x = q.x ∧ r'.good mde B = true ∧ OEq r.lt r'.lt (r.seen 0) (r'.seen 0) ∧ PR (C2 S) (r.seen 0) (r'.seen 0) := by
  obtain ⟨u, v, t, a, b⟩ := tr_of hP hv hl D T s h; obtain ⟨u', v', t', a', b'⟩ := tr_of hP hv hl D T s h'
  have nk : ∀ u : KP P two R accts roles, u.good mde A = true → u.w.hkeys = [] ∧ noDisk u.x = true := fun u h =>
    let c := T.cls _ (good_fair h).2.2.2; ⟨(PaymentKeys.pkO_K (by rw [hv]; rfl) _ _ u c.1 c.2.1).1, calm_disk c.1⟩
  have ln : u.w.ev.length = u'.w.ev.length := by rw [← reverse_inj.1 t.x, ← reverse_inj.1 t'.x, (vlen p).1, (vlen q).1, n]
  have fo := T.fol accts roles
  rw [t.x, t'.x] at l
  obtain ⟨S, bu, k⟩ := NullifierLists.pasF D (fo u a) (fo u' a') (nk u a).1 (nk u' a').1 epo_ok ln (s _ b).2.2 (s _ b').2.2 l
  have r0 := (k _ _ u.w u'.w (fo u a) (fo u' a') rfl rfl (T.eq _ _ u u a rfl).2.2.1 (T.eq _ _ u' u' a' rfl).2.2.1).1
  have pe : u.x.map (sh roles) = u'.x.map (sh roles) := Priv.TallyMatch.MoveVerdicts.map_eq.1 (Priv.TallyMatch.MoveVerdicts.imp r0 fun e _ e' _ r => by
    unfold RW at r; unfold sh; generalize shownA roles e = o at r; generalize shownA roles e' = o' at r; cases o <;> cases o' <;> first | rfl | exact r.elim)
  let N := PoolPartsShown.Idle (u.x.map (sh roles)); let S0 a b := C2 S a b ∧ PoolPartsShown.No N a ∧ PoolPartsShown.No N b; let W (a b : Term) := a = b ∧ ∃ i j, a = .coin i j ∧ N i j
  have d0 : ∀ {a b}, C2 S0 a b → C2 S a b := Cl.mono fun _ _ h => h.1
  have bu' : BiU fun a b => S0 a b ∨ W a b := fun x y _ _ c c' =>
    ⟨fun e => PoolPartsShown.HonestTransfer.half2 (S := S0) (A := W) (fun _ _ _ c c' => (bu _ _ _ _ (d0 c) (d0 c')).1 rfl) (fun _ _ m => m.2.1) (fun _ _ h => h.2) (fun _ _ _ c c' => c.1.symm.trans c'.1)
      _ x (Nat.lt_succ_self _) _ _ c (e ▸ c'),
     fun e => PoolPartsShown.HonestTransfer.half2 (S := flip S0) (A := flip W) (fun _ _ _ c c' => (bu _ _ _ _ (d0 c.flip) (d0 c'.flip)).2 rfl) (fun _ _ m => m.2.2) (fun _ _ h => h.1 ▸ h.2)
      (fun _ _ _ c c' => c.1.trans c'.1.symm) _ y (Nat.lt_succ_self _) _ _ c.flip (e ▸ c'.flip)⟩
  have pk : ∀ lt a, PoolPartsShown.HonestTransfer.NoC (pkOf (cG P two R lt) (symEnv accts roles lt) a) := fun lt a =>
    have c := PoolPartsShown.no_closed (lt := lt) (N := fun _ _ => True)
    have ks : let k := pak (symOps lt) box (.seed a.1) a.2; PoolPartsShown.HonestTransfer.NoC k.au ∧ PoolPartsShown.HonestTransfer.NoC k.bl ∧ PoolPartsShown.HonestTransfer.NoC k.nk := by simp [pak, pakV, key, box, symOps, PoolPartsShown.HonestTransfer.NoC, PoolPartsShown.No, Term.ofList]
    c.h2 (c.u (c.h2 ks.1 ks.2.1)) (c.h1 ks.2.2)
  have cl : ∀ y : KP P two R accts roles, y.good mde A = true → y.x.map (sh roles) = u.x.map (sh roles) →
      (∀ d ∈ y.w.view, ∀ a ∈ d.words, PoolPartsShown.No N a) ∧ ∀ a i m j, noteAt y.w i = some m → PoolPartsShown.No N (nfW a m j) := fun y h e => by
    have c := T.cls _ (good_fair h).2.2.2; have r : run (symEnv accts roles y.lt) (World.start _) y.ms.reverse.reverse = some y.w := by rw [reverse_reverse]; exact y.ok
    have := run_no hP hv hl y.ord _ y.ms.reverse (fun m q => (PoolPartsShown.HonestTransfer.hon_moves (pk y.lt) _ r (PoolPartsShown.HonestTransfer.hon_all (Bool.and_eq_true_iff.2 ⟨c.2.2, c.2.1⟩)) m q).bas) r ⟨[], (append_nil _).trans e⟩
    refine ⟨fun d m a z => this.1.K a (view_K _ r d m z), fun a i m j z => ?_⟩
    have x1 := this.2 i m z m.rcm (by simp [dNote, Doc.ws, Doc.list, Doc.words]); have x2 := this.2 i m z m.psi (by simp [dNote, Doc.ws, Doc.list, Doc.words])
    exact ⟨⟨by repeat' constructor, by repeat' constructor, x1, x2, trivial⟩, trivial, trivial, trivial⟩
  have vw := fun Q {y y' w w' r r'} (c : Tr (em := em) y w r) (c' : Tr y' w' r') d d' (x : y.x = u.x) (x' : y'.x = u'.x) => views (Q := Q) (S := S) (S' := fun a b => S0 a b ∨ W a b) hP c c' (fo y d) (fo y' d') (x ▸ (s _ b).2.2) (x' ▸ (s _ b').2.2)
    (fun a b p q c => .base (.inl ⟨c, p, q⟩)) (fun a i m j z => z.elim ((cl y d (by rw [x])).2 a i m j) ((cl y' d' (by rw [x', pe])).2 a i m j)) fun k e i z h => .base (.inr ⟨rfl, _, _, rfl, Nat.mul_mod_right .., by
      have l := (List.getElem?_eq_some_iff.1 z).1
      rw [← x, Nat.mul_div_cancel_left _ (by decide), getD_eq_getElem?_getD, getElem?_map, Play.x, getElem?_reverse' (j := k) (by omega), z]; exact h⟩)
  refine ⟨fun m0 m1 _ f0 f1 e => ?_, _, bu', fun r ac gr => ?_⟩
  · have dn := fun Q => (vw Q t t' a a' rfl rfl r0).1
    have x := @admit _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP t t' (fo u a) (fo u' a') (s _ b).2.2 (s _ b').2.2 hv dn (nk u a).2 (nk u' a').2
    have y := @admit _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP t' t (fo u' a') (fo u a) (s _ b').2.2 (s _ b).2.2 hv (fun Q h => (dn _ h.flip).flip) (nk u' a').2 (nk u a).2
    have e' : OEq q.lt p.lt (q.seen 0 [m1.input]) (p.seen 0 [m0.input]) := ⟨e.1.symm, fun r s u v => ⟨(e.2 r s u v).1.symm, (e.2 r s u v).2.symm⟩⟩
    refine Bool.eq_iff_iff.2 ⟨fun z => ?_, fun z => ?_⟩
    · by_cases c : ∃ a d, m0 = .reveal (.disk a d)
      · obtain ⟨_, _, rfl⟩ := c; exact x (m0 := .nop) nofun rfl f1 e rfl
      · exact x (fun a d e => c ⟨a, d, e⟩) f0 f1 e z
    · by_cases c : ∃ a d, m1 = .reveal (.disk a d)
      · obtain ⟨_, _, rfl⟩ := c; exact y (m0 := .nop) nofun rfl f0 e' rfl
      · exact y (fun a d e => c ⟨a, d, e⟩) f1 f0 e' z
  obtain ⟨y, w, c, d, e⟩ := tr_of hP hv hl D T s gr
  have at' : ∀ {u v p}, Tr (P := P) (two := two) (R := R) (em := em) (accts := accts) (roles := roles) u v p → p.act = u.act := fun t => t.b.ev.2.1.trans t.a.ev.2.1
  obtain ⟨x, _, sm, _⟩ := T.eq _ _ u y a ((at' c).symm.trans (ac.trans (at' t)))
  obtain ⟨y', e1, e2, e3⟩ := T.ex _ _ u' a' _ (pull_ord y.ord (back fun a b => S0 a b ∨ W a b))
  obtain ⟨x', d', sm', _⟩ := T.eq _ _ u' y' a' e2; replace d' := d' (named_of a' e3)
  have o : OrdPair y.lt y'.lt (C2 fun a b => S0 a b ∨ W a b) := e1 ▸ pull_ord2 bu'
  obtain ⟨w', j1, j2⟩ := (RefuseUnsorted.sim2 (em := em) hP hv hl accts roles).2 y' (x' ▸ (s _ b').2.1) fun m z => by rw [(qt T rfl d' m z).1]; exact ⟨nofun, nofun⟩
  obtain ⟨r', j3⟩ := sim.2 w' (qt T rfl (j1.good ▸ d'))
  have c' : Tr y' w' r' := ⟨j1, j2, j3⟩
  obtain ⟨rw, dp⟩ := k _ _ y.w y'.w (fo y d) (fo y' d') (reverse_inj.1 x) (reverse_inj.1 x') sm sm'
  have pk : PR (C2 fun a b => S0 a b ∨ W a b) (y.seen 0) (y'.seen 0) := .cons (by
    rw [append_nil, append_nil]
    refine pr_list.2 ⟨by rw [length_map, length_map, ← (vlen y).1, ← (vlen y').1, reverse_inj.1 x, reverse_inj.1 x', ln], fun k _ _ v w => ?_⟩
    obtain ⟨_, m, rfl⟩ := mem_map.1 (mem_of_getElem? v); obtain ⟨_, m', rfl⟩ := mem_map.1 (mem_of_getElem? w)
    rw [(qt T rfl d _ m).1, (qt T rfl d' _ m').1]; exact .nil) (pr_list.2 ((lr_all2 (dp _ _ bu' (fun a b p q c => .base (.inl ⟨c, p, q⟩)) (cl y d (by rw [x])).1 (cl y' d' (by rw [x', pe])).1 y.ord y'.ord o)).map fun _ _ => wire_pr y'.ord o))
  have pr := (vw S c c' d d' x x' (by rw [x, x']; exact rw)).2 (by rw [c.a.lt, j1.lt]; exact o) ((RefuseUnsorted.seen_tr c.a j1 lr_nil lr_nil o).1 pk)
  exact ⟨r', (at' c').trans (e2.trans (at' t').symm), c'.x.trans (x'.trans t'.x.symm), c'.good.trans (Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 d').1, x' ▸ b'⟩),
    oeq_of bu' (by rw [c.b.lt, c.a.lt, j3.lt, j1.lt]; exact o) pr, pr⟩
theorem all : LedgerRules.Sort.AllAt (nodeS P (hGap P two R) em) mde B (leakL g (epo P two R)) accts roles := by
  have ln : ∀ {p q : SP P two R em accts roles} {i x y}, x.length = y.length → OEq p.lt q.lt (p.seen i x) (q.seen i y) → p.ms.length = q.ms.length := fun n e => by
    have := (pr_list.1 (pr_cons.1 (oeq_pr e)).1).1; simp only [length_append, length_map] at this; omega
  refine ⟨⟨fun p q h h' l => ⟨fun e => ?_, fun m0 m1 w f0 f1 e => (lift hP hv hl D T s h h' l (ln (x := [m0.input]) (y := [m1.input]) rfl e)).1 m0 m1 w f0 f1 e⟩, fun p q h h' l e => ?_⟩, fun p q h h' l n _ _ => ?_⟩
  · obtain ⟨_, _, _, k⟩ := lift hP hv hl D T s h h' l (ln rfl e); obtain ⟨r, a, b, c, d, _⟩ := k p rfl h; exact ⟨r, a, c, b ▸ l, d⟩
  · obtain ⟨_, S, u, k⟩ := lift hP hv hl D T s h h' l (ln rfl e)
    have f : ∀ d, Fr mde B (leakL g (epo P two R)) p p d → Fr mde B (leakL g (epo P two R)) p q (dmap (back (flip S)) d) ∧ d = dmap (back S) (dmap (back (flip S)) d) := by
      rintro _ ⟨r, a, b, _, c, rfl⟩
      obtain ⟨r', e2, e3, e4, o, m⟩ := k r a b
      rw [← pr_back u.flip (m.flip.mono fun _ _ _ _ z => Cl.flip z)]; exact ⟨⟨r', e2, e4, congrArg _ e3, oeq_trans c o, rfl⟩, pr_back u m⟩
    exact ⟨_, fun d x => (f d x).1, fun d d' x y e => by rw [(f d x).2, (f d' y).2, e]⟩
  · obtain ⟨_, _, _, k⟩ := lift hP hv hl D T s h h' l n; obtain ⟨r, a, b, _, d, _⟩ := k p rfl h; exact ⟨r, a, b, d⟩
end LedgerRules.Criterion.UnseenMerges.ListView
