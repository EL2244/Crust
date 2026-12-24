import LedgerRules.VerdictLiftMerge
/-! The move mine: the ledger's rule minable is the node's rule; blocks, mail and anchors stay named. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
namespace Mine
section
variable {α β γ : Type} {R : α → β → Prop}
theorem bg_of {l m} (h : All2 R l m) : BG R l m := ⟨m, h, .refl _⟩
theorem bg_permL {l l' : List α} (p : l.Perm l') : ∀ {m}, BG R l m → BG R l' m := by
  induction p with
  | nil => exact id
  | cons x _ ih => rintro m ⟨_, _ | ⟨a, b⟩, q⟩; obtain ⟨k, u, t⟩ := ih (bg_of b); exact ⟨_, .cons a u, (t.cons _).trans q⟩
  | swap => rintro m ⟨_, _ | ⟨a, _ | ⟨b, c⟩⟩, q⟩; exact ⟨_, .cons b (.cons a c), (List.Perm.swap ..).trans q⟩
  | trans _ _ a b => exact fun h => b (a h)
theorem bg_map {f : α → γ} {k : β → γ} {l m} (h : BG R l m) (e : ∀ a b, R a b → f a = k b) : (l.map f).Perm (m.map k) := by
  obtain ⟨u, a, p⟩ := h
  refine List.Perm.trans (.of_eq ?_) (p.map k)
  clear p; induction a with
  | nil => rfl
  | cons x _ ih => rw [List.map_cons, List.map_cons, e _ _ x, ih]
theorem bg_pair {S : α → α → Prop} {S' : β → β → Prop} {l m} (h : BG R l m) (sy : ∀ {a b}, S' a b → S' b a)
    (e : ∀ a b a' b', R a b → R a' b' → (S a a' ↔ S' b b')) : l.Pairwise S ↔ m.Pairwise S' := by
  obtain ⟨u, a, p⟩ := h
  rw [← p.pairwise_iff sy]
  clear p; induction a with
  | nil => simp
  | cons x t ih =>
    rw [List.pairwise_cons, List.pairwise_cons, ih]
    exact and_congr_left' ⟨fun k b mb => let ⟨a, ma, r⟩ := all2_r t b mb; (e _ _ _ _ x r).1 (k a ma),
      fun k a ma => let ⟨b, mb, r⟩ := all2_l t a ma; (e _ _ _ _ x r).2 (k b mb)⟩
theorem bg_all {p : α → Prop} {q : β → Prop} {l m} (h : BG R l m) (e : ∀ a ∈ l, ∀ b, R a b → (p a ↔ q b)) :
    (∀ a ∈ l, p a) ↔ ∀ b ∈ m, q b :=
  ⟨fun k b mb => let ⟨a, ma, r⟩ := h.r b mb; (e a ma b r).1 (k a ma), fun k a ma => let ⟨b, mb, r⟩ := h.l a ma; (e a ma b r).2 (k b mb)⟩
/-- two actions share a dated word that block epoch T files -/
def Clash (two : Bool) (T : Nat) (a b : Nat × α × α) : Prop := ∃ d ∈ dated a, d ∈ dated b ∧ (two = true ∨ d.1 = T)
theorem Clash.symm {T} {a b : Nat × α × α} (h : Clash two T a b) : Clash two T b a := let ⟨d, x, y, z⟩ := h; ⟨d, y, x, z⟩
theorem head_all {f : α → γ} [DecidableEq γ] {l : List α} : (l.all fun y => l.head?.all (f · = f y)) = true ↔ ∀ a ∈ l, ∀ b ∈ l, f a = f b := by
  cases l with
  | nil => simp
  | cons x r =>
    simp only [List.all_eq_true, List.head?_cons, Option.all_some, decide_eq_true_eq]
    exact ⟨fun k a ma b mb => (k a ma).symm.trans (k b mb), fun k a ma => k x (.head _) a ma⟩
end
theorem pick_iff {t i} {a : Nat × Term × Term} {y} : pick P two t i a = some y ↔ (i, y) ∈ dated a ∧ (two = true ∨ i = t / P.E) := by
  unfold pick dated; cases two <;> grind
theorem no_clash {t} {a b : Nat × Term × Term} : (∀ d ∈ dated b, pick P two t d.1 a ≠ some d.2) ↔ ¬Clash two (t / P.E) a b :=
  ⟨fun k ⟨d, x, y, z⟩ => k d y (pick_iff.2 ⟨x, z⟩), fun k d y p => k ⟨d, (pick_iff.1 p).1, y, (pick_iff.1 p).2⟩⟩
theorem mem_files {T y d} : d ∈ CoreLeakView.files g T y ↔ d ∈ dated y ∧ (g.two = true ∨ d.1 = T) := by simp [CoreLeakView.files, dated, List.mem_filter]
theorem fold_win (T) : ∀ (L : List (Nat × AllowedLeakage.Nm × AllowedLeakage.Nm)) (old ok), (L.foldl (fun (a : List (Nat × AllowedLeakage.Nm) × Bool) y =>
    (CoreLeakView.files g T y ++ a.1, a.2 && !a.1.contains (y.1, y.2.1) && !a.1.contains (y.1 + 1, y.2.2))) (old, ok)).2 = true ↔
    ok = true ∧ (∀ y ∈ L, ∀ d ∈ dated y, d ∉ old) ∧ L.Pairwise fun a b => ¬Clash g.two T a b
  | [], _, _ => by simp
  | y :: L, old, ok => by
    rw [List.foldl_cons, fold_win T L, List.pairwise_cons, List.forall_mem_cons]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, mem_files, not_or, Clash]
    refine ⟨fun ⟨⟨⟨a, b⟩, c⟩, d, e⟩ => ⟨a, ⟨by simp [dated, b, c], fun z m x q => (d z m x q).2⟩,
      fun z m ⟨x, p, q, r⟩ => (d z m x q).1 ⟨p, r⟩, e⟩, fun ⟨a, ⟨b, c⟩, d, e⟩ => ⟨⟨⟨a, b _ (.head _)⟩, b _ (.tail _ (.head _))⟩,
      fun z m x q => ⟨fun u => d z m ⟨x, u.1, q, u.2⟩, c z m x q⟩, e⟩⟩
theorem root_mem (t) {x : Term} : ∀ d (xs ys : List Term), xs.length ≤ 2 ^ d → root oo t d xs = root oo t d ys → x ∈ xs →
    x = zero oo ∨ x ∈ ys
  | _, [], _, _, _, m => nomatch m
  | 0, [_], [], _, e, m => by cases List.mem_singleton.1 m; exact .inl e
  | 0, [_], _ :: _, _, e, m => by cases List.mem_singleton.1 m; exact .inr (List.mem_cons.2 (.inl e))
  | 0, _ :: _ :: _, _, l, _, _ => by simp at l
  | _ + 1, _ :: _, [], _, e, _ => nomatch e
  | d + 1, a :: r, b :: u, l, e, m => by
    have e := Key.H_inj lt e
    simp only [List.cons.injEq, and_true] at e
    rw [← List.take_append_drop (2 ^ d) (a :: r)] at m
    rcases List.mem_append.1 m with m | m
    · exact (root_mem t d _ _ (List.length_take_le ..) e.1 m).imp_right List.mem_of_mem_take
    · exact (root_mem t d _ _ (by rw [List.length_drop]; omega) e.2 m).imp_right List.mem_of_mem_drop
theorem coins_iff {old new : List Nat} (h : (old.filter (· > 0)).Nodup) : ((old ++ new).filter (· > 0)).Nodup ↔
    ∀ x ∈ new, x ≠ 0 → x ∉ old ∧ (new.filter (· == x)).length = 1 := by
  rw [List.filter_append, List.nodup_append, List.nodup_iff_count_eq_one (l := new.filter _)]
  simp only [h, true_and, List.mem_filter, decide_eq_true_eq, ← List.count_eq_length_filter, and_imp]
  refine ⟨fun ⟨a, b⟩ x m z => ⟨fun u => b x u (by omega) x m (by omega) rfl, ?_⟩, fun k => ⟨fun x m z => ?_, fun x u _ y m z e => (k y m (by omega)).1 (e ▸ u)⟩⟩
  · rw [← a x m (by omega), List.count_filter (by simp; omega)]
  · rw [List.count_filter (by simpa using z)]; exact (k x m (by omega)).2

abbrev WR (w : World (cD lt P two Kc)) (s : CoreLeakView.S) (y : Nat × AllowedLeakage.Nm × AllowedLeakage.Nm) (z : Nat × Term × Term) : Prop :=
  y.1 = z.1 ∧ WM w s y.2.1 z.2.1 ∧ WM w s y.2.2 z.2.2
abbrev DM (w : World (cD lt P two Kc)) (s : CoreLeakView.S) (y : Nat × AllowedLeakage.Nm) (z : Nat × Term) : Prop := y.1 = z.1 ∧ WM w s y.2 z.2
theorem dated_rel {y z} (h : WR w s y z) : All2 (DM w s) (dated y) (dated z) :=
  .cons ⟨h.1, h.2.1⟩ (.cons ⟨congrArg (· + 1) h.1, h.2.2⟩ .nil)
theorem all2_map {α β γ δ} {R : γ → δ → Prop} {f : α → γ} {k : β → δ} {l m} (h : All2 (fun a b => R (f a) (k b)) l m) :
    All2 R (l.map f) (m.map k) := by
  induction h with | nil => exact .nil | cons p _ ih => exact .cons p ih
theorem wm_pad {x t} (h : WM w s x t) {i} (e : x = .pad i) : ∃ n m, NM w s n m ∧ n.id = i ∧ n.cls % 4 = 1 := by
  cases h with
  | pad a b => exact ⟨_, _, a, by injection e, b⟩
  | _ => cases e
theorem nm_clash {e T} {a b : AllowedLeakage.Act} (t : e = T ∨ e + 1 = T) (h : ¬Clash two T (e, nm0 e a, nm1 e a) (e, nm0 e b, nm1 e b)) :
    ∀ x ∈ [nm0 e a, nm1 e a], ∀ y ∈ [nm0 e b, nm1 e b], x ≠ y := by
  have k : ¬(nm0 e a = nm0 e b ∧ nm1 e a = nm1 e b) := fun ⟨p, q⟩ => h (t.elim
    (fun t => ⟨(e, nm0 e a), .head _, p ▸ .head _, .inr t⟩) fun t => ⟨(e + 1, nm1 e a), .tail _ (.head _), q ▸ .tail _ (.head _), .inr t⟩)
  clear h; revert k; unfold nm0 nm1
  cases a.spend <;> cases b.spend <;> simp
theorem exec_heads {W} [DecidableEq W] {c : Core W} {E : Env W} {w : World c} {ls i n} (h : Wch E w ls i n) :
    n.exec.map (·.head) = n.chain.reverse.flatMap heads := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ _ _ ih => simp [ih, Link.heads, heads]
theorem ext_gen {W} [DecidableEq W] {c : Core W} {w : World c} {n : LedgerRules.Node c} {hs : List (Head W)}
    (nd : (((n.exec.map (·.head)).map (·.ext.coin)).filter (· > 0)).Nodup)
    (pr : ∀ h ∈ hs, h.ext.coin % 2 = 0 ∨ ∃ z ∈ w.presses, (z.1 = coinOwner h.ext.coin ∧ z.2.txid = h.txid) ∧ z.2.ext = h.ext) :
    extOk w n hs = true ↔ (((n.exec.map (·.head)).map (·.ext.coin) ++ hs.map (·.ext.coin)).filter (· > 0)).Nodup ∧
      ∀ h ∈ hs, (h.ext.till = 0 ∨ n.chain.length ≤ h.ext.till) ∧ (h.ext.coin > 0 ∨ h.pub + h.fee ≥ 0) := by
  rw [coins_iff nd]
  simp only [extOk, List.all_eq_true, List.filter_map, List.length_map, List.map_map, List.forall_mem_map, ← forall_and, ← imp_and,
    Function.comp_def]
  refine forall_congr' fun h => imp_congr_right fun m => ?_
  by_cases z : h.ext.coin = 0
  · simp [z]
  · simp only [z, beq_iff_eq, ite_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.any_eq_true, ne_eq, not_false_eq_true, true_imp_iff]
    exact ⟨fun ⟨a, u, _⟩ => ⟨u, a, .inl (Nat.pos_of_ne_zero z)⟩, fun ⟨u, a, _⟩ => ⟨a, u, pr h m⟩⟩
theorem add_cases {W} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c} {G} (i : Inv E w G) {tip : Nat} {n b tab cs vs ks}
    (t : w.nodes[tip]? = some n) (hk : vs.mapM w.pack? = some ks) (e : addBlock E w tip b tab (cs.filter w.log.contains) vs true = v) :
    ((¬∃ tb st, LedgerRules.Fits E w n b tab tb st cs (ks.flatMap (·.oks))) ∧ ∃ ep, v = w.emit (.block 0 tip ep vs [] true false) (.n 0)) ∨
    ∃ tb st fm, LedgerRules.Fits E w n b tab tb st cs (ks.flatMap (·.oks)) ∧ v.ev = .block w.nodes.length tip (nextEpoch c n) vs fm true true :: w.ev ∧
      v.nodes = w.nodes ++ [child w n (linkOn w n b tb) st] ∧ v.credits = w.credits ∧
      v.inbox = w.inbox ++ ((heads b).flatMap (madeBy w)).filterMap fun m => (acctOf c E (c.owner m)).map fun a => (a, m, w.nodes.length) := by
  unfold addBlock at e
  simp only [ite_true, filterMap_mapM hk] at e
  split at e
  · rename_i x
    refine .inl ⟨fun ⟨tb, st, f⟩ => ?_, _, e.symm⟩
    obtain ⟨_, _, y⟩ := extend_iff.2 ⟨n, tb, st, t, f, rfl⟩
    cases x.symm.trans y
  · rename_i x
    obtain ⟨_, tb, st, t', f, rfl⟩ := extend_iff.1 ⟨_, _, x⟩
    cases t.symm.trans t'
    rw [show List.filter _ (child w n (linkOn w n b tb) st).exec = _ from
      (List.filter_congr fun y _ => by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨fun e => congrArg some e.symm, fun e => (Option.some.inj e).symm⟩).trans (fresh_child i t)] at e
    generalize hw : World.nameChg w _ = w1 at e
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ nameChg_eq ..
    subst e
    refine .inr ⟨tb, st, _, f, rfl, rfl, rfl, congrArg (w.inbox ++ ·) ?_⟩
    simp only [List.filterMap_flatMap, heads, Link.exec, linkOn, List.flatMap_map]
theorem put_eq (u : CoreLeakView.S) (k z no e o) : ∃ z' e', CoreLeakView.put? u k z no e o = CoreLeakView.put u z' e' o := by
  unfold CoreLeakView.put?; split <;> exact ⟨_, _, rfl⟩
theorem mapM_of {α β} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, p⟩ := h a (.head _); obtain ⟨r, q⟩ := mapM_of fun x m => h x (.tail _ m)
    exact ⟨b :: r, by simp [p, q]⟩
theorem zip_sets : ∀ {A B : List (List AllowedLeakage.Nm)}, A.length = B.length → ((A.zip B).all fun x => sameSet x.1 x.2) = true →
    ∀ x, x ∈ A.flatten ↔ x ∈ B.flatten
  | [], [], _, _, _ => .rfl
  | a :: A, b :: B, l, h, x => by
    simp only [List.zip_cons_cons, List.all_cons, sameSet, Bool.and_eq_true, List.all_eq_true (l := a), List.all_eq_true (l := b),
      List.contains_iff_mem] at h
    rw [List.flatten_cons, List.flatten_cons, List.mem_append, List.mem_append, zip_sets (Nat.succ.inj l) h.2]
    exact or_congr_left ⟨h.1.1 x, h.1.2 x⟩
theorem flat_ne {α} [BEq α] : ∀ L : List (List α), (L.filter (· != [])).flatten = L.flatten
  | [] => rfl
  | [] :: L => flat_ne L
  | (a :: l) :: L => congrArg ((a :: l) ++ ·) (flat_ne L)
def Match (n : AllowedLeakage.Node) (p : Nat) (sg : List (List AllowedLeakage.Nm)) : Prop :=
  (n.sig.1 = p ∧ n.sig.2.2.length = sg.length) ∧ ((n.sig.2.2.zip sg).all fun x => sameSet x.1 x.2) = true
theorem hds_nmL : ∀ l : List (Form × Nat), hds (nmL l) = l.map fun y => (y.1.e, .cm y.1.chg.id)
  | [] => rfl
  | y :: l => by
    have k : ∀ (as : List AllowedLeakage.Act) r, hds ((as.flatMap fun a => [nm0 y.1.e a, nm1 y.1.e a]) ++ r) = hds r := fun as r => by
      induction as with
      | nil => rfl
      | cons a _ ih => rw [List.flatMap_cons, List.append_assoc, ← ih]; unfold nm0 nm1; cases a.spend <;> rfl
    show hds (.fresh _ :: (tags y.1 ++ nmL l)) = _
    rw [tags_eq, List.map_cons, ← hds_nmL l, ← k y.1.p.acts (nmL l)]; rfl
theorem nmL_flat (ls : List (List (Form × Nat))) : ((ls.map nmL).filter (· != [])).flatten = nmL ls.flatten := by
  rw [flat_ne]; induction ls with
  | nil => rfl
  | cons l _ ih => simp only [List.map_cons, List.flatten_cons, ih, nmL, List.map_append, List.flatMap_append]
theorem all2_fun {α β} {R : α → β → Prop} (f : ∀ a b b', R a b → R a b' → b = b') {l m m'} (h : All2 R l m) (k : All2 R l m') : m = m' := by
  induction h generalizing m' with
  | nil => cases k; rfl
  | cons a _ ih => cases k with | cons b k => rw [f _ _ _ a b, ih k]
theorem leB_of (o : StrictTotal lt) {k : Pack Term} (h : k.Pairwise (leE P lt)) :
    (k.map (·.1)).Pairwise (leB P lt) := by
  refine List.pairwise_map.2 (h.imp_of_mem fun {a b} p q r => ?_)
  simp only [leE, leB, kS, kB, dEnt, Doc.list, Doc.cmp.eq_4] at r ⊢
  revert r; cases Doc.cmp lt (.w _) (.w _) <;> cases Doc.cmp lt (dBody _) (dBody _) <;> first | exact id | exact fun _ => rfl
theorem view_of {b b' : Blk Term} (e : b.flatten.map (·.1) = b'.flatten.map (·.1)) : b.leaves = b'.leaves ∧ b.view oo P = b'.view oo P := by
  have k : ∀ {β} (f : Body Term → List β), (b.flatten.flatMap fun y => f y.1) = b'.flatten.flatMap fun y => f y.1 := fun f => by
    rw [← List.flatMap_map, e, List.flatMap_map]
  have l : b.leaves = b'.leaves := k _
  exact ⟨l, by rw [Blk.view, l, k fun y => y.pairs.map fun g => (y.x.toNat, g)]; rfl⟩
theorem bodies_rts : ∀ {ch ch' : List (Blk Term)}, bodies ch = bodies ch' → rts lt P ch = rts lt P ch'
  | [], [], _ => rfl
  | _ :: _, _ :: _, e => by
    injection e with a b
    rw [rts, List.map_cons, (view_of (lt := lt) (P := P) a).1]; exact congrArg _ (bodies_rts b)
/-- state and anchors read the bodies only -/
theorem arch_bodies (hP : P.Ok) {ch ch' st st'} (a : Chain oo P HH ch st) (a' : Chain oo P HH ch' st') (e : bodies ch = bodies ch') :
    st = st' ∧ (arch oo P HH ch).ancs = (arch oo P HH ch').ancs := by
  induction a generalizing ch' st' with
  | nil => cases a' with | nil => exact ⟨rfl, rfl⟩ | cons => cases e
  | cons k p ih =>
    cases a' with
    | nil => cases e
    | cons k' p' =>
      injection e with e1 e2
      obtain ⟨rfl, q⟩ := ih k' e2
      obtain ⟨_, _, _, u, r⟩ := (apply_iff hP).1 p; obtain ⟨_, _, _, u', r'⟩ := (apply_iff hP).1 p'
      rw [← (view_of e1).2] at u' r'
      cases u.symm.trans u'; cases r.trans r'.symm
      exact ⟨rfl, by rw [arch_cons k.arch.1 p, arch_cons k'.arch.1 p', q]⟩
/-- the ledger on an honest block of honest packs -/
theorem low_block (o : ∀ u, (s.t.pack u).1.own = []) (b par e vs fm ok) : ∃ z x sg k,
    let fs := (vs.map fun u => (s.t.pack u).1).flatMap (·.forms)
    CoreLeakView.lowerEv g s (.block b par e vs fm true ok) = CoreLeakView.put (if !ok then s else { s with
        t.nodes := s.t.nodes ++ [⟨b :: (s.t.node par).path, e, k, (CoreLeakView.cls s par, e, sg), fs, 0⟩],
        t.inbox := s.t.inbox ++ ((fs.filter (·.p.me % 2 = 0)).flatMap AllowedLeakage.made).filterMap fun n => n.key.map (·, n, b) }) z x
      (some (why [] (CoreLeakView.minable g s par (vs.map (CoreLeakView.ents s)) :: vs.map fun u => (s.t.pack u).2) == 0)) ∧
    sg = (vs.map fun u => (s.t.pack u).1.forms.flatMap fun f => .fresh f.e :: tags f).filter (· != []) ∧
    ((k = b ∧ ∀ n ∈ s.t.nodes.tail, ¬Match n (CoreLeakView.cls s par) sg) ∨ ∃ n ∈ s.t.nodes.tail, Match n (CoreLeakView.cls s par) sg ∧ k = n.cls) := by
  have pu : ((vs.map fun u => (s.t.pack u).1).all (·.own.isEmpty)) = true := by simp [o]
  simp only [CoreLeakView.lowerEv, pu, Bool.and_self, ite_true]
  generalize h : CoreLeakView.put? _ _ _ _ _ _ = u
  obtain ⟨z, x, q⟩ := h ▸ put_eq ..
  refine ⟨z, x, _, _, q, by rw [List.map_map]; rfl, ?_⟩
  cases q : List.find? _ _ with
  | none => exact .inl ⟨rfl, fun n m k => List.find?_eq_none.1 q n m (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact k)⟩
  | some y =>
    have := List.find?_some q
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact .inr ⟨y, List.mem_of_find?_eq_some q, this, rfl⟩
theorem heads_eq (b : Blk Term) : heads (c := cD lt P two Kc) b = b.flatten.map fun e => (cD lt P two Kc).head e.1 := List.map_map
variable (c : Cv accts roles g w s τ G)
include c
theorem mem_iff {ns ms d d'} (h : BG (DM w s) ns ms) (k : DM w s d d') : d ∈ ns ↔ d' ∈ ms :=
  ⟨fun m => let ⟨z, a, r⟩ := h.l d m; (Prod.ext (r.1.symm.trans k.1) ((c.wm_iff r.2 k.2).1 rfl) : z = d') ▸ a,
    fun m => let ⟨z, a, r⟩ := h.r d' m; (Prod.ext (r.1.trans k.1.symm) ((c.wm_iff r.2 k.2).2 rfl) : z = d) ▸ a⟩
theorem clash_iff {T y z y' z'} (a : WR w s y z) (b : WR w s y' z') : Clash two T y y' ↔ Clash two T z z' :=
  ⟨fun ⟨d, p, q, r⟩ => let ⟨d', p', k⟩ := all2_l (dated_rel a) d p; ⟨d', p', (mem_iff c (bg_of (dated_rel b)) k).1 q, k.1 ▸ r⟩,
    fun ⟨d', p', q, r⟩ => let ⟨d, p, k⟩ := all2_r (dated_rel a) d' p'; ⟨d, p, (mem_iff c (bg_of (dated_rel b)) k).2 q, k.1 ▸ r⟩⟩
theorem words_bg {L} {B : Pack Term} (h : BG (FM w s) L B) : BG (WR w s) ((L.map (·.1)).flatMap CoreLeakView.words)
    (B.flatMap fun y => y.1.pairs.map fun q => (y.1.x.toNat, q)) := by
  rw [List.flatMap_map]
  refine h.flat fun y e h => ?_
  have b := c.body h
  rw [words_eq]
  exact bg_permL (b.perm.map _) (bg_of (all2_map (all2_imp b.pairs fun _ _ r => ⟨b.num.1.symm, r⟩)))
theorem tags_bg {y e} (h : FM w s y e) : BG (WM w s) (tags y.1) (e.1.cmF :: e.1.pairs.flatMap fun q => [q.1, q.2]) := by
  obtain ⟨_, ⟨m, q, f⟩, pm, pr⟩ := c.body h
  rw [tags_eq, f]
  exact BG.app (l := [_]) (m := [_]) (bg_of (.cons (.cm q) .nil))
    (bg_permL (pm.flatMap_right _) ((bg_of pr).flat fun _ _ r => bg_of (.cons r.1 (.cons r.2 .nil))))
/-- a change note is no output -/
theorem chg_name {y e y' e'} (h : FM w s y e) (h' : FM w s y' e') : ∀ a ∈ y'.1.p.acts, .cm y.1.chg.id ∉ [nm0 y'.1.e a, nm1 y'.1.e a] := by
  intro a ma m
  obtain ⟨_, ⟨_, i, _⟩, _⟩ := (c.body h).chg
  obtain ⟨r, x, _, cl, _, f, _⟩ := h
  obtain ⟨_, _, q⟩ := (c.pok cl.1).chg
  have k : y.1.chg.cls % 4 = 2 := by rw [f]; simp only [CoreLeakView.formOf, CoreLeakView.chgAt, AllowedLeakage.atFee, q, mkNote]; omega
  obtain ⟨_, _, _, u⟩ := all2_l (c.body h').pairs a ((c.body h').perm.mem_iff.2 ma)
  unfold nm0 nm1 at *
  cases sp : a.spend <;> simp [sp] at m u
  obtain ⟨n, _, ⟨_, j, _⟩, e, t⟩ := wm_pad u rfl
  have := (PassiveNames.id_key c.sim.p.ok (PassiveNames.ref_sc c.sim.p.ok i) (PassiveNames.ref_sc c.sim.p.ok j) (m.trans e.symm)).1
  omega
theorem chg_mem {y e L} {B : Pack Term} (h : FM w s y e) (h' : BG (FM w s) L B) {f} (mf : f ∈ L.map (·.1)) (m : .cm y.1.chg.id ∈ tags f) :
    AllowedLeakage.Nm.cm y.1.chg.id ∈ (L.map (·.1)).map fun f => .cm f.chg.id := by
  obtain ⟨y', my, rfl⟩ := List.mem_map.1 mf
  obtain ⟨e', _, k⟩ := h'.l y' my
  rw [tags_eq] at m
  rcases List.mem_cons.1 m with m | m
  · exact List.mem_map.2 ⟨_, mf, m.symm⟩
  · obtain ⟨a, ma, m⟩ := List.mem_flatMap.1 m; exact (chg_name c h k a ma m).elim
theorem body_nodup {y e T} (h : FM w s y e) (t : y.1.e = T ∨ y.1.e + 1 = T) (p : (CoreLeakView.words y.1).Pairwise fun a b => ¬Clash two T a b) :
    (e.1.cmF :: e.1.pairs.flatMap fun q => [q.1, q.2]).Nodup := by
  refine (bg_pair (S := (· ≠ ·)) (tags_bg c h) Ne.symm fun _ _ _ _ a b => not_congr (c.wm_iff a b)).1 ?_
  rw [words_eq, List.pairwise_map] at p
  rw [tags_eq]
  refine List.pairwise_cons.2 ⟨fun x m e => ?_, List.pairwise_flatMap.2 ⟨fun a _ => ?_, p.imp fun k => nm_clash t k⟩⟩
  · obtain ⟨a, ma, m⟩ := List.mem_flatMap.1 m; exact chg_name c h h a ma (e ▸ m)
  · unfold nm0 nm1; cases a.spend <;> simp
theorem form_ok {y e} (h : FM w s y e) : ((0 < e.1.n.toNat ∧ e.1.n.toNat ≤ P.maxN ∧ e.1.pairs.length = e.1.n.toNat ∧
      e.1.As.length = P.cells e.1.n.toNat) ∧ (e.1.vbal ≤ P.MAX ∨ 0 - e.1.vbal ≤ P.MAX) ∧ e.1.branch = P.branch ∧ e.1.short = true) ∧
    (y.1.p.acts.length + 1 = e.1.leaves.length ∧ y.1.p.me % 2 = 0) ∧
    (toInt e.1.vbal = y.1.p.pub ∧ e.1.coin = y.1.p.ext.coin ∧ e.1.till.toNat = y.1.p.ext.till) ∧
    (e.1.coin % 2 = 0 ∨ ∃ z ∈ w.presses, (z.1 = coinOwner e.1.coin ∧ z.2.txid = e.1.m oo P) ∧ z.2.ext = ⟨e.1.coin, e.1.till.toNat⟩) := by
  have b := c.body h
  have l1 := all2_len b.pairs; have l0 := b.perm.length_eq
  obtain ⟨r, x, st, cl, tx, f, k, _⟩ := h
  obtain ⟨X, ck, all, fe, B, im, _⟩ := c.built cl
  have l2 := all2_len im
  have q : y.1.p = (s.t.plan r).q := by rw [f]; rfl
  obtain ⟨_, m2, m3, _, m5, _, _, m8, m9⟩ := (c.sim.p.yes r x cl.1).hd
  have n := B.ok.n
  rw [q] at l0 l1 ⊢
  rw [Body.leaves, k.hd.1, m3, m5, List.length_append, List.length_map]
  refine ⟨⟨⟨by omega, by omega, by omega, by rw [n.1]; exact B.ok.lenAs.trans B.ok.len⟩, B.ok.vbal, B.ok.branch, B.ok.short c.d.ok⟩,
    ⟨by simp only [List.length_singleton]; omega, by omega⟩, ⟨B.hd.1, B.hd.2.2⟩, (m8 ▸ m9).imp_right fun o => ?_⟩
  obtain ⟨_, _, _, po⟩ := c.inv.plan r x cl.1
  obtain ⟨id, t⟩ := Option.isSome_iff_exists.1 tx
  obtain ⟨_, D, pr, _⟩ := po.press id t
  obtain ⟨_, sg, _⟩ := device_some pr.sign
  cases (LedgerRules.ite_some sg).2
  exact ⟨_, pr.press, ⟨o.symm, rfl⟩, rfl⟩
theorem known_iff {tip : Nat} {n y e} (t : w.nodes[tip]? = some n) (h : FM w s y e) (r : Ix g s y) :
    ((s.t.chain tip).any (·.cls = y.2)) = true ↔ ∃ an, (ar n).ancs[e.2.1]? = some an ∧ an.word oo P = e.2.2 :=
  let ⟨_, _, _, _, _, _, _, a⟩ := h; c.on_chain t a r.2
theorem one_iff {l k} (h : PM w s l k) (r : ∀ y ∈ l, Ix g s y) : CoreLeakView.oneAnc l = true ↔ Pack.one k = true := by
  rw [one_all, CoreLeakView.oneAnc, head_all (f := fun y : Form × Nat => y.2)]
  exact bg_all h fun _ p _ a => bg_all h fun _ q _ b => c.anc_iff a b (r _ p) (r _ q)
theorem old_iff {tip n d d'} (t : w.nodes[tip]? = some n) (k : DM w s d d') :
    d ∈ ((s.t.chain tip).flatMap fun q => (q.fs.flatMap CoreLeakView.words).flatMap (CoreLeakView.files g q.ep)) ↔ d'.2 ∈ setOf P two (ar n).views d'.1 := by
  obtain ⟨k0, ks, e, f0, A⟩ := c.chain t
  have bg : BG (fun a (b : Nat × Nat × Term × Term) => a.1 = b.1 / P.E ∧ WR w s a.2 b.2)
      (ks.flatMap fun q => (q.fs.flatMap CoreLeakView.words).map (q.ep, ·)) (hfrom 0 (ar n).views) := by
    rw [(c.node t).2.1.arch.2.1, hfrom]
    unfold views; rw [List.zipIdx_map, List.flatMap_map]
    exact (bg_of A).flat fun q b ⟨ep, ls, pm, fs⟩ => fs ▸ (words_bg c (pm_flat pm)).map fun _ _ r => ⟨ep, r⟩
  rw [e, List.flatMap_cons, f0, PrunedWindows.mem_setOf]
  simp only [List.flatMap_nil, List.nil_append, pick_iff, List.mem_flatMap (l := ks), List.mem_flatMap (f := CoreLeakView.files _ _), mem_files, c.dl.ep.2.2.2.1]
  constructor
  · rintro ⟨q, mq, y, my, p, u⟩
    obtain ⟨b, mb, r⟩ := bg.l (q.ep, y) (List.mem_flatMap.2 ⟨q, mq, List.mem_map_of_mem my⟩)
    exact ⟨b, mb, (mem_iff c (bg_of (dated_rel r.2)) k).1 p, r.1 ▸ k.1 ▸ u⟩
  · rintro ⟨b, mb, p, u⟩
    obtain ⟨a, ma, r⟩ := bg.r b mb
    obtain ⟨q, mq, ma⟩ := List.mem_flatMap.1 ma
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 ma
    exact ⟨q, mq, y, my, (mem_iff c (bg_of (dated_rel r.2)) k).2 p, by rw [k.1, show q.ep = _ from r.1]; exact u⟩

theorem win_iff {tip n L} {b : Blk Term} (t : w.nodes[tip]? = some n) (h : BG (FM w s) L b.flatten)
    (f : ∀ q ∈ (b.view oo P).pairs, P.fit two n.chain.length q) :
    (∃ hs, (HH).step oo n.st.hs n.chain.length (b.view oo P) = .ok hs) ↔
    (∀ y ∈ (L.map (·.1)).flatMap CoreLeakView.words, ∀ d ∈ dated y,
      d ∉ (s.t.chain tip).flatMap fun q => (q.fs.flatMap CoreLeakView.words).flatMap (CoreLeakView.files g q.ep)) ∧
    ((L.map (·.1)).flatMap CoreLeakView.words).Pairwise fun a b => ¬Clash two (n.chain.length / P.E) a b := by
  obtain ⟨_, N, _⟩ := c.sim.k.node tip n t
  have I := PrunedWindows.run_inv oo two c.d.ok (c.node t).1.spec.run c.dl.lag
  have wb := words_bg c h
  rw [← N.len.2.1] at f ⊢
  have st := fun z => PrunedWindows.step_winOf oo two c.d.ok (PrunedWindows.allFit_snoc two I.fit f) f (s' := z) c.dl.lag
  rw [N.st.1, I.st]
  refine (exists_congr st).trans ?_
  simp only [exists_eq_left, no_clash]
  exact and_congr (bg_all wb fun _ _ _ r => bg_all (bg_of (dated_rel r)) fun _ _ _ k => not_congr (old_iff c t k)).symm
    (bg_pair (S' := fun a b => ¬Clash two _ a b) wb (fun h k => h k.symm) fun _ _ _ _ a b => not_congr (clash_iff c a b)).symm
theorem ext_iff {tip n L} {b : Blk Term} (t : w.nodes[tip]? = some n) (h : BG (FM w s) L b.flatten) :
    extOk w n (heads (c := cD lt P two Kc) b) = true ↔
    ((((s.t.chain tip).flatMap (·.fs) ++ L.map (·.1)).map (·.p.ext.coin)).filter (· > 0)).Nodup ∧
    ∀ y ∈ L, (y.1.p.ext.till = 0 ∨ n.chain.length ≤ y.1.p.ext.till) ∧ (y.1.p.ext.coin > 0 ∨ y.1.p.pub + y.1.fee ≥ 0) := by
  obtain ⟨ls, W⟩ := c.inv.node tip n t
  have co : ∀ {L} {b : Blk Term}, BG (FM w s) L b.flatten → BG (fun (f : Form) (y : Head Term) => f.p.ext.coin = y.ext.coin) (L.map (·.1))
      (heads (c := cD lt P two Kc) b) := fun h => by
    rw [heads_eq]; exact h.map fun _ _ r => (form_ok c r).2.2.1.2.1.symm
  have p1 : (((s.t.chain tip).flatMap (·.fs)).map (·.p.ext.coin)).Perm ((n.exec.map (·.head)).map (·.ext.coin)) := by
    obtain ⟨k0, ks, e, f0, A⟩ := c.chain t
    rw [e, List.flatMap_cons, f0, exec_heads W, ← List.zipIdx_map_fst 0 n.chain.reverse, List.flatMap_map]
    exact bg_map ((bg_of A).flat fun _ _ ⟨_, _, pm, fs⟩ => fs ▸ co (pm_flat pm)) fun _ _ => id
  have nd := W.coins_nodup
  rw [List.filter_congr (q := fun x => decide (x > 0)) fun x _ => by simp [Nat.pos_iff_ne_zero]] at nd
  rw [List.map_append, ((p1.append (bg_map (co h) fun _ _ => id)).filter _).nodup_iff]
  refine (ext_gen (by rw [List.map_map]; exact nd) ?_).trans (and_congr_right' ?_) <;> rw [heads_eq, List.forall_mem_map]
  · exact fun e m => let ⟨_, _, r⟩ := h.r e m; (form_ok c r).2.2.2
  · refine (bg_all h fun y _ e r => ?_).symm
    obtain ⟨_, _, ⟨a, b, d⟩, _⟩ := form_ok c r
    rw [← a, ← b, ← d, ← (c.body r).num.2.1]; rfl
theorem minable_iff {tip n ls} {b : Blk Term} (t : w.nodes[tip]? = some n) (A : BG (PM w s) ls b)
    (ix : ∀ y ∈ ls.flatten, Ix g s y) :
    CoreLeakView.minable g s tip ls = 0 ↔ (∃ st, apply oo P HH n.st b = .ok st) ∧ extOk w n (heads (c := cD lt P two Kc) b) = true := by
  have h := pm_flat A
  obtain ⟨AO, _, ht, rm⟩ := c.node t
  obtain ⟨_, N, _⟩ := c.sim.k.node tip n t
  have sp := AO.spec; rw [← N.st.1] at sp
  have ex : ∀ x, g.exp x = (HH).exp x := fun x => by
    show _ = P.exp two x; simp only [CoreLeakView.Dial.exp, Par.exp, c.dl.ep.1, c.dl.ep.2.2.1, c.dl.ep.2.2.2.1]
  have rl : ((ls.flatten.map (·.1)).map (·.p.acts.length + 1)).sum = (b.leaves ++ []).length := by
    rw [List.append_nil, Blk.leaves, List.length_flatMap, List.map_map]
    exact (bg_map h fun _ _ r => (form_ok c r).2.1.1).sum_nat
  have one := bg_all A fun l p _ r => one_iff c r fun y m => ix y (List.mem_flatten.2 ⟨l, p, m⟩)
  have ix' : ∀ y ∈ ls.flatten, ∀ e, FM w s y e → e.1.x.toNat ≤ P.x e.2.1 := fun y m e r => by
    rw [(c.body r).num.1, ← c.x_eq]
    obtain ⟨_, _, _, _, _, _, _, a⟩ := r
    obtain ⟨k, p, q⟩ := Option.bind_eq_some_iff.1 a
    obtain ⟨_, _, q⟩ := Option.map_eq_some_iff.1 q
    rw [← q, ← (c.node p).2.2.1]; exact (ix y m).1
  simp only [CoreLeakView.minable, why_zero, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Nat.reduceEqDiff,
    or_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, fold_win, nodup_iff, ht, c.dl.ep.1, c.dl.ep.2.2.2.1,
    c.dl.cap.1, c.dl.cap.2.1, c.dl.cap.2.2.2.2.2, true_and, ex, rl, one, List.forall_mem_map, ext_iff c t h,
    sp.apply_iff c.d.ok c.law.toSound, N.len.2.1]
  constructor
  · rintro ⟨a, o, wn, k, x⟩
    have ft : ∀ y ∈ ls.flatten, ∀ e, FM w s y e → ∀ z : Term × Term, P.fit two n.chain.length (e.1.x.toNat, z) := fun y m e r _ =>
      let ⟨_, u, _⟩ := (known_iff c t r (ix y m)).1 (k y m).2
      ⟨Nat.le_trans (ix' y m e r) (P.x_mono (N.len.2.1 ▸ sp.anc.le u)), (c.body r).num.1 ▸ (k y m).1⟩
    obtain ⟨hs, st⟩ := (win_iff c t h fun q m => by
      obtain ⟨e, me, u, _⟩ := mem_view.1 m
      obtain ⟨y, my, r⟩ := h.r e me
      exact (u ▸ ft y my e r q.2 :)).2 wn
    refine ⟨⟨_, ⟨a.1, a.2, o⟩, fun e me => ?_, hs, st, rfl⟩, x⟩
    obtain ⟨y, my, r⟩ := h.r e me
    obtain ⟨⟨f1, f2, f3, f4⟩, _, ⟨_, _, f5⟩, _⟩ := form_ok c r
    refine ⟨f1, body_nodup c r ((c.body r).num.1 ▸ PrunedWindows.fit_idx two c.d.ok (ft y my e r (e.2.2, e.2.2)))
      ((List.pairwise_flatMap.1 wn.2).1 _ (List.mem_map_of_mem my)), f2, f3, (f5 ▸ (x.2 y my).1).imp_left fun z => UInt64.toNat_inj.1 z,
      ix' y my e r, (known_iff c t r (ix y my)).1 (k y my).2, (c.body r).num.1 ▸ (k y my).1, f4⟩
  · rintro ⟨⟨_, ⟨a1, a2, o⟩, k, hs, st, _⟩, x⟩
    rw [← N.len.2.1] at k
    refine ⟨⟨a1, a2⟩, o, (win_iff c t h (N.len.2.1 ▸ (fits_of c.d.ok sp.anc (N.len.2.1 ▸ a1) a2 k).2.2)).1 ⟨hs, st⟩, fun y my => ?_, x⟩
    obtain ⟨e, me, r⟩ := h.l y my
    exact ⟨(c.body r).num.1 ▸ N.len.2.1 ▸ (k e me).age, (known_iff c t r (ix y my)).2 (k e me).known⟩

theorem leaves_bg {L} {b : Blk Term} (h : BG (FM w s) L b.flatten) {y e} (r : FM w s y e) (m : e.1.cmF ∈ b.leaves) :
    AllowedLeakage.Nm.cm y.1.chg.id ∈ (L.map (·.1)).map fun f => .cm f.chg.id := by
  obtain ⟨e', me, m⟩ := List.mem_flatMap.1 m
  obtain ⟨y', my, r'⟩ := h.r e' me
  obtain ⟨x, mx, k⟩ := (tags_bg c r').r e.1.cmF (by
    rcases List.mem_append.1 m with m | m
    · obtain ⟨q, mq, e⟩ := List.mem_map.1 m; exact .tail _ (List.mem_flatMap.2 ⟨q, mq, e ▸ .head _⟩)
    · exact List.mem_singleton.1 m ▸ .head _)
  obtain ⟨_, q, f⟩ := (c.body r).chg
  exact chg_mem c r h (List.mem_map_of_mem my) ((c.wm_iff k (.cm q)).2 f ▸ mx)
/-- blocks with one subtree root carry the same plans at the same fees -/
theorem sib {L L'} {b b' : Blk Term} (h : BG (FM w s) L b.flatten) (h' : BG (FM w s) L' b'.flatten) (l : b.leaves.length ≤ 2 ^ P.dI)
    (l' : b'.leaves.length ≤ 2 ^ P.dI) (e : root oo DomainTagNumber.nd P.dI b.leaves = root oo DomainTagNumber.nd P.dI b'.leaves) :
    sameSet ((L.map (·.1)).map fun f => .cm f.chg.id) ((L'.map (·.1)).map fun f => .cm f.chg.id) = true := by
  have k : ∀ {L L'} {b b' : Blk Term}, BG (FM w s) L b.flatten → BG (FM w s) L' b'.flatten → b.leaves.length ≤ 2 ^ P.dI →
      root oo DomainTagNumber.nd P.dI b.leaves = root oo DomainTagNumber.nd P.dI b'.leaves → ∀ y ∈ L, AllowedLeakage.Nm.cm y.1.chg.id ∈ (L'.map (·.1)).map fun f => .cm f.chg.id :=
    fun h h' l e y m => by
      obtain ⟨z, mz, r⟩ := h.l y m
      refine leaves_bg c h' r ((root_mem _ _ _ _ l e (List.mem_flatMap.2 ⟨z, mz, List.mem_append_right _ (.head _)⟩)).resolve_left ?_)
      obtain ⟨_, _, f⟩ := (c.body r).chg
      rw [f]; nofun
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.forall_mem_map]
  exact ⟨k h h' l e, k h' h l' e.symm⟩
theorem key_fun {y e y' e'} (h : FM w s y e) (h' : FM w s y' e') (q : (y.1.e, AllowedLeakage.Nm.cm y.1.chg.id) = (y'.1.e, .cm y'.1.chg.id)) :
    y.1 = y'.1 ∧ e.1 = e'.1 := by
  obtain ⟨m, a, _⟩ := (c.body h).chg; obtain ⟨m', b, _⟩ := (c.body h').chg
  have n := (c.uq.nm _ _ _ _ a b).2 ((c.id_iff a b).1 (AllowedLeakage.Nm.cm.inj (Prod.mk.inj q).2))
  obtain ⟨r, x, st, cl, _, f, p, _⟩ := h; obtain ⟨r', x', st', cl', _, f', p', _⟩ := h'
  rw [f, f'] at n
  obtain ⟨_, _, u⟩ := (c.pok cl.1).chg; obtain ⟨_, _, u'⟩ := (c.pok cl'.1).chg
  have k : (s.t.plan r).q.chg.cls = (s.t.plan r').q.chg.cls := (congrArg AllowedLeakage.Note.cls n :)
  rw [u, u'] at k
  obtain rfl : r = r' := by simp only [mkNote] at k; omega
  cases cl.1.symm.trans cl'.1
  have : y.1.fee = y'.1.fee := by
    have v : (s.t.plan r).q.cap - y.1.fee = (s.t.plan r).q.cap - y'.1.fee := (congrArg AllowedLeakage.Note.v n :)
    have := (c.sim.p.yes r x cl.1).hd.2.2.2.1
    have ⟨_, _, _, _, _, _, _, _⟩ := p; have ⟨_, _, _, _, _, _, _, _⟩ := p'
    omega
  rw [← (Prod.mk.inj q).1, ← this] at p'
  exact ⟨by rw [f, f', (Prod.mk.inj q).1, this], c.uq.body _ _ _ _ _ _ _ _ cl p p'⟩
theorem pack_exact {l l'} {k k' : Pack Term} (h : PM w s l k) (h' : PM w s l' k') (o : (k.map (·.1)).Pairwise (leB P lt))
    (o' : (k'.map (·.1)).Pairwise (leB P lt)) (p : (hds (nmL l)).Perm (hds (nmL l'))) :
    k.map (·.1) = k'.map (·.1) ∧ sameSet (nmL l) (nmL l') = true := by
  rw [hds_nmL, hds_nmL] at p
  have t : ∀ {l k}, PM w s l k → BG (fun z b => ∃ y e, FM w s y e ∧ (y.1.e, AllowedLeakage.Nm.cm y.1.chg.id) = z ∧ e.1 = b)
      (l.map fun y => (y.1.e, .cm y.1.chg.id)) (k.map (·.1)) := fun h => BG.map h fun y e r => ⟨y, e, r, rfl, rfl⟩
  obtain ⟨u, a, b⟩ := bg_permL p (t h); obtain ⟨u', a', b'⟩ := t h'
  cases all2_fun (fun _ _ _ ⟨_, _, r, x, y⟩ ⟨_, _, r', x', y'⟩ => y ▸ y' ▸ (key_fun c r r' (x.trans x'.symm)).2) a a'
  have sub : ∀ {l l' k k'}, PM w s l k → PM w s l' k' → (l.map fun y => (y.1.e, AllowedLeakage.Nm.cm y.1.chg.id)).Perm (l'.map fun y => (y.1.e, .cm y.1.chg.id)) →
      ∀ x ∈ nmL l, x ∈ nmL l' := fun h h' p x m => by
    obtain ⟨_, q, m'⟩ := List.mem_flatMap.1 m
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 q
    obtain ⟨y', my', e⟩ := List.mem_map.1 (p.subset (List.mem_map_of_mem my))
    obtain ⟨_, _, r⟩ := BG.l h y my; obtain ⟨_, _, r'⟩ := BG.l h' y' my'
    exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem my', (key_fun c r' r e).1 ▸ m'⟩
  refine ⟨(b.symm.trans b').eq_of_pairwise (fun x y _ _ u t => (Laws.body x y).1 (Doc.cons.inj (dcmp_eq (a := kB lt P x) (b := kB lt P y) c.dl.ord ?_)).2) o o', ?_⟩
  · unfold leB at u t; rw [dcmp_swap c.dl.ord] at t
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
      have x := pack_exact c a a' z z' e.2.1; have y := ih _ _ q' ⟨e.1, e.2.2⟩
      exact ⟨by rw [List.map_cons, List.map_cons, x.1, y.1], x.2, y.2⟩
theorem parent {a : Nat} {n b ch} (h : w.nodes[a]? = some n) (e : n.chain = b :: ch) : ∃ p : Nat, ∃ m ls, w.nodes[p]? = some m ∧ m.chain = ch ∧
    (s.t.node a).path = a :: m.path ∧ m.path.head? = some p ∧ BG (FM w s) ls (List.flatten b) ∧ (s.t.node a).fs = ls.map (·.1) ∧
    (Blk.leaves b).length ≤ 2 ^ P.dI := by
  have k := c.l.blk a n h
  have rm := (c.node h).2.1.room c.d.ok c.law.toSound (Blk.leaves b) (by rw [e]; exact List.mem_map_of_mem (List.mem_reverse.2 (.head _)))
  rw [e] at k
  obtain ⟨_, ⟨ls, pm, fs⟩, _⟩ := k
  obtain ⟨_, W⟩ := c.inv.node a n h
  have p := (c.sim.k.node a n h).1
  cases W with
  | nil => cases e
  | cons W => cases e; exact ⟨_, _, _, W.at, rfl, p, W.head, pm_flat pm, fs, rm⟩
theorem genesis {a : Nat} {n} (h : w.nodes[a]? = some n) : n.chain = [] ↔ a = 0 := by
  obtain ⟨_, W⟩ := c.inv.node a n h
  cases W with
  | nil => simp
  | cons _ l => exact ⟨nofun, by omega⟩
theorem fits_iff {n vs ks cs} {b : Blk Term} (A : All2 (fun u k => w.pack? u = some k) vs ks) (bp : b ⊆ ks.map (·.pack)) :
    (∃ tb st, LedgerRules.Fits EE w n b (ks.flatMap (·.tab)) tb st cs (ks.flatMap (·.oks))) ↔
    (∃ st, apply oo P HH n.st b = .ok st) ∧ extOk w n (heads (c := cD lt P two Kc) b) = true := by
  refine ⟨fun ⟨_, _, ⟨_, _, a, _⟩, x, _⟩ => let ⟨z, e, _⟩ := Option.map_eq_some_iff.1 a; ⟨⟨z, Key.ok_of e⟩, x⟩, fun ⟨⟨st, a⟩, x⟩ => ?_⟩
  obtain ⟨tb, r⟩ := restrict_of (tab := ks.flatMap (·.tab)) (fs := b.flatMap (Pack.facts oo P)) fun f m => by
    obtain ⟨_, mk, m⟩ := List.mem_flatMap.1 m
    obtain ⟨k, mk', rfl⟩ := List.mem_map.1 (bp mk)
    obtain ⟨_, _, e⟩ := all2_r A k mk'
    obtain ⟨y, _, my⟩ := (c.inv.pack k (pack?_mem e)).cov.look m
    exact look_of_mem (List.mem_flatMap.2 ⟨k, mk', my⟩)
  refine ⟨tb, st, ⟨_, [], congrArg (Option.map _) (congrArg Except.toOption a), r, nofun⟩, x, List.all_eq_true.2 fun y m => ?_⟩
  obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
  obtain ⟨_, mk, mz⟩ := List.mem_flatten.1 mz
  obtain ⟨k, mk', rfl⟩ := List.mem_map.1 (bp mk)
  obtain ⟨_, _, e⟩ := all2_r A k mk'
  exact Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 (List.all_eq_true.1 (c.sim.k.yes _ k e).2.2 _ (List.mem_map_of_mem mz))).imp_right
    fun q => List.contains_iff_mem.2 (List.mem_flatMap.2 ⟨k, mk', List.contains_iff_mem.1 q⟩))
end Mine
open Mine
theorem v_mine {tip vs} (c : Cv accts roles g w s τ G) (pk : Pk w) (h : step EE w (.mine tip vs) = some v) : Out g w s τ (.mine tip vs) v := by
  have S := c.sim.k
  have fail : ∀ ep, why [] (CoreLeakView.minable g s tip (vs.map (CoreLeakView.ents s)) :: vs.map fun u => (s.t.pack u).2) ≠ 0 →
      Out g w s τ (.mine tip vs) (w.emit (.block 0 tip ep vs [] true false) (.n 0)) := fun ep no => by
    obtain ⟨z, x, _, _, lo, _⟩ := low_block (g := g) S.own 0 tip ep vs [] false
    refine ⟨_, rfl, fun b o => ?_, fun _ => ⟨.inr rfl, fun τ' e => ?_⟩⟩
    · cases o; rw [lo, beq_false_of_ne no]; rfl
    · rw [lo] at e ⊢; exact c.l.frame e ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ c.l.idx
  have h0 := h
  obtain ⟨n, t, h⟩ := bind_some h
  obtain ⟨_, mx, h⟩ := bind_some h
  split at h
  · cases h
    refine fail _ fun z => ?_
    obtain ⟨_, q⟩ := mapM_of (f := w.pack?) (l := vs) fun u m => Option.ne_none_iff_exists'.1 fun e =>
      S.no u e ((why_zero.1 z).2 _ (.tail _ (List.mem_map.2 ⟨u, m, rfl⟩)))
    cases q.symm.trans ‹_ = none›
  rename_i ks hk
  have A : All2 (fun u k => w.pack? u = some k) vs ks := all2_mapM hk
  have pm0 : All2 (PM w s) (vs.map (CoreLeakView.ents s)) (ks.map (·.pack)) := all2_map (all2_imp A fun _ _ e => (S.yes _ _ e).2.1.2.2.2.2)
  have iv := (LedgerRules.step_ok c.inv h0).inv
  replace h0 := Option.some.inj ((step_mine t (LedgerRules.guard_some.1 mx) hk).symm.trans h0)
  have bp : List.Perm ((cD lt P two Kc).mkBlk n.chain (ks.map (·.pack))) (ks.map (·.pack)) := Criterion.srtB_perm _
  have bs : Criterion.BSrt lt P ((cD lt P two Kc).mkBlk n.chain (ks.map (·.pack))) := Criterion.bsrt_sort c.dl.ord _
  clear h
  generalize (cD lt P two Kc).mkBlk n.chain (ks.map (·.pack)) = bk at h0 bp bs
  have pm : BG (PM w s) (vs.map (CoreLeakView.ents s)) bk := ⟨_, pm0, bp.symm⟩
  have bg := pm_flat pm
  have vd := (minable_iff c t pm fun y m => by
    obtain ⟨_, ml, m⟩ := List.mem_flatten.1 m
    obtain ⟨u, mu, rfl⟩ := List.mem_map.1 ml
    obtain ⟨k, _, e⟩ := all2_l A u mu
    exact c.l.idx u (S.yes _ _ e).1 y m).trans (fits_iff c (cs := ks.flatMap fun k => ((cD lt P two Kc).claims k.pack).2) A bp.subset).symm
  rcases add_cases c.inv t hk h0 with
    ⟨nf, ep, rfl⟩ | ⟨tb, st, fm, f, ev, a4, a3, a5⟩
  · exact fail _ fun z => nf (vd.1 ((why_zero.1 z).2 _ (.head _)))
  obtain ⟨z, x, sg, k, lo, sf, tw⟩ := low_block (g := g) S.own w.nodes.length tip (nextEpoch (cD lt P two Kc) n) vs fm true
  have fs : (vs.map fun u => (s.t.pack u).1).flatMap (·.forms) = (vs.map (CoreLeakView.ents s)).flatten.map (·.1) := by
    rw [List.flatMap_map, List.map_flatten, List.map_map, List.flatMap_def]
    exact congrArg _ (List.map_congr_left fun u m => let ⟨_, _, e⟩ := all2_l A u m; (S.yes _ _ e).2.1.1)
  rw [fs, (List.filter_eq_self (p := fun f : Form => f.p.me % 2 = 0)).2 (List.forall_mem_map.2 fun y m => let ⟨_, _, r⟩ := bg.l y m; decide_eq_true (form_ok c r).2.1.2),
    (why_zero (l := [])).2 ⟨nofun, List.forall_mem_cons.2 ⟨vd.2 ⟨tb, st, f⟩, List.forall_mem_map.2 fun u m => let ⟨_, _, e⟩ := all2_l A u m; (S.yes _ _ e).1⟩⟩] at lo
  replace sf : sg = ((vs.map (CoreLeakView.ents s)).map nmL).filter (· != []) := by
    rw [sf, List.map_map]
    exact congrArg _ (List.map_congr_left fun u m => let ⟨_, _, e⟩ := all2_l A u m; congrArg (List.flatMap _) (S.yes _ _ e).2.1.1)
  have so : ∀ p ∈ ks.map ents, (p.map (·.1)).Pairwise (leB P lt) := List.forall_mem_map.2 fun k m =>
    let ⟨_, _, e⟩ := all2_r A k m; leB_of c.dl.ord (pk k (pack?_mem e)).1
  have nd : ((List.flatten bk).map (·.1.m oo P)).Nodup := by
    have q : v.nodes[w.nodes.length]? = some (child w n (linkOn w n bk tb) st) := by rw [a4]; simp
    obtain ⟨_, W⟩ := iv.node _ _ q
    have := (Safe.leds (N := .plain c.law.toSound (by rw [c.d.lay.2.2]; rfl)) ⟨nc_sym lt _, numInj_sym lt, c.d.ok⟩ (List.Subset.refl _) iv _ (List.mem_of_getElem? q)).tN
    replace this : (((child w n (linkOn w n bk tb) st).exec.map (·.head)).map (·.txid)).Nodup := by rw [List.map_map]; exact this
    rw [exec_heads W] at this
    erw [List.reverse_cons, List.flatMap_append, List.map_append, List.flatMap_singleton, heads_eq, List.map_map] at this
    exact (List.nodup_append.1 this).2.1
  refine ⟨_, ev, fun b o => by cases o; rw [lo]; rfl, ?_⟩
  generalize CoreLeakView.lowerEv g s _ = s' at lo
  intro nt
  obtain ⟨N, e0, N1, N2, N3, N4, N5⟩ : ∃ N, s'.t.nodes = s.t.nodes ++ [N] ∧ N.path = w.nodes.length :: n.path ∧ N.ep = n.chain.length / P.E ∧
      N.cls = k ∧ N.sig = (CoreLeakView.cls s tip, N.ep, sg) ∧ N.fs = (vs.map (CoreLeakView.ents s)).flatten.map (·.1) :=
    ⟨_, by rw [lo]; rfl, congrArg _ (S.node tip n t).1, rfl, rfl, rfl, rfl⟩
  have e1 : ∀ a, s'.t.node a = if a = w.nodes.length then N else s.t.node a := fun a => by
    simp only [Tab.node, e0, get_snoc, S.len.2.2]; split <;> rfl
  obtain ⟨st', ch⟩ : ∃ st, Chain oo P HH (bk :: n.chain) st := by
    obtain ⟨_, _, ap, _⟩ := f.app
    obtain ⟨_, ap, _⟩ := Option.map_eq_some_iff.1 ap
    exact ⟨_, (c.node t).2.1.cons (Key.ok_of ap)⟩
  have tl : ∀ {y}, y ∈ s.t.nodes.tail ↔ ∃ j, j + 1 < w.nodes.length ∧ s.t.node (j + 1) = y := by
    simp only [List.mem_iff_getElem?, List.getElem?_tail, Tab.node, ← S.len.2.2]
    exact exists_congr fun j => ⟨fun e => ⟨(List.getElem?_eq_some_iff.1 e).1, by rw [e]; rfl⟩, fun ⟨l, e⟩ => by rw [← e, List.getElem?_eq_getElem l]; rfl⟩
  -- an old block matches the new one iff it has its bodies
  have old : ∀ {j m}, w.nodes[j + 1]? = some m → (Match (s.t.node (j + 1)) (CoreLeakView.cls s tip) sg ∨ rts lt P m.chain = rts lt P (bk :: n.chain)) →
      Match (s.t.node (j + 1)) (CoreLeakView.cls s tip) sg ∧ bodies m.chain = bodies (bk :: n.chain) := fun {j m} a o => by
    have l := (List.getElem?_eq_some_iff.1 a).1
    have bl := c.l.blk _ _ a
    cases e : m.chain with
    | nil => cases (genesis c a).1 e
    | cons b r =>
      obtain ⟨p, m', _, u, rfl, pa, hd, _, _, rm⟩ := parent c a e
      rw [e] at bl o
      obtain ⟨_, _, ⟨L, pl, fs', sg'⟩, sb⟩ := bl
      have pr := c.l.tw.par _ l p (by rw [pa, List.getElem?_cons_succ, ← List.head?_eq_getElem?, hd])
      obtain ⟨cp, ss⟩ : CoreLeakView.cls s p = CoreLeakView.cls s tip ∧ sameSet ((L.flatten.map (·.1)).map fun f => .cm f.chg.id)
          (((vs.map (CoreLeakView.ents s)).flatten.map (·.1)).map fun f => .cm f.chg.id) = true := by
        rcases o with o | o
        · have q := zip_sets o.1.2 o.2
          rw [sg', sf, nmL_flat, nmL_flat] at q
          have k : ∀ {L L'} {B B' : Pack Term}, BG (FM w s) L B → BG (FM w s) L' B' → (∀ x, x ∈ nmL L → x ∈ nmL L') →
              ∀ y ∈ L, AllowedLeakage.Nm.cm y.1.chg.id ∈ (L'.map (·.1)).map fun f => .cm f.chg.id := fun h h' q y m => by
            obtain ⟨_, _, r⟩ := h.l y m
            obtain ⟨f, mf, u⟩ := List.mem_flatMap.1 (q (.cm y.1.chg.id) (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, .tail _ (.head _)⟩))
            exact chg_mem c r h' mf ((List.mem_cons.1 u).resolve_left nofun)
          simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.forall_mem_map]
          exact ⟨pr.symm.trans o.1.1, k (pm_flat pl) bg fun x => (q x).1, k bg (pm_flat pl) fun x => (q x).2⟩
        · injection o with r1 r2
          exact ⟨c.l.tw.back _ _ _ _ u t r2, sib c (pm_flat pl) bg rm
            (ch.room c.d.ok c.law.toSound _ (List.mem_map_of_mem (List.mem_reverse.2 (.head _)))) r1⟩
      have ex := of_decide_eq_true nt
      rw [e0, List.tail_append_of_ne_nil (List.ne_nil_of_length_pos (by have := S.len.2.2; omega))] at ex
      replace ex := (List.pairwise_append.1 ex).2.2 _ (tl.2 ⟨j, l, rfl⟩) N (.head _) (by rw [N4, pr, cp]) (by rw [fs', N5]; exact ss)
      rw [N4, sg', sf] at ex
      obtain ⟨b0, pl0, pp⟩ := pl
      have y := blk_exact c pl0 pm0 (fun p m => sb.1 p (pp.subset m)) so ex
      exact ⟨⟨⟨pr.trans cp, by rw [sg', sf]; exact of_decide_eq_true (Bool.and_eq_true_iff.1 ex).1⟩, by rw [sg', sf]; exact y.2⟩,
        List.cons_eq_cons.2 ⟨sb.2.bodies c.dl.ord bs nd (((pp.symm.map _).filter _).trans ((List.Perm.of_eq y.1).trans ((bp.symm.map _).filter _))), c.l.tw.view _ _ _ _ u t cp⟩⟩
  have kk : (k = w.nodes.length ∧ ∀ (a : Nat) m, w.nodes[a]? = some m → rts lt P m.chain ≠ rts lt P (bk :: n.chain)) ∨
      ∃ (a : Nat), ∃ m, w.nodes[a]? = some m ∧ CoreLeakView.cls s a = k ∧ bodies m.chain = bodies (bk :: n.chain) :=
    tw.imp (fun ⟨p, q⟩ => ⟨p, fun a m u r => by
      cases a with
      | zero => rw [(genesis c u).2 rfl] at r; cases r
      | succ j => exact q _ (tl.2 ⟨j, (List.getElem?_eq_some_iff.1 u).1, rfl⟩) (old u (.inr r)).1⟩) fun ⟨y, my, p, q⟩ => by
      obtain ⟨j, l, rfl⟩ := tl.1 my
      exact ⟨_, _, List.getElem?_eq_getElem l, q.symm, (old (List.getElem?_eq_getElem l) (.inl p)).2⟩
  have nw : ∀ {a : Nat} {m}, w.nodes[a]? = some m → (CoreLeakView.cls s a = k → bodies m.chain = bodies (bk :: n.chain)) ∧
      (rts lt P m.chain = rts lt P (bk :: n.chain) → CoreLeakView.cls s a = k) := fun u => by
    rcases kk with ⟨p, q⟩ | ⟨_, _, u', rfl, q⟩
    · exact ⟨fun e => by have := (S.node _ _ u).2.2.1; omega, fun r => (q _ _ u r).elim⟩
    · exact ⟨fun e => (c.l.tw.view _ _ _ _ u u' e).trans q, fun r => c.l.tw.back _ _ _ _ u u' (r.trans (bodies_rts q).symm)⟩
  have cl : ∀ {a}, a < w.nodes.length → CoreLeakView.cls s' a = CoreLeakView.cls s a := fun l => by rw [CoreLeakView.cls, e1, if_neg (Nat.ne_of_lt l)]; rfl
  have cn : CoreLeakView.cls s' w.nodes.length = k := by rw [CoreLeakView.cls, e1, if_pos rfl, N3]
  have vn : ∀ {a : Nat} {m}, v.nodes[a]? = some m → (CoreLeakView.cls s' a = k ∧ m.chain = bk :: n.chain) ∨
      w.nodes[a]? = some m ∧ CoreLeakView.cls s' a = CoreLeakView.cls s a := fun e => by
    rw [a4, get_snoc] at e
    split at e
    · cases e; exact .inl ⟨‹_ = _› ▸ cn, rfl⟩
    · exact .inr ⟨e, cl (List.getElem?_eq_some_iff.1 e).1⟩
  refine ⟨.inl ?_, fun τ' x => ?_⟩
  · rw [cn]
    rcases kk with ⟨p, _⟩ | ⟨a, m, u, rfl, q⟩
    · rw [p]
    · have l : m.chain.length = n.chain.length + 1 :=
        (List.length_map _).symm.trans ((congrArg List.length q).trans (List.length_map _))
      have := (S.node a m u).2.2.2
      rw [anc, anc, u, Option.bind_some, (arch_bodies c.d.ok (c.node u).2.1 ch q).2, l] at this
      rw [anc, anc, a4, List.getElem?_append_left (S.node a m u).2.2.1, List.getElem?_concat_length, this]; rfl
  have ml : BG (fun (y : Acct × Nt × Nat) (z : Acct × Note Term × Nat) => NM w s y.2.1 z.2.1 ∧ y.1 = z.1 ∧ y.2.2 = z.2.2) _ _ :=
    BG.fmap (f := fun n => n.key.map (·, n, w.nodes.length)) (g := fun m => (acctOf (cD lt P two Kc) EE m.pk).map (·, m, w.nodes.length))
      (bg.flat fun _ _ => fm_made c.sim.p c.uq) fun a b r => by
        rw [(c.uq.key a b r).1]; cases a.key; exact .nil; exact .cons ⟨r, rfl, rfl⟩ .nil
  replace a5 := a5.trans (congrArg (fun l => w.inbox ++ List.filterMap _ l) ((congrArg _ (heads_eq _)).trans (List.flatMap_map ..)))
  have b5 := (congrArg (·.t.inbox) lo).trans (congrArg (fun l => s.t.inbox ++ List.filterMap _ l) (List.flatMap_map ..))
  have b3 : s'.t.credits = s.t.credits := by rw [lo]; rfl
  refine ⟨fun a m e => ?_, ?_, ?_, ⟨fun a l p e => ?_, fun a b m m' p q e => ?_, fun a b m m' p q e => ?_⟩, fun u z y m => ?_⟩
  · rw [a4, get_snoc] at e; rw [e1]
    split at e
    · cases e; rw [if_pos ‹_›]
      have : BG (PM v s') _ bk := ⟨_, all2_imp pm0 fun _ _ => PM.mono x, bp.symm⟩
      exact ⟨N2, ⟨_, this, N5⟩, ⟨_, this, N5, by rw [N4]; exact sf⟩, fun p m => so p (bp.subset m), bs⟩
    · rw [if_neg ‹_›]; exact (c.l.blk a m e).mono x
  · rw [a3, b3]
    exact ⟨fun y m => let ⟨n, k, p, q⟩ := c.l.cr.1 y m; ⟨n, k, x.nm _ _ p, q⟩, fun y m => let ⟨n, p, q⟩ := c.l.cr.2 y m; ⟨n, x.nm _ _ p, q⟩⟩
  · rw [a5, b5]
    refine ⟨all_app (fun y m => let ⟨n, p, q⟩ := c.l.bx.1 y m; ⟨n, x.nm _ _ p, List.mem_append_left _ q⟩) fun y m => ?_,
      all_app (fun y m => let ⟨n, p, q⟩ := c.l.bx.2 y m; ⟨n, x.nm _ _ p, List.mem_append_left _ q⟩) fun y m => ?_⟩
    · obtain ⟨z, q, p, r, u⟩ := ml.l y m; exact ⟨_, x.nm _ _ p, List.mem_append_right _ (by rw [r, u]; exact q)⟩
    · obtain ⟨z, q, p, r, u⟩ := ml.r y m; exact ⟨_, x.nm _ _ p, List.mem_append_right _ (by rw [← r, ← u]; exact q)⟩
  · rw [e1] at e ⊢
    split at e
    · obtain ⟨_, W⟩ := c.inv.node tip n t
      rw [N1, List.getElem?_cons_succ, ← List.head?_eq_getElem?, W.head] at e
      cases e; rw [if_pos ‹_›, N4, cl (List.getElem?_eq_some_iff.1 t).1]
    · have l : a < w.nodes.length := by rw [a4, List.length_append, List.length_singleton] at l; omega
      have k := S.node a _ (List.getElem?_eq_getElem l)
      rw [if_neg ‹_›, cl (k.2.1.up 1 p (k.1 ▸ e)).1]; exact c.l.tw.par a l p e
  · rcases vn p with ⟨p1, p2⟩ | ⟨p2, p1⟩ <;> rcases vn q with ⟨q1, q2⟩ | ⟨q2, q1⟩ <;> rw [p1, q1] at e
    · rw [p2, q2]
    · rw [p2]; exact ((nw q2).1 e.symm).symm
    · rw [q2]; exact (nw p2).1 e
    · exact c.l.tw.view _ _ _ _ p2 q2 e
  · rcases vn p with ⟨p1, p2⟩ | ⟨p2, p1⟩ <;> rcases vn q with ⟨q1, q2⟩ | ⟨q2, q1⟩ <;> rw [p1, q1]
    · rw [p2] at e; exact ((nw q2).2 e.symm).symm
    · rw [q2] at e; exact (nw p2).2 e
    · exact c.l.tw.back _ _ _ _ p2 q2 e
  · rw [lo] at z m
    obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 fun e => S.no u e z
    obtain ⟨_, _, _, _, _, _, _, _, _, a⟩ := BG.l (S.yes _ _ e).2.1.2.2.2.2 y m
    obtain ⟨_, p, _⟩ := Option.bind_eq_some_iff.1 a
    rw [Ix, (x.node _ _ p).2, cl (List.getElem?_eq_some_iff.1 p).1]; exact c.l.idx u z y m
end LedgerRules.Priv.DeliverySim
#print axioms LedgerRules.Priv.DeliverySim.v_mine
