import LedgerRules.DeliveryClosedPlans
/-! Active runs with deliveries: the class and PostAnswers.Obeys. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.DeliveryRuns
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim LedgerRules.Criterion.CoalitionObjects
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
local notation "All2" => LedgerRules.Priv.All2
local notation "Cl" => LedgerRules.Priv.DeliverySim.Cl
local notation "Built" => LedgerRules.ChainCircuits.Built
/-- nameOk, or delivered before -/
def nameD (s : CoreLeakView.S) (n : INote) : Bool := nameOk n || s.t.got.any (·.1.id = n.id)
def obD (g : CoreLeakView.Dial) (s : CoreLeakView.S) : Ev → Bool
  | e@(.block b _ _ _ fs _ true) => CoreLeakView.cls (CoreLeakView.lowerEv g s e) b == b && fs.all fun f => (f.ins ++ f.outs ++ f.chg).all (nameD s)
  | e => obE g s e
/-- its part on names -/
def obM (s : CoreLeakView.S) : Ev → Bool | .block _ _ _ _ fs _ true => fs.all fun f => (f.ins ++ f.outs ++ f.chg).all (nameD s) | _ => true
theorem obM_of {e} (h : obD g s e = true) : obM s e = true := by unfold obM; split; exact (Bool.and_eq_true_iff.1 h).2; rfl
def obw (g : CoreLeakView.Dial) : List Ev → Bool | [] => true | e :: l => obD g (CoreLeakView.run g l.reverse) e && obw g l
def inDlv (g : CoreLeakView.Dial) (x : List Ev) : Bool := PostAnswers.actd g x.reverse && PostAnswers.calm g x.reverse && obw g x.reverse && CoreLeakView.agrees g x
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c}
theorem named : ∀ (ys : List (Name c)) (w : World c), ∀ y ∈ ys, ∃ z ∈ (w.nameS ys).names, z.nid = y.nid
  | x :: ys, w, y, m => (List.mem_cons.1 m).elim (fun e => by
      obtain ⟨z, a, b, _⟩ := (PostAnswers.nx_one (w := w) x).2; obtain ⟨i, q⟩ := List.getElem?_of_mem a; obtain ⟨u, p, t, _⟩ := (PostAnswers.nx_nameS ys (w.nameS [x])).1 i z q
      exact ⟨u, List.mem_of_getElem? p, e ▸ t.trans b⟩) (named ys (w.nameS [x]) y)
theorem nm_id (x) : (nmS E w x).id = w.names.findIdx (·.nid == x.1) ∧ (nmS E w x).value = x.2 := by unfold nmS; dsimp only; split <;> exact ⟨rfl, rfl⟩
theorem block_forms {G tip b tab held vs hon} (i : Inv E w G) (e : addBlock E w tip b tab held vs hon = v) : v.nodes = w.nodes ∨ ∃ n ep fm,
    v.nodes = w.nodes ++ [n] ∧ v.ev = .block w.nodes.length tip ep vs fm hon true :: w.ev ∧ (v.plans = w.plans ∧ v.got = w.got) ∧
    (fresh n).map (·.head) = (c.txs b).map c.head ∧ (∀ f ∈ fm, ∃ x ∈ fresh n, IFm E w v f x) ∧
    ∀ x ∈ fresh n, x.epoch = ep ∧ (∃ f ∈ fm, IFm E w v f x) ∧ (∀ m ∈ x.mv.ins, Noted v (c.nid m)) ∧
      ∀ z ∈ x.made, ∃ y ∈ v.names, y.nid = z.1 := by
  unfold addBlock at e; split at e
  · exact .inl (e ▸ rfl)
  rename_i n' tb ss x
  replace x := (LedgerRules.ite_some x).2
  obtain ⟨n, a, x⟩ := bind_some x; obtain ⟨⟨st, fs, ss'⟩, ap, x⟩ := bind_some x; obtain ⟨tb', -, x⟩ := bind_some x; obtain ⟨_, -, x⟩ := bind_some x
  cases x
  obtain ⟨ls, W⟩ := i.node tip n a; have l := (List.getElem?_eq_some_iff.1 a).1
  dsimp only at e
  generalize hx : List.map (fun t => (⟨c.head t, c.moves b (look tb) t, w.nodes.length, nextEpoch c n, (planOf w (c.head t).txid).isSome⟩ : Exec c)) (c.txs b) = xs at e
  have fr : ∀ q : Exec c → Bool, (∀ y, q y = true ↔ y.node = w.nodes.length) → (n.exec ++ xs).filter q = xs := fun q h => by
    rw [List.filter_append, List.filter_eq_nil_iff.2 fun y m => by have := W.node_le y m; rw [h]; omega,
      List.filter_eq_self.2 fun y m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 (hx ▸ m); exact (h _).2 rfl, List.nil_append]
  rw [fr _ (by simp)] at e
  generalize hw : World.nameChg w _ = w1 at e
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ nameChg_eq ..
  subst e
  refine .inr ⟨_, _, _, rfl, rfl, ⟨rfl, rfl⟩, ?_⟩
  rw [show fresh ⟨_ :: _, _, _, n.exec ++ xs, _⟩ = xs from fr _ fun y => beq_iff_eq.trans ⟨fun e => (Option.some.inj e).symm, fun e => congrArg some e.symm⟩]
  refine ⟨by rw [← hx, List.map_map]; rfl, fun f m => ?_, fun x m => ⟨?_, ?_, fun k q => noted _ (.inl (noted _ (.inr ⟨_,
    List.mem_map_of_mem (List.mem_append_left _ (List.mem_flatMap.2 ⟨x, m, q⟩)), rfl, rfl⟩))),
    fun z q => named _ _ ⟨z.1, none, none, none⟩ (List.mem_flatMap.2 ⟨x, m, List.mem_map_of_mem q⟩)⟩⟩
  · obtain ⟨y, q, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 m)
    exact ⟨y.1.1, (List.of_mem_zip (List.fst_mem_of_mem_zipIdx q)).1, rfl, rfl, fun z => by simp only [show planOf _ _ = none from z]; exact ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 (hx ▸ m); rfl
  · obtain ⟨j, q⟩ := List.mem_iff_getElem?.1 m
    have q' := List.getElem?_eq_getElem (show j < (c.txs b).length by have := (List.getElem?_eq_some_iff.1 q).1; rw [← hx] at this; simpa using this)
    exact ⟨_, List.mem_mergeSort.2 (List.mem_map_of_mem (a := ((x, _), j)) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_zip_eq_some.2 ⟨q, q'⟩))),
      rfl, rfl, fun z => by simp only [show planOf _ _ = none from z]; exact ⟨rfl, rfl, rfl⟩⟩
end
namespace Cw
variable (c : Cw accts roles g w s τ G) (r : Refs v) (p : v.plans = w.plans ∧ v.got = w.got)
include c r p
theorem ext_cases (nx : PostAnswers.NX w.names v.names) {x} (k : nameD s (nmS EE v x) = true) : (∃ m, NM w s (CoreLeakView.ext s (nmS EE v x)) m ∧ m.cm oo = x.1) ∨
    (CoreLeakView.ext s (nmS EE v x)).id % 2 = 1 ∧ (CoreLeakView.ext s (nmS EE v x)).key = none ∧ (nmS EE v x).owner = none ∧
      (CoreLeakView.ext s (nmS EE v x)).id = 2 * (nmS EE v x).id + 1 ∧ (CoreLeakView.ext s (nmS EE v x)).v = (nmS EE v x).value := by
  unfold CoreLeakView.ext; split
  · rename_i i _ a _
    obtain ⟨y, m, e, q⟩ := nm_ref a; obtain ⟨n, u, t⟩ := r y m i q
    have u : noteAt w i = some n := by rw [← u]; unfold noteAt World.plan?; rw [p.1, p.2]
    exact .inl ⟨n, ⟨i, Prod.ext rfl (by rw [c.sim.p.ref, u]; rfl), u⟩, t.trans e⟩
  · rename_i a
    dsimp only; cases fd : s.t.got.find? (·.1.id = (nmS EE v x).id) with
    | some y =>
      obtain ⟨i, q⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some fd); obtain ⟨n, b, ⟨z, z1, z2, _⟩, _⟩ := all2_at c.gi.at_ i y q
      obtain ⟨u, u1, u2, _⟩ := nx.1 _ z z1; have fy := List.find?_some fd; rw [of_decide_eq_true fy, (nm_id x).1] at u1
      exact .inl ⟨n, ⟨.got i, PassiveNames.ref_got.2 ⟨y, q, rfl⟩, b⟩, z2.symm.trans (u2.symm.trans (nm_at u1).2)⟩
    | none =>
      rw [nameD, List.any_eq_false.2 (List.find?_eq_none.1 fd), Bool.or_false] at k
      simp only [nameOk, Bool.or_eq_true, Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at k
      obtain ⟨k1, k2⟩ := k.resolve_left fun ⟨⟨_, u⟩, _, t⟩ => a _ _ u t
      simp only [k2, Option.map_none, Option.filter_none]
      exact .inr ⟨Nat.mul_add_mod .., k1, k1, trivial, rfl⟩
theorem fx_host (nx : PostAnswers.NX w.names v.names) {G'} (iv : Inv EE v G') {f x b i y} (h : IFm EE w v f x) (pl : f.plan = none) (k : (f.ins ++ f.outs ++ f.chg).all (nameD s) = true)
    (nt : ∀ m ∈ x.mv.ins, Noted v (Note.cm oo m)) (nd : ∀ z ∈ x.made, ∃ y ∈ v.names, y.nid = z.1) (ch : x.mv.chg = [y]) : FX accts roles w s v.names (hostF s b f i) x := by
  obtain ⟨e1, e2, e3⟩ := h.2.2 pl
  simp only [e1, e2, e3, List.all_append, Bool.and_eq_true, List.all_eq_true, List.forall_mem_map] at k
  have mem : ∀ t n, (∃ a ∈ (hostF s b f i).p.acts, a.spend = t ∧ a.n = n) ↔ (t = true ∧ ∃ m ∈ x.mv.ins, CoreLeakView.ext s (nm EE v m) = n) ∨
      t = false ∧ ∃ m ∈ x.mv.outs, CoreLeakView.ext s (nmS EE v m) = n := fun t n => by
    have : ∀ l : List (Bool × INote), (∃ a ∈ l.zipIdx, a.1.1 = t ∧ CoreLeakView.ext s a.1.2 = n) ↔ ∃ a ∈ l, a.1 = t ∧ CoreLeakView.ext s a.2 = n := fun l => by
      conv => rhs; rw [← List.zipIdx_map_fst 0 l]
      simp only [List.mem_map, exists_exists_and_eq_and]
    simp only [hostF, List.mem_map, exists_exists_and_eq_and, this, e1, e2]
    cases t <;> simp
  have tg : ∀ z ∈ x.made, nameD s (nmS EE v z) = true → (∃ (j : Nat) (u : _), (CoreLeakView.ext s (nmS EE v z)).id = 2 * j + 1 ∧ v.names[j]? = some u ∧ u.nid ∈ x.made.map (·.1)) ∨
      ∃ k m, NM w s k m ∧ k.id = (CoreLeakView.ext s (nmS EE v z)).id ∧ m.cm oo ∈ x.made.map (·.1) := fun z m o =>
    (c.ext_cases r p nx o).symm.imp (fun t => by
      have a := List.getElem?_eq_getElem (List.findIdx_lt_length.2 (show ∃ y ∈ v.names, (y.nid == z.1) = true by simpa using nd z m))
      exact ⟨_, _, (nm_id z).1 ▸ t.2.2.2.1, a, (nm_at a).2.symm ▸ List.mem_map_of_mem m⟩) fun ⟨n, a, q⟩ => ⟨_, n, a, rfl, q ▸ List.mem_map_of_mem m⟩
  refine ⟨fun j m => ?_, fun a m q => ?_, fun m q => ?_⟩
  · rw [tags_eq] at m
    rcases List.mem_cons.1 m with m | m
    · cases m; simp only [hostF, e3, ch]; exact tg y (List.mem_append_right _ (ch ▸ .head _)) (k.2 y (ch ▸ .head _))
    · obtain ⟨a, ma, m⟩ := List.mem_flatMap.1 m
      cases q : a.spend <;> simp [nm0, nm1, q] at m
      obtain ⟨_, z, u, t⟩ := ((mem _ _).1 ⟨a, ma, q, rfl⟩).resolve_left nofun
      rw [m, ← t]; exact tg z (List.mem_append_left _ u) (k.1.2 z u)
  · obtain ⟨_, z, u, t⟩ := ((mem _ _).1 ⟨a, m, q, rfl⟩).resolve_right nofun
    rw [← t]; exact (c.ext_cases r p nx (k.1.1 z u)).symm.imp (·.2.1) fun ⟨n, a, q⟩ => ⟨z, u, Key.cm_inj q ▸ a⟩
  · refine (c.ext_cases r p nx (k.1.1 m q)).symm.imp (fun z => ?_) fun ⟨n, a, t⟩ => ?_
    · obtain ⟨y, my, n, a, b, o⟩ := nm_owner (E := EE) (x := sv m) (nt m q)
      cases Key.cm_inj (((iv.name y my).nid n b).trans a); exact o.symm.trans z.2.2.1
    · obtain ⟨y, my, u, t'⟩ := (mem _ _).2 (.inl ⟨rfl, m, q, rfl⟩)
      exact ⟨y, my, u, t' ▸ Key.cm_inj t ▸ a⟩
omit p in
/-- the forms of a new block -/
theorem blks_add {G' tip b tab held vs hon} (iv : Inv EE v G') (L : Blks accts roles w s) (e : addBlock EE w tip b tab held vs hon = v)
    (hb : hon = true → ∃ ks, vs.mapM w.pack? = some ks ∧ List.Perm b (ks.map (·.pack))) {ev} (q : v.ev = ev :: w.ev) (ob : obM s ev = true)
    (x : DeliverySim.Ext w s τ v (CoreLeakView.lowerEv g s ev) τ') : v.nodes = w.nodes ∨ Blks accts roles v (CoreLeakView.lowerEv g s ev) := by
  refine (block_forms c.inv e).imp_right fun ⟨n, ep, fm, a1, a2, p, hd, f1, f2⟩ => ?_
  cases q.symm.trans a2
  have nx : PostAnswers.NX w.names v.names := e ▸ PostAnswers.ng_block.1.1
  obtain ⟨_, _, _, lo⟩ := low_node (g := g) (s := s) w.nodes.length tip ep vs fm hon
  have mn : n ∈ v.nodes := a1 ▸ List.mem_append_right _ (.head _)
  have hon : ∀ {r y z} e, z ∈ fresh n → Cl w r y → y.id = some z.head.txid → FX accts roles w s v.names (CoreLeakView.formOf s r e z.head.fee) z := fun e m cl t =>
    c.fx_plan cl (plan_mv c.d c.dl iv mn (List.mem_filter.1 m).1 (by rw [← cl.1]; unfold World.plan?; rw [p.1]) t) e
  generalize hf : fsOf .. = fs at lo
  have key : (∀ f ∈ fs, ∃ z ∈ fresh n, FX accts roles w s v.names f z) ∧ ∀ z ∈ fresh n, ∃ f ∈ fs, FX accts roles w s v.names f z := by
    subst hf; unfold fsOf; split <;> rename_i pu
    · obtain ⟨h1, pu⟩ := Bool.and_eq_true_iff.1 pu; obtain ⟨ks, mk, bp⟩ := hb h1
      have A := PostAnswers.all2_and (Q := fun u => (s.t.pack u).1.own = []) (all2_mapM mk) (by simpa using pu)
      have pm : BG (FM w s) (vs.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten := BG.flat ⟨_, A, .refl _⟩ fun _ _ e => (c.sim.k.yes _ _ e.1 e.2).2.1.2.2.2.2
      replace pm := pm.perm bp.symm.flatten
      have fs : (vs.map fun u => (s.t.pack u).1).flatMap (·.forms) = (vs.flatMap (CoreLeakView.ents s)).map (·.1) := by
        rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
        exact congrArg _ (List.map_congr_left fun u m => let ⟨_, _, e⟩ := all2_l A u m; (c.sim.k.yes _ _ e.1 e.2).2.1.1)
      have one : ∀ {y t z}, FM w s y t → z ∈ fresh n → z.head = (cD lt P two Kc).head t.1 → FX accts roles w s v.names y.1 z := fun ⟨r, u, _, cl, _, f, k, _⟩ m t => by
        rw [f, ← k.hd.2.1]; have := hon (r := r) (Form.e (Prod.fst ‹_›)) m cl (by rw [t, (c.sim.p.yes r u cl.1).id, ite_eq_left cl.2, ← k.hd.1]; rfl)
        rw [t] at this; exact this
      rw [fs]
      refine ⟨List.forall_mem_map.2 fun y m => ?_, fun z m => ?_⟩
      · obtain ⟨t, mt, f⟩ := pm.l y m
        obtain ⟨z, mz, u⟩ := List.mem_map.1 (hd ▸ List.mem_map_of_mem (f := (cD lt P two Kc).head) (List.mem_map_of_mem (f := Prod.fst) mt))
        exact ⟨z, mz, one f mz u⟩
      · obtain ⟨_, m1, u⟩ := List.mem_map.1 (hd ▸ List.mem_map_of_mem m); obtain ⟨t, mt, rfl⟩ := List.mem_map.1 m1
        obtain ⟨y, my, f⟩ := pm.r t mt
        exact ⟨_, List.mem_map_of_mem my, one f m u.symm⟩
    · have one : ∀ {f z} i, f ∈ fm → z ∈ fresh n → IFm EE w v f z → FX accts roles w s v.names (formI s w.nodes.length (f, i)) z := fun i mf m h => by
        unfold formI; split <;> rename_i pl
        · obtain ⟨y, a, t⟩ := planOf_some (h.1.symm.trans pl); exact h.2.1 ▸ hon _ m ⟨a, c.inv.closed a t⟩ t
        · obtain ⟨z, _, _, t, _⟩ := Safe.linked (N := slot c.dl c.d) (cx c.d _) (List.Subset.refl _) iv n mn _ (List.mem_filter.1 m).1
          exact c.fx_host r p nx iv h pl (List.all_eq_true.1 ob _ mf) (f2 _ m).2.2.1 (f2 _ m).2.2.2 (by rw [t]; rfl)
      refine ⟨List.forall_mem_map.2 fun y m => ?_, fun z m => ?_⟩
      · have mf := List.fst_mem_of_mem_zipIdx m; exact let ⟨z, mz, h⟩ := f1 _ mf; ⟨z, mz, one _ mf mz h⟩
      · obtain ⟨f, mf, h⟩ := (f2 z m).2.1; obtain ⟨i, t⟩ := List.mem_iff_getElem?.1 mf
        exact ⟨_, List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.2 (show fm[(f, i).2]? = some (f, i).1 from t)), one i mf m h⟩
  intro a k t
  rw [a1] at t; rw [Tab.node, lo, DeliverySim.get_snoc, c.sim.k.len.2.2]
  rcases LedgerRules.get_snoc t with t | ⟨rfl, rfl⟩
  · rw [ite_eq_right (Nat.ne_of_lt (List.getElem?_eq_some_iff.1 t).1)]
    exact ⟨fun f m => let ⟨z, u, o, y⟩ := (L a k t).1 f m; ⟨z, u, o, y.mono x nx⟩, fun z m => let ⟨f, u, y⟩ := (L a k t).2 z m; ⟨f, u, y.mono x nx⟩⟩
  · rw [ite_eq_left rfl]
    exact ⟨fun f m => let ⟨z, u, y⟩ := key.1 f m; ⟨z, u, (f2 z u).1, y.mono x .refl⟩, fun z m => let ⟨f, u, y⟩ := key.2 z m; ⟨f, u, y.mono x .refl⟩⟩
omit r p
theorem same_pack {a b ka kb} (p : BG (FM w s) a ka) (q : BG (FM w s) b kb) (sa : ka.Pairwise (leE P lt)) (sb : kb.Pairwise (leE P lt))
    (inj : ∀ y ∈ a, ∀ z ∈ a ++ b, CoreLeakView.same y.1 z.1 = true → CoreLeakView.ht s y.2 = CoreLeakView.ht s z.2 → y.2 = z.2) :
    CoreLeakView.samePack a b = (dPack ka == dPack kb) := by
  have len : ∀ {a ka}, BG (FM w s) a ka → a.length = ka.length := fun ⟨_, u, v⟩ => (DeliverySim.all2_len u).trans v.length_eq
  have cnt : ∀ {y e l k}, y ∈ a → FM w s y e → BG (FM w s) l k → l ⊆ a ++ b → l.countP (fun z => CoreLeakView.same y.1 z.1 && y.2 = z.2) = k.count e := fun {y e _ _} m f ⟨_, u, t⟩ o => by
    rw [List.count, List.countP_eq_length_filter, List.countP_eq_length_filter]
    obtain ⟨_, u, t⟩ := BG.filter (R := fun z e => FM w s z e ∧ z ∈ a ++ b) ⟨_, PostAnswers.all2_and u o, t⟩ fun z e' ⟨f', mz⟩ => show
        (CoreLeakView.same y.1 z.1 && decide (y.2 = z.2)) = (e' == e) by
      have i := inj _ m z mz
      rw [DeliverySim.same_iff c.sim.p c.uq f f'] at i ⊢; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at i ⊢
      obtain ⟨_, _, _, _, _, _, _, p⟩ := f; obtain ⟨_, _, _, _, _, _, _, q⟩ := f'
      exact ⟨fun u => Prod.ext u.1 (Option.some.inj (q.symm.trans (u.2 ▸ p))), fun u => ⟨u ▸ rfl, i (u ▸ rfl)
        ((PostAnswers.anc_hgt c.sim.k p).symm.trans (u ▸ PostAnswers.anc_hgt c.sim.k q))⟩⟩
    exact (DeliverySim.all2_len u).trans t.length_eq
  rw [Bool.eq_iff_iff, beq_iff_eq, Laws.pack, CoreLeakView.samePack, len p, len q]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨fun ⟨l, k⟩ => List.Perm.eq_of_pairwise (fun x y _ _ u t => (Laws.ent x y).1 (Doc.cons.inj (dcmp_eq (a := kS (symOps lt) P x) (b := kS (symOps lt) P y) c.dl.ord ?_)).2) sa sb
    ((List.subperm_ext_iff.2 fun e m => ?_).perm_of_length_le (Nat.le_of_eq l.symm)), fun e => ⟨e ▸ rfl, fun y m => ?_⟩⟩
  · unfold leE at u t; rw [dcmp_swap c.dl.ord] at t
    generalize Doc.cmp lt (kS (symOps lt) P x) (kS (symOps lt) P y) = z at u t; revert u t; cases z <;> decide
  · obtain ⟨y, my, f⟩ := p.r e m; rw [← cnt my f p (List.subset_append_left ..), ← cnt my f q (List.subset_append_right ..)]; exact Nat.le_of_eq (k y my)
  · obtain ⟨_, _, f⟩ := p.l y m; rw [cnt m f p (List.subset_append_left ..), cnt m f q (List.subset_append_right ..), e]
theorem ob_agg (sr : Srt w) {a tip op args e} (h : step EE w (.agg a tip op args) = some v) (ev : v.ev = e :: w.ev) (ac : PostAnswers.actD s e = true)
    (ob : obD g s e = true) : DeliverySim.Obey g w s v (CoreLeakView.lowerEv g s e) (.agg a tip op args) := by
  obtain ⟨c0, rfl⟩ : ∃ c, e = .agg w.packs.length a tip op args c := by
    obtain ⟨_, _, st⟩ := bind_some h; obtain ⟨_, _, st⟩ := bind_some st; cases st; exact ⟨_, (List.head_eq_of_cons_eq ev).symm⟩
  have ow : ∀ u ∈ args, (s.t.pack u).1.own = [] := by simpa [PostAnswers.actD, PostAnswers.actE] using ac
  replace ob : obE g s _ = true := ob
  have K := c.sim.k
  have nt : args.any w.taint.contains = false := by simpa using fun u m => (K.t.2 u).2 (ow u m)
  simp only [step, nt, Bool.false_eq_true, ite_false, List.nil_append] at h
  obtain ⟨n, t, st⟩ := bind_some h; obtain ⟨_, _, st⟩ := bind_some st
  generalize hr : (bind (List.mapM _ args) _ : Option (PackRec _)) = res at st
  cases st; cases ev
  intro z hz u mu k' hk
  obtain rfl : res = some z := by simpa [World.pack?, World.emit] using hz
  obtain ⟨no, lo⟩ := PostAnswers.low_agg (g := g) w.packs.length a tip op args true ow
  erw [lo, PostAnswers.ents_new K]
  obtain ⟨ks, mk, hr⟩ := bind_some hr
  obtain ⟨an, ha, k0, sp', gg, z1, z2, z3⟩ : ∃ an, (∀ d, op = .lift d → n.path[d]? = some an) ∧ ∃ k0 sp, agg (symOps lt) P (DeliverySim.ar n) op (ks.map (·.pack)) = some (k0, sp) ∧
      z.pack = Doc.sortOn lt (kS (symOps lt) P) k0 ∧ z.oks = oksIn z.pack ((if op == .merge then ks else ks.take 1).flatMap (·.oks)) ∧ z.rel = ((ks.find? fun x => dPack x.pack == dPack z.pack).map (·.rel)).getD w.t := by
    cases op <;> (obtain ⟨an, ha, hr⟩ := bind_some hr; obtain ⟨⟨k, sp⟩, gg, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr
                  obtain ⟨cl, _, hr⟩ := bind_some hr; cases hr; obtain ⟨⟨k0, sp'⟩, g2, e⟩ := Option.map_eq_some_iff.1 gg; cases e
                  exact ⟨an, fun d e => by cases e <;> exact ha, _, _, g2, rfl, rfl, rfl⟩)
  clear hr
  have B : All2 (fun u k => w.pack? u = some k ∧ (s.t.pack u).1.own = []) args ks := PostAnswers.all2_and (all2_mapM mk) ow
  have pm : ∀ {u k}, w.pack? u = some k ∧ (s.t.pack u).1.own = [] → BG (FM w s) (CoreLeakView.ents s u) k.pack := fun e => (K.yes _ _ e.1 e.2).2.1.2.2.2.2
  have fl : ∀ {l : List Nat} {ks}, All2 (fun u k => w.pack? u = some k ∧ (s.t.pack u).1.own = []) l ks → BG (FM w s) (l.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten :=
    fun A => BG.flat ⟨_, A, .refl _⟩ fun _ _ => pm
  have main : BG (FM w s) (aggL s tip op args) k0 ∧ ∀ y ∈ k0, ∃ k ∈ ks, ∃ y' ∈ (show Pack Term from k.pack), y'.1 = y.1 := by
    cases op with
    | merge =>
      simp only [agg] at gg; split at gg <;> cases gg
      exact ⟨fl B, fun y m => by obtain ⟨l, u, m⟩ := List.mem_flatten.1 m; obtain ⟨k, u', rfl⟩ := List.mem_map.1 u; exact ⟨k, u', y, m, rfl⟩⟩
    | cut =>
      cases B with
      | nil => cases gg
      | cons p B =>
        cases gg
        refine ⟨(pm p).filter fun y e f => congrArg not ?_, fun y m => ⟨_, .head _, y, (List.mem_filter.1 m).1, rfl⟩⟩
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        exact ⟨fun ⟨y', u, q⟩ => let ⟨e', u', f'⟩ := (fl B).l y' u; ⟨e', u', DeliverySim.same_iff c.sim.p c.uq f f' ▸ q⟩,
          fun ⟨e', u', q⟩ => let ⟨y', u, f'⟩ := (fl B).r e' u'; ⟨y', u, (DeliverySim.same_iff c.sim.p c.uq f f').trans q⟩⟩
    | lift d =>
      rcases B with _ | ⟨p, _ | _⟩ <;> try cases gg
      obtain ⟨y, e, gg⟩ := bind_some gg; obtain ⟨_, _, gg⟩ := bind_some gg; cases gg
      have N := K.node tip n t; have vl : (arch (symOps lt) P (hGap P two Kc) n.chain).views.length = n.chain.length := N.2.1.len.2.1
      rw [vl] at e ⊢; have q := PostAnswers.anc_at K t (ha d rfl) e
      refine ⟨?_, fun y m => by obtain ⟨y', u, rfl⟩ := List.mem_map.1 m; exact ⟨_, .head _, y', u, rfl⟩⟩
      simp only [aggL, N.1, List.getD_eq_getElem?_getD, ha d rfl, Option.getD_some]
      exact (pm p).map fun _ _ ⟨r, x, st, c, i, f, pv, _⟩ => ⟨r, x, st, c, i, f, pv, q.2.2.2 ▸ q.1⟩
  refine c.same_pack (pm ⟨hk, ow u mu⟩) (main.1.perm (z1 ▸ (List.mergeSort_perm _ _).symm)) (sr u k' hk ((K.t.2 u).2 (ow u mu)))
    (z1 ▸ sort_leE c.dl.ord k0) fun y my x mx e1 e2 => ?_
  simpa [e1, e2] using List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 ob u mu) y my) x mx
theorem obey (L : Blks accts roles w s) (sr : Srt w) {m e} (h : step EE w m = some v) (ev : v.ev = e :: w.ev) (ac : PostAnswers.actD s e = true)
    (ob : obD g s e = true) : PostAnswers.Obey g w s v (CoreLeakView.lowerEv g s e) m := by
  have blk : anc v (CoreLeakView.cls (CoreLeakView.lowerEv g s e) w.nodes.length) = anc v w.nodes.length ∨ v.nodes.length = w.nodes.length := by
    rcases step_cases h with ⟨_, _, _, _, _, _, q, _⟩ | ⟨q, _⟩
    · refine (block_forms c.inv q).symm.imp (fun ⟨_, _, _, _, t, _⟩ => ?_) (congrArg _)
      cases ev.symm.trans t; rw [beq_iff_eq.1 (Bool.and_eq_true_iff.1 ob).1]
    · exact .inr (congrArg _ q)
  cases m with
  | mine | forge => exact blk
  | agg => exact c.ob_agg sr h ev ac ob
  | job r tip fee d ro =>
    intro n a x t p cl
    simp only [step, t, p, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at h
    obtain rfl : e = .job r tip fee a ro := by subst h; exact (List.head_eq_of_cons_eq ev).symm
    exact c.provable_iff L cl t p fun y m q => by simpa [q] using List.all_eq_true.1 ob y m
  | ask a i =>
    intro n m t q k
    simp only [step, t, q, Option.filter_some, k, ite_true, Option.bind_eq_bind, Option.bind_some, pure] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; cases h; cases ev
    exact (c.born L t ⟨i, Prod.ext rfl (by rw [c.sim.p.ref, q]; rfl), q⟩ (bne_iff_ne.1 ob)).2
  | _ => trivial
theorem ht (t) : CoreLeakView.ht s t < 2 ^ 62 := by
  cases e : w.nodes[t]? with
  | none => rw [CoreLeakView.ht, Tab.node, List.getElem?_eq_none (c.sim.k.len.2.2 ▸ List.getElem?_eq_none_iff.1 e)]; decide
  | some n =>
    have := (c.node e).2.2; have := Nat.pow_le_pow_right (n := 2) (by decide) c.d.ok.d.2
    omega
end Cw
variable (accts roles g w) in
/-- what the proof keeps beside Sim -/
structure Kept : Prop where
  blks : Blks accts roles w (CoreLeakView.run g w.ev.reverse)
  refs : Refs w
  srt : Srt w
  xp : ∀ a ∈ (CoreLeakView.run g w.ev.reverse).aux, a.xp < 2 ^ 62
  gv : ∀ m ∈ (show List (Note Term) from w.got), m.v ≤ P.MAX
theorem kept_start : Kept accts roles g (World.start (cD lt P two Kc)) :=
  ⟨fun a n e => by cases a <;> cases e; exact ⟨nofun, nofun⟩, nofun, fun u k e => (by cases u <;> cases e), nofun, nofun⟩
/-- the value cap is at the floor of the parameters or above -/
class _root_.LedgerRules.Criterion.Rich (P : Par) : Prop where v : 2100000000000000 ≤ P.MAX.toNat
variable [Rich P]
theorem Kept.step (c : Cw accts roles g w (CoreLeakView.run g w.ev.reverse) τ G) (k : Kept accts roles g w) {m e} (h : step EE w m = some v) (ev : v.ev = e :: w.ev)
    (ob : obD g (CoreLeakView.run g w.ev.reverse) e = true) (po : PostAnswers.Post EE g w (CoreLeakView.run g w.ev.reverse) τ v) (fv : fair .any v = true) : Kept accts roles g v := by
  have nx : PostAnswers.NX w.names v.names := by
    rcases PostAnswers.step_ng h with ⟨_, _, _, rfl⟩ | ⟨q, _⟩
    · obtain ⟨_, _, st⟩ := bind_some h; cases st; exact (PostAnswers.ng_fold (fun w _ => PostAnswers.ng_fold (fun w _ => PostAnswers.ng_name w _ _ _) _ w) _ w).1.trans (PostAnswers.nx_nameS _ _)
    · exact q.1
  obtain ⟨τ', _, _, _, p, K, x, _⟩ := po
  rw [DeliverySim.run_cons ev] at p K x
  have r := refs_step c.inv h c.sim.p p k.refs
  refine ⟨DeliverySim.run_cons ev ▸ ?_, r, srt_step c.dl.ord c.inv h k.srt, fun y my => ?_, ?_⟩
  · have same : v.nodes = w.nodes → Blks accts roles v (CoreLeakView.lowerEv g (CoreLeakView.run g w.ev.reverse) e) := fun q a n t => by
      rw [Tab.node, ← (low_step _ e).2.1.eq_of_length (by rw [K.len.2.2, c.sim.k.len.2.2, q])]
      have L := k.blks a n (q ▸ t)
      exact ⟨fun f m => let ⟨z, u, o, y⟩ := L.1 f m; ⟨z, u, o, y.mono x nx⟩, fun z m => let ⟨f, u, y⟩ := L.2 z m; ⟨f, u, y.mono x nx⟩⟩
    rcases step_cases h with ⟨_, _, _, _, _, _, q, hb⟩ | ⟨q, _⟩
    · exact (c.blks_add r (step_ok c.inv h).inv k.blks q hb ev (obM_of ob) x).elim same id
    · exact same q
  · rw [DeliverySim.run_cons ev] at my
    refine ((low_step _ e).2.2 y my).elim (k.xp y) fun ⟨t, q⟩ => ?_
    have := c.ht t; have := Nat.div_le_self (CoreLeakView.ht (CoreLeakView.run g w.ev.reverse) t - 1) g.E
    omega
  · rcases PostAnswers.step_ng h with ⟨_, n, _, rfl⟩ | ⟨q, _⟩
    · obtain ⟨_, _, st⟩ := bind_some h; unchg st w; cases st; intro y my
      refine (List.mem_append.1 my).elim (k.gv y) fun z => ?_
      cases List.mem_singleton.1 z
      have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 fv).1).1 _ (.head _)
      exact UInt64.le_iff_toNat_le.2 ((nm_id (E := EE) (sv n)).2 ▸ Nat.max_eq_left (Rich.v (P := P)) ▸ of_decide_eq_true this :)
    · rw [q.2]; exact k.gv
omit [Rich P] in
theorem obw_back : ∀ {y x : List Ev}, obw g (y ++ x) = true → obw g x = true
  | [], _, h => h | _ :: y, _, h => obw_back (y := y) (Bool.and_eq_true_iff.1 h).2
variable (d : DialOk g P) (dl : Dials g lt P two Kc)
include d dl
theorem ran {ms} (r : run EE (World.start _) ms = some w) (p : PostAnswers.actd g w.ev = true ∧ fair .any w = true)
    (b : PostAnswers.calm g w.ev = true ∧ obw g w.ev = true ∧ CoreLeakView.agrees g w.ev.reverse = true) :
    (PostAnswers.Obeys EE g ms ∧ PostAnswers.Mores EE g ms) ∧ Kept accts roles g w ∧ PostAnswers.AI w ∧ PostAnswers.CI w (CoreLeakView.run g w.ev.reverse) := by
  rw [← ms.reverse_reverse] at r ⊢
  generalize ms.reverse = l at r ⊢
  induction l generalizing w with
  | nil => cases r; exact ⟨⟨fun a _ _ _ _ e => (by cases a <;> cases e), fun a _ _ _ _ e => (by cases a <;> cases e)⟩, kept_start, ⟨nofun, nofun, nofun, nofun, nofun⟩, .nil⟩
  | cons m a ih =>
    rw [List.reverse_cons] at r ⊢
    have gi := PostAnswers.gi_of r p.1
    unfold run at r; rw [List.foldlM_append] at r
    obtain ⟨u, ra, st⟩ := bind_some r
    replace st : step EE u m = some w := by simpa using st
    have le := (step_ok (run_inv ra) st).le; have pu := PostAnswers.backD le p
    obtain ⟨e, ev⟩ := step_ev st
    obtain ⟨o, k, ai, ci⟩ := ih pu ⟨PostAnswers.calm_back le.ev b.1, obw_back (y := [e]) (ev ▸ b.2.1 :), agrees_back (y := [e]) (ev ▸ b.2.2 :)⟩ ra
    have fo := PostAnswers.sim_runD d ra pu.1 pu.2 o.1 o.2
    have c : Cw .. := ⟨d, dl, run_inv ra, fo.sim, uqU fo.sim.p d ⟨_, ra⟩ (PostAnswers.actd_tape pu.1), PostAnswers.actd_tape pu.1, dl.young pu.2, k.xp, PostAnswers.gi_of ra pu.1, k.gv⟩
    have ob := (Bool.and_eq_true_iff.1 (ev ▸ b.2.1 :)).1
    have ob' := And.intro (DeliverySim.run_cons ev ▸ c.obey k.blks k.srt st ev (PostAnswers.act_headD rfl ev p.1) ob) b.2.2
    have ai' := PostAnswers.ai_step d.ok c.inv (Age.run_noV d.ok d.lay.2.2 (hGap_pub ..) c.law.toSound ra) gi.nd ai st (PostAnswers.actd_tape p.1) (PostAnswers.calm_out c.sim.p st gi p.1 b.1)
    have mo : PostAnswers.More u (CoreLeakView.run g u.ev.reverse) w m := ⟨ai'.ap, fun _ _ _ _ _ _ t => PostAnswers.ci_out c.inv c.sim c.uq ci t⟩
    have po := PostAnswers.post_all ⟨d, ⟨_, ra⟩, rfl, c.sim, c.uq, st, p, ob', mo⟩
    have sn : ∀ {Q : World (cD lt P two Kc) → Move (cD lt P two Kc) → World (cD lt P two Kc) → Prop}, Q u m w →
        (∀ a' m' b u' v', a.reverse = a' ++ m' :: b → run EE (World.start _) a' = some u' → step EE u' m' = some v' → Q u' m' v') →
        ∀ a' m' b u' v', a.reverse ++ [m] = a' ++ m' :: b → run EE (World.start _) a' = some u' → step EE u' m' = some v' → Q u' m' v' := fun x y a' m' b u' v' q ra' st' => by
      rcases List.eq_nil_or_concat b with rfl | ⟨b, z, rfl⟩
      · obtain ⟨rfl, q'⟩ := List.append_inj' q rfl
        cases q'; cases (show run EE _ _ = _ from ra).symm.trans ra'; cases st.symm.trans st'; exact x
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at q
        exact y a' m' b u' v' (List.append_inj' q rfl).1 ra' st'
    refine ⟨⟨sn (Q := fun u m v => PostAnswers.Obey g u _ v _ m ∧ CoreLeakView.agrees g v.ev.reverse = true) ob' o.1, sn (Q := fun u m v => PostAnswers.More u _ v m) mo o.2⟩,
      k.step c st ev ob po p.2, ai', ?_⟩
    obtain ⟨_, _, _, _, _, _, x, _⟩ := po; exact PostAnswers.ci_step c.sim.p rfl ci st b.2.2 x
theorem dlv_run {ms mde} (r : run EE (World.start _) ms = some w) (f : fair mde w = true) (p : inDlv g w.ev.reverse = true) :
    PostAnswers.Obeys EE g ms ∧ PostAnswers.Mores EE g ms ∧ PostAnswers.FolD accts roles g w := by
  simp only [inDlv, Bool.and_eq_true, List.reverse_reverse] at p
  have o := (ran d dl r ⟨p.1.1.1, fair_any f⟩ ⟨p.1.1.2, p.1.2, p.2⟩).1; exact ⟨o.1, o.2, PostAnswers.sim_runD d r p.1.1.1 f o.1 o.2⟩
omit dl in
/-- Runs with deliveries follow the ledger. -/
theorem fol_dlv (da : ∀ lt, StrictTotal lt → Dials g lt P two Kc) {mde} (p : KP P two Kc accts roles) (h : p.good mde (inDlv g) = true) :
    PostAnswers.Obeys (symEnv accts roles p.lt) g p.ms ∧ PostAnswers.Mores (symEnv accts roles p.lt) g p.ms ∧ PostAnswers.FolD accts roles g p.w := by
  simp only [Play.good, Bool.and_eq_true] at h; exact dlv_run d (da _ p.ord) p.ok h.1.1.1 h.2
end LedgerRules.Criterion.DeliveryRuns
#print axioms LedgerRules.Criterion.DeliveryRuns.fol_dlv
