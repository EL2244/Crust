import LedgerRules.BlockForms
import LedgerRules.ObeyingClass
import LedgerRules.PrivacyStepGrowth
import LedgerRules.TallyVerdict
/-! A new block: how the machine names its notes, and the forms that the ledger makes of them. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.CoalitionObjects
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
local notation "All2" => LedgerRules.Priv.All2
local notation "Cl" => LedgerRules.Priv.DeliverySim.Cl
local notation "Built" => LedgerRules.ChainCircuits.Built
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c}
def Noted (w : World c) (x : W) : Prop := (∃ y ∈ w.names, y.nid = x) ∧ ∀ y ∈ w.names, y.nid = x → y.note.isSome = true
theorem noted_one {x} (y : Name c) (h : Noted w x ∨ y.nid = x ∧ y.note.isSome = true) : Noted (w.nameS [y]) x := by
  simp only [Noted, World.nameS, List.foldl_cons, List.foldl_nil] at h ⊢
  split <;> rename_i a
  · simp only [List.any_eq_true, beq_iff_eq] at a
    refine ⟨?_, List.forall_mem_map.2 fun z m => ?_⟩
    · obtain ⟨z, m, e⟩ : ∃ z ∈ w.names, z.nid = x := h.elim (·.1) fun h => h.1 ▸ a
      exact ⟨_, List.mem_map_of_mem m, by split <;> exact e⟩
    · split <;> rename_i b <;> intro e
      · rcases h with h | h
        · obtain ⟨_, q⟩ := Option.isSome_iff_exists.1 (h.2 z m e); simp [q]
        · cases z.note <;> simp [h.2]
      · exact h.elim (·.2 z m e) fun h => absurd (beq_iff_eq.2 (e.trans h.1.symm)) b
  · have a : ∀ z ∈ w.names, z.nid ≠ y.nid := by simpa using a
    rcases h with ⟨⟨z, m, e⟩, h⟩ | h
    · exact ⟨⟨z, List.mem_append_left _ m, e⟩, all_app h (all_one fun q => absurd (e.trans q.symm) (a z m))⟩
    · exact ⟨⟨y, by simp, h.1⟩, all_app (fun z m e => absurd (e.trans h.1.symm) (a z m)) (all_one fun _ => h.2)⟩
theorem noted {x} : ∀ (ys : List (Name c)) {w : World c}, (Noted w x ∨ ∃ y ∈ ys, y.nid = x ∧ y.note.isSome = true) → Noted (w.nameS ys) x
  | [], _, h => h.resolve_right nofun
  | y :: ys, w, h => noted ys (w := w.nameS [y]) (h.elim (fun h => .inl (noted_one y (.inl h))) fun ⟨z, m, h⟩ =>
      (List.mem_cons.1 m).elim (fun e => .inl (noted_one y (.inr (e ▸ h)))) fun m => .inr ⟨z, m, h⟩)
variable (E w v) in
def IFm (f : IForm) (x : Exec c) : Prop := f.plan = planOf w x.head.txid ∧ f.fee = x.head.fee ∧
  (f.plan = none → f.ins = x.mv.ins.map (nm E v) ∧ f.outs = x.mv.outs.map (nmS E v) ∧ f.chg = x.mv.chg.map (nmS E v))
theorem block_forms {G tip b tab held vs hon} (i : Inv E w G) (e : addBlock E w tip b tab held vs hon = v) : v.nodes = w.nodes ∨ ∃ n ep fm,
    v.nodes = w.nodes ++ [n] ∧ v.ev = .block w.nodes.length tip ep vs fm hon true :: w.ev ∧ (v.plans = w.plans ∧ v.got = w.got) ∧
    (fresh n).map (·.head) = (c.txs b).map c.head ∧ (∀ f ∈ fm, ∃ x ∈ fresh n, IFm E w v f x) ∧
    ∀ x ∈ fresh n, x.epoch = ep ∧ (∃ f ∈ fm, IFm E w v f x) ∧ ∀ m ∈ x.mv.ins, Noted v (c.nid m) := by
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
    List.mem_map_of_mem (List.mem_append_left _ (List.mem_flatMap.2 ⟨x, m, q⟩)), rfl, rfl⟩)))⟩⟩
  · obtain ⟨y, q, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 m)
    exact ⟨y.1.1, (List.of_mem_zip (List.fst_mem_of_mem_zipIdx q)).1, rfl, rfl, fun z => by simp only [show planOf _ _ = none from z]; exact ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 (hx ▸ m); rfl
  · obtain ⟨j, q⟩ := List.mem_iff_getElem?.1 m
    have q' := List.getElem?_eq_getElem (show j < (c.txs b).length by have := (List.getElem?_eq_some_iff.1 q).1; rw [← hx] at this; simpa using this)
    exact ⟨_, List.mem_mergeSort.2 (List.mem_map_of_mem (a := ((x, _), j)) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_zip_eq_some.2 ⟨q, q'⟩))),
      rfl, rfl, fun z => by simp only [show planOf _ _ = none from z]; exact ⟨rfl, rfl, rfl⟩⟩
theorem nm_at {x y} (h : w.names[w.names.findIdx (·.nid == x)]? = some y) : y ∈ w.names ∧ y.nid = x := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨List.getElem_mem l, beq_iff_eq.1 (List.findIdx_getElem (w := l))⟩
theorem nm_ref {x i} (h : (nmS E w x).ref = some i) : ∃ y ∈ w.names, y.nid = x.1 ∧ y.ref = some i := by
  unfold nmS at h; dsimp only at h; split at h; · cases h
  obtain ⟨y, a, b⟩ := Option.bind_eq_some_iff.1 h; exact ⟨y, (nm_at a).1, (nm_at a).2, b⟩
theorem nm_owner {x} (h : Noted w x.1) : ∃ y ∈ w.names, ∃ n, y.nid = x.1 ∧ y.note = some n ∧ (nmS E w x).owner = acctOf c E (c.owner n) := by
  have a := List.getElem?_eq_getElem (List.findIdx_lt_length.2 (show ∃ y ∈ w.names, (y.nid == x.1) = true by simpa using h.1))
  obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 (h.2 _ (nm_at a).1 (nm_at a).2)
  exact ⟨_, (nm_at a).1, n, (nm_at a).2, e, by simp only [nmS, a, Option.bind_some, e]⟩
end
def Refs (w : World (cD lt P two Kc)) : Prop := ∀ y ∈ w.names, ∀ i, y.ref = some i → ∃ n, noteAt w i = some n ∧ Note.cm oo n = y.nid
def hostF (s : CoreLeakView.S) (b : Nat) (f : IForm) (i : Nat) : Form := let r := 2 * cp b i + 1; let c := (f.chg.head?.map (CoreLeakView.ext s)).getD default
  ⟨⟨(f.ins.map (true, ·) ++ f.outs.map (false, ·)).zipIdx.map fun (x, j) => ⟨r, j, x.1, CoreLeakView.ext s x.2⟩, r, 0, f.pub, 0, 0, {}, c, r, []⟩, f.tag, f.fee, c, [], [], true⟩
def formI (s : CoreLeakView.S) (b : Nat) (y : IForm × Nat) : Form := match y.1.plan with | some r => CoreLeakView.formOf s r y.1.tag y.1.fee | none => hostF s b y.1 y.2
def fsOf (s : CoreLeakView.S) (b : Nat) (vs : List Nat) (fm : List IForm) (hon : Bool) : List Form :=
  if hon && (vs.map fun u => (s.t.pack u).1).all (·.own.isEmpty) then (vs.map fun u => (s.t.pack u).1).flatMap (·.forms) else fm.zipIdx.map (formI s b)
theorem low_node (b par e vs fm hon) : ∃ p c sg, (CoreLeakView.lowerEv g s (.block b par e vs fm hon true)).t.nodes = s.t.nodes ++ [⟨p, e, c, sg, fsOf s b vs fm hon, 0⟩] := by
  have p : ∀ (u : CoreLeakView.S) k x n e o, (CoreLeakView.put? u k x n e o).t.nodes = u.t.nodes := fun u k x n e o => by unfold CoreLeakView.put?; split <;> rfl
  cases hon
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, p ..⟩
namespace Cw
variable (c : Cw accts roles g w s τ G) (r : Refs v) (p : v.plans = w.plans ∧ v.got = w.got)
include c r p
theorem ext_cases {x} (k : nameOk (nmS EE v x) = true) : (∃ m, NM w s (CoreLeakView.ext s (nmS EE v x)) m ∧ m.cm oo = x.1) ∨
    (CoreLeakView.ext s (nmS EE v x)).id % 2 = 1 ∧ (CoreLeakView.ext s (nmS EE v x)).key = none ∧ (nmS EE v x).owner = none ∧
      (CoreLeakView.ext s (nmS EE v x)).id = 2 * (nmS EE v x).id + 1 ∧ (CoreLeakView.ext s (nmS EE v x)).v = (nmS EE v x).value := by
  unfold CoreLeakView.ext; split
  · rename_i i _ a _
    obtain ⟨y, m, e, q⟩ := nm_ref a; obtain ⟨n, u, t⟩ := r y m i q
    have u : noteAt w i = some n := by rw [← u]; unfold noteAt World.plan?; rw [p.1, p.2]
    exact .inl ⟨n, ⟨i, Prod.ext rfl (by rw [c.sim.p.ref, u]; rfl), u⟩, t.trans e⟩
  · rename_i a
    simp only [nameOk, Bool.or_eq_true, Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at k
    obtain ⟨k1, k2⟩ := k.resolve_left fun ⟨⟨_, u⟩, _, t⟩ => a _ _ u t
    simp only [c.got.2, k2, List.find?_nil, Option.map_none, Option.filter_none]
    exact .inr ⟨Nat.mul_add_mod .., k1, k1, trivial, rfl⟩
theorem fx_host {G'} (iv : Inv EE v G') {f x b i y} (h : IFm EE w v f x) (pl : f.plan = none) (k : (f.ins ++ f.outs ++ f.chg).all nameOk = true)
    (nt : ∀ m ∈ x.mv.ins, Noted v (Note.cm oo m)) (ch : x.mv.chg = [y]) : FX accts roles w s (hostF s b f i) x := by
  obtain ⟨e1, e2, e3⟩ := h.2.2 pl
  simp only [e1, e2, e3, List.all_append, Bool.and_eq_true, List.all_eq_true, List.forall_mem_map] at k
  have mem : ∀ t n, (∃ a ∈ (hostF s b f i).p.acts, a.spend = t ∧ a.n = n) ↔ (t = true ∧ ∃ m ∈ x.mv.ins, CoreLeakView.ext s (nm EE v m) = n) ∨
      t = false ∧ ∃ m ∈ x.mv.outs, CoreLeakView.ext s (nmS EE v m) = n := fun t n => by
    have : ∀ l : List (Bool × INote), (∃ a ∈ l.zipIdx, a.1.1 = t ∧ CoreLeakView.ext s a.1.2 = n) ↔ ∃ a ∈ l, a.1 = t ∧ CoreLeakView.ext s a.2 = n := fun l => by
      conv => rhs; rw [← List.zipIdx_map_fst 0 l]
      simp only [List.mem_map, exists_exists_and_eq_and]
    simp only [hostF, List.mem_map, exists_exists_and_eq_and, this, e1, e2]
    cases t <;> simp
  have tg : ∀ z ∈ x.made, nameOk (nmS EE v z) = true → (CoreLeakView.ext s (nmS EE v z)).id % 2 = 1 ∨
      ∃ k m, NM w s k m ∧ k.id = (CoreLeakView.ext s (nmS EE v z)).id ∧ m.cm oo ∈ x.made.map (·.1) := fun z m o =>
    (c.ext_cases r p o).symm.imp (·.1) fun ⟨n, a, q⟩ => ⟨_, n, a, rfl, q ▸ List.mem_map_of_mem m⟩
  refine ⟨fun j m => ?_, fun a m q => ?_, fun m q => ?_⟩
  · rw [tags_eq] at m
    rcases List.mem_cons.1 m with m | m
    · cases m; simp only [hostF, e3, ch]; exact tg y (List.mem_append_right _ (ch ▸ .head _)) (k.2 y (ch ▸ .head _))
    · obtain ⟨a, ma, m⟩ := List.mem_flatMap.1 m
      cases q : a.spend <;> simp [nm0, nm1, q] at m
      obtain ⟨_, z, u, t⟩ := ((mem _ _).1 ⟨a, ma, q, rfl⟩).resolve_left nofun
      rw [m, ← t]; exact tg z (List.mem_append_left _ u) (k.1.2 z u)
  · obtain ⟨_, z, u, t⟩ := ((mem _ _).1 ⟨a, m, q, rfl⟩).resolve_right nofun
    rw [← t]; exact (c.ext_cases r p (k.1.1 z u)).symm.imp (·.2.1) fun ⟨n, a, q⟩ => ⟨z, u, Key.cm_inj q ▸ a⟩
  · refine (c.ext_cases r p (k.1.1 m q)).symm.imp (fun z => ?_) fun ⟨n, a, t⟩ => ?_
    · obtain ⟨y, my, n, a, b, o⟩ := nm_owner (E := EE) (x := sv m) (nt m q)
      cases Key.cm_inj (((iv.name y my).nid n b).trans a); exact o.symm.trans z.2.2.1
    · obtain ⟨y, my, u, t'⟩ := (mem _ _).2 (.inl ⟨rfl, m, q, rfl⟩)
      exact ⟨y, my, u, t' ▸ Key.cm_inj t ▸ a⟩
omit p in
/-- the forms of a new block -/
theorem blks_add {G' tip b tab held vs hon} (iv : Inv EE v G') (L : Blks accts roles w s) (e : addBlock EE w tip b tab held vs hon = v)
    (hb : hon = true → ∃ ks, vs.mapM w.pack? = some ks ∧ List.Perm b (ks.map (·.pack))) {ev} (q : v.ev = ev :: w.ev) (ob : obN ev = true)
    (x : DeliverySim.Ext w s τ v (CoreLeakView.lowerEv g s ev) τ') : v.nodes = w.nodes ∨ Blks accts roles v (CoreLeakView.lowerEv g s ev) := by
  refine (block_forms c.inv e).imp_right fun ⟨n, ep, fm, a1, a2, p, hd, f1, f2⟩ => ?_
  cases q.symm.trans a2
  obtain ⟨_, _, _, lo⟩ := low_node (g := g) (s := s) w.nodes.length tip ep vs fm hon
  have mn : n ∈ v.nodes := a1 ▸ List.mem_append_right _ (.head _)
  have hon : ∀ {r y z} e, z ∈ fresh n → Cl w r y → y.id = some z.head.txid → FX accts roles w s (CoreLeakView.formOf s r e z.head.fee) z := fun e m cl t =>
    c.fx_plan cl (plan_mv c.d c.dl iv mn (List.mem_filter.1 m).1 (by rw [← cl.1]; unfold World.plan?; rw [p.1]) t) e
  generalize hf : fsOf .. = fs at lo
  have key : (∀ f ∈ fs, ∃ z ∈ fresh n, FX accts roles w s f z) ∧ ∀ z ∈ fresh n, ∃ f ∈ fs, FX accts roles w s f z := by
    subst hf; unfold fsOf; split <;> rename_i pu
    · obtain ⟨h1, pu⟩ := Bool.and_eq_true_iff.1 pu; obtain ⟨ks, mk, bp⟩ := hb h1
      have A := PostAnswers.all2_and (Q := fun u => (s.t.pack u).1.own = []) (all2_mapM mk) (by simpa using pu)
      have pm : BG (FM w s) (vs.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten := BG.flat ⟨_, A, .refl _⟩ fun _ _ e => (c.sim.k.yes _ _ e.1 e.2).2.1.2.2.2.2
      replace pm := pm.perm bp.symm.flatten
      have fs : (vs.map fun u => (s.t.pack u).1).flatMap (·.forms) = (vs.flatMap (CoreLeakView.ents s)).map (·.1) := by
        rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
        exact congrArg _ (List.map_congr_left fun u m => let ⟨_, _, e⟩ := all2_l A u m; (c.sim.k.yes _ _ e.1 e.2).2.1.1)
      have one : ∀ {y t z}, FM w s y t → z ∈ fresh n → z.head = (cD lt P two Kc).head t.1 → FX accts roles w s y.1 z := fun ⟨r, u, _, cl, _, f, k, _⟩ m t => by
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
    · have one : ∀ {f z} i, f ∈ fm → z ∈ fresh n → IFm EE w v f z → FX accts roles w s (formI s w.nodes.length (f, i)) z := fun i mf m h => by
        unfold formI; split <;> rename_i pl
        · obtain ⟨y, a, t⟩ := planOf_some (h.1.symm.trans pl); exact h.2.1 ▸ hon _ m ⟨a, c.inv.closed a t⟩ t
        · obtain ⟨z, _, _, t, _⟩ := Safe.linked (N := slot c.dl c.d) (cx c.d _) (List.Subset.refl _) iv n mn _ (List.mem_filter.1 m).1
          exact c.fx_host r p iv h pl (List.all_eq_true.1 ob _ mf) (f2 _ m).2.2 (by rw [t]; rfl)
      refine ⟨List.forall_mem_map.2 fun y m => ?_, fun z m => ?_⟩
      · have mf := List.fst_mem_of_mem_zipIdx m; exact let ⟨z, mz, h⟩ := f1 _ mf; ⟨z, mz, one _ mf mz h⟩
      · obtain ⟨f, mf, h⟩ := (f2 z m).2.1; obtain ⟨i, t⟩ := List.mem_iff_getElem?.1 mf
        exact ⟨_, List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.2 (show fm[(f, i).2]? = some (f, i).1 from t)), one i mf m h⟩
  intro a k t
  rw [a1] at t; rw [Tab.node, lo, DeliverySim.get_snoc, c.sim.k.len.2.2]
  rcases LedgerRules.get_snoc t with t | ⟨rfl, rfl⟩
  · rw [ite_eq_right (Nat.ne_of_lt (List.getElem?_eq_some_iff.1 t).1)]
    exact ⟨fun f m => let ⟨z, u, o, y⟩ := (L a k t).1 f m; ⟨z, u, o, y.mono x⟩, fun z m => let ⟨f, u, y⟩ := (L a k t).2 z m; ⟨f, u, y.mono x⟩⟩
  · rw [ite_eq_left rfl]
    exact ⟨fun f m => let ⟨z, u, y⟩ := key.1 f m; ⟨z, u, (f2 z u).1, y.mono x⟩, fun z m => let ⟨f, u, y⟩ := key.2 z m; ⟨f, u, y.mono x⟩⟩
end Cw
end LedgerRules.Criterion.CoalitionObjects
