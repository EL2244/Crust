import LedgerRules.FairRunsFollow
import LedgerRules.PrivacyNoteNames
/-! Forms and bodies one to one: index, change note, coin, outputs. -/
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
theorem block_zip {G tip b tab held vs hon} (i : Inv E w G) (e : addBlock E w tip b tab held vs hon = v) : v.presses = w.presses ∧ (v.nodes = w.nodes ∨ ∃ n ep fm,
    v.nodes = w.nodes ++ [n] ∧ v.ev = .block w.nodes.length tip ep vs fm hon true :: w.ev ∧ n.chain.head? = some b ∧
    BG (fun f (y : Exec c × c.Tx) => IFm E w v f y.1 ∧ f.tag = c.tagOf n.chain.tail b y.2) fm ((fresh n).zip (c.txs b)) ∧
    ∀ x ∈ fresh n, ∀ z ∈ x.made, z.1 ∈ nids v) := by
  unfold addBlock at e; split at e
  · exact ⟨e ▸ rfl, .inl (e ▸ rfl)⟩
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
  refine ⟨rfl, .inr ⟨_, _, _, rfl, rfl, rfl, ?_⟩⟩
  rw [show fresh ⟨_ :: _, _, _, n.exec ++ xs, _⟩ = xs from fr _ fun y => beq_iff_eq.trans ⟨fun e => (Option.some.inj e).symm, fun e => congrArg some e.symm⟩]
  have z : ∀ {α β : Type} (R : β → α → Prop) (F : α × Nat → β) (l : List α) k, (∀ y, R (F y) y.1) → All2 R ((l.zipIdx k).map F) l := fun R F l k h => by
    induction l generalizing k with | nil => exact .nil | cons y _ ih => exact .cons (h (y, k)) (ih _)
  exact ⟨Mine.bg_permL (List.mergeSort_perm _ _).symm (Mine.bg_of (z _ _ _ _ fun y =>
      ⟨⟨rfl, rfl, fun z => by simp only [show planOf _ _ = none from z]; exact ⟨rfl, rfl, rfl⟩⟩, rfl⟩)),
    fun x m z q => (nids_pre _ _).2 ⟨z.1, none, none, none⟩ (List.mem_flatMap.2 ⟨x, m, List.mem_map_of_mem q⟩)⟩
theorem nm_id {x} : (nmS E w x).id = (nids w).findIdx (· == x.1) ∧ (nmS E w x).value = x.2 := by
  rw [nids, List.findIdx_map]; unfold nmS; dsimp only; split <;> exact ⟨rfl, rfl⟩
end
variable (w s) in
structure FY (N : List Term) (X : List Ev) (f : Form) (y : Exec (cD lt P two Kc) × Body Term) : Prop where
  e : f.e = y.2.x.toNat
  out : ∀ a ∈ f.p.acts, a.spend = false → a.n.id % 2 = 1 ∨ ∃ m, NM w s a.n m ∧ m.cm oo ∈ y.1.mv.outs.map (·.1)
  chg : ∀ z ∈ y.1.mv.chg, (∃ m, NM w s f.chg m ∧ m.cm oo = z.1) ∨ z.1 ∈ N ∧ f.chg.id = 2 * N.findIdx (· == z.1) + 1 ∧ f.chg.v = z.2
  coin : f.p.ext.coin = y.2.coin ∨ f.p.ext.coin = 0 ∧ f.p.me % 2 = 1 ∧ (y.2.coin % 2 = 0 ∨ .pressX (coinOwner y.2.coin) ∈ X)
theorem FY.mono (x : DeliverySim.Ext w s τ v s' τ') {N N' X X' f y} (n : N <+: N') (e : X ⊆ X') (h : FY w s N X f y) : FY v s' N' X' f y :=
  ⟨h.e, fun a m q => (h.out a m q).imp_right fun ⟨n, a, b⟩ => ⟨n, x.nm _ _ a, b⟩, fun z m => (h.chg z m).imp (fun ⟨n, a, b⟩ => ⟨n, x.nm _ _ a, b⟩)
    fun ⟨a, b, d⟩ => ⟨n.subset a, by obtain ⟨l, rfl⟩ := n; rw [List.findIdx_append, ite_eq_left (List.findIdx_lt_length.2 ⟨_, a, by simp⟩)]; exact b, d⟩,
   h.coin.imp_right fun ⟨a, b, d⟩ => ⟨a, b, d.imp_right fun q => e q⟩⟩
abbrev bods (b : Blk Term) : List (Body Term) := b.flatten.map (·.1)
variable (accts roles w s) in
abbrev FZ (ep : Nat) (f : Form) (y : Exec (cD lt P two Kc) × Body Term) : Prop := y.1.epoch = ep ∧ FX accts roles w s f y.1 ∧ FY w s (nids w) w.ev f y
variable (accts roles w s) in
def BlkFresh : Prop := ∀ a n, w.nodes[a]? = some n → BG (FZ accts roles w s (s.t.node a).ep) (s.t.node a).fs ((fresh n).zip (bods (n.chain.headD [])))
def Prs (w : World (cD lt P two Kc)) : Prop := ∀ y ∈ w.presses, .pressX y.1 ∈ w.ev ∨ ∃ r x, w.plan? r = some x ∧ x.txid = some y.2.txid
local macro "steps " h:ident : tactic => `(tactic| (simp only [step] at $h:ident; repeat' first
  | (replace $h := bind_some $h; obtain ⟨_, -, $h:ident⟩ := $h) | split at $h:ident))
theorem prs_step {m} (i : Inv EE w G) (h : step EE w m = some v) (a : Prs w) : Prs v := by
  have le := (step_ok i h).le
  have old : ∀ y ∈ w.presses, .pressX y.1 ∈ v.ev ∨ ∃ r x, v.plan? r = some x ∧ x.txid = some y.2.txid := fun y m =>
    (a y m).imp (fun q => le.ev.subset q) fun ⟨r, x, p, q⟩ => ⟨r, x, le.pressed r x p (by rw [q]; rfl), q⟩
  clear le
  cases m with
  | plan | join =>
    steps h <;> cases h <;> try exact old
    all_goals
      generalize hw : List.foldl _ _ _ = w1 at old ⊢
      obtain ⟨ns, rfl⟩ := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
      exact old
  | prove =>
    simp only [step] at h
    obtain ⟨n, t, h⟩ := bind_some h; obtain ⟨a, p, h⟩ := bind_some h; obtain ⟨na, ta, h⟩ := bind_some h
    replace h := bind_some h; obtain ⟨_, hlp, h⟩ := h
    generalize hr : (bind (Option.filter _ _) _ : Option (World _ × PackRec _)) = res at h
    cases res with
    | none => cases h; exact old
    | some z =>
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨⟨_, _, _⟩, _, hr⟩ := bind_some hr
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; cases hr; cases h; exact old
  | press r =>
    steps h <;> cases h <;> try exact old
    exact List.forall_mem_cons.2 ⟨.inr ⟨r, _, plan?_set_self (Option.filter_eq_some_iff.1 ‹_›).1, rfl⟩, old⟩
  | pressX => steps h <;> cases h <;> first | exact old | exact List.forall_mem_cons.2 ⟨.inl (.head _), old⟩
  | agg => obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h; exact old
  | serve => obtain ⟨⟨_, q⟩, -, h⟩ := bind_some h; obtain ⟨_, -, h⟩ := bind_some h; cases h; exact old
  | mine =>
    obtain ⟨_, -, h⟩ := bind_some h; obtain ⟨_, -, h⟩ := bind_some h
    split at h
    · cases h; exact old
    · unfold Prs; rw [(block_zip i (Option.some.inj h)).1]; exact old
  | forge => steps h; unfold Prs; rw [(block_zip i (Option.some.inj h)).1]; exact old
  | deliver _ x => steps h; cases h; obtain ⟨_, q⟩ := chg_names w [sv x]; rw [q] at old ⊢; exact old
  | _ => steps h <;> cases h <;> exact old
theorem bg_zip {α β γ : Type} {R : α → β → Prop} {f : γ → β} {l m} (h : BG R l (List.map f m)) : BG (fun a c => R a (f c)) l m := by
  obtain ⟨k, a, p⟩ := h
  obtain ⟨m', q, rfl⟩ : ∃ m' : List γ, m'.Perm m ∧ k = m'.map f := by
    clear a; induction m generalizing k with
    | nil => exact ⟨[], .nil, p.eq_nil⟩
    | cons y m ih =>
      obtain ⟨u, t, rfl⟩ := List.append_of_mem (p.mem_iff.2 (.head _))
      obtain ⟨m', q, e⟩ := ih _ (List.perm_middle.symm.trans p).cons_inv
      obtain ⟨u', t', rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e.symm
      exact ⟨u' ++ y :: t', List.perm_middle.trans (q.cons y), by simp⟩
  refine ⟨m', ?_, q⟩; clear p q
  induction m' generalizing l with
  | nil => cases a; exact .nil
  | cons y m ih => cases a with | cons x a => exact .cons x (ih a)
theorem bg_memR {α β : Type} {R : α → β → Prop} {l m} (h : BG R l m) : BG (fun a b => (a ∈ l ∧ b ∈ m) ∧ R a b) l m := by
  obtain ⟨k, a, p⟩ := h; refine ⟨k, ?_, p⟩
  have : ∀ {l' k'}, All2 R l' k' → l' ⊆ l → k' ⊆ m → All2 (fun a b => (a ∈ l ∧ b ∈ m) ∧ R a b) l' k' := fun a u t => by
    induction a with
    | nil => exact .nil
    | cons x _ ih => exact .cons ⟨⟨u (.head _), t (.head _)⟩, x⟩ (ih (fun _ q => u (.tail _ q)) fun _ q => t (.tail _ q))
  exact this a (fun _ => id) p.subset
theorem bg_imp {α β : Type} {R S : α → β → Prop} {l m} (h : BG R l m) (k : ∀ a b, R a b → S a b) : BG S l m := let ⟨z, a, p⟩ := h; ⟨z, all2_imp a k, p⟩
theorem zip_heads {α β γ} {f : α → γ} {k : β → γ} : ∀ {l m}, l.map f = m.map k → ∀ y ∈ List.zip l m, f y.1 = k y.2
  | [], _, _ | _ :: _, [], _ => nofun
  | _ :: _, _ :: _, e => List.forall_mem_cons.2 ⟨List.head_eq_of_cons_eq e, zip_heads (List.tail_eq_of_cons_eq e)⟩
namespace Cw
variable (c : Cw accts roles g w s τ G) {G' : Ghost (cD lt P two Kc)} (iv : Inv (symEnv accts roles lt) v G') (r : Refs v) (p : v.plans = w.plans ∧ v.got = w.got)
include c iv p
theorem fy_plan {n k y N X} {x : Exec (cD lt P two Kc) × Body Term} (mn : n ∈ v.nodes) (mx : x.1 ∈ n.exec) (hd : x.1.head = (cD lt P two Kc).head x.2)
    (cl : Cl w k y) (t : y.id = some x.1.head.txid) : FY w s N X (CoreLeakView.formOf s k x.2.x.toNat x.1.head.fee) x := by
  have C := cx (lt := lt) c.d (Safe.runB (slot c.dl c.d).sc EE v G' ++ (wits v).flatMap (Safe.witC (slot c.dl c.d).sc))
  have pm := (Safe.sound C (List.Subset.refl _) iv (envOk_sym c.dl.ord)).plan n mn _ mx k y (by rw [← cl.1]; unfold World.plan?; rw [p.1]) t
  obtain ⟨_, _, all, f, B, im, pr, ch, _⟩ := c.built cl
  have M := c.sim.p.yes k y cl.1
  refine ⟨rfl, fun a m q => .inr ?_, fun z m => .inl ⟨_, ch _, ?_⟩, .inl ?_⟩
  · obtain ⟨z, mz, u, nm, _⟩ := all2_l im a (pr.mem_iff.2 m)
    exact ⟨_, nm, List.mem_map_of_mem (f := (·.1)) (pm.2.1.mem_iff.2 (List.mem_map_of_mem (f := sv)
      ((B.ok.outs c.d.ok).mem_iff.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨mz, by simp [← u, q]⟩)))))⟩
  · have := pm.2.2.mem_iff.1 m
    change z ∈ List.map _ (List.map _ (Option.toList _)) at this
    rw [B.ok.chg c.d.ok] at this; cases List.mem_singleton.1 this; rfl
  · rw [M.id, ite_eq_left cl.2, hd] at t
    have := Key.H_inj lt (Option.some.inj t)
    simp only [List.cons.injEq, LedgerRules.ChainCircuits.u_on oo c.d.ok.on] at this
    have : y.plan.q.hd.coin = x.2.coin := Int.natCast_inj.1 (Term.num.inj this.2.2.1)
    rw [← this, B.hd.2.2.1]; exact congrArg Ext.coin M.hd.2.2.2.2.1
include r
theorem fy_host (pr : Prs v) {n f b i z} {x : Exec (cD lt P two Kc) × Body Term} (mn : n ∈ v.nodes) (mx : x.1 ∈ n.exec) (hd : x.1.head = (cD lt P two Kc).head x.2)
    (h : IFm EE w v f x.1) (tg : f.tag = x.2.x.toNat) (pl : f.plan = none) (k : (f.ins ++ f.outs ++ f.chg).all nameOk = true)
    (ch : x.1.mv.chg = [z]) (nz : z.1 ∈ nids v) : FY w s (nids v) v.ev (hostF s b f i) x := by
  obtain ⟨e1, e2, e3⟩ := h.2.2 pl
  simp only [e1, e2, e3, List.all_append, Bool.and_eq_true, List.all_eq_true, List.forall_mem_map] at k
  refine ⟨tg, fun a m q => ?_, fun y m => ?_, .inr ⟨rfl, Nat.mul_add_mod .., ?_⟩⟩
  · obtain ⟨⟨y, j⟩, u, rfl⟩ := List.mem_map.1 m
    rcases List.mem_append.1 (List.fst_mem_of_mem_zipIdx u) with u | u <;> obtain ⟨_, t, rfl⟩ := List.mem_map.1 u
    · cases q
    · obtain ⟨y, my, rfl⟩ := List.mem_map.1 (e2 ▸ t)
      exact (c.ext_cases r p (k.1.2 y my)).symm.imp (·.1) fun ⟨n, a, q⟩ => ⟨n, a, q ▸ List.mem_map_of_mem my⟩
  · have o := k.2 y m; cases List.mem_singleton.1 (ch ▸ m)
    simp only [hostF, e3, ch, List.map_cons, List.head?_cons, Option.map_some, Option.getD_some]
    exact (c.ext_cases r p o).imp_right fun q => ⟨nz, q.2.2.2.1.trans (congrArg (2 * · + 1) nm_id.1), q.2.2.2.2.trans nm_id.2⟩
  · obtain ⟨_, _, W⟩ := iv.wch mn
    refine (Nat.mod_two_eq_zero_or_one _).imp_right fun o => ?_
    obtain ⟨y, my, ⟨a, t⟩, _⟩ := (W.ext mx).2 (hd ▸ o)
    refine (pr y my).elim (fun q => by rw [a, hd] at q; exact q) fun ⟨j, u, q, e⟩ => ?_
    have := List.findIdx?_eq_none_iff.1 (h.1.symm.trans pl) (some u) (p.1 ▸ mem_plans.2 ⟨j, q⟩)
    exact absurd this (by simpa using (iv.id_of q e).trans (congrArg some t))
omit p in
theorem blk2_add (pr : Prs v) {tip b tab held vs hon} (L : BlkFresh accts roles w s) (e : addBlock EE w tip b tab held vs hon = v)
    (hb : hon = true → ∃ ks, vs.mapM w.pack? = some ks ∧ List.Perm b (ks.map (·.pack))) {ev} (q : v.ev = ev :: w.ev) (ob : obN ev = true)
    (x : DeliverySim.Ext w s τ v (CoreLeakView.lowerEv g s ev) τ') (nd : nids w <+: nids v) : v.nodes = w.nodes ∨ BlkFresh accts roles v (CoreLeakView.lowerEv g s ev) := by
  refine (block_forms c.inv e).imp_right fun ⟨n, ep, fm, a1, a2, p, hd, _, f2⟩ => ?_
  obtain ⟨_, _, _, b1, b2, hc, bg, nz⟩ := (block_zip c.inv e).2.resolve_left (by simp [a1])
  cases List.append_cancel_left (a1.symm.trans b1); cases a2.symm.trans b2; cases q.symm.trans a2
  obtain ⟨_, _, _, lo⟩ := low_node (g := g) (s := s) w.nodes.length tip ep vs fm hon
  have mn : n ∈ v.nodes := a1 ▸ List.mem_append_right _ (.head _)
  have hon' : ∀ {r y z}, z ∈ (fresh n).zip (bods b) → Cl w r y → y.id = some z.1.head.txid → FX accts roles w s (CoreLeakView.formOf s r z.2.x.toNat z.1.head.fee) z.1 ∧
      FY w s (nids v) v.ev (CoreLeakView.formOf s r z.2.x.toNat z.1.head.fee) z := fun m cl t => have mx := (List.mem_filter.1 (List.of_mem_zip m).1).1
    ⟨c.fx_plan cl (plan_mv c.d c.dl iv mn mx (by rw [← cl.1]; unfold World.plan?; rw [p.1]) t) _, c.fy_plan iv p mn mx (zip_heads hd _ m) cl t⟩
  have key : BG (fun f z => FX accts roles w s f z.1 ∧ FY w s (nids v) v.ev f z) (fsOf s w.nodes.length vs fm hon) ((fresh n).zip (bods b)) := by
    unfold fsOf; split <;> rename_i pu
    · obtain ⟨h1, pu⟩ := Bool.and_eq_true_iff.1 pu; obtain ⟨ks, mk, bp⟩ := hb h1
      have A := PostAnswers.all2_and (Q := fun u => (s.t.pack u).1.own = []) (all2_mapM mk) (by simpa using pu)
      have pm : BG (FM w s) (vs.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten := BG.flat ⟨_, A, .refl _⟩ fun _ _ e => (c.sim.k.yes _ _ e.1 e.2).2.1.2.2.2.2
      replace pm := pm.perm bp.symm.flatten
      have fs : (vs.map fun u => (s.t.pack u).1).flatMap (·.forms) = (vs.flatMap (CoreLeakView.ents s)).map (·.1) := by
        rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
        exact congrArg _ (List.map_congr_left fun u m => let ⟨_, _, e⟩ := all2_l A u m; (c.sim.k.yes _ _ e.1 e.2).2.1.1)
      have := pm.map (S := fun f t => ∃ y e, FM w s y e ∧ f = y.1 ∧ t = e.1) (f := (·.1)) (g := (·.1)) fun y e h => ⟨y, e, h, rfl, rfl⟩
      replace this := this.perm (.of_eq (List.map_snd_zip (l₁ := fresh n) (Nat.le_of_eq ((List.length_map _).symm.trans
        ((congrArg List.length hd).symm.trans (List.length_map _))))).symm)
      rw [fs]; refine bg_imp (bg_memR (bg_zip this)) fun f z ⟨⟨_, m⟩, y, e, ⟨r, u, _, cl, _, f0, k, _⟩, e1, e2⟩ => ?_
      have t := zip_heads hd _ m
      have := hon' m cl (by rw [t, (c.sim.p.yes r u cl.1).id, ite_eq_left cl.2, ← k.hd.1, e2]; rfl)
      rw [e1, f0, ← k.hd.2.1, ← k.hd.2.2, ← e2]; rw [t] at this; exact this
    · rw [← List.zipIdx_map_fst 0 fm] at bg
      have : ∀ {α β γ : Type} {R : β → γ → Prop} {f : α → β} {l m}, BG R (List.map f l) m → BG (fun a => R (f a)) l m := by
        rintro _ _ _ _ _ l _ ⟨k, a, p⟩; refine ⟨k, ?_, p⟩; clear p
        induction l generalizing k with
        | nil => cases a; exact .nil
        | cons y l ih => cases a with | cons x a => exact .cons x (ih _ a)
      rw [← List.map_id (List.zip _ _)]
      refine (bg_memR (this bg)).map fun y z ⟨⟨mf, m⟩, h, tg⟩ => ?_
      have mz := (List.of_mem_zip m).1
      unfold formI; split <;> rename_i pl
      · obtain ⟨y, a, t⟩ := planOf_some (h.1.symm.trans pl); rw [h.2.1, tg]; exact hon' m ⟨a, c.inv.closed a t⟩ t
      · obtain ⟨u, _, _, t, _⟩ := Safe.linked (N := slot c.dl c.d) (cx c.d _) (List.Subset.refl _) iv n mn _ (List.mem_filter.1 mz).1
        have o := List.all_eq_true.1 ob _ (List.fst_mem_of_mem_zipIdx mf)
        have ch : z.1.mv.chg = [(u.b.cmF, (u.chg oo P).v.toNat)] := by rw [t]; rfl
        exact ⟨c.fx_host r p iv h pl o (f2 _ mz).2.2 ch, c.fy_host iv r p pr mn (List.mem_filter.1 mz).1 (zip_heads hd _ m) h tg pl o ch
          (nz _ mz _ (List.mem_append_right _ (ch ▸ .head _)))⟩
  intro a k t
  rw [a1] at t; rw [Tab.node, lo, DeliverySim.get_snoc, c.sim.k.len.2.2]
  rcases LedgerRules.get_snoc t with t | ⟨rfl, rfl⟩
  · rw [ite_eq_right (Nat.ne_of_lt (List.getElem?_eq_some_iff.1 t).1)]
    exact bg_imp (L a k t) fun _ _ h => ⟨h.1, h.2.1.mono x, h.2.2.mono x nd (q ▸ List.subset_cons_self ..)⟩
  · rw [ite_eq_left rfl]; erw [List.headD_eq_head?_getD, hc]
    exact bg_imp (bg_memR key) fun _ _ h => ⟨(f2 _ (List.of_mem_zip h.1.2).1).1, h.2.1.mono x, h.2.2.mono x (List.prefix_refl _) fun _ => id⟩
end Cw
end LedgerRules.Criterion.CoalitionObjects
