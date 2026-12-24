import LedgerRules.SlotSortingCores
set_option linter.unusedSectionVars false
/-! The wire-order core against the games' core, on all runs. -/
namespace LedgerRules.Criterion.PlanWorlds.WireOrder
open LedgerRules.PassiveSlot
open LedgerRules.Criterion.UnseenMerges hiding Pair SP Sim admit_S agg_ok cG count_S de_dq fG fS frame_tr instKeysDesignS kind obl_S oeq_tr owes priv_S seen_tr sim_K ti whole_S
open LedgerRules.ChainCircuits
variable (lt : Term → Term → Bool) (P : Par)
variable {P} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role}
abbrev SP (P Hs accts roles) := Play (designSH P Hs) accts roles
structure Pair (u : KP P Hs accts roles) (p : SP P Hs accts roles) : Prop where
  lt : p.lt = u.lt
  ev : p.x = u.x ∧ p.act = u.act ∧ ∀ mde, fair mde p.w = fair mde u.w
  len : p.ms.length = u.ms.length ∧ p.w.view.length = u.ms.length
  inp : ∀ (k : Nat) a b, u.ms[k]? = some a → p.ms[k]? = some b → TI u.lt P a.input b.input
  ent : ∀ (k : Nat) e d, u.x[k]? = some e → p.w.view.reverse[k]? = some d → TE u.lt P (PlanWorlds.inp u k) e (PlanWorlds.ent u k) d
  adm : ∀ m, m.formed (symEnv accts roles p.lt) p.w = true → ∃ n, TI u.lt P n.input m.input ∧ n.formed (symEnv accts roles u.lt) u.w = true ∧
    (step (symEnv accts roles u.lt) u.w n).isSome = (step (symEnv accts roles p.lt) p.w m).isSome
  tx : ∀ v, txD p v = txD u v
variable (P Hs) in
def Sim : Prop := ∀ accts roles, (∀ p : SP P Hs accts roles, ∃ u, Pair u p) ∧ ∀ u : KP P Hs accts roles, ∃ p, Pair u p
end LedgerRules.Criterion.PlanWorlds.WireOrder
/-! The wire-order core against the games' core: whole runs. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.PlanWorlds.WireOrder
open LedgerRules.PassiveSlot
open LedgerRules.Criterion.UnseenMerges hiding Pair SP Sim admit_S agg_ok cG count_S de_dq fG fS frame_tr instKeysDesignS kind obl_S oeq_tr owes priv_S seen_tr sim_K ti whole_S
open LedgerRules.ChainCircuits TwoOrders TwoOrders.WireForms List
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {lt : Term → Term → Bool}
variable (P Hs lt)
abbrev cG := designH P Hs Term (symOps lt)
abbrev fG : WireForms.Alt (cG P Hs lt) := ⟨dPack, dBlk, (cG P Hs lt).mkBlk, (cG P Hs lt).agg⟩
abbrev fS : WireForms.Alt (cG P Hs lt) := ⟨pS lt P, bS lt P, (designSH P Hs Term (symOps lt)).mkBlk, (designSH P Hs Term (symOps lt)).agg⟩
variable {P Hs lt}
theorem de_dq {Q i e d d'} (g : DE (fG P Hs lt) (fS P Hs lt) i e d d') : (DQ Q d' → DQ Q d) ∧ (Closed (symOps lt) Q → DQ Q d → DQ Q d') := by
  have r : ∀ {d}, (DQ Q d → DQ Q d) ∧ (Closed (symOps lt) Q → DQ Q d → DQ Q d) := ⟨id, fun _ => id⟩
  have k : ∀ {a a' b b'}, (DQ Q a' → DQ Q a) ∧ (Closed (symOps lt) Q → DQ Q a → DQ Q a') → (DQ Q b' → DQ Q b) ∧ (Closed (symOps lt) Q → DQ Q b → DQ Q b') →
      (DQ Q (.cons a' b') → DQ Q (.cons a b)) ∧ (Closed (symOps lt) Q → DQ Q (.cons a b) → DQ Q (.cons a' b')) := fun x y => by
    simp only [dq_cons]; exact ⟨And.imp x.1 y.1, fun c => And.imp (x.2 c) (y.2 c)⟩
  cases g with
  | send => exact k r (k r (k r (k dq_pS r))) | mine => exact k r (k r (k dq_bS r)) | forge => exact k r (k r (k dq_bS r))
  | forgeNo => exact k r (k dq_bS r) | offer => exact k r dq_pS | _ => exact r
theorem agg_ok (hP : P.Ok) (hv : P.vt = .empty) (hl : PLaw P Hs Ok) (t : StrictTotal lt) (ms v)
    (r : run (symEnv accts roles lt) (World.start (WireForms.alt _ (fG P Hs lt))) ms = some v) : AggOk (fS P Hs lt) (symEnv accts roles lt) v := by
  intro y m op ks z mk e0
  have n := knows_sym (accts := accts) (roles := roles) (lt := lt); have law := hl.sound _ (Safe.ord_of t) (numInj_sym lt)
  have cl := run_clean (n.duty hl.pub (virtPub_empty hv) hP law) r fun _ _ => trivial
  have od := Priv.Age.run_noV hP hv hl.pub law r
  obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 e0
  clear e0
  have A := archOk hP law y.chain; have q := archQ (o := symOps lt) (P := P) (Hs := nrm P Hs) (od.nodes y m)
  have wq := fun a => A.wordQ (y := a) Priv.Age.old_closed hl.pub q.1 q.2
  have pk : ∀ k ∈ ks.map (·.pack), DQ (Priv.Age.Old v.t) (dPack k) := forall_mem_map.2 fun k u => (od.packs k (mk k u)).1
  refine ⟨Priv.Age.Old v.t, fun x o => ?_, dq_pack.2 fun x u => dq_pack.1 (aggQ wq pk e) x (mem_sortOn.1 u), ?_⟩
  · have nc : ∀ N, ∀ y ∈ (range N).map ((symEnv accts roles lt).coin v.t), ¬ Priv.Age.Old v.t y := fun N =>
      forall_mem_map.2 fun i _ h => Nat.lt_irrefl _ (h (Nat.mul_mod_right ..))
    refine (known_old (nc _) o).trans (Eq.trans (congrFun (KR.kn ⟨fun x u => ?_, fun x u => ?_⟩) x) (known_old (nc _) o).symm)
    · simp only [pruned, mem_append, mem_flatMap] at u ⊢
      exact u.imp (.imp_right fun ⟨z, a, b⟩ => ⟨z, a, dq_bS.1 (fun _ => id) x b⟩) fun ⟨z, a, b⟩ => ⟨z, a, dq_pS.1 (fun _ => id) x b⟩
    · rcases mem_append.1 u with u | u
      · rcases mem_append.1 u with u | u
        · exact .inl (mem_append_left _ (mem_append_left _ u))
        · obtain ⟨z, a, b⟩ := mem_flatMap.1 u
          exact .inr (dq_bS.2 (n.cl _) (fun j p => n.mem _ j (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨z, a, p⟩))) (cl.nodes y m z (mem_of_mem_take a) j p)) x b)
      · obtain ⟨z, a, b⟩ := mem_flatMap.1 u; obtain ⟨k, a', rfl⟩ := mem_map.1 a
        exact .inr (dq_pS.2 (n.cl _) (fun j p => n.mem _ j (mem_append_right _ (mem_flatMap.2 ⟨_, a, p⟩)) ((cl.packs k (mk k a')).1 j p)) x b)
  · refine (?_ : ∀ l : List (Pack Term), agg _ _ _ op l = some z → (∀ k ∈ l, DQ (Priv.Age.Old v.t) (dPack k)) → _) _ e pk
    clear e pk; intro l e pk
    unfold agg at e; split at e
    · cases (ite_some e).2; exact nofun
    · cases e; exact nofun
    · obtain ⟨an, ea, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨sts, es, e⟩ := Option.bind_eq_some_iff.1 e
      cases e
      intro s u; obtain ⟨_, a, u⟩ := mem_flatten.1 u; obtain ⟨x, mx, b⟩ := LedgerRules.mapM_mem es _ a
      obtain ⟨lw, g, rfl⟩ := Option.map_eq_some_iff.1 b; obtain ⟨j, _, rfl⟩ := mem_map.1 u
      have d := dq_pack.1 (pk _ (.head _)) x (mem_filter.1 mx).1
      exact ⟨dq_cons.2 ⟨dq_w.2 (wq _ (mem_of_getElem? ea)), dq_lw.2 (A.liftQ Priv.Age.old_closed hl.pub q.1 q.2 g)⟩,
        forall_mem_singleton.2 (Priv.Age.old_closed.vfact d.1 d.2 j)⟩
    · cases e
theorem owes (hP : P.Ok) (hv : P.vt = .empty) (hl : PLaw P Hs Ok) (t : StrictTotal lt) :
    WireForms.Owes (fG P Hs lt) (fS P Hs lt) (symEnv accts roles lt) KR := by
  have n := knows_sym (accts := accts) (roles := roles) (lt := lt)
  refine ⟨⟨fun K k => Bool.eq_iff_iff.2 ⟨fun h => can_iff.2 (dq_pS.1 (can_iff.1 h)), fun h => can_iff.2 (dq_pS.2 (n.cl K) (can_iff.1 h))⟩,
    fun K k => Bool.eq_iff_iff.2 ⟨fun h => can_iff.2 (dq_bS.1 (can_iff.1 h)), fun h => can_iff.2 (dq_bS.2 (n.cl K) (can_iff.1 h))⟩, fun _ _ => rfl, rfl, fun a b => ?_⟩,
    ⟨nofun, nofun⟩, fun _ _ => KR.kn, fun ms v r => ?_, agg_ok hP hv hl t⟩
  · refine Bool.eq_iff_iff.2 ?_
    rw [beq_iff_eq, beq_iff_eq]
    refine ⟨fun e => congrArg dPack ((map_inj_right fun x y z => (Laws.ent x y).1 (Doc.cons.inj z).2).1 (TwoOrders.list_inj (Doc.set.inj e))), fun e => ?_⟩
    rw [(Laws.pack ..).1 e]
  have cl := run_clean (n.duty hl.pub (virtPub_empty hv) hP (hl.sound _ (Safe.ord_of t) (numInj_sym _))) r fun _ _ => trivial
  refine ⟨fun y m a b => KR.kn ⟨fun x q => ?_, fun x q => ?_⟩, fun i e d d' k k' g s ⟨k1, k2⟩ => ⟨fun x q => add_mem.2 ((add_mem.1 q).imp ((de_dq g).1 (fun _ => id) x) (k1 ·)), fun x q => ?_⟩⟩
  · simp only [mem_append, mem_flatMap] at q ⊢; exact q.imp_left (.imp_left fun ⟨z, u, v⟩ => ⟨z, u, dq_bS.1 (fun _ => id) x v⟩)
  · rw [append_assoc] at q ⊢
    refine (mem_append.1 q).elim (fun q => .inr ?_) fun q => .inl (mem_append_right _ q)
    obtain ⟨z, u, v⟩ := mem_flatMap.1 q
    exact dq_bS.2 (n.cl _) (fun j p => n.mem _ j (mem_append_left _ (mem_flatMap.2 ⟨z, u, p⟩)) (cl.nodes y m z u j p)) x v
  · rcases add_mem.1 q with q | q
    · exact .inr ((de_dq g).2 (n.cl _) (fun j p => n.mem _ j (add_mem.2 (.inl p)) (cl.K j (s p))) x q)
    · exact (k2 x q).imp (fun u => add_mem.2 (.inr u)) (mono_sym (accts := accts) (roles := roles) (lt := lt) _ _ x fun _ u => add_mem.2 (.inr u))
theorem ti (m : Move (WireForms.alt _ (fG P Hs lt))) : TI lt P m.input (WireForms.reM (fS P Hs lt) m).input := by
  have n : ∀ (k : Nat) l, k ≠ 3 → k ≠ 4 → TI lt P (.tup k l) (.tup k l) := fun k l a b => .same fun r =>
    ⟨fun e => a (Int.ofNat_inj.1 (Doc.n.inj (Doc.cons.inj e).1)), fun e => b (Int.ofNat_inj.1 (Doc.n.inj (Doc.cons.inj e).1))⟩
  cases m <;> simp only [WireForms.reM, Move.input, steps_re (F := fG P Hs lt) (F' := fS P Hs lt)]
  case forge => exact .forge ..
  case offer => exact .offer ..
  case plan q _ =>
    generalize q.outs.map _ ++ _ = l
    induction l with
    | nil => exact .same fun _ => ⟨nofun, nofun⟩
    | cons y _ ih => cases y; exact ih; exact .same fun _ => ⟨nofun, nofun⟩
  case join hos _ => cases hos <;> exact .same fun _ => ⟨nofun, nofun⟩
  all_goals first | exact n _ _ (by decide) (by decide) | exact .same fun _ => ⟨nofun, nofun⟩
theorem sim_K (hP : P.Ok) (hv : P.vt = .empty) (hl : PLaw P Hs Ok) : Sim P Hs := fun accts roles => by
  have pair : ∀ {lt} (t : StrictTotal lt) (ms : List (Move (WireForms.alt _ (fG P Hs lt)))) (w : World (WireForms.alt _ (fG P Hs lt))) X r r', KR w.K X.1 → VT _ (fS P Hs lt) ms.reverse w.ev w.view X.2 →
      Pair (accts := accts) (roles := roles) ⟨lt, t, ms, w, r⟩ ⟨lt, t, ms.map (WireForms.reM (fS P Hs lt)), WireForms.put (fS P Hs lt) w X, r'⟩ := fun {lt} t ms w X r _ k v =>
    ⟨rfl, ⟨rfl, Prod.ext rfl (map_map.trans (map_congr_left fun m _ => (re_re m).2)), WireForms.fair_put (w := w)⟩, ⟨length_map _, v.get.1.2.2.trans length_reverse⟩,
      fun j a b x y => (Option.some.inj ((getElem?_map.trans (congrArg _ x)).symm.trans y) : WireForms.reM (F := fG P Hs lt) (fS P Hs lt) a = b) ▸ ti a, fun j e d x y => by
        have := v.get.2 j e d x y; rw [reverse_reverse] at this
        change TE _ _ ((ms.map Move.input).getD j .nil) e (w.view.reverse.getD j .nil) d
        generalize getD _ j _ = i at this; generalize getD _ j _ = d0 at this
        cases this with
        | same z => exact .same z
        | mine => exact .mine ..
        | forgeNo _ _ _ z => exact .forgeNo _ _ _ z | forge _ _ _ _ _ z => exact .forge _ _ _ _ _ z
        | unseen => exact .unseen | none => exact .none _ | send => exact .send .. | no => exact .no | offer => exact .offer ..,
      fun (m : Move (WireForms.alt _ (fS P Hs lt))) f => by
        have a := adm (X := X) (owes hP hv hl t) r k (WireForms.reM _ m); have b := ti (WireForms.reM _ m); rw [(re_re m).1] at a b
        exact ⟨_, b, a.2.symm.trans f, a.1.symm⟩, fun v => by
        unfold txD; erw [put_pack (w := w) (X := X) v]; cases h : w.pack? v <;> erw [h] <;> rfl⟩
  refine ⟨fun ⟨lt, t, ms, w, r⟩ => ?_, fun ⟨lt, t, ms, w, r⟩ => ?_⟩
  · have e : (ms.map (WireForms.reM (F := fS P Hs lt) (fG P Hs lt))).map (WireForms.reM (fS P Hs lt)) = ms := map_map.trans ((map_congr_left fun m _ => (re_re m).1).trans (map_id' _))
    have := runs (owes (accts := accts) (roles := roles) hP hv hl t) (ms.map (WireForms.reM (F := fS P Hs lt) (fG P Hs lt))).reverse
    generalize ms.map (WireForms.reM (F := fS P Hs lt) (fG P Hs lt)) = ns at e this; subst e
    rw [← map_reverse, reverse_reverse] at this; erw [r] at this
    generalize z : run _ _ ns = a at this
    cases this with | some q => obtain ⟨X, rfl, k, v⟩ := q; exact ⟨_, pair t ns _ X z r k v⟩
  · have r0 := r; rw [← reverse_reverse ms] at r0
    obtain ⟨_, r', X, rfl, k, v⟩ := (runs (owes hP hv hl t) ms.reverse).left r0
    erw [← map_reverse, reverse_reverse] at r'
    exact ⟨_, pair t ms w X r r' k v⟩
end LedgerRules.Criterion.PlanWorlds.WireOrder
