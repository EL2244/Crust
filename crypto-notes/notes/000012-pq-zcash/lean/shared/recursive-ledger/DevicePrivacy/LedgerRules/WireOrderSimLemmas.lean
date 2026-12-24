import DevicePrivacy.LedgerRules.WireFormMoveLemmas
import DevicePrivacy.LedgerRules.WireOrderDefs
import DevicePrivacy.LedgerRules.TwinWholeRuns
import DevicePrivacy.LedgerRules.PrivacyOrderOblivious
import DevicePrivacy.LedgerRules.CoinAge
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The wire-order core against the games' core: whole runs. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.TwoOrders.WireForms
open List
variable {W : Type} [DecidableEq W] {c : Core W} {F F' : Alt c} {E : Env W} {KR : List W → List W → Prop}
inductive VT (F F' : Alt c) : List (Move (alt c F)) → List Ev → List (Doc W) → List (Doc W) → Prop
  | nil : VT F F' [] [] [] []
  | cons {m e d d' ms x a b} : DE F F' m.input e d d' → VT F F' ms x a b → VT F F' (m :: ms) (e :: x) (d :: a) (d' :: b)
theorem VT.get {ms x a b} (h : VT F F' ms x a b) : (x.length = ms.length ∧ a.length = ms.length ∧ b.length = ms.length) ∧ ∀ (j : Nat) e d', x.reverse[j]? = some e →
    b.reverse[j]? = some d' → DE F F' ((ms.reverse.map Move.input).getD j .nil) e (a.reverse.getD j .nil) d' := by
  induction h with
  | nil => exact ⟨⟨rfl, rfl, rfl⟩, nofun⟩
  | @cons m e d d' ms x a b p _ ih =>
    refine ⟨by simp [ih.1], fun j y z u v => ?_⟩
    simp only [reverse_cons, map_append, getD_eq_getElem?_getD, getElem?_append, length_reverse, length_map, ih.1] at u v ih ⊢
    split at u
    · simp only [‹j < ms.length›, ite_true] at v ⊢; exact ih.2 j y z u v
    · have q : j - ms.length = 0 := by simpa using (List.getElem?_eq_some_iff.1 u).1
      simp only [‹¬j < ms.length›, q, ite_false] at u v ⊢; cases u; cases v; exact p
abbrev add (d : Doc W) (k : List W) := d.words.foldl (fun l x => if l.contains x then l else x :: l) k
structure Owes (F F' : Alt c) (E : Env W) (KR : List W → List W → Prop) : Prop where
  wd : Wd F F' E
  z : KR [] []
  kn : ∀ k k', KR k k' → E.knows k' = E.knows k
  at' : ∀ ms v, run E (World.start (alt c F)) ms = some v → (∀ n ∈ v.nodes, ∀ a b,
    E.knows (n.chain.flatMap (fun b => (F'.docBlk b).words) ++ a ++ b) = E.knows (n.chain.flatMap (fun b => (F.docBlk b).words) ++ a ++ b)) ∧
    ∀ i e d d' k k', DE F F' i e d d' → d.words ⊆ v.K → KR k k' → KR (add d k) (add d' k')
  ag : ∀ ms v, run E (World.start (alt c F)) ms = some v → AggOk F' E v
theorem runs (h : Owes F F' E KR) : ∀ ms, OR (fun w w' => ∃ X, w' = put F' w X ∧ KR w.K X.1 ∧ VT F F' ms w.ev w.view X.2)
    (run E (World.start (alt c F)) ms.reverse) (run E (World.start (alt c F')) (ms.map (reM F')).reverse)
  | [] => .some ⟨([], []), rfl, h.z, .nil⟩
  | m :: ms => by
    rw [map_cons, run_snoc, run_snoc]
    refine (runs h ms).bind fun w _ r _ ⟨X, e, k, t⟩ => ?_
    subst e
    refine (w_step h.wd (h.kn _ _ k) (h.at' _ _ r).1 (h.ag _ _ r) m).imp fun v _ s _ ⟨u, e, d, d', a, b, g, z⟩ => ?_
    obtain ⟨_, _, p, ⟨q, y⟩, _⟩ := step_said s
    subst a b; injection p with _ p; injection q with q0 q; subst q0
    exact ⟨(add d' X.1, d' :: X.2), rfl, (h.at' (m :: ms).reverse _ (by rw [run_snoc, r]; exact s)).2 _ _ _ _ _ _ g y (z ▸ k), .cons g (p ▸ q ▸ t)⟩
theorem re_re (m : Move (alt c F')) : reM F' (reM F m) = m ∧ (reM F m).disk = m.disk := by cases m <;> exact ⟨rfl, rfl⟩
theorem steps_re (st) : docSteps (c := alt c F') st = docSteps (c := alt c F) st := by krfl
theorem adm (h : Owes F F' E KR) {ms w X} (r : run E (World.start (alt c F)) ms = some w) (k : KR w.K X.1) (m) :
    (step E (put F' w X) (reM F' m)).isSome = (step E w m).isSome ∧ (reM F' m).formed E (put F' w X) = m.formed E w := by
  have a : (step E (put F' w X) (reM F' m)).isSome = (step E w m).isSome :=
    (w_step h.wd (h.kn _ _ k) (h.at' _ _ r).1 (h.ag _ _ r) m).isSome
  refine ⟨a, ?_⟩
  cases m <;> first | exact a | rfl | (simp only [reM, Move.formed, put_len]; try rfl)
end DevicePrivacy.LedgerRules.Criterion.TwoOrders.WireForms
namespace DevicePrivacy.LedgerRules.Criterion.UnseenMerges
open LedgerRules.ChainCircuits TwoOrders TwoOrders.WireForms List
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt : Term → Term → Bool}
variable (P two R lt)
abbrev qS (lt : Term → Term → Bool) (P : Par) (k : PP Term) : Doc Term := .cons (pS lt P k.1) (dParts k.2)
abbrev cG := designQ P two R Term (symOps lt)
abbrev fG : WireForms.Alt (cG P two R lt) := ⟨dPP, dBlk, (cG P two R lt).mkBlk, (cG P two R lt).agg⟩
abbrev fS : WireForms.Alt (cG P two R lt) := ⟨qS lt P, bS lt P, (designT P two R Term (symOps lt)).mkBlk, (cG P two R lt).agg⟩
variable {P two R lt}
theorem dq_pS {Q} {k : Pack Term} : (DQ Q (pS lt P k) → DQ Q (dPack k)) ∧ (Closed (symOps lt) Q → DQ Q (dPack k) → DQ Q (pS lt P k)) :=
  ⟨fun h => dq_dl.2 fun y m => (dq_cons.1 (dq_dl.1 h y m)).2, fun c h => dq_dl.2 fun y m =>
    dq_cons.2 ⟨dq_w.2 (c.m (dq_body.1 (dq_pack.1 h y m).1).1), dq_dl.1 h y m⟩⟩
theorem dq_qS {Q} {k : PP Term} : (DQ Q (qS lt P k) → DQ Q (dPP k)) ∧ (Closed (symOps lt) Q → DQ Q (dPP k) → DQ Q (qS lt P k)) :=
  ⟨fun h => dq_cons.2 ((dq_cons.1 h).imp_left dq_pS.1), fun c h => dq_cons.2 ((dq_cons.1 h).imp_left (dq_pS.2 c))⟩
theorem dq_bS {Q} {b : Blk Term} : (DQ Q (bS lt P b) → DQ Q (dBlk b)) ∧ (Closed (symOps lt) Q → DQ Q (dBlk b) → DQ Q (bS lt P b)) :=
  ⟨fun h => dq_dl.2 fun y m => dq_pS.1 (dq_dl.1 h y m), fun c h => dq_dl.2 fun y m => dq_pS.2 c (dq_dl.1 h y m)⟩
theorem de_dq {Q i e d d'} (g : DE (fG P two R lt) (fS P two R lt) i e d d') : (DQ Q d' → DQ Q d) ∧ (Closed (symOps lt) Q → DQ Q d → DQ Q d') := by
  have r : ∀ {d}, (DQ Q d → DQ Q d) ∧ (Closed (symOps lt) Q → DQ Q d → DQ Q d) := ⟨id, fun _ => id⟩
  have k : ∀ {a a' b b'}, (DQ Q a' → DQ Q a) ∧ (Closed (symOps lt) Q → DQ Q a → DQ Q a') → (DQ Q b' → DQ Q b) ∧ (Closed (symOps lt) Q → DQ Q b → DQ Q b') →
      (DQ Q (.cons a' b') → DQ Q (.cons a b)) ∧ (Closed (symOps lt) Q → DQ Q (.cons a b) → DQ Q (.cons a' b')) := fun x y => by
    simp only [dq_cons]; exact ⟨And.imp x.1 y.1, fun c => And.imp (x.2 c) (y.2 c)⟩
  cases g with
  | send => exact k r (k r (k r (k dq_qS r))) | mine => exact k r (k r (k dq_bS r)) | forge => exact k r (k r (k dq_bS r))
  | forgeNo => exact k r (k dq_bS r) | offer => exact k r dq_qS | _ => exact r
def KR (k k' : List Term) : Prop := k ⊆ k' ∧ ∀ a ∈ k', a ∈ k ∨ Term.known k a = true
theorem KR.kn {k k'} (h : KR k k') : Term.known k' = Term.known k := funext fun x => Bool.eq_iff_iff.2 ⟨fun e => by
  have : ∀ (t : Term) b, Term.built k'.contains b t = true → Term.built k.contains b t = true := fun t => by
    have q : ∀ a, Proper a → k'.contains a = true → Term.built k.contains false a = true := fun a p m =>
      (h.2 a (contains_iff_mem.1 m)).elim (known_mem · p) id
    induction t with
    | cons a r i j => intro b; cases b; exact id; exact fun z => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 z).imp (i _) (j _))
    | h t a i => intro b; cases b; exact fun z => (Bool.or_eq_true_iff.1 z).elim (q _ trivial) fun z => Bool.or_eq_true_iff.2 (.inr (i _ z)); exact id
    | _ => intro b; cases b <;> first | exact id | exact q _ trivial
  exact this x _ e, mono_sym (accts := []) (roles := []) (lt := Term.lt) _ _ x h.1⟩
theorem add_mem {d : Doc Term} {k x} : x ∈ add d k ↔ x ∈ d.words ∨ x ∈ k := ⟨fold_inv (P := fun l => x ∈ l → x ∈ d.words ∨ x ∈ k) _ _
  (fun l y m a => by split; exact a; exact fun q => (mem_cons.1 q).elim (fun e => .inl (e ▸ m)) a) .inr, fold_mem _ _⟩
theorem known_old {T} {A C : List Term} (c : ∀ y ∈ C, ¬ Priv.Age.Old T y) {x} (o : Priv.Age.Old T x) : Term.known (A ++ C) x = Term.known A x := by
  have q : ∀ y, Priv.Age.Old T y → (A ++ C).contains y = A.contains y := fun y o => Bool.eq_iff_iff.2 (by
    rw [contains_iff_mem, contains_iff_mem, mem_append]; exact or_iff_left fun m => c y m o)
  have : ∀ x b, Priv.Age.Old T x → Term.built (A ++ C).contains b x = Term.built A.contains b x := fun x => by
    induction x with
    | cons a r i j => intro b o; cases b; rfl; simp only [Term.built, i _ o.1, j _ o.2]
    | h t a i => intro b o; cases b; simp only [Term.built, i _ o, q _ o]; rfl
    | _ => intro b o; cases b <;> first | rfl | exact q _ o
  exact this x _ o
theorem agg_ok (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (t : StrictTotal lt) (ms v)
    (r : run (symEnv accts roles lt) (World.start (WireForms.alt _ (fG P two R lt))) ms = some v) : AggOk (fS P two R lt) (symEnv accts roles lt) v := by
  intro y m op ks z mk e0
  have n := knows_sym (accts := accts) (roles := roles) (lt := lt); have law := hGap_sound _ two hP R (Safe.ord_of t) (numInj_sym lt) hl
  have cl := run_clean (n.duty (hGap_pub two R) (virtPub_empty hv) hP law) r fun _ _ => trivial
  have od := Priv.Age.run_noV hP hv (hGap_pub two R) law r
  obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 e0
  clear e0
  have A := archOk hP law y.chain; have q := archQ (o := symOps lt) (P := P) (Hs := hGap P two R) (od.nodes y m)
  have wq := fun a => A.wordQ (y := a) Priv.Age.old_closed (hGap_pub two R) q.1 q.2
  have pk : ∀ k ∈ (ks.map (·.pack)).map (·.1), DQ (Priv.Age.Old v.t) (dPack k) := forall_mem_map.2 (forall_mem_map.2 fun k u => (cl_pp.1 (od.packs k (mk k u)).1).1)
  refine ⟨Priv.Age.Old v.t, fun x o => ?_, cl_pp.2 ⟨dq_pack.2 fun x u => dq_pack.1 (aggQ wq pk e) x (mem_sortOn.1 u),
    cl_pT (forall_mem_map.2 fun k u => (cl_pp.1 (od.packs k (mk k u)).1).2)⟩, ?_⟩
  · have nc : ∀ N, ∀ y ∈ (range N).map ((symEnv accts roles lt).coin v.t), ¬ Priv.Age.Old v.t y := fun N =>
      forall_mem_map.2 fun i _ h => Nat.lt_irrefl _ (h (Nat.mul_mod_right ..))
    refine (known_old (nc _) o).trans (Eq.trans (congrFun (KR.kn ⟨fun x u => ?_, fun x u => ?_⟩) x) (known_old (nc _) o).symm)
    · simp only [pruned, mem_append, mem_flatMap] at u ⊢
      exact u.imp (.imp_right fun ⟨z, a, b⟩ => ⟨z, a, dq_bS.1 (fun _ => id) x b⟩) fun ⟨z, a, b⟩ => ⟨z, a, dq_qS.1 (fun _ => id) x b⟩
    · rcases mem_append.1 u with u | u
      · rcases mem_append.1 u with u | u
        · exact .inl (mem_append_left _ (mem_append_left _ u))
        · obtain ⟨z, a, b⟩ := mem_flatMap.1 u
          exact .inr (dq_bS.2 (n.cl _) (fun j p => n.mem _ j (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨z, a, p⟩))) (cl.nodes y m z (mem_of_mem_take a) j p)) x b)
      · obtain ⟨z, a, b⟩ := mem_flatMap.1 u; obtain ⟨k, a', rfl⟩ := mem_map.1 a
        exact .inr (dq_qS.2 (n.cl _) (fun j p => n.mem _ j (mem_append_right _ (mem_flatMap.2 ⟨_, a, p⟩)) ((cl.packs k (mk k a')).1 j p)) x b)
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
      exact ⟨dq_cons.2 ⟨dq_w.2 (wq _ (mem_of_getElem? ea)), dq_lw.2 (A.liftQ Priv.Age.old_closed (hGap_pub two R) q.1 q.2 g)⟩,
        forall_mem_singleton.2 (Priv.Age.old_closed.vfact d.1 d.2 j)⟩
    · cases e
theorem owes (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (t : StrictTotal lt) :
    WireForms.Owes (fG P two R lt) (fS P two R lt) (symEnv accts roles lt) KR := by
  have n := knows_sym (accts := accts) (roles := roles) (lt := lt)
  refine ⟨⟨fun K k => Bool.eq_iff_iff.2 ⟨fun h => can_iff.2 (dq_qS.1 (can_iff.1 h)), fun h => can_iff.2 (dq_qS.2 (n.cl K) (can_iff.1 h))⟩,
    fun K k => Bool.eq_iff_iff.2 ⟨fun h => can_iff.2 (dq_bS.1 (can_iff.1 h)), fun h => can_iff.2 (dq_bS.2 (n.cl K) (can_iff.1 h))⟩, fun _ _ => rfl, rfl, fun a b => ?_⟩,
    ⟨nofun, nofun⟩, fun _ _ => KR.kn, fun ms v r => ?_, agg_ok hP hv hl t⟩
  · refine Bool.eq_iff_iff.2 ?_
    rw [beq_iff_eq, beq_iff_eq]
    refine ⟨fun e => congrArg dPP (Prod.ext ((map_inj_right fun x y z => (Laws.ent x y).1 (Doc.cons.inj z).2).1 (TwoOrders.list_inj (Doc.set.inj (Doc.cons.inj e).1)))
      ((parts_inj ..).1 (Doc.cons.inj e).2)), fun e => ?_⟩
    rw [(pp_inj ..).1 e]
  have cl := run_clean (n.duty (hGap_pub two R) (virtPub_empty hv) hP (hGap_sound _ two hP R (Safe.ord_of t) (numInj_sym _) hl)) r fun _ _ => trivial
  refine ⟨fun y m a b => KR.kn ⟨fun x q => ?_, fun x q => ?_⟩, fun i e d d' k k' g s ⟨k1, k2⟩ => ⟨fun x q => add_mem.2 ((add_mem.1 q).imp ((de_dq g).1 (fun _ => id) x) (k1 ·)), fun x q => ?_⟩⟩
  · simp only [mem_append, mem_flatMap] at q ⊢; exact q.imp_left (.imp_left fun ⟨z, u, v⟩ => ⟨z, u, dq_bS.1 (fun _ => id) x v⟩)
  · rw [append_assoc] at q ⊢
    refine (mem_append.1 q).elim (fun q => .inr ?_) fun q => .inl (mem_append_right _ q)
    obtain ⟨z, u, v⟩ := mem_flatMap.1 q
    exact dq_bS.2 (n.cl _) (fun j p => n.mem _ j (mem_append_left _ (mem_flatMap.2 ⟨z, u, p⟩)) (cl.nodes y m z u j p)) x v
  · rcases add_mem.1 q with q | q
    · exact .inr ((de_dq g).2 (n.cl _) (fun j p => n.mem _ j (add_mem.2 (.inl p)) (cl.K j (s p))) x q)
    · exact (k2 x q).imp (fun u => add_mem.2 (.inr u)) (mono_sym (accts := accts) (roles := roles) (lt := lt) _ _ x fun _ u => add_mem.2 (.inr u))
theorem ti (m : Move (WireForms.alt _ (fG P two R lt))) : TI lt P m.input (WireForms.reM (fS P two R lt) m).input := by
  have n : ∀ (k : Nat) l, k ≠ 3 → k ≠ 4 → TI lt P (.tup k l) (.tup k l) := fun k l a b => .same fun r =>
    ⟨fun e => a (Int.ofNat_inj.1 (Doc.n.inj (Doc.cons.inj e).1)), fun e => b (Int.ofNat_inj.1 (Doc.n.inj (Doc.cons.inj e).1))⟩
  cases m <;> simp only [WireForms.reM, Move.input, steps_re (F := fG P two R lt) (F' := fS P two R lt)]
  case forge => exact .forge ..
  case offer => exact .offer ..
  case plan q _ =>
    generalize q.outs.map _ ++ _ = l
    induction l with
    | nil => exact .same fun _ => ⟨nofun, nofun⟩
    | cons y _ ih => cases y; exact ih; exact .same fun _ => ⟨nofun, nofun⟩
  case join hos _ => cases hos <;> exact .same fun _ => ⟨nofun, nofun⟩
  all_goals first | exact n _ _ (by decide) (by decide) | exact .same fun _ => ⟨nofun, nofun⟩
theorem sim_K (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) : Sim P two R := fun accts roles => by
  have pair : ∀ {lt} (t : StrictTotal lt) (ms : List (Move (WireForms.alt _ (fG P two R lt)))) (w : World (WireForms.alt _ (fG P two R lt))) X r r', KR w.K X.1 → VT _ (fS P two R lt) ms.reverse w.ev w.view X.2 →
      Pair (accts := accts) (roles := roles) ⟨lt, t, ms, w, r⟩ ⟨lt, t, ms.map (WireForms.reM (fS P two R lt)), WireForms.put (fS P two R lt) w X, r'⟩ := fun {lt} t ms w X r _ k v =>
    ⟨rfl, ⟨rfl, Prod.ext rfl (map_map.trans (map_congr_left fun m _ => (re_re m).2)), WireForms.fair_put (w := w)⟩, ⟨length_map _, v.get.1.2.2.trans length_reverse⟩,
      fun j a b x y => (Option.some.inj ((getElem?_map.trans (congrArg _ x)).symm.trans y) : WireForms.reM (F := fG P two R lt) (fS P two R lt) a = b) ▸ ti a, fun j e d x y => by
        have := v.get.2 j e d x y; rw [reverse_reverse] at this
        change TE _ _ ((ms.map Move.input).getD j .nil) e (w.view.reverse.getD j .nil) d
        generalize getD _ j _ = i at this; generalize getD _ j _ = d0 at this
        cases this with
        | same z => exact .same z
        | mine => exact .mine ..
        | forgeNo _ _ _ z => exact .forgeNo _ _ _ z | forge _ _ _ _ _ z => exact .forge _ _ _ _ _ z
        | unseen => exact .unseen | none => exact .none _ | send => exact .send .. | no => exact .no | offer => exact .offer ..,
      fun (m : Move (WireForms.alt _ (fS P two R lt))) f => by
        have a := adm (X := X) (owes hP hv hl t) r k (WireForms.reM _ m); have b := ti (WireForms.reM _ m); rw [(re_re m).1] at a b
        exact ⟨_, b, a.2.symm.trans f, a.1.symm⟩, fun v => by
        unfold txD; erw [put_pack (w := w) (X := X) v]; cases h : w.pack? v <;> erw [h] <;> rfl⟩
  refine ⟨fun ⟨lt, t, ms, w, r⟩ => ?_, fun ⟨lt, t, ms, w, r⟩ => ?_⟩
  · have e : (ms.map (WireForms.reM (F := fS P two R lt) (fG P two R lt))).map (WireForms.reM (fS P two R lt)) = ms := map_map.trans ((map_congr_left fun m _ => (re_re m).1).trans (map_id' _))
    have := runs (owes (accts := accts) (roles := roles) hP hv hl t) (ms.map (WireForms.reM (F := fS P two R lt) (fG P two R lt))).reverse
    generalize ms.map (WireForms.reM (F := fS P two R lt) (fG P two R lt)) = ns at e this; subst e
    rw [← map_reverse, reverse_reverse] at this; erw [r] at this
    generalize z : run _ _ ns = a at this
    cases this with | some q => obtain ⟨X, rfl, k, v⟩ := q; exact ⟨_, pair t ns _ X z r k v⟩
  · have r0 := r; rw [← reverse_reverse ms] at r0
    obtain ⟨_, r', X, rfl, k, v⟩ := (runs (owes hP hv hl t) ms.reverse).left r0
    erw [← map_reverse, reverse_reverse] at r'
    exact ⟨_, pair t ms w X r r' k v⟩
end DevicePrivacy.LedgerRules.Criterion.UnseenMerges
#print axioms LedgerRules.Criterion.UnseenMerges.sim_K
