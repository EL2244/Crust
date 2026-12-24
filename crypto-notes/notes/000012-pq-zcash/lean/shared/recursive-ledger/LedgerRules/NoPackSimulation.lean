import LedgerRules.WireFormMove
import LedgerRules.WireOrderSimLemmas
import LedgerRules.WireOrderPrivacy
/-! The recursive design's node model (wire order and pool parts, the tower profile) against the games' core, while no pack is shown. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.UnseenMerges.PoolPartsShown
open LedgerRules.ChainCircuits TwoOrders TwoOrders.WireForms TwoOrders.WireForms.DroppedParts List
def designPS (P : Par) (two : Bool) (K : Nat) (cap : Option Nat) : Design := fun W _ o => prof o (designS P two K W o) cap
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt : Term → Term → Bool}
local notation "cP" => pf (symOps lt) (cG P two R lt) (fS P two R lt)
local notation "cK" => WireForms.alt (cG P two R lt) (fG P two R lt)
local notation "EE" => symEnv accts roles lt
local notation "dn" => DroppedParts.reM (o := symOps lt) (F := fS P two R lt) (fG P two R lt)
/-- free of the atoms N -/
def No (N : Nat → Nat → Prop) : Term → Prop
  | .coin a i => ¬ N a i | .cons a b => No N a ∧ No N b | .h _ a => No N a | _ => True
variable {N : Nat → Nat → Prop}
theorem no_list : ∀ {xs : List Term}, No N (.ofList xs) ↔ ∀ x ∈ xs, No N x
  | [] => by simp [Term.ofList, No] | x :: xs => by simp [Term.ofList, No, no_list (xs := xs)]
theorem no_built {ok} (h : ∀ x, ok x = true → No N x) : ∀ x b, Term.built ok b x = true → No N x := by
  intro x; induction x with
  | cons a b p q => intro k e; cases k <;> simp [Term.built] at e; exact ⟨p _ e.1, q _ e.2⟩
  | h g a p => intro k e; cases k <;> simp [Term.built] at e; exact e.elim (h _) (p _)
  | coin a b => intro k e; cases k <;> simp [Term.built] at e; exact h _ e
  | _ => exact fun _ _ => trivial
theorem no_closed : Closed (symOps lt) (No N) := ⟨fun _ _ h => no_list.2 h, fun _ => trivial⟩
theorem known_via {A B : List Term} (h : ∀ y ∈ A, No N y → Proper y → Term.known B y = true) : ∀ x b, No N x →
    Term.built A.contains b x = true → Term.built B.contains b x = true := fun x => by
  have q : ∀ a, No N a → Proper a → A.contains a = true → Term.built B.contains false a = true := fun a n p m => h a (contains_iff_mem.1 m) n p
  induction x with
  | cons a r i j => intro b n; cases b; exact id; exact fun z => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 z).imp (i _ n.1) (j _ n.2))
  | h t a i => intro b n; cases b; exact fun z => (Bool.or_eq_true_iff.1 z).elim (q _ n trivial) fun z => Bool.or_eq_true_iff.2 (.inr (i _ n z)); exact id
  | _ => intro b n; cases b <;> first | exact id | exact q _ n trivial
/-- coins of steps that prove (pv, oldest first) or are to come -/
def Idle (pv : List Bool) (a _i : Nat) : Prop := a % 3 = 0 ∧ pv.getD (a / 3 - 1) true = true
theorem run_t {c : Core Term} {E} : ∀ (ms : List (Move c)) {w}, run E (World.start c) ms.reverse = some w → w.t = ms.length + 1
  | [], _, r => by cases r; rfl
  | m :: ms, w, r => by rw [TwoOrders.run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r; rw [Priv.DeliverySim.PostAnswers.step_t s, run_t ms ru]; rfl
variable (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (t : StrictTotal lt)
include hP hv hl t
theorem run_no (pv : List Bool) : ∀ (ms : List (Move cK)) {w}, ms.reverse.map isProve <+: pv → (∀ m ∈ ms, basM m) →
    run EE (World.start _) ms.reverse = some w → Clean (No (Idle pv)) w
  | [], _, _, _, r => by cases r; exact ⟨nofun, all_one nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  | m :: ms, v, p, g, r => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨w, ru, s⟩ := bind_some r
    rw [reverse_cons, map_append] at p
    have ih := run_no pv ms ((prefix_append ..).trans p) (fun m q => g m (.tail _ q)) ru
    have D : Duty cK { EE with coin := fun t i => if pv.getD (t - 1) true then .num 0 else .coin (3 * t) i } (No (Idle pv)) :=
      core_duty no_closed (hGap_pub two R) (virtPub_empty hv) hP (hGap_sound _ two hP R (Safe.ord_of t) (numInj_sym lt) hl)
        (fun K x k e => no_built (fun y q => k y (by simpa using q)) x _ e)
        (fun t i => by dsimp only; split; trivial; next n => exact fun h => n (by simpa using h.2)) (fun t i h => by have := h.1; omega) (fun t h => by have := h.1; omega)
        fun p j => by simp [pak, pakV, key, box, symOps, symEnv, No, Term.ofList]
    refine step_clean D ih (m := m) (Eq.trans ?_ s) fun _ _ => trivial
    have e : pv.getD (w.t - 1) true = isProve m := by obtain ⟨z, rfl⟩ := p; simp [run_t ms ru]
    have g := g m (.head _)
    cases m
    case plan => cases (g : _ = 0); simp only [step, ite_true, e, isProve]; rfl
    all_goals simp only [step, Priv.Age.steps_coin, e, isProve] <;> rfl
omit hP hv hl
/-- parts of honest packs: one txid each, in order -/
def Can (lt : Term → Term → Bool) (P : Par) (N : Nat → Nat → Prop) (k : Pack Term × List (Piece Term)) : Prop :=
  (∀ y ∈ k.2, (∃ z ∈ k.1, y.live = [z.1.m (symOps lt) P]) ∧ y.dead = [] ∧ ∃ a i, y.word = .coin a i ∧ N a i) ∧ Srt lt Piece.doc k.2
abbrev PP := Pack Term × List (Piece Term)
def idT (lt : Term → Term → Bool) (P : Par) (k : Pack Term) : List Term := Doc.sortOn lt .w ((k.map (·.1)).map (·.m (symOps lt) P))
def pT (lt : Term → Term → Bool) (P : Par) (op : AggOp) (ks : List PP) (k : Pack Term) : List (Piece Term) := let l := idT lt P k
  Doc.sortOn lt Piece.doc ((((if op = .merge then ks else ks.take 1).flatMap (·.2)).filter (·.live.any l.contains)).map fun y =>
    { y with live := y.live.filter l.contains, dead := Doc.sortOn lt .w (y.dead ++ y.live.filter (!l.contains ·)) })
omit t in
theorem mem_ids {k : Pack Term} {i} : (idT lt P k).contains i = true ↔ ∃ z ∈ k, z.1.m (symOps lt) P = i := by
  rw [contains_iff_mem]; exact mem_sortOn.trans (by erw [map_map]; exact mem_map)
omit t in
theorem parts_eq {op ks k} (h : ∀ x ∈ ks, Can lt P N x) : pT lt P op ks k = Doc.sortOn lt Piece.doc
    (((if op = .merge then ks else ks.take 1).flatMap (·.2)).filter (·.live.any (idT lt P k).contains)) := by
  refine congrArg (Doc.sortOn lt Piece.doc) ((map_congr_left fun y m => ?_).trans (map_id' _))
  obtain ⟨m, a⟩ := mem_filter.1 m; obtain ⟨x, u, m⟩ := mem_flatMap.1 m
  obtain ⟨⟨z, _, e⟩, d, _⟩ := (h x (by split at u; exact u; exact mem_of_mem_take u)).1 y m
  cases y; cases e; cases d; simp only [any_cons, any_nil, Bool.or_false] at a
  simp only [filter_cons, a, ite_true, filter_nil, Bool.not_true, Bool.false_eq_true, ite_false, append_nil, Doc.sortOn, mergeSort_nil]
omit t in
theorem parts_mem {op ks k y} (h : ∀ x ∈ ks, Can lt P N x) (m : y ∈ pT lt P op ks k) :
    (∃ x ∈ ks, y ∈ x.2) ∧ ∃ z ∈ (k : Pack Term), y.live = [z.1.m (symOps lt) P] := by
  rw [parts_eq h] at m; obtain ⟨m, a⟩ := mem_filter.1 (mem_sortOn.1 m); obtain ⟨x, u, m⟩ := mem_flatMap.1 m
  have u : x ∈ ks := by split at u; exact u; exact mem_of_mem_take u
  obtain ⟨⟨z, _, e⟩, _⟩ := (h x u).1 y m
  rw [e, any_cons, any_nil, Bool.or_false] at a; obtain ⟨z', b, c⟩ := mem_ids.1 a
  exact ⟨⟨x, u, m⟩, z', b, c ▸ e⟩
theorem run_can (pv : List Bool) : ∀ (ms : List (Move cP)) {w}, ms.reverse.map isProve <+: pv → (∀ m ∈ ms, basM m) →
    run EE (World.start _) ms.reverse = some w → ∀ k, some k ∈ w.packs → Can lt P (Idle pv) k.pack
  | [], _, _, _, r => by cases r; exact nofun
  | m :: ms, v, p, g, r => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨w, ru, s⟩ := bind_some r
    rw [reverse_cons, map_append] at p
    have ih := run_can pv ms ((prefix_append ..).trans p) (fun m q => g m (.tail _ q)) ru
    intro k mk
    rcases step_packs' (fun _ _ _ => rfl) (g m (.head _)) s k mk with h | ⟨h, _, _, _, _, _, _, _, _, _, q⟩ | ⟨_, op, _, _, ks, h, q⟩
    · exact ih k h
    · obtain ⟨_, q1, e⟩ := Option.map_eq_some_iff.1 q; obtain ⟨x, q2, rfl⟩ := Option.map_eq_some_iff.1 q1; obtain ⟨y, q⟩ := Priv.DeliverySim.prove_one q2
      rw [← (Prod.mk.inj e).1]; dsimp only; rw [q]
      exact ⟨forall_mem_singleton.2 ⟨⟨y, .head _, mergeSort_singleton _⟩, rfl, _, _, rfl, Nat.mul_mod_right .., by obtain ⟨z, rfl⟩ := p; simp [run_t ms ru, h]⟩, pairwise_singleton ..⟩
    · obtain ⟨x, _, e⟩ := Option.map_eq_some_iff.1 q
      have c : ∀ x ∈ ks.map (·.pack), Can lt P (Idle pv) x := forall_mem_map.2 fun y u => ih y (h y u)
      rw [← (Prod.mk.inj e).1]
      exact ⟨fun y u => let ⟨⟨x, a, b⟩, d⟩ := parts_mem c u; ⟨d, ((c x a).1 y b).2⟩, srt_sortOn t ..⟩
omit t in
/-- a step that returns one of its arguments returns its parts -/
theorem parts_same {X} {a : Arch Term X} {op z k} {ks : List PP} {x : PP} (h : ∀ x ∈ ks, Can lt P N x) (e : agg (symOps lt) P a op (ks.map (·.1)) = some z) (p : k ~ z.1) (m : x ∈ ks)
    (q : x.1 = k) : x.2 = pT lt P op ks k := by
  have em : ∀ y ∈ ks, y.1 = [] → y.2 = [] := fun y u n => eq_nil_iff_forall_not_mem.2 fun s v => by
    obtain ⟨⟨_, b, _⟩, _⟩ := (h y u).1 s v; rw [n] at b; cases b
  have fin : (if op = .merge then ks else ks.take 1).flatMap (·.2) = x.2 → x.2 = pT lt P op ks k := fun f => by
    rw [parts_eq h, f, filter_eq_self.2 fun y u => ?_]; exact (mergeSort_of_pairwise (h x m).2).symm
    obtain ⟨⟨s, b, c⟩, _⟩ := (h x m).1 y u; rw [c, any_cons, mem_ids.2 ⟨s, q ▸ b, rfl⟩]; rfl
  cases op with
  | merge =>
    cases (ite_some e).2
    obtain ⟨l, r, rfl⟩ := append_of_mem m
    have n : k.length = (l.map (·.1)).flatten.length + (k.length + (r.map (·.1)).flatten.length) := by
      have := p.length_eq; simp only [map_append, map_cons, flatten_append, flatten_cons, length_append, q] at this; exact this
    have z : ∀ s : List (Pack Term × List (Piece Term)), (∀ y ∈ s, y ∈ l ++ x :: r) → (s.map (·.1)).flatten.length = 0 → s.flatMap (·.2) = [] := fun s u n =>
      flatMap_eq_nil_iff.2 fun y v => em y (u y v) (flatten_eq_nil_iff.1 (length_eq_zero_iff.1 n) _ (mem_map_of_mem v))
    obtain ⟨n1, n2⟩ := (fun a b c (h : a = b + (a + c)) => (by omega : b = 0 ∧ c = 0)) _ _ _ n
    refine fin ?_
    rw [if_pos rfl, flatMap_append, flatMap_cons, z l (fun _ => mem_append_left _) n1, z r (fun _ u => mem_append_right _ (.tail _ u)) n2]; simp
  | lift =>
    match ks, m, e, fin with
    | [_], m, _, fin => cases mem_singleton.1 m; exact fin (by simp)
  | cut =>
    match ks, m, e, fin, em, h with
    | y :: r, m, e, fin, em, h =>
      cases e
      rcases mem_cons.1 m with rfl | u; exact fin (by simp)
      have n : k = [] := eq_nil_iff_forall_not_mem.2 fun s v => by
        have := (mem_filter.1 (p.subset v)).2
        rw [Bool.not_eq_true', any_eq_false] at this; exact this s (mem_flatten.2 ⟨_, mem_map_of_mem u, q ▸ v⟩) (beq_self_eq_true _)
      rw [em x m (q.trans n)]
      exact (eq_nil_iff_forall_not_mem.2 fun s v => by obtain ⟨_, _, b, _⟩ := parts_mem h v; rw [n] at b; cases b).symm
include hP hv hl
theorem agg_ok (ms : List (Move cP)) {w X} (g : ∀ m ∈ ms, basM m) (r : run EE (World.start cP) ms.reverse = some w)
    (r' : run EE (World.start cK) (ms.map dn).reverse = some (DroppedParts.put (fG P two R lt) w X)) : DroppedParts.AggOk (fG P two R lt) EE w := by
  intro y m0 op ks z mk e0
  have n := knows_sym (accts := accts) (roles := roles) (lt := lt); have law := hGap_sound _ two hP R (Safe.ord_of t) (numInj_sym lt) hl
  have cl := run_clean (n.duty (hGap_pub two R) (virtPub_empty hv) hP law) r' fun _ _ => trivial
  have od := run_no hP hv hl t (ms.reverse.map isProve) (ms.map dn) (by
    rw [← map_reverse, map_map, map_congr_left (g := isProve) fun m _ => by cases m <;> rfl]; exact prefix_rfl)
    (forall_mem_map.2 fun m u => by have := g m u; cases m <;> exact this) r'
  have cn := run_can t _ ms prefix_rfl g r
  have nc : ∀ M, ∀ y ∈ (range M).map ((EE).coin w.t), ¬ No (Idle (ms.reverse.map isProve)) y := fun M =>
    forall_mem_map.2 fun i _ h => h ⟨Nat.mul_mod_right .., by simp [run_t ms r]⟩
  generalize Idle _ = N at od cn nc
  have m := mem_map_of_mem (f := DroppedParts.reN (fG P two R lt)) m0
  have mk' : ∀ k ∈ ks, some (DroppedParts.reK (fG P two R lt) k) ∈ (DroppedParts.put (fG P two R lt) w X).packs := fun k u => mem_map_of_mem (f := Option.map _) (mk k u)
  have c : ∀ x ∈ ks.map (·.pack), Can lt P N x := forall_mem_map.2 fun y u => cn y (mk y u)
  obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 e0
  clear e0
  have gc := no_closed (lt := lt) (N := N)
  refine ⟨?_, can_iff.2 (dq_dl.2 fun s u x v => ?_), fun x u q => parts_same c (map_map.symm ▸ e :) (sortOn_perm ..) (mem_map_of_mem u)
    ((map_inj_right fun x y z => (Laws.ent x y).1 (Doc.cons.inj z).2).1 (TwoOrders.list_inj (Doc.set.inj q)))⟩
  rotate_left
  · obtain ⟨⟨k, a, b⟩, _⟩ := parts_mem c u
    refine n.mem _ x (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨k, a, mem_append_right _ (words_list.2 ⟨_, mem_map_of_mem b, v⟩)⟩))) ?_
    obtain ⟨⟨_, _, e1⟩, e2, _, _, e3, _⟩ := (c k a).1 s b
    simp only [Piece.doc, e1, e2, e3, Doc.list, Doc.bag, Doc.words, map_cons, map_nil, mem_append, mem_cons, not_mem_nil, or_false, false_or] at v
    rcases v with rfl | rfl <;> trivial
  have A := archOk hP law y.chain; have q := archQ (o := symOps lt) (P := P) (Hs := hGap P two R) (od.nodes _ m)
  have wq := fun a => A.wordQ (y := a) gc (hGap_pub two R) q.1 q.2
  have pk : ∀ k ∈ ks.map (·.pack.1), DQ (No N) (dPack k) := forall_mem_map.2 fun k u => (od.packs _ (mk' k u)).1
  refine ⟨No N, fun x o => Bool.eq_iff_iff.2 ⟨known_via (fun x u nx px => ?_) x _ o, known_via (fun x u nx px => ?_) x _ o⟩,
    dq_pS.2 gc (dq_pack.2 fun x u => dq_pack.1 (aggQ wq pk e) x (mem_sortOn.1 u)), ?_⟩
  · refine known_mem (mem_append_left _ ?_) px
    replace u := (mem_append.1 u).resolve_right fun u => nc _ x u nx
    simp only [pruned, mem_append, mem_flatMap, mem_map] at u ⊢
    exact u.imp (.imp_right fun ⟨z, a, b⟩ => ⟨z, a, dq_bS.1 (fun _ => id) x b⟩) fun ⟨_, ⟨z, a, rfl⟩, b⟩ => ⟨_, ⟨z, a, rfl⟩, mem_append_left _ (dq_pS.1 (fun _ => id) x b)⟩
  · rcases mem_append.1 ((mem_append.1 u).resolve_right fun u => nc _ x u nx) with u | u
    · rcases mem_append.1 u with u | u
      · exact known_mem (mem_append_left _ (mem_append_left _ (mem_append_left _ u))) px
      · obtain ⟨z, a, b⟩ := mem_flatMap.1 u
        exact dq_bS.2 (n.cl _) (fun j p => n.mem _ j (mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨z, a, p⟩)))) (cl.nodes _ m z (mem_of_mem_take a) j p)) x b
    · obtain ⟨z, a, b⟩ := mem_flatMap.1 u; obtain ⟨k, a', rfl⟩ := mem_map.1 a
      have kn := (dq_pS (P := P) (k := k.pack.1)).2 (n.cl (pubA cK EE w.t (DroppedParts.reN _ y) (ks.map (·.pack.1)))) fun j p => n.mem _ j
        (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem a', p⟩))) ((cl.packs _ (mk' k a')).1 j p)
      refine (mem_append.1 b).elim (kn x) fun b => ?_
      obtain ⟨_, s0, v⟩ := words_list.1 b; obtain ⟨s, b, rfl⟩ := mem_map.1 s0
      obtain ⟨⟨j, mj, e1⟩, e2, _, _, e3, e4⟩ := (c _ a).1 s b
      simp only [Piece.doc, e1, e2, e3, Doc.list, Doc.bag, Doc.words, map_cons, map_nil, mem_append, mem_cons, not_mem_nil, or_false, false_or] at v
      rcases v with rfl | rfl
      · exact absurd e4 nx
      · exact kn _ (words_list.2 ⟨_, mem_map_of_mem mj, .head _⟩)
  · refine (?_ : ∀ l : List (Pack Term), agg _ _ _ op l = some z → (∀ k ∈ l, DQ (No N) (dPack k)) → _) _ e pk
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
      exact ⟨dq_cons.2 ⟨dq_w.2 (wq _ (mem_of_getElem? ea)), dq_lw.2 (A.liftQ gc (hGap_pub two R) q.1 q.2 g)⟩,
        forall_mem_singleton.2 (gc.vfact d.1 d.2 j)⟩
    · cases e
theorem wdS : Wd (fS P two R lt) (fG P two R lt) EE := let h := (owes (accts := accts) (roles := roles) (R := R) hP hv hl t).wd
  ⟨fun _ _ => (h.pack ..).symm, fun _ _ => (h.blk ..).symm, fun _ _ => (h.mk' ..).symm, h.agg.symm, fun _ _ => (h.inj ..).symm⟩
theorem go (ms : List (Move cP)) {w X} (g : ∀ m ∈ ms, oneM EE m) (r : run EE (World.start cP) ms.reverse = some w)
    (r' : run EE (World.start cK) (ms.map dn).reverse = some (DroppedParts.put (fG P two R lt) w X)) (k : KR X.1 w.K) {m} (o : oneM EE m) : DroppedParts.Goal (fG P two R lt) EE w X m :=
  DroppedParts.w_step' (wdS hP hv hl t) (fun n u a b => (((owes hP hv hl t).at' _ _ r').1 _ (mem_map_of_mem u) a b).symm) (agg_ok hP hv hl t ms (fun m u => (g m u).bas) r r') (fun _ _ _ => rfl) (kn_of k.kn.symm _) o
theorem runs : ∀ ms : List (Move cP), (∀ m ∈ ms, oneM EE m) → OR (fun w w' => ∃ X, w' = DroppedParts.put (fG P two R lt) w X ∧ KR X.1 w.K ∧ VT _ (fS P two R lt) (ms.map dn) w.ev X.2 w.view)
    (run EE (World.start cP) ms.reverse) (run EE (World.start cK) (ms.map dn).reverse)
  | [], _ => .some ⟨([], []), rfl, ⟨nofun, nofun⟩, .nil⟩
  | m :: ms, o => by
    rw [map_cons, TwoOrders.run_snoc, TwoOrders.run_snoc]
    refine (runs ms fun m q => o m (.tail _ q)).bind fun w _ r r' ⟨X, e, k, v⟩ => ?_
    subst e
    refine (go hP hv hl t ms (fun m q => o m (.tail _ q)) r r' k (o m (.head _))).imp fun _ _ s s' ⟨u, e, d, d', a, b, g, z⟩ => ?_
    obtain ⟨_, _, p, ⟨q, _⟩, _⟩ := step_said s; obtain ⟨_, _, _, ⟨q', y⟩, _⟩ := step_said s'
    subst a b; injection p with _ p; injection q with q0 q; injection q' with q1; subst q0 q1
    exact ⟨(add d' X.1, d' :: X.2), rfl, ((owes hP hv hl t).at' ((m :: ms).map dn).reverse _ (by rw [map_cons, TwoOrders.run_snoc, r']; exact s')).2 _ _ _ _ _ _ g y (z ▸ k),
      .cons g (p ▸ q ▸ v)⟩
omit hP hv hl t
/-- the coalition C is shown no pool pack and offers none; fresh coins -/
def dark (C : List Role) (x : List Ev) : Bool := x.all fun
  | .send _ l => !l.any C.contains | .offer .. => false | .plan _ _ _ _ _ _ _ _ _ _ _ _ tape _ => tape == 0 | _ => true
theorem dark_moves {c : Core Term} : ∀ (ms : List (Move c)) {w}, run EE (World.start c) ms.reverse = some w → dark roles w.ev = true → ∀ m ∈ ms, oneM EE m
  | [], _, _, _ => nofun
  | m :: ms, w, r, o => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r
    obtain ⟨e, _, a, _, t⟩ := step_said s
    rw [a] at o; obtain ⟨o1, o⟩ := Bool.and_eq_true_iff.1 o
    refine forall_mem_cons.2 ⟨?_, dark_moves ms ru o⟩
    cases m with
    | send => cases e <;> cases t; exact (Bool.not_eq_true' _).mp o1
    | offer => cases e <;> cases t; cases o1
    | plan => obtain ⟨_, t⟩ := t; cases e <;> cases t; exact beq_iff_eq.1 o1
    | _ => trivial
abbrev SP (P two R accts roles) := Play (designPS P two R none) accts roles
/-- written in the games' core, in the recursive design's model, and the parts of an offer -/
inductive TJ (lt : Term → Term → Bool) (P : Par) : Doc Term → Doc Term → Doc Term → Prop
  | ti {a b} : TI lt P a b → TJ lt P a b .nil
  | offer (k s x) : TJ lt P (.tup 4 [dPack k, s]) (.tup 4 [.cons (pS lt P k) x, s]) x
structure Pair (u : KP P two R accts roles) (p : SP P two R accts roles) : Prop where
  lt : p.lt = u.lt
  ev : p.x = u.x ∧ p.act = u.act ∧ ∀ mde, fair mde p.w = fair mde u.w
  len : p.ms.length = u.ms.length ∧ p.w.view.length = u.ms.length
  inp : ∀ (k : Nat) a b, u.ms[k]? = some a → p.ms[k]? = some b → TI u.lt P a.input b.input
  ent : ∀ (k : Nat) e d, u.x[k]? = some e → p.w.view.reverse[k]? = some d → TE u.lt P (Criterion.inp u k) e (Criterion.ent u k) d
  adm : ∀ m, m.formed (symEnv accts roles p.lt) p.w = true → ∃ n x, TJ u.lt P n.input m.input x ∧ n.formed (symEnv accts roles u.lt) u.w = true ∧
    (step (symEnv accts roles p.lt) p.w m).isSome = ((step (symEnv accts roles u.lt) u.w n).isSome && can (symEnv accts roles u.lt) u.w.K x)
  tx : ∀ v, txD p v = txD u v
variable (P two R) in
def Sim : Prop := ∀ accts roles, (∀ p : SP P two R accts roles, dark roles p.x = true → ∃ u, Pair u p) ∧ ∀ u : KP P two R accts roles, dark roles u.x = true → ∃ p, Pair u p
def up : Move cK → Move cP
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a b d | .offer a b => .offer (a, []) b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
theorem tj (m : Move cP) : TJ lt P (dn m).input m.input (extra m) ∧ (oneM EE m → TI lt P (dn m).input m.input) := by
  have s : ∀ st, docSteps (c := cP) st = docSteps (c := WireForms.alt _ (fS P two R lt)) st := fun _ => by krfl
  have a := ti (dn m)
  cases m
  case offer => exact ⟨by simp only [DroppedParts.reM, Move.input, s, steps_re (F := fG P two R lt) (F' := fS P two R lt)]; exact .offer .., nofun⟩
  all_goals (simp only [Move.input, s]; exact ⟨.ti a, fun _ => a⟩)
theorem sim (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) : Sim P two R := fun accts roles => by
  have pair : ∀ {lt} (t : StrictTotal lt) (ms : List (Move (pf (symOps lt) (cG P two R lt) (fS P two R lt)))) (w : World (pf (symOps lt) (cG P two R lt) (fS P two R lt))) X r r',
      (∀ m ∈ ms, oneM (symEnv accts roles lt) m) → KR X.1 w.K → VT _ (fS P two R lt) (ms.reverse.map (DroppedParts.reM (fG P two R lt))) w.ev X.2 w.view →
      Pair (accts := accts) (roles := roles) ⟨lt, t, ms.map (DroppedParts.reM (fG P two R lt)), DroppedParts.put (fG P two R lt) w X, r'⟩ ⟨lt, t, ms, w, r⟩ := fun {lt} t ms w X r r' g k v =>
    ⟨rfl, ⟨rfl, Prod.ext rfl (map_map.trans (map_congr_left fun m _ => by cases m <;> rfl)).symm, fun mde => (DroppedParts.fair_put (w := w) mde).symm⟩,
      ⟨(length_map _).symm, v.get.1.2.2.trans ((length_map _).trans (length_reverse.trans (length_map _).symm))⟩,
      fun j a b x y => (Option.some.inj ((getElem?_map.trans (congrArg _ y)).symm.trans x) : DroppedParts.reM (o := symOps lt) (F := fS P two R lt) (fG P two R lt) b = a) ▸ (tj b).2 (g b (mem_of_getElem? y)), fun j e d x y => by
        have := v.get.2 j e d x y; rw [← map_reverse, reverse_reverse] at this
        change TE _ _ (((ms.map (DroppedParts.reM (fG P two R lt))).map Move.input).getD j .nil) e (X.2.reverse.getD j .nil) d
        generalize getD _ j _ = i at this; generalize getD _ j _ = d0 at this
        cases this with
        | same z => exact .same z
        | mine => exact .mine ..
        | forgeNo _ _ _ z => exact .forgeNo _ _ _ z | forge _ _ _ _ _ z => exact .forge _ _ _ _ _ z
        | unseen => exact .unseen | none => exact .none _ | send => exact .send .. | no => exact .no | offer => exact .offer ..,
      fun (m : Move (pf (symOps lt) (cG P two R lt) (fS P two R lt))) f => by
        have a : (step (symEnv accts roles lt) w m).isSome = ((step (symEnv accts roles lt) (DroppedParts.put (fG P two R lt) w X) (DroppedParts.reM _ m)).isSome &&
            can (symEnv accts roles lt) X.1 (extra m)) := (Classical.em _).elim (fun o => by
          rw [(go hP hv hl t ms.reverse (fun m u => g m (mem_reverse.1 u)) (by rw [reverse_reverse]; exact r) (by rw [← map_reverse, reverse_reverse]; exact r') k o).isSome]
          cases m <;> first | exact (Bool.and_true _).symm | cases o) (DroppedParts.w_adm (wdS hP hv hl t) k.kn.symm)
        refine ⟨_, _, (tj (accts := accts) (roles := roles) m).1, Eq.trans ?_ f, a⟩
        change Move.formed (c := WireForms.alt _ (fG P two R lt)) _ (DroppedParts.put _ w X) (DroppedParts.reM _ m) = m.formed _ w
        cases m <;> first | exact (a.trans (Bool.and_true _)).symm | rfl | (simp only [DroppedParts.reM, Move.formed, DroppedParts.put_len]; try rfl), fun v => by
        unfold txD; erw [DroppedParts.put_pack (w := w) (X := X) v]; cases h : w.pack? v <;> erw [h] <;> rfl⟩
  have on : ∀ {x}, dark roles (reverse x) = true → dark roles x = true := fun h => all_reverse.symm.trans h
  refine ⟨fun ⟨lt, t, ms, w, r⟩ o => ?_, fun ⟨lt, t, ms, w, r⟩ o => ?_⟩
  · have r0 := r; rw [← reverse_reverse ms] at r0
    have g := dark_moves _ r0 (on o)
    obtain ⟨_, r', X, rfl, k, v⟩ := (runs hP hv hl t ms.reverse g).left r0
    erw [← map_reverse, reverse_reverse] at r'
    exact ⟨_, pair t ms w X r r' (fun m u => g m (mem_reverse.2 u)) k v⟩
  · have e : (ms.map up).map (DroppedParts.reM (fG P two R lt)) = ms := map_map.trans ((map_congr_left fun m _ => by cases m <;> rfl).trans (map_id' _))
    have g : ∀ m ∈ ms.map up, oneM (symEnv accts roles lt) m := forall_mem_map.2 fun y u => by
      have := dark_moves ms.reverse (by rw [reverse_reverse]; exact r) (on o) y (mem_reverse.2 u); cases y <;> exact this
    have := runs hP hv hl t (ms.map up).reverse fun m q => g m (mem_reverse.1 q)
    generalize ms.map up = ns at e g this; subst e
    rw [← map_reverse, reverse_reverse] at this; erw [r] at this
    generalize z : run _ _ ns = a at this
    cases this with | some q => obtain ⟨X, rfl, k, v⟩ := q; exact ⟨_, pair t ns _ X z r g k v⟩
end LedgerRules.Criterion.UnseenMerges.PoolPartsShown
