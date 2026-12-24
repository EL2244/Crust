import LedgerRules.ListedServiceMoves
import LedgerRules.ListedMatching
import LedgerRules.RejectingCoreTransfer
import LedgerRules.PoolPackTransfer
import LedgerRules.SyncServiceNode
/-! Runs of the recursive view with lists against the refusing recursive design, nothing written. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.UnseenMerges.RefuseUnsorted
open LedgerRules.ChainCircuits TwoOrders TwoOrders.WireForms TwoOrders.WireForms.BlockCheck List
open PoolPartsShown.HonestTransfer (ext)
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role}
structure Ex (u : KP P two R accts roles) (v : SP P two R em accts roles) : Prop where
  note : ∀ i, (noteAt v.w i : Option (Note Term)) = noteAt u.w i
  kr : KR2 u.w.K v.w.K
  adm : ∀ k vw, v.w.K ⊆ k → ∀ m, (∀ k st, m = .offer k st → dor u.lt P em k = true) → m.formed (symEnv accts roles v.lt) { v.w with K := k, view := vw } = true →
    ∃ n, TISort u.lt P em n.input m.input ∧ n.formed (symEnv accts roles u.lt) (ext u k) = true ∧
      (step (symEnv accts roles u.lt) (ext u k) n).isSome = (step (symEnv accts roles v.lt) { v.w with K := k, view := vw } m).isSome
variable (P two em R) in
def SimPut : Prop := ∀ accts roles, (∀ p : SP P two R em accts roles, uncut em p.x = true → ∃ u, Pair u p ∧ Ex u p) ∧
  ∀ u : KP P two R accts roles, uncut em u.x = true → (∀ m ∈ u.ms, okF u.lt P em m.input) → ∃ p : SP P two R em accts roles, Pair u p ∧ Ex u p
theorem ex (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) {lt} (t : StrictTotal lt) {ms ns} {w : World (WireForms.alt _ (fG P two R lt))} {X} r r' (k : KR2 w.K X.1) :
    Ex (accts := accts) (roles := roles) ⟨lt, t, ms, w, r⟩ ⟨lt, t, ns, BlockCheck.put (fV P two em R lt) w X, r'⟩ := by
  refine ⟨fun i => BlockCheck.put_note (w := w) i, k, fun y vw s (m : Move (rj _ (fV P two em R lt))) d f => ?_⟩
  obtain ⟨e, o⟩ := dn_up m; replace o := o d; clear d; generalize up m = n at e o; subst e
  let z : World (WireForms.alt _ (fG P two R lt)) := { w with K := w.K ++ y, view := w.view ++ y.map .w }
  have h := owes (accts := accts) (roles := roles) (R := R) hP hv hl t
  have go := fun {m} => BlockCheck.w_step (F' := fV P two em R lt) (w := z) (X := (y, vw)) h.wd (KR2.kn ⟨fun a q => (mem_append.1 q).elim
    (fun q => (k.1 a q).imp (s ·) (mono_sym (accts := accts) (roles := roles) (lt := lt) _ _ a s)) .inl, fun a q => .inl (mem_append_right _ q)⟩) (h.at' _ _ r).1 (h.ag _ w r :) (jk hP) (m := m)
  have a : (step (symEnv accts roles lt) (BlockCheck.put (fV P two em R lt) z (y, vw)) (BlockCheck.reM _ n)).isSome = (step (symEnv accts roles lt) z n).isSome := by
    cases n
    case mine => exact BlockCheck.w_adm
    case forge => exact (go (m := .forge ..) (o.1 _ _ _ rfl)).isSome
    case agg => exact BlockCheck.w_admA
    case offer => exact (go (m := .offer ..) (o.2 _ _ rfl)).isSome
    all_goals exact (go (by trivial)).isSome
  refine ⟨n, (ti2 n o).1, Eq.trans ?_ f, a.symm⟩
  change n.formed _ z = Move.formed (c := rj _ (fV P two em R lt)) _ (BlockCheck.put _ z (y, vw)) (BlockCheck.reM _ n)
  cases n <;> first | exact a.symm | rfl | (simp only [BlockCheck.reM, Move.formed, BlockCheck.put_len]; try rfl)
theorem sim2 (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) : SimPut P two em R := fun accts roles => by
  have pair : ∀ {lt} (t : StrictTotal lt) (ms : List (Move (WireForms.alt _ (fG P two R lt)))) (w : World (WireForms.alt _ (fG P two R lt))) X r r',
      (∀ m ∈ ms, okF lt P em m.input) → KR2 w.K X.1 → VT em ms.reverse w.ev w.view X.2 →
      Pair (accts := accts) (roles := roles) ⟨lt, t, ms, w, r⟩ ⟨lt, t, ms.map (BlockCheck.reM (fV P two em R lt)), BlockCheck.put (fV P two em R lt) w X, r'⟩ := fun {lt} t ms w X r r' g k v =>
    ⟨rfl, ⟨rfl, Prod.ext rfl (map_map.trans (map_congr_left fun m _ => by cases m <;> rfl)), BlockCheck.fair_put (w := w)⟩, ⟨length_map _, v.get.1.2.2.trans length_reverse⟩,
      fun j a b x y => (Option.some.inj ((getElem?_map.trans (congrArg _ x)).symm.trans y) : BlockCheck.reM (F := fG P two R lt) (fV P two em R lt) a = b) ▸ (ti2 a (g a (mem_of_getElem? x))).1,
      fun j e d x y => by
        have l : j < ms.length := by have := (List.getElem?_eq_some_iff.1 x).1; rw [lens.1] at this; exact this
        have z := List.getElem?_eq_getElem l; generalize ms[j] = m at z
        have := v.get.2 j m e d (by rw [reverse_reverse]; exact z) x y
        rw [inp_at (p := ⟨lt, t, ms, w, r⟩) z]
        change TESort _ _ em m.input e (w.view.reverse.getD j .nil) d
        unfold D2 at this; split at this; exact .inr this
        refine .inl ⟨?_, (ti2 m (g m (mem_of_getElem? z))).2 (Bool.not_eq_true _ ▸ ‹_›)⟩
        generalize m.input = i at this; generalize getD _ j _ = d0 at this
        cases this with
        | same z => exact .same z
        | mine => exact .mine ..
        | forgeNo _ _ _ z => exact .forgeNo _ _ _ z | forge _ _ _ _ _ z => exact .forge _ _ _ _ _ z
        | unseen => exact .unseen | none => exact .none _ | send => exact .send .. | no => exact .no | offer => exact .offer ..,
      fun (m : Move (rj _ (fV P two em R lt))) f => by
        refine (Classical.em (∀ k st, m = .offer k st → dor lt P em k = true)).imp (fun d => ?_) fun d => by
          simp only [Classical.not_forall] at d; obtain ⟨k, st, rfl, d⟩ := d
          exact ⟨Bool.of_not_eq_true fun q => let ⟨_, q⟩ := Option.isSome_iff_exists.1 q; d (door_offer nb (run_inv r') q), k, _, rfl, Bool.of_not_eq_true d⟩
        obtain ⟨e, o⟩ := dn_up m; replace o := o d; clear d; generalize up m = n at e o; subst e
        have a : (step (symEnv accts roles lt) (BlockCheck.put (fV P two em R lt) w X) (BlockCheck.reM _ n)).isSome = (step (symEnv accts roles lt) w n).isSome := by
          cases n
          case mine => exact BlockCheck.w_adm
          case forge => exact (go hP hv hl t r k (m := .forge ..) (o.1 _ _ _ rfl)).isSome
          case agg => exact BlockCheck.w_admA
          case offer => exact (go hP hv hl t r k (m := .offer ..) (o.2 _ _ rfl)).isSome
          all_goals exact (go hP hv hl t r k (by trivial)).isSome
        refine ⟨n, (ti2 n o).1, Eq.trans ?_ f, a.symm⟩
        change n.formed _ w = Move.formed (c := rj _ (fV P two em R lt)) _ (BlockCheck.put _ w X) (BlockCheck.reM _ n)
        cases n <;> first | exact a.symm | rfl | (simp only [BlockCheck.reM, Move.formed, BlockCheck.put_len]; try rfl), fun v => by
        unfold txD; erw [BlockCheck.put_pack (w := w) (X := X) v]; cases h : w.pack? v <;> erw [h] <;> rfl⟩
  refine ⟨fun ⟨lt, t, ms, w, r⟩ o => ?_, fun ⟨lt, t, ms, w, r⟩ o g => ?_⟩ <;> have r0 := r <;> rw [← reverse_reverse ms] at r0
  · have e : (ms.map up).map (BlockCheck.reM (fV P two em R lt)) = ms := map_map.trans ((map_congr_left fun m _ => (dn_up m).1).trans (map_id' _))
    have g : ∀ m ∈ ms.map (up (lt := lt)), okF lt P em m.input := forall_mem_map.2 fun y u =>
      (dn_up y).2 fun k st e => door_moves _ r0 k st (mem_reverse.2 (e ▸ u))
    have := runs (accts := accts) (roles := roles) hP hv hl t (ms.map up).reverse (fun m q => g m (mem_reverse.1 q))
      (map_reverse ▸ (cut_moves _ r0 o).map (f := up (lt := lt)) fun m => by cases m <;> rfl :)
    clear r0; generalize ms.map up = ns at e g this; subst e
    rw [← map_reverse, reverse_reverse] at this; erw [r] at this
    generalize z : run _ _ ns = a at this
    cases this with | some q => obtain ⟨X, rfl, k, v⟩ := q; exact ⟨_, pair t ns _ X z r g k v, ex hP hv hl t z r k⟩
  · obtain ⟨_, r', X, rfl, k, v⟩ := (runs hP hv hl t ms.reverse (fun m q => g m (mem_reverse.1 q)) (cut_moves _ r0 o)).left r0
    erw [← map_reverse, reverse_reverse] at r'
    exact ⟨_, pair t ms w X r r' g k v, ex hP hv hl t r r' k⟩
end LedgerRules.Criterion.UnseenMerges.RefuseUnsorted
namespace LedgerRules.Criterion.UnseenMerges.ListView
open LedgerRules.ChainCircuits TwoOrders TwoOrders.WireForms TwoOrders.WireForms.ListedAsks List
variable [SvOrd] {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt : Term → Term → Bool}
abbrev cV (P two em R lt) := designV P two R em Term (symOps lt)
variable (P two em R lt) in
abbrev fL : Sv (cV P two em R lt) := let c := coreL (symOps lt) P em (hGap P two R) (fun _ => 0) (arch (symOps lt) P _)
  ⟨Lst Term, Lst.doc (symOps lt), (·.reads), fun ks ch y pl co => listAsk (symOps lt) P (hGap P two R) (ks y.1) y.2 ((arch (symOps lt) P (hGap P two R) ch).born P (y.2.cm (symOps lt))) pl co,
    fun ch q => (c.serve ch q fun _ => .nil).1, fun | .d .. => false | _ => true⟩
local notation "cE" => cV P two em R lt
local notation "cL" => ls (cV P two em R lt) (fL P two em R lt)
local notation "EE" => symEnv accts roles lt
theorem law : Law (fL P two em R lt) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => ⟨_, fun _ _ => rfl⟩, fun _ _ _ => rfl, fun ch s m => ?_, fun ch q s m => ?_, fun _ _ _ _ _ _ _ _ _ z e s m => ?_, fun k f m => ?_⟩
  · rcases mem_append.1 m with m | m; rcases mem_append.1 m with m | m
    · obtain ⟨_, _, m⟩ := mem_filterMap.1 m; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨_, _, rfl, rfl⟩
    all_goals obtain ⟨_, _, rfl⟩ := mem_map.1 m; exact ⟨_, _, rfl, rfl⟩
  · obtain ⟨_, _, m⟩ := mem_filterMap.1 m; exact mem_of_find?_eq_some m
  · obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, _, q⟩ := Option.bind_eq_some_iff.1 q; nx q; nx q; nx q; cases q
    obtain ⟨_, _, m⟩ := mem_flatMap.1 m; rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact ⟨_, _, rfl⟩
  · change f ∈ (ite (?c = true) _ _ : List (Fact Term)) at m; by_cases c : ?c = true
    · erw [if_pos c] at m; obtain ⟨_, _, m⟩ := mem_flatMap.1 m; obtain ⟨_, _, m⟩ := mem_flatMap.1 m
      rcases mem_append.1 m with m | m <;> split at m <;> first | cases mem_singleton.1 m; rfl | cases m
    · erw [if_neg c] at m; cases mem_singleton.1 m; rfl
def St {c : Core Term} (w : World c) (m : c.Note) : NRef → Prop
  | .out r j => r < w.plans.length ∧ ∀ m', noteAt w (.out r j) = some m' → m' = m | i => noteAt w i = some m
theorem St.step {c : Core Term} {w v : World c} (l : Le w v) (b : Bk w v) {m i} (h : St w m i) : St v m i := by
  cases i with
  | out r j =>
    refine ⟨Nat.lt_of_lt_of_le h.1 l.plen, fun m' e => h.2 m' ?_⟩
    obtain ⟨y, p, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨x, q, o⟩ := b r h.1 y p; exact Option.bind_eq_some_iff.2 ⟨x, q, o ▸ e⟩
  | chg r f =>
    obtain ⟨x, p, e⟩ := Option.bind_eq_some_iff.1 h; split at e
    · obtain ⟨_, _, q⟩ := l.closed r x p ‹_›; exact Option.bind_eq_some_iff.2 ⟨_, q, (if_pos ‹_›).trans e⟩
    · cases e
  | got k => exact pre_get l.got h
theorem St.of {c : Core Term} {w : World c} {m i} (h : noteAt w i = some m) : St w m i := by
  cases i with
  | out r j => exact ⟨let ⟨_, p, _⟩ := Option.bind_eq_some_iff.1 h; (List.getElem?_eq_some_iff.1 (plan?_iff.1 p)).1, fun _ e => Option.some.inj (e.symm.trans h)⟩
  | _ => exact h
variable (accts roles) in
def EN (w : World cE) (co : Nat → Term) (d d' : Doc Term) : Ev → Prop
  | .ask _ a _ i pol rs true => ∃ b m, St w m i ∧ d = shown EE rs ((cE).docAsk (wants (symOps lt) P (hGap P two R) (keys cE EE a.1 a) m b pol co)) ∧
      d' = shown EE rs ((listAsk (symOps lt) P (hGap P two R) (keys cE EE a.1 a) m b pol co).doc (symOps lt))
  | _ => d' = d
def tm : Nat → List Nat | 0 => [] | n + 1 => (n + 1) :: tm n
theorem tm_get : ∀ {n k}, k < n → (tm n)[k]? = some (n - k) | _ + 1, 0, _ => rfl | n + 1, k + 1, h => by rw [tm, getElem?_cons_succ, tm_get (by omega)]; simp
theorem tm_len : ∀ n, (tm n).length = n | 0 => rfl | n + 1 => congrArg (· + 1) (tm_len n)
def quiet {c : Core Term} (m : Move c) : Prop := m.input = .nil ∧ ∀ p d, m ≠ .reveal (.disk p d)
variable (accts roles) in
def Rel (w : World cE) (w' : World cL) : Prop := ∃ X, w' = WireForms.ListedAsks.put (fL P two em R lt) w X ∧ Iv w X ∧ LR (fun y d' => EN accts roles w (.coin (3 * y.2)) y.1.2 d' y.1.1) ((w.ev.zip w.view).zip (tm w.ev.length)) X.view
theorem runs : ∀ ms : List (Move cE), (∀ m ∈ ms, quiet m) → OR (Rel accts roles) (run EE (World.start cE) ms.reverse) (run EE (World.start cL) (ms.map (WireForms.ListedAsks.reM _)).reverse)
  | [], _ => .some ⟨⟨[], [], [], []⟩, rfl, ⟨rfl, rfl⟩, lr_nil⟩
  | m :: ms, o => by
    rw [map_cons, TwoOrders.run_snoc, TwoOrders.run_snoc]
    refine (runs ms fun m q => o m (.tail _ q)).bind fun w _ r r' ⟨X, e, i, v⟩ => ?_
    subst e
    refine (WireForms.ListedAsks.w_step law i (.inr (o m (.head _)).1) (o m (.head _)).2).imp fun _ _ s _ ⟨u, e, d, d', A, D, a, b, g, j, k⟩ => ?_
    obtain ⟨_, _, p, ⟨q, _⟩, _⟩ := step_said s
    have l := (step_ok (run_inv r) s).le
    subst a b; injection p with _ p; injection q with _ q
    refine ⟨⟨add d' X.K, d' :: X.view, A, D⟩, rfl, j, lr_cons.2 ⟨?_, ?_⟩⟩
    · have tt : u.ev.length + 1 = w.t := by obtain ⟨_, _, a, _, c, _, z⟩ := run_ev r; rw [p, a, z]; simp [c, World.start]; omega
      rw [tt]; clear s p q v; cases e with
      | ask _ _ _ _ _ _ ok => cases ok; exact g; obtain ⟨_, y, _, n, z, g⟩ := g; cases z () none; exact ⟨_, y, (St.of n).step l k, g⟩
      | _ => exact g
    · rw [p, q]; refine v.mono fun ⟨⟨y, _⟩, _⟩ _ _ _ g => ?_
      cases y with
      | ask _ _ _ _ _ _ ok => cases ok; exact g; obtain ⟨_, _, n, g⟩ := g; exact ⟨_, _, n.step l k, g⟩
      | _ => exact g
abbrev VP (P two R em accts roles) := Play (designV P two R em) accts roles
abbrev SP (P two R em accts roles) := Play (nodeS P (hGap P two R) em) accts roles
structure Pair (v : VP P two R em accts roles) (p : SP P two R em accts roles) : Prop where
  lt : p.lt = v.lt
  ev : p.x = v.x ∧ p.act = v.act ∧ ∀ mde, fair mde p.w = fair mde v.w
  inp : p.ms.map Move.input = v.ms.map Move.input
  ent : LR (fun y d' => EN accts roles v.w (.coin (3 * y.2)) y.1.2 d' y.1.1) ((v.w.ev.zip v.w.view).zip (tm v.w.ev.length)) p.w.view
  adm : ∀ m, (∀ a d, m ≠ .reveal (.disk a d)) → m.formed (symEnv accts roles p.lt) p.w = true → ∃ n, n.input = m.input ∧ (∀ k st, n = .offer k st → ∃ st, m = .offer k st) ∧
    n.formed (symEnv accts roles v.lt) { v.w with K := p.w.K, view := p.w.view } = true ∧
    (step (symEnv accts roles p.lt) p.w m).isSome = (step (symEnv accts roles v.lt) { v.w with K := p.w.K, view := p.w.view } n).isSome
def up : Move cL → Move cE
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a b d | .offer a b => .offer a b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
theorem inp_re (m : Move cE) : (WireForms.ListedAsks.reM (fL P two em R lt) m).input = m.input := by
  have s : ∀ st, docSteps (c := cL) st = docSteps (c := cE) st := fun _ => by krfl
  cases m <;> first | rfl | simp only [WireForms.ListedAsks.reM, Move.input, s]
theorem sim : (∀ p : SP P two R em accts roles, (∀ m ∈ p.ms, quiet m) → ∃ v, Pair v p) ∧ ∀ v : VP P two R em accts roles, (∀ m ∈ v.ms, quiet m) → ∃ p, Pair v p := by
  have pair : ∀ {lt} (t : StrictTotal lt) (ms : List (Move (cV P two em R lt))) w w' r r', Rel accts roles w w' →
      Pair (accts := accts) (roles := roles) ⟨lt, t, ms, w, r⟩ ⟨lt, t, ms.map (WireForms.ListedAsks.reM (fL P two em R lt)), w', r'⟩ := fun {lt} t ms w w' r r' ⟨X, e, i, v⟩ => by
    subst e
    refine ⟨rfl, ⟨rfl, Prod.ext rfl (map_map.trans (map_congr_left fun m _ => by cases m <;> rfl)), WireForms.ListedAsks.fair_put (w := w)⟩, map_map.trans (map_congr_left fun m _ => inp_re m), v,
      fun (m : Move (ls _ (fL P two em R lt))) nd f => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = WireForms.ListedAsks.reM _ n := ⟨up m, by cases m <;> rfl⟩
    have a := (WireForms.ListedAsks.w_step (E := symEnv accts roles lt) (w := { w with K := X.K, view := X.view }) (X := X) law i (m := n) (.inl rfl) fun a d e => nd a d (by rw [e]; rfl)).isSome
    refine ⟨n, (inp_re n).symm, fun _ _ e => ⟨_, by rw [e]; rfl⟩, Eq.trans ?_ f, a⟩
    change n.formed _ { w with K := X.K, view := X.view } = Move.formed (c := ls _ (fL P two em R lt)) _ (WireForms.ListedAsks.put _ { w with K := X.K, view := X.view } X) (WireForms.ListedAsks.reM _ n)
    cases n <;> first | exact a.symm | rfl | (simp only [WireForms.ListedAsks.reM, Move.formed, WireForms.ListedAsks.put_len]; try rfl)
  refine ⟨fun ⟨lt, t, ms, w, r⟩ o => ?_, fun ⟨lt, t, ms, w, r⟩ o => ?_⟩
  · have e : (ms.map up).map (WireForms.ListedAsks.reM (fL P two em R lt)) = ms := map_map.trans ((map_congr_left fun m _ => by cases m <;> rfl).trans (map_id' _))
    generalize ms.map up = ns at e; subst e
    have := runs (accts := accts) (roles := roles) ns.reverse fun m q => let z := o _ (mem_map_of_mem (mem_reverse.1 q)); ⟨(inp_re m).symm.trans z.1, fun a d e => z.2 a d (by rw [e]; rfl)⟩
    rw [← map_reverse, reverse_reverse] at this; erw [r] at this
    generalize z : run _ _ ns = a at this
    cases this with | some q => exact ⟨_, pair t ns _ _ z r q⟩
  · obtain ⟨_, r', q⟩ := (runs ms.reverse fun m q => o m (mem_reverse.1 q)).left (by rw [reverse_reverse]; exact r)
    erw [← map_reverse, reverse_reverse] at r'
    exact ⟨_, pair t ms w _ r r' q⟩
theorem plan_pk {c : Core Term} {E} {w v : World c} {p d tip q tape} (h : step E w (.plan p d tip q tape) = some v) : ∃ a b d e f g i j k l n hk ok,
    v.ev.head? = some (.plan a b d e f g i j k l n hk tape ok) ∧ (hk.all (· == 0) = true → ∀ x, .word x ∈ q.chg :: q.outs.map (·.1) → (acctOf c E x).isSome = true) := by
  obtain ⟨_, -, h⟩ := bind_some h; obtain ⟨_, -, h⟩ := bind_some h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
  have k : ∀ f : Term → Nat, ((outs.map Prod.fst ++ [chg]).map fun k => if (acctOf c E k).isSome then 0 else f k + 1).all (· == 0) = true →
      ∀ x, .word x ∈ q.chg :: q.outs.map (·.1) → (acctOf c E x).isSome = true := fun f a x m => by
    have : x ∈ outs.map Prod.fst ++ [chg] := by
      rcases mem_cons.1 m with m | m
      · rw [(payee_key hc).1, ← m]; exact mem_append_right _ (.head _)
      · rw [(outs_key (g := gco E _) ho).1, map_map]; refine mem_append_left _ ?_
        obtain ⟨y, u, e⟩ := mem_map.1 m; obtain ⟨i, u⟩ := getElem?_of_mem u
        exact mem_map.2 ⟨((pkey E c y.1, y.2), i), mk_mem_zipIdx_iff_getElem?.2 (by simp [u]), by rw [e]; rfl⟩
    have := all_eq_true.1 a _ (mem_map_of_mem this); split at this
    · assumption
    · simp at this
  dsimp only at h
  split at h
  · cases h; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, k _⟩
  · split at h <;> (cases h; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, k _⟩)
theorem quiet_of {c : Core Term} (j : c.joint = false) : ∀ (ms : List (Move c)) {w}, run EE (World.start c) ms.reverse = some w → (∀ e ∈ w.ev, PoolPartsShown.HonestTransfer.hon [e] = true) →
    (∀ a b d q t, .plan a b d q t ∈ ms → ∀ x ∈ (Move.plan (c := c) a b d q t).input.words, (acctOf c EE x).isNone = true) → ∀ m ∈ ms, quiet m
  | [], _, _, _, _ => nofun
  | m :: ms, w, r, o, n => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r
    obtain ⟨e, _, a, _, t⟩ := step_said s
    rw [a] at o; have o1 := o e (.head _)
    refine forall_mem_cons.2 ⟨?_, quiet_of j ms ru (fun e q => o e (.tail _ q)) fun _ _ _ _ _ q => n _ _ _ _ _ (.tail _ q)⟩
    cases m with
    | offer | pressX | deliver => cases e <;> cases t; cases o1
    | forge => cases e with
      | block _ _ _ _ _ b => cases b; cases o1; cases t
      | _ => cases t
    | answer =>
      obtain ⟨_, t⟩ := t
      cases e with
      | absorb _ _ _ b => cases b; cases o1; cases t
      | _ => cases t
    | plan _ _ _ q =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, z, k⟩ := plan_pk s
      rw [a] at z; cases z; simp only [PoolPartsShown.HonestTransfer.hon, Priv.DeliverySim.pasv, PaymentKeys.noHk, all_cons, all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at o1
      refine ⟨congrArg Doc.list (filterMap_eq_nil_iff.2 fun y m => ?_), nofun⟩
      cases y with
      | acct => rfl
      | word x =>
        have := n _ _ _ _ _ (.head _) x (words_list.2 ⟨_, mem_filterMap.2 ⟨_, m, rfl⟩, .head _⟩)
        have := k o1.2 x (by simp only [mem_append, mem_cons, not_mem_nil, or_false] at m ⊢; exact m.symm)
        simp_all
    | join _ _ hos =>
      obtain ⟨_, g, -⟩ := bind_some s; replace g := guard_some.1 g
      cases hos; exact ⟨rfl, nofun⟩; simp [joinOk, j] at g
    | reveal x => refine ⟨rfl, fun _ _ z => ?_⟩; cases z; cases e <;> cases t; cases o1
    | _ => exact ⟨rfl, nofun⟩
end LedgerRules.Criterion.UnseenMerges.ListView
