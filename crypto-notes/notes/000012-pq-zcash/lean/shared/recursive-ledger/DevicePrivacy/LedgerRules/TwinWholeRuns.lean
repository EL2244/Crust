import DevicePrivacy.LedgerRules.TwinProveAggMine
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Twins: one move, whole runs. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.TwoOrders
open List
variable {W : Type} [DecidableEq W] {c : Core W}
def calmE : Ev → Bool
  | .pressX _ | .offer .. | .deliver .. | .reveal (.disk ..) | .block _ _ _ _ _ false _ | .absorb _ _ _ false => false | _ => true
def hk0 : Ev → Bool | .plan _ _ _ _ _ _ _ _ _ _ _ hk .. => hk.all (· == 0) | _ => true
theorem req_calm (e : Ev) : calmE e.req = calmE e ∧ hk0 e.req = hk0 e := by cases e <;> first | exact ⟨rfl, rfl⟩ | (rename_i b _; cases b <;> exact ⟨rfl, rfl⟩)
section
variable {E : Env W} {w v : World c}
theorem join_nil (j : c.joint = false) {r hon hos od} (h : step E w (.join r hon hos od) = some v) : hos = [] := by
  obtain ⟨_, g, _⟩ := bind_some h
  have g := guard_some.1 g
  simp only [joinOk, j, Bool.and_eq_true, Bool.false_or, beq_iff_eq, length_eq_zero_iff] at g; exact g.1.1.2.1.1.2.2
theorem plan_keys {p d tip q tape e x} (h : step E w (.plan p d tip q tape) = some v) (a : v.ev = e :: x) :
    ∀ y ∈ q.outs.map (·.1) ++ [q.chg], payee E w y = some (pkey E c y) ∧ (hk0 e = true → (acctOf c E (pkey E c y)).isSome = true) := by
  nx h; nx h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
  have k : outs.map Prod.fst ++ [chg] = (q.outs.map (·.1) ++ [q.chg]).map (pkey E c) := by
    rw [(outs_key (g := gco E _) ho).1, (payee_key hc).1, map_append, map_map, map_map]
    exact congrArg (· ++ _) ((map_map (f := Prod.fst) (g := Prod.fst)).symm.trans (by rw [zipIdx_map_fst, map_map]; rfl))
  dsimp only at h; rw [k] at h
  have : ∃ g : W → Nat, hk0 e = (((q.outs.map (·.1) ++ [q.chg]).map (pkey E c)).map fun k => if (acctOf c E k).isSome then 0 else g k + 1).all (· == 0) := by
    split at h
    · cases h; cases a; exact ⟨_, rfl⟩
    · split at h <;> cases h <;> cases a <;> exact ⟨_, rfl⟩
  obtain ⟨g, z⟩ := this
  refine fun y m => ⟨?_, fun u => ?_⟩
  · rcases mem_append.1 m with m | m
    · obtain ⟨y, n, rfl⟩ := mem_map.1 m; obtain ⟨i, m⟩ := getElem?_of_mem n
      obtain ⟨_, _, s⟩ := mapM_all ho (y, i) (mem_zipIdx_iff_getElem?.2 m)
      obtain ⟨_, s, _⟩ := Option.map_eq_some_iff.1 s; exact (payee_key s).1 ▸ s
    · cases mem_singleton.1 m; exact (payee_key hc).1 ▸ hc
  · have := all_eq_true.1 (z ▸ u) _ (mem_map_of_mem (mem_map_of_mem m)); split at this; assumption; cases this
theorem input_nil (j : c.joint = false) {m e} (s : step E w m = some v) (t : Tells E w m e) (a : calmE e = true) (k : kindM m ≠ 0) : m.input = .nil := by
  cases m with
  | plan => exact absurd rfl k | join => cases join_nil j s; rfl | answer => obtain ⟨_, rfl⟩ := t; cases a
  | pressX => cases t; cases a | forge => cases t; cases a | offer => cases t; cases a | deliver => cases t; cases a | _ => rfl
theorem vd_kind {e : Ev} (h : kindE e.req < 8 ∨ kindE e.req = 11) : vd e = false := by
  cases e with
  | agg => exact absurd h (by decide : ¬ (8 < 8 ∨ 8 = 11))
  | block _ _ _ _ _ b => cases b; exact absurd h (by decide : ¬ (13 < 8 ∨ 13 = 11)); exact absurd h (by decide : ¬ (12 < 8 ∨ 12 = 11))
  | _ => rfl
theorem tells_two {m} {e e' : Ev} (t : Tells E w m e.req) (t' : Tells E w m e'.req) : e'.req = e.req ∨ vd e' = vd e := by
  have z : kindM m < 8 ∨ kindM m = 11 → vd e' = vd e := fun h => (vd_kind (t'.kind ▸ h)).trans (vd_kind (t.kind ▸ h)).symm
  cases m with
  | plan => exact .inr (z (.inl (by decide : 0 < 8))) | prove => exact .inr (z (.inl (by decide : 5 < 8)))
  | job => exact .inr (z (.inl (by decide : 6 < 8))) | answer => exact .inr (z (.inr rfl)) | _ => exact .inl (Eq.trans t' (Eq.symm t))
theorem ev_len : ∀ (ms : List (Move c)) {w}, run E (World.start c) ms.reverse = some w → w.ev.length = ms.length ∧ w.view.length = ms.length
  | [], _, r => by cases r; exact ⟨rfl, rfl⟩
  | m :: ms, w, r => by
    rw [run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r
    obtain ⟨_, d, a, ⟨b, _⟩, _⟩ := step_said s
    rw [a, b]; exact ⟨congrArg (· + 1) (ev_len ms ru).1, congrArg (· + 1) (ev_len ms ru).2⟩
theorem fair_le (le : Le w v) (h : fair .any v = true) : fair .any w = true := by
  simp only [fair, fair0, Bool.and_eq_true, all_eq_true] at h ⊢
  exact ⟨⟨fun e m => h.1.1 e (le.ev.subset m), rfl⟩, fun n m => h.2 n (le.nodes.subset m)⟩
end
variable {F F' : Alt c} {E : Env W} {l : W → W → Bool} {Ok Ok' : List c.Blk → Prop}
theorem reM_same (m : Move (alt c F)) : (reM F' m).disk = m.disk ∧ (reM F' m).input = m.input := by cases m <;> exact ⟨rfl, by krfl⟩
theorem tells2 {w : World (alt c F)} {X : Loose (alt c F')} (t : Lo w X) {m e} (a : Tells E w m e) : Tells (reE E l) (put w X) (reM F' m) e := by
  have p := t.plen; have q := put_len (w := w) (X := X)
  cases m <;> simp only [reM, Tells, p, q] <;> try exact a
  · obtain ⟨n, an, ep, x, y, z⟩ := a; obtain ⟨n', x', r⟩ := (t.node _).left x; exact ⟨n', an, ep, x', r.path ▸ y, z⟩
  · obtain ⟨n, an, x, y, z⟩ := a; obtain ⟨n', x', r⟩ := (t.node _).left x; exact ⟨n', an, x', r.path ▸ y, z⟩
/-- what both cores owe; A x e: the ledger decides request e after the events x (newest first) -/
structure Twin (F F' : Alt c) (E : Env W) (l : W → W → Bool) (Ok Ok' : List c.Blk → Prop) (A : List Ev → Ev → Prop) : Prop where
  b : Blind2 F F' Ok Ok'
  joint : c.joint = false
  wire : Wire c
  fine : ∀ ms w, run E (World.start (alt c F)) ms = some w → FineReach (c := alt c F) E Ok w
  fine' : ∀ ms w, run (reE E l) (World.start (alt c F')) ms = some w → FineReach (c := alt c F') (reE E l) Ok' w
  vd : ∀ ms u m v e ms' u' m' v' e', run E (World.start (alt c F)) ms = some u → step E u m = some v → v.ev = e :: u.ev →
    run (reE E l) (World.start (alt c F')) ms' = some u' → step (reE E l) u' m' = some v' → v'.ev = e' :: u.ev → u'.ev = u.ev →
    fair .any u = true → fair .any u' = true → e'.req = e.req → A u.ev e.req → vd e' = vd e
variable {A : List Ev → Ev → Prop} (T : Twin F F' E l Ok Ok' A)
include T
theorem step3 {ms ms' w X m v e} (r : run E (World.start (alt c F)) (reverse ms) = some w) (r' : run (reE E l) (World.start (alt c F')) ms' = some (put w X))
    (t : Lo w X) (s : step E w m = some v) (a : Tells E w m e) (cm : calmE e = true) (kn : ∀ x ∈ m.input.words, E.knows X.K x = true) :
    GoalAlt E l w X m := by
  have f := T.fine _ _ r; have f' := T.fine' _ _ r'; have i := run_inv r; have i' := run_inv r'
  cases m with
  | plan p d tip q tape =>
    obtain ⟨_, _, z, _⟩ := step_said s
    have : ∀ y ∈ q.outs.map (·.1) ++ [q.chg], payee (reE E l) (put w X) y = payee E w y := fun y m => by
      cases y with
      | acct => rfl
      | word x => exact (ite_eq_left (kn x (by rw [Move.input, words_list]; exact mem_flatMap.2 ⟨.w x, mem_filterMap.2 ⟨_, m, rfl⟩, .head _⟩))).trans (plan_keys s z _ m).1.symm
    exact t_plan t T.b f.ok f'.ok p d d tip q tape _ _ (F2.refl fun x m => ⟨this _ (mem_append_left _ (mem_map_of_mem m)), rfl⟩) (this _ (mem_append_right _ (.head _)))
  | part => exact t_part t .. | join => exact t_join t _ _ _ _ (join_nil (c := alt c F) T.joint s) | press => exact t_press t ..
  | prove => exact t_prove t T.b i i' f f' .. | job => exact t_job t T.b f.ok f'.ok .. | send => exact t_send t T.b ..
  | agg => exact t_agg t T.b .. | ask => exact t_ask t T.b f.ok f'.ok .. | serve => exact t_serve t T.b ..
  | mine x y => exact t_mine t T.b i i' f f' _ _ fun v q => (T.fine (.mine x y :: ms).reverse v (by rw [run_snoc, r]; exact q)).tn
  | credit => exact t_credit t T.b f.ok f'.ok .. | nop => exact t_nop t
  | reveal x => exact t_reveal t x fun p d q => by subst q; cases a; cases cm
  | answer => obtain ⟨_, rfl⟩ := a; cases cm
  | _ => cases a; cases cm
theorem step_same {ms ms' u X m m' v v' e e' x x'} (r : run E (World.start (alt c F)) (reverse ms) = some u) (r' : run (reE E l) (World.start (alt c F')) ms' = some (put u X))
    (L : Lo u X) (s : step E u m = some v) (s' : step (reE E l) (put u X) m' = some v') (a : v.ev = e :: x) (a' : v'.ev = e' :: x')
    (t : Tells E u m e.req) (t' : Tells (reE E l) (put u X) m' e.req) (d1 : m'.disk = m.disk) (n1 : calmE e = true) (n2 : hk0 e = true) : PostSim v v' := by
  by_cases k : kindM m = 0
  · have k' := t'.kind.trans (t.kind.symm.trans k)
    cases m <;> cases k; cases m' <;> cases k'
    rename_i x _ _ _ _ x' _
    obtain ⟨_, o', _, _, ch', _, _, _⟩ := x'
    obtain ⟨_, t⟩ := t; obtain ⟨_, t'⟩ := t'
    injection t.symm.trans t' with _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 _ e11
    dsimp only at e3 e4 e5 e6 e7 e8 e9 e10; subst e1 e2 e3 e5 e6 e8 e9 e10 e11
    have p := plan_keys s a; have p' := plan_keys s' a'
    have key : ∀ y ∈ x.outs.map (·.1) ++ [x.chg], ∀ y' ∈ o'.map (·.1) ++ [ch'], acctOf c E (pkey E c y) = acctOf c E (pkey E c y') →
        payee (reE E l) (put u X) y' = payee E u y := fun y m y' m' z => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((p y m).2 n2)
      rw [(p y m).1, (p' y' m').1]; exact congrArg some ((acct_key (z.symm.trans hb)).symm.trans (acct_key hb))
    have f2 : ∀ {α β γ} {f : α → γ} {g : β → γ} {a b}, map f a = map g b → F2 (fun x y => f x = g y) a b := fun {_ _ _ f g a} => by
      induction a with
      | nil => rintro (_ | _) z; exact .nil; cases z
      | cons _ _ ih => rintro (_ | _) z; cases z; injection z with z1 z2; exact .cons z1 (ih z2)
    obtain ⟨_, z, y⟩ := (t_plan L T.b (T.fine _ _ r).ok (T.fine' _ _ r').ok _ _ _ _ x _ o' ch' ((f2 e4).imp fun y m y' m' z =>
      ⟨key _ (mem_append_left _ (mem_map_of_mem m)) _ (mem_append_left _ (mem_map_of_mem m')) (congrArg Prod.fst z), (congrArg Prod.snd z).symm⟩)
      (key _ (mem_append_right _ (.head _)) _ (mem_append_right _ (.head _)) e7)).left s
    cases z.symm.trans s'; exact y
  · have n1 := (req_calm e).1.trans n1; have t2 := tells2 (l := l) L t
    obtain ⟨_, z, y⟩ := (step3 T r r' L s t n1 (by rw [input_nil (c := alt c F) T.joint s t n1 k]; exact nofun)).left s
    cases step_det (c := alt c F') T.wire (run_inv r') z s' t2 t' ((reM_same m).1.trans d1.symm) ((input_nil (c := alt c F') T.joint z t2 n1 (t2.kind ▸ t.kind ▸ k)).trans
      (input_nil (c := alt c F') T.joint s' t' n1 (t'.kind ▸ t.kind ▸ k)).symm)
    exact y
def InA (A : List Ev → Ev → Prop) (x : List Ev) : Prop := ∀ e y, e :: y <:+ x → calmE e = true ∧ hk0 e = true ∧ A y e.req
omit T in
theorem lo_start : SimPut (World.start (alt c F)) (World.start (alt c F')) := .of rfl (.cons ⟨rfl, .nil, .nil⟩ .nil) .nil .nil .nil
theorem twin_same : ∀ (ms ms') {w w'}, run E (World.start (alt c F)) (reverse ms) = some w → run (reE E l) (World.start (alt c F')) (reverse ms') = some w' →
    w'.ev.map Ev.req = w.ev.map Ev.req → ms'.map Move.disk = ms.map Move.disk → InA A w.ev → fair .any w = true → SimPut w w'
  | [], [], _, _, r, r', _, _, _, _ => by cases r; cases r'; exact lo_start
  | m :: ms, m' :: ms', v, v', r, r', q, d, n, fr => by
    rw [run_snoc] at r r'; obtain ⟨u, r, s⟩ := bind_some r; obtain ⟨u', r', s'⟩ := bind_some r'
    obtain ⟨e, _, a, _, t⟩ := step_said s; obtain ⟨e', _, a', _, t'⟩ := step_said s'
    rw [a, a'] at q; rw [a] at n; injection q with q1 q; injection d with d1 d
    have fu := fair_le (step_ok (run_inv r) s).le fr
    obtain ⟨X, rfl, L⟩ := twin_same ms ms' r r' q d (fun e y z => n e y (z.trans (suffix_cons ..))) fu
    obtain ⟨n1, n2, n3⟩ := n e _ (suffix_refl _)
    suffices PostSim v v' from this (by rw [a, a']; exact congrArg some (T.vd _ _ _ _ _ _ _ _ _ _ r s a r' s' a' rfl fu ((L.fair _).trans fu) q1 n3))
    exact step_same T r r' L s s' a a' t (q1 ▸ t') d1 n1 n2
theorem twin_run : ∀ (ms) {w}, run E (World.start (alt c F)) (reverse ms) = some w → InA A w.ev → fair .any w = true →
    (∀ m ms0 u ms' u', m :: ms0 <:+ ms → run E (World.start (alt c F)) (reverse ms0) = some u → u.ev <:+ w.ev → u.view <:+ w.view →
      run (reE E l) (World.start (alt c F')) ms' = some u' → VR u.ev u.view u'.view → ∀ x ∈ m.input.words, E.knows u'.K x = true) →
    ∃ w', run (reE E l) (World.start (alt c F')) (ms.map (reM F')).reverse = some w' ∧ SimPut w w'
  | [], _, r, _, _, _ => by cases r; exact ⟨_, rfl, lo_start⟩
  | m :: ms, v, r, n, fr, kn => by
    rw [run_snoc] at r; obtain ⟨u, r, s⟩ := bind_some r
    obtain ⟨e, _, a, ⟨b, _⟩, t⟩ := step_said s
    rw [a] at n; rw [a, b] at kn
    have fu := fair_le (step_ok (run_inv r) s).le fr
    obtain ⟨_, r', X, rfl, L⟩ := twin_run ms r (fun e y z => n e y (z.trans (suffix_cons ..))) fu fun _ _ _ _ _ x y z k =>
      kn _ _ _ _ _ (x.trans (suffix_cons ..)) y (z.trans (suffix_cons ..)) (k.trans (suffix_cons ..))
    obtain ⟨n1, n2, n3⟩ := n e _ (suffix_refl _)
    obtain ⟨v', s', y⟩ := (step3 T r r' L s t ((req_calm e).1.trans n1) (kn _ _ _ _ _ (suffix_refl _) r (suffix_cons ..) (suffix_cons ..) r' L.view)).left s
    obtain ⟨e', _, a', _, t'⟩ := step_said s'
    refine ⟨v', by rw [map_cons, run_snoc, r']; exact s', y ?_⟩
    rw [a, a']; refine congrArg some ?_
    exact (tells_two (tells2 L t) t').elim (fun k => T.vd _ _ _ _ _ _ _ _ _ _ r s a r' s' a' rfl fu ((L.fair _).trans fu) k n3) id
end DevicePrivacy.LedgerRules.Criterion.TwoOrders
