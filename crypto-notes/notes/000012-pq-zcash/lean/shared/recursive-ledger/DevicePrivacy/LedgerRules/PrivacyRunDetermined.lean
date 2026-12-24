import DevicePrivacy.LedgerRules.TwoOrderRuns
import LedgerRules.WitnessedChains
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Requests, disks and what the coalition wrote fix the run. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.TwoOrders
open List
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v v' : World c} {G : Ghost c}
def kindM : Move c → Nat
  | .plan .. => 0 | .part .. => 1 | .join .. => 2 | .press .. => 3 | .pressX .. => 4 | .prove .. => 5 | .job .. => 6 | .send .. => 7
  | .agg .. => 8 | .ask .. => 9 | .serve .. => 10 | .answer .. => 11 | .mine .. => 12 | .forge .. => 13 | .offer .. => 14
  | .deliver .. => 15 | .credit .. => 16 | .reveal .. => 17 | .nop => 18
def kindE : Ev → Nat
  | .plan .. => 0 | .part .. => 1 | .join .. => 2 | .press .. => 3 | .pressX .. => 4 | .prove .. => 5 | .job .. => 6 | .send .. => 7
  | .agg .. => 8 | .ask .. => 9 | .absorb _ _ _ b => if b then 10 else 11 | .block _ _ _ _ _ b _ => if b then 12 else 13 | .offer .. => 14
  | .deliver .. => 15 | .credit .. => 16 | .reveal .. => 17 | .nop => 18
theorem Tells.kind {m e} (t : Tells E w m e) : kindM m = kindE e := by
  cases m <;> (obtain ⟨_, _, _, _, _, rfl⟩ := t; rfl)
theorem dl_inj {α} {f : α → Doc W} (h : ∀ a b, f a = f b → a = b) {a b : List α} (e : Doc.list (a.map f) = .list (b.map f)) : a = b :=
  (map_inj_right h).1 (list_inj e)
theorem steps_inj (wi : Wire c) {a b : Steps c} (e : docSteps a = docSteps b) : a = b := dl_inj (fun s s' e => by
  obtain ⟨_, _, _, _, _, hf, _, _, _, _, _, hw, ho, _⟩ := wi
  cases s <;> cases s' <;> injection e with e1 e2
  · injection e2 with x y; injection y with y; rw [hf _ _ x, hw _ _ y]
  · cases e1
  · cases e1
  · injection e2 with x y; rw [ho _ _ x, dl_inj hf y]) e
theorem acct_key {k a} (e : acctOf c E k = some a) : pkOf c E a = k := by simpa using find?_some e
theorem keys_eq : ∀ {a b : List W}, a.map (acctOf c E) = b.map (acctOf c E) →
    a.filter (fun k => (acctOf c E k).isNone) = b.filter (fun k => (acctOf c E k).isNone) → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, p, q => by
    injection p with p1 p2
    rw [filter_cons, filter_cons, ← p1] at q
    cases e : acctOf c E x with
    | none => rw [e] at q; injection q with q1 q2; rw [q1, keys_eq p2 q2]
    | some z => rw [e] at q; rw [keys_eq p2 q, ← acct_key e, acct_key (p1.symm.trans e)]
theorem input_keys {f : Payee W → Option (Doc W)} (f1 : ∀ a, f (.acct a) = none) (f2 : ∀ x, f (.word x) = some (.w x)) :
    ∀ ps : List (Payee W), (∀ y ∈ ps, ∀ a, y = .acct a → a ∈ E.accts) → (ps.map (pkey E c)).filter (fun k => (acctOf c E k).isNone) =
      (Doc.list (ps.filterMap f)).words.filter fun k => (acctOf c E k).isNone
  | [], _ => rfl
  | .acct a :: r, h => by
    have : (acctOf c E (pkOf c E a)).isSome = true := find?_isSome.2 ⟨a, h _ (.head _) a rfl, by simp⟩
    rw [filterMap_cons, f1, map_cons, filter_cons_of_neg (by simpa [pkey] using Option.isSome_iff_ne_none.1 this)]
    exact input_keys f1 f2 r fun y m => h y (.tail _ m)
  | .word x :: r, h => by
    rw [filterMap_cons, f2, map_cons]; show _ = filter _ (x :: _)
    rw [filter_cons, filter_cons, input_keys f1 f2 r fun y m => h y (.tail _ m)]; rfl
theorem depth_inj (i : Inv E w G) {t : Nat} {n} (e : w.nodes[t]? = some n) {a b : Nat} {x} (p : n.path[a]? = some x) (q : n.path[b]? = some x) : a = b := by
  have : ∀ {ls j n}, Wch E w ls j n → n.path.Pairwise (· > ·) := fun k => by
    induction k with
    | nil => simp
    | cons k lt _ _ _ _ _ _ _ _ ih => exact .cons (fun u m => Nat.lt_of_le_of_lt (k.le.2 u m) lt) ih
  obtain ⟨_, k⟩ := i.node t n e
  have := pairwise_iff_getElem.1 (this k)
  obtain ⟨p, p'⟩ := List.getElem?_eq_some_iff.1 p; obtain ⟨q, q'⟩ := List.getElem?_eq_some_iff.1 q
  have x := this a b p q; have y := this b a q p; omega
theorem step_det (wi : Wire c) (i : Inv E w G) {m m' e} (h : step E w m = some v) (h' : step E w m' = some v') (t : Tells E w m e)
    (t' : Tells E w m' e) (d : m.disk = m'.disk) (n : m.input = m'.input) : v = v' := by
  have k := t.kind.trans t'.kind.symm
  have fin : m = m' → v = v' := fun e => Option.some.inj (h.symm.trans (e ▸ h'))
  have ⟨hn, _, hp, hb, _, hf, _, _, hs, ht, _⟩ := wi
  cases m <;> cases m' <;> cases k <;> try (cases t; cases t'; cases d; exact fin rfl)
  · rename_i q _ _ _ _ q' _
    obtain ⟨ins, o, pub, cap, ch, me, len, ext⟩ := q; obtain ⟨_, o', _, _, ch', _, _, _⟩ := q'
    obtain ⟨_, rfl⟩ := t; obtain ⟨_, t'⟩ := t'; cases d
    injection t' with _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 _ e11
    dsimp only at e3 e4 e5 e6 e7 e8 e9 e10; subst e1 e2 e3 e5 e6 e8 e9 e10 e11
    replace h := bind_some h; obtain ⟨_, a, h⟩ := h; nx h
    replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
    replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
    replace h' := bind_some h'; obtain ⟨_, a', h'⟩ := h'; nx h'
    replace h' := bind_some h'; obtain ⟨outs', ho', h'⟩ := h'
    replace h' := bind_some h'; obtain ⟨chg', hc', h'⟩ := h'
    cases a.symm.trans a'
    obtain ⟨b1, b2, b3⟩ := outs_key (c := c) (g := gco E _) ho; obtain ⟨c1, c2, c3⟩ := outs_key (c := c) (g := gco E _) ho'
    obtain ⟨d1, d2⟩ := payee_key hc; obtain ⟨f1, f2⟩ := payee_key hc'
    have s := congrArg (map Prod.snd) e4; have r := congrArg (map Prod.fst) e4; simp only [map_map] at s r
    have ks : (o.map (·.1) ++ [ch]).map (pkey E c) = (o'.map (·.1) ++ [ch']).map (pkey E c) := keys_eq
      (by simp only [map_append, map_map, map_cons, map_nil, e7]; exact congrArg (· ++ _) r)
      ((input_keys (fun _ => rfl) (fun _ => rfl) _ (all_app (forall_mem_map.2 b2) (all_one d2))).trans ((congrArg (fun x => filter _ (Doc.words x)) n).trans
        (input_keys (fun _ => rfl) (fun _ => rfl) _ (all_app (forall_mem_map.2 c2) (all_one f2))).symm))
    simp only [map_append, map_map, map_cons, map_nil] at ks
    obtain ⟨k1, k2⟩ := append_inj' ks rfl
    have z : (o.map fun x => (pkey E c x.1, x.2)) = o'.map fun x => (pkey E c x.1, x.2) := by
      exact zip_map'.symm.trans ((congr (congrArg zip k1) s).trans zip_map')
    obtain rfl : outs = outs' := by rw [b1, c1, z]
    obtain rfl : chg = chg' := by rw [d1, f1]; exact (cons.inj k2).1
    have y : o'.map (·.2.2) = o.map (·.2.2) := by have := congrArg (map Prod.snd) s; simp only [map_map] at this; exact this.symm
    dsimp only at h h'; rw [c3, ← e4, ← b3, y] at h'
    exact Option.some.inj (h.symm.trans h')
  · cases t; injection t' with e1 e2 _ e4; subst e1 e2; cases dl_inj ht n
    nx h; nx h'; dsimp only at h h'; rw [← e4] at h'; exact Option.some.inj (h.symm.trans h')
  · cases t; cases t'; injection n with _ n; injection n with _ n; injection n with n; cases hs _ _ n; exact fin rfl
  · obtain ⟨_, _, _, a, b, rfl⟩ := t; obtain ⟨_, _, _, a', b', t'⟩ := t'; cases t'; cases a.symm.trans a'; cases depth_inj i a b b'; cases d; exact fin rfl
  · obtain ⟨_, _, a, b, rfl⟩ := t; obtain ⟨_, _, a', b', t'⟩ := t'; cases t'; cases a.symm.trans a'; cases depth_inj i a b b'; exact fin rfl
  · obtain ⟨_, rfl⟩ := t; obtain ⟨_, t'⟩ := t'; cases t'; cases d
    injection n with _ n; injection n with a n; injection n with b n; injection n with n; injection a with a
    cases Int.ofNat_inj.1 a; cases steps_inj wi b; cases dl_inj hf n; exact fin rfl
  · injection n with _ n; injection n with a n; injection n with b n; injection n with n; injection a with a
    cases Int.ofNat_inj.1 a; cases steps_inj wi n; cases hb _ _ b; exact fin rfl
  · injection n with _ n; injection n with a n; injection n with n; cases steps_inj wi n; cases hp _ _ a; exact fin rfl
  · cases t; cases t'; injection n with _ n; injection n with _ n; injection n with n; cases hn _ _ n; exact fin rfl
theorem run_det (wi : Wire c) : ∀ (ms ms' : List (Move c)) {w w'}, run E (World.start c) ms.reverse = some w → run E (World.start c) ms'.reverse = some w' →
    w.ev.map Ev.req = w'.ev.map Ev.req → ms.map Move.disk = ms'.map Move.disk → ms.map Move.input = ms'.map Move.input → w = w'
  | [], [], _, _, a, b, _, _, _ => Option.some.inj (a.symm.trans b)
  | m :: ms, m' :: ms', _, _, a, b, e, d, n => by
    rw [run_snoc] at a b
    obtain ⟨u, a, s⟩ := bind_some a; obtain ⟨u', b, s'⟩ := bind_some b
    obtain ⟨_, _, p, _, t⟩ := step_said s; obtain ⟨_, _, p', _, t'⟩ := step_said s'
    rw [p, p'] at e; injection e with e1 e; injection d with d1 d; injection n with n1 n
    cases run_det wi ms ms' a b e d n
    exact step_det wi (run_inv a) s s' t (e1 ▸ t') d1 n1
end DevicePrivacy.LedgerRules.Criterion.TwoOrders
