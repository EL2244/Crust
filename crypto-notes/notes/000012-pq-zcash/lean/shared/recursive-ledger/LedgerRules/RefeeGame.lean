import LedgerRules.SafeKey
import LedgerRules.SafeSealLemmas
import LedgerRules.SafeBody
import LedgerRules.WalletDerivability
import LedgerRules.LiveLaw
/-! Game refee on free terms: without the openings of a plan nobody but its host proves it, at any fee. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Key
open Safe
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Q : W → Prop} {low : W → U}
  {ar : List (Blk W) → Arch W (Hs.S W)} {E : Env W}

/-- how a record of the recursive design was built -/
theorem made_K {x : PlanRec (coreAt o P Hs low ar)} {τ} (m : Made E x τ) : ∃ lv X d p0 ord p,
    draft o P lv (keys (coreAt o P Hs low ar) E x.p) X x.req (E.coin τ 0) = some d ∧
    d.close o P box low (.range d.acts.length) = some p0 ∧ d.close o P box low ord = some p ∧ x.plan.q = p.q ∧
    (x.closed = true → x.plan = p.shut o) ∧ ∀ m, some m ∈ x.outs → m ∈ p0.outs := by
  obtain ⟨_, ch, pl, _, e, a, b, c⟩ := m
  obtain ⟨_, e', q⟩ := Option.map_eq_some_iff.1 e
  cases q
  obtain ⟨d, e1, e2⟩ := Option.bind_eq_some_iff.1 e'
  have c : ∀ m, some m ∈ x.outs → m ∈ pl.outs := fun m hm => by obtain ⟨k, u, rfl | rfl⟩ := c m hm <;> exact u
  cases g : x.closed with
  | false => exact ⟨_, _, d, pl, _, pl, e1, e2, e2, by rw [a g], nofun, c⟩
  | true =>
    obtain ⟨ps, od, j⟩ := b g
    obtain ⟨p, e3, q⟩ := Option.map_eq_some_iff.1 (LedgerRules.ite_some j).2
    rw [(close_dr e2).1, (close_dr e2).2.1] at e3
    exact ⟨_, _, d, pl, od, p, e1, e2, e3, by rw [← q]; rfl, fun _ => q.symm, c⟩

/-- the recursive design keeps the coins of a closing secret: t0 names it -/
theorem Open.seal (h : Open o P Hs Q) (hv : P.vt.on = false) (kn : ∀ K x, (∀ k ∈ K, Q k) → E.knows K x = true → Q x)
    (me : ∀ t i, Q (E.memo t i)) (ns : ∀ k, Q (E.nseed k)) (ky : ∀ x r j, Q (key o x r j)) {t0}
    (c0 : ∀ d od, Q (co3 o d od 0)) (c3 : ∀ d od i, co3 o d od 2 ≠ t0 → Q (co3 o d od i))
    (st : ∀ ch, (∀ b ∈ ch, (dl dPack b).Cl Q) → ∀ s ∈ (ar ch).store o P Hs, ∃ i l, s = .own (.d i l) .d ∧ ∀ x ∈ l, Q x) :
    Seal (coreAt o P Hs low ar) E Q fun p _ => p.tmp ≠ t0 :=
  have dr : ∀ {lv p X q z d}, ClReq0 (c := coreAt o P Hs low ar) Q q →
      ChainCircuits.draft o P lv (keys (coreAt o P Hs low ar) E p) X q z = some d → (dDraft { d with ck := zero o }).Cl Q := fun hq e =>
    (h.draft (fun _ => ⟨h.hash, ky ..⟩) (fun _ hy => hq.1 _ (List.mem_map_of_mem hy)) hq.2.1 hq.2.2.1 hq.2.2.2 e).1
  { knows := kn, memo := me, nseed := ns, pk := fun _ => h.hash, disk0 := cl_nil
    pak := fun _ => cl_ws.2 (by cl_simp; exact ⟨h.hash, ky ..⟩)
    host := fun _ => cl_ws.2 (by cl_simp; exact ⟨h.hash, ky .., ky .., ky ..⟩)
    part := fun _ _ _ _ _ _ _ _ _ _ => cl_nil
    sign := fun _ _ _ e => h.sign e
    made := fun x _ m hq => by
      obtain ⟨_, _, d, p0, od, p, e, e0, e1, _, s, u⟩ := made_K m
      have k := (h.close (dr hq e) e1).2.1 (c0 ..)
      refine ⟨cl_nil, fun n hn => h.made ((h.close (dr hq e) e0).2.1 (c0 ..)) 0 n (List.mem_append_left _ (u n hn)), fun f g => ?_⟩
      rw [s g]; exact h.made (p := p.shut o) ⟨k.1, k.2.1, nofun⟩ f
    prove := fun x _ _ _ _ _ _ _ _ m hq _ _ _ e' => by
      obtain ⟨_, _, d, _, _, p, e, _, e1, q, _⟩ := made_K m
      exact h.proveC (q ▸ (h.close (dr hq e) e1).1) (fun _ => ky ..) (fun on => nomatch hv.symm.trans on) e'
    shown := fun x _ m hq g t => by
      obtain ⟨_, _, d, _, od, p, e, _, e1, _, s, _⟩ := made_K m
      have a : (dPlan x.plan).Cl Q := by
        rw [s g] at t ⊢
        exact (h.shut ((h.close (dr hq e) e1).2.2 fun i => c3 d od i ((close_dr e1).2.2.1 ▸ t)) :)
      exact ⟨a, (cl_plan.1 a).2.1, fun _ _ _ _ => ⟨h.jobC a fun _ => ky .., nofun⟩⟩
    steps := fun _ _ _ _ _ => nofun
    store := fun ch a s hs => by
      obtain ⟨i, l, rfl, k⟩ := st ch a s hs
      show (dFact (.d i l)).Cl Q
      unfold dFact; cl_simp; exact k
    post := fun _ _ _ a b e => h.post (cl_w.1 (cl_cons.1 a).1) b e
    claims := fun _ a => h.claims a
    agg := fun _ _ _ _ _ _ a e => h.aggC a e
    mkBlk := fun _ _ _ a => cl_dl.2 fun k m => a k (List.mem_mergeSort.1 m)
    ask := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨cl_dl.2 fun _ _ => cl_n, cl_nil⟩
    serve := fun _ _ _ _ _ _ e => nomatch e
    absorb := fun _ _ _ _ _ _ _ => cl_nil
    accept := fun _ _ _ _ _ _ _ _ _ => cl_nil }

theorem agg_via {X} {a : Arch W X} {op ks z f y} (e : agg o P a op ks = some z) : .own f y ∉ z.2 := by
  unfold agg at e
  split at e
  · cases (LedgerRules.ite_some e).2; nofun
  · cases e; nofun
  · replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨st, hs, e⟩ := e
    cases e
    intro m
    obtain ⟨l, ml, m⟩ := List.mem_flatten.1 m
    obtain ⟨_, _, e⟩ := LedgerRules.mapM_mem hs l ml
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, _, e⟩ := List.mem_map.1 m; cases e
  · cases e
theorem post_v {op prem x ls v} (e : post o P op prem = some (.v x, .v ls v)) :
    ∃ a ls', prem = [(.v { x with anc := a }, .v ls' v)] := by
  unfold post at e
  split at e
  · rename_i f ls' w
    obtain ⟨g, e1, e2⟩ := Option.map_eq_some_iff.1 e
    cases e2
    cases f with
    | v x' => rw [postF] at e1; split at e1 <;> cases e1; exact ⟨x'.anc, ls', rfl⟩
    | _ => cases e1
  · cases e

/-- a V proof was written by one who knows al, or by the host of a pressed plan at a recorded fee -/
theorem from_v {w : World (coreAt o P Hs low ar)} (hK : ∀ k ∈ w.K, Q k) (kn : ∀ K x, (∀ k ∈ K, Q k) → E.knows K x = true → Q x)
    {y} (f : From E w y) : ∀ x ls v, y = (.v x, .v ls v) → Q v.al ∨ ∃ r z fee e, ∃ b : Body W, ∃ a k, w.plan? r = some z ∧
      z.txid.isSome = true ∧ e ∈ w.ev ∧ e.proves = some (r, fee) ∧ fee < UInt64.size ∧ b.toHd = z.plan.q.hd ∧
      b.fee = .ofNat fee ∧ { x with anc := a } = b.vpub o P a k := by
  induction f with
  | own b m k =>
    intro x ls v e
    cases e
    cases b with
    | adv s =>
      have : (dWit (.v ls v)).Cl Q := fun u hu => kn _ u (fun k m => hK k (s.subset m)) (can_iff.1 (k _ rfl) u hu)
      unfold dWit dVW at this; cl_simp at this
      exact .inl this.2.1.2.2.2.1
    | host a t e me pr _ =>
      obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨an, _, _, ws, _, lt, _, s⟩ := prove_inv e'
      obtain ⟨u, _, j, q | q⟩ := s _ m <;> cases q
      exact .inr ⟨_, _, _, _, _, an.word o P, j, a, t, me, pr, lt, rfl, rfl, rfl⟩
    | serve => cases m
    | store => obtain ⟨_, _, e, _⟩ := mem_store.1 m; cases e
    | agg e => obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact (agg_via e' m).elim
  | via _ _ _ _ po ih =>
    rintro x ls v rfl
    obtain ⟨a, ls', rfl⟩ := post_v po
    exact (ih _ (.head _) _ _ _ rfl :)

theorem draft_live {lv ks x q z d} (e : draft o P lv ks x q z = some d) : draft o P (fun _ => true) ks x q z = some d := by
  replace e := bind_some e; obtain ⟨_, g, e⟩ := e
  have : ∀ {p : Prop} [Decidable p] {f : Unit → Option (Draft W)}, p → f () = some d → (guard p >>= f) = some d :=
    fun a b => by rw [guard_some.2 a]; exact b
  refine this ?_ e
  have g := guard_some.1 g
  simp only [Bool.and_eq_true, List.all_eq_true, implies_true, and_true] at g ⊢
  exact ⟨⟨⟨⟨g.1.1.1.1.1, g.1.1.1.2⟩, g.1.1.2⟩, g.1.2⟩, g.2⟩
theorem draft_ck {lv ks x q z d} (e : draft o P lv ks x q z = some d) : d.rc = none ∧
    d.ck = o.H DomainTagNumber.ck [(ks (0, 0)).hk, z, o.H DomainTagNumber.dig (parW o P ++ o.H DomainTagNumber.dig [(ks (0, 0)).au, zero o] :: o.H DomainTagNumber.mm q.memo :: q.chg ::
      o.num q.ext.coin :: (val o).pk (ofInt q.pub) (.ofNat q.cap) (.ofNat x) (.ofNat q.ext.till) :: (val o).n (.ofNat q.ins.length) ::
      q.ins.map (·.2.cm o) ++ q.outs.flatMap fun y => [y.1, o.num y.2.1, y.2.2])] ∧
    q.cap + (q.outs.map fun y => (y.2.1 : Int)).sum = sumV (q.ins.map (·.2)) - q.pub ∧ q.pub.natAbs ≤ P.MAX.toNat ∧
    q.ins.length ≤ P.maxN ∧ x < 2 ^ 64 ∧ q.ext.till < 2 ^ 32 := by
  replace e := bind_some e; obtain ⟨_, g, e⟩ := e
  have g := guard_some.1 g
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.size] at g
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at e
  split at e <;>
  · replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    cases e
    exact ⟨rfl, rfl, g.1.1.1.1.1.1.1.1.1.1.1, by omega, by omega, by omega, by omega⟩
end

variable {lt : Term → Term → Bool} {P : Par} {Hs : Hist} {low : Term → U} {ar : List (Blk Term) → Arch Term (Hs.S Term)}
  {accts : List Acct} {roles : List Role} {w : World (coreAt (symOps lt) P Hs low ar)} {G : Ghost (coreAt (symOps lt) P Hs low ar)}
theorem H_inj (lt) {t xs ys} (e : (symOps lt).H t xs = (symOps lt).H t ys) : xs = ys := by
  injection e with _ e; exact Term.ofList_inj e
theorem map_inj {α β} {f : α → β} : ∀ {l l' : List α}, l.map f = l'.map f → (∀ a ∈ l, ∀ b ∈ l', f a = f b → a = b) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, e, _ => nomatch e
  | _ :: _, [], e, _ => nomatch e
  | a :: _, b :: _, e, h => by
    injection e with e1 e2
    rw [h a (.head _) b (.head _) e1, map_inj e2 fun a m b m' => h a (.tail _ m) b (.tail _ m')]
theorem outs_inj : ∀ {l l' : List (Term × Nat × Term)}, (l.flatMap fun y => [y.1, (symOps lt).num y.2.1, y.2.2]) =
    (l'.flatMap fun y => [y.1, (symOps lt).num y.2.1, y.2.2]) → l = l'
  | [], [], _ => rfl
  | [], _ :: _, e => nomatch e
  | _ :: _, [], e => nomatch e
  | (_, _, _) :: _, (_, _, _) :: _, e => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, symOps, Term.num.injEq, Int.natCast_inj] at e
    rw [e.1, e.2.1, e.2.2.1, outs_inj e.2.2.2]
theorem cm_inj {a b : Note Term} (e : a.cm (symOps lt) = b.cm (symOps lt)) : a = b := by
  have e := H_inj lt e
  simp only [List.cons.injEq, and_true] at e
  have k := H_inj lt e.1
  simp only [List.cons.injEq, and_true] at k
  cases a; cases b; simp only [Note.mk.injEq]
  exact ⟨k.2, e.2.1, k.1, (numInj_sym lt).n e.2.2⟩

/-- the coin key binds the request -/
theorem draft_inj (hP : P.Ok) {lv lv' ks x x' z z' d d'} {q q' : Req (Note Term) Term} (e : draft (symOps lt) P lv ks x q z = some d)
    (e' : draft (symOps lt) P lv' ks x' q' z' = some d') (k : d.ck = d'.ck)
    (ac : ∀ y ∈ q.ins, ∀ y' ∈ q'.ins, y.2 = y'.2 → y.1 = y'.1) : d = d' := by
  obtain ⟨_, a, a1, a2, a3, a4, a5⟩ := draft_ck e
  obtain ⟨_, b, b1, b2, b3, b4, b5⟩ := draft_ck e'
  have k := H_inj lt (a.symm.trans (k.trans b))
  simp only [List.cons.injEq, and_true, true_and] at k
  have v := H_inj lt k.2
  simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq, List.cons.injEq, true_and] at v
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := v
  obtain ⟨p1, _, p3, p4⟩ := (numInj_sym lt).pk v4
  have p5 := congrArg UInt64.toNat ((numInj_sym lt).n v5)
  have p1 := congrArg UInt64.toNat p1; have p3 := congrArg UInt64.toNat p3; have p4 := congrArg UInt64.toNat p4
  simp only [ofInt, UInt64.toNat_ofNat'] at p1 p3 p4 p5
  have s := hP.sum
  have : 2 * P.MAX.toNat ≤ (P.maxN + 2) * P.MAX.toNat := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨u1, u2⟩ := List.append_inj v6 (by simp only [List.length_map]; omega)
  obtain ⟨i, os, pb, cp, cg, me, ⟨cn, tl⟩⟩ := q
  obtain ⟨i', os', pb', cp', cg', me', ⟨cn', tl'⟩⟩ := q'
  dsimp only at *
  cases map_inj u1 fun a m b m' e => Prod.ext (ac a m b m' (cm_inj e)) (cm_inj e)
  cases outs_inj u2; cases H_inj lt v1; cases v2; cases k.1
  obtain rfl : cn = cn' := by injection v3 with v3; omega
  obtain rfl : pb = pb' := by omega
  obtain rfl : cp = cp' := by omega
  obtain rfl : tl = tl' := by omega
  obtain rfl : x = x' := by omega
  exact Option.some.inj ((draft_live e).symm.trans (draft_live e'))

theorem pk_inj {a b : Acct} (e : (pak (symOps lt) box (.seed a.1) a.2).pk (symOps lt) P =
    (pak (symOps lt) box (.seed b.1) b.2).pk (symOps lt) P) : a = b := by
  have e : Term.h _ (.cons _ (.cons (.h _ (.cons (.h _ (.cons (.h _ (.cons (.seed a.1) _)) (.cons _ (.cons (.num a.2) _)))) _)) _)) =
    .h _ (.cons _ (.cons (.h _ (.cons (.h _ (.cons (.h _ (.cons (.seed b.1) _)) (.cons _ (.cons (.num b.2) _)))) _)) _)) := e
  simp only [Term.h.injEq, Term.cons.injEq, Term.seed.injEq, Term.num.injEq, Int.natCast_inj] at e
  exact Prod.ext (by tauto) (by tauto)

/-- closed plans that drew the same closing coins have one id -/
theorem tmp_inj (hP : P.Ok) (i : Inv (symEnv accts roles lt) w G) {r r' x x'} (a : w.plan? r = some x) (a' : w.plan? r' = some x')
    (c : x.closed = true) (c' : x'.closed = true) (e : x.plan.tmp = x'.plan.tmp) : x.id = x'.id := by
  have pk : ∀ {r x}, w.plan? r = some x → ∀ y ∈ x.req.ins, y.2.pk = (pak (symOps lt) box (.seed y.1.1) y.1.2).pk (symOps lt) P := by
    intro r x a y my
    obtain ⟨b, mb, _, po⟩ := i.plan r x a
    obtain ⟨_, _, _, _, fu, _⟩ := (i.born b mb).made
    obtain ⟨_, _, _, cr⟩ := fu y (po.same.2.2.1 ▸ my)
    obtain ⟨_, _, _, _, _, _, ac, _⟩ := i.credit _ cr
    simp only [coreAt, accept, hP.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at ac; exact ac.1.1
  obtain ⟨_, _, _, m⟩ := i.made a
  obtain ⟨_, _, _, m'⟩ := i.made a'
  obtain ⟨_, _, d, _, od, p, e1, _, e2, _, s, _⟩ := made_K m
  obtain ⟨_, _, d', _, od', p', e1', _, e2', _, s', _⟩ := made_K m'
  rw [s c, s' c'] at e
  have k := H_inj lt ((close_dr e2).2.2.1.symm.trans (Eq.trans e (close_dr e2').2.2.1))
  simp only [List.cons.injEq, and_true] at k
  have hk := List.head_eq_of_cons_eq (H_inj lt ((draft_ck e1).2.1.symm.trans (k.1.trans (draft_ck e1').2.1)))
  have ep : x.p = x'.p := Term.seed.inj (List.head_eq_of_cons_eq (H_inj lt (List.head_eq_of_cons_eq (H_inj lt hk))))
  rw [← ep] at e1'
  cases draft_inj hP e1 e1' k.1 fun y my y' my' e => pk_inj (P := P) ((pk a y my).symm.trans (e ▸ pk a' y' my'))
  cases map_inj (List.tail_eq_of_cons_eq (H_inj lt k.2)) fun a _ b _ e => by injection e with e; omega
  cases e2.symm.trans e2'
  obtain ⟨_, _, _, po⟩ := i.plan r x a
  obtain ⟨_, _, _, po'⟩ := i.plan r' x' a'
  rw [po.id, po'.id, c, c', s c, s' c', ep]

/-- all terms but coins, coin keys, the coin z and its al -/
def Fee (z x : Term) : Prop := (∀ t i, x ≠ .coin (3 * t) i) ∧ (∀ a t i r, x ≠ .h DomainTagNumber.ck (.cons a (.cons (.coin (3 * t) i) r))) ∧
  x ≠ z ∧ ∀ r, x ≠ .h DomainTagNumber.al (.cons z r)
variable {z hk v dg j : Term} {τ : Nat} (hz : z = .h DomainTagNumber.co (.ofList [.h DomainTagNumber.ck (.ofList [hk, .coin (3 * τ) 0, v]), dg, j]))
include hz
theorem fee_h {t a} (h : ∀ x r, a = .cons x r → Fee z x ∧ ∀ y s, r = .cons y s → Fee z y) : Fee z (.h t a) := by
  refine ⟨nofun, fun _ _ _ _ e => ?_, fun e => ?_, fun _ e => ?_⟩
  · cases e; exact ((h _ _ rfl).2 _ _ rfl).1 _ _ rfl
  · cases e.trans hz; exact (h _ _ rfl).1.2.1 _ _ _ _ rfl
  · cases e; exact (h _ _ rfl).1.2.2.1 rfl
theorem fee_atom {x} (a : ∀ t i, x ≠ .coin (3 * t) i) (b : ∀ t r, x ≠ .h t r) : Fee z x :=
  ⟨a, fun _ _ _ _ => b _ _, hz ▸ b _ _, fun _ => b _ _⟩
theorem fee_tag {t a} (h : t ≠ DomainTagNumber.ck ∧ t ≠ DomainTagNumber.co ∧ t ≠ DomainTagNumber.al) : Fee z (.h t a) :=
  ⟨nofun, fun _ _ _ _ e => h.1 (by injection e), fun e => h.2.1 (by injection e.trans hz), fun _ e => h.2.2 (by injection e)⟩
omit hz in
theorem fee_co {a} (h : .h DomainTagNumber.co a ≠ z) : Fee z (.h DomainTagNumber.co a) := ⟨nofun, nofun, h, nofun⟩
theorem fee_known {K} (h : ∀ k ∈ K, Fee z k) (x : Term) : (Term.known K x = true → Fee z x) ∧
    (Term.built K.contains true x = true → ∀ y r, x = .cons y r → Fee z y ∧ ∀ u s, r = .cons u s → Fee z u) := by
  induction x with
  | cons a r iha ihr =>
    refine ⟨nofun, fun e y s q => ?_⟩
    cases q
    exact ⟨iha.1 (Bool.and_eq_true_iff.1 e).1, fun u s q => (ihr.2 (Bool.and_eq_true_iff.1 e).2 u s q).1⟩
  | h t a ih =>
    exact ⟨fun e => (Bool.or_eq_true_iff.1 e).elim (fun m => h _ (List.contains_iff_mem.1 m)) fun b => fee_h hz (ih.2 b), nofun⟩
  | coin => exact ⟨fun e => h _ (List.contains_iff_mem.1 e), nofun⟩
  | _ => exact ⟨fun _ => fee_atom hz nofun nofun, nofun⟩
theorem fee_closed : Closed (symOps lt) (Fee z) where
  num _ := fee_atom hz nofun nofun
  H t xs h := fee_h hz fun x r e => by
    match xs, e with
    | [_], e => cases e; exact ⟨h _ (.head _), nofun⟩
    | _ :: _ :: _, e => cases e; exact ⟨h _ (.head _), fun _ _ e => by cases e; exact h _ (.tail _ (.head _))⟩
omit hz

theorem cell_z {c c' : Cell Term} {au lo hi au' lo' hi'} (e : (c.link (symOps lt) P au lo hi).cell (val (symOps lt)) P =
    (c'.link (symOps lt) P au' lo' hi').cell (val (symOps lt)) P) : c.z = c'.z :=
  List.head_eq_of_cons_eq (H_inj lt (List.head_eq_of_cons_eq (H_inj lt (List.head_eq_of_cons_eq (H_inj lt e)))))
theorem ok_of {ε α} {x : Except ε α} {a} (h : x.toOption = some a) : x = .ok a := by cases x <;> cases h; rfl
theorem getD_mem {α} {l l' : List α} {k} (d) (e : l = l') (h : k < l.length) : l.getD k d ∈ l' := by
  rw [← e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

/-- REFEE, both modes, for every history slot whose nullifiers are hashes under its own tags and whose store is
    written from the blocks. -/
theorem refee_K {mde} (hP : P.Ok) (hv : P.vt.on = false)
    (nf : ∀ mk j, ∃ t xs, (t = DomainTagNumber.nf ∨ 64 ≤ t) ∧ Hs.Nf (val (symOps lt)) mk j = .h t xs)
    (st : ∀ Q, Closed (symOps lt) Q → ∀ ch, (∀ b ∈ ch, (dl dPack b).Cl Q) → ∀ s ∈ (ar ch).store (symOps lt) P Hs,
      ∃ i l, s = .own (.d i l) .d ∧ ∀ x ∈ l, Q x)
    {ms} (r : run (symEnv accts roles lt) (World.start _) ms = some w) :
    win mde (symEnv accts roles lt) w .refee = false := win_false fun t n hn => Bool.eq_false_iff.2 fun g => by
  have i := run_inv r
  simp only [winAt, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at g
  obtain ⟨x, mx, pl, all⟩ := g
  obtain ⟨ls, wc⟩ := i.node t n hn
  -- the block, the body, a plan on its id
  obtain ⟨b, anc, sh, ⟨hd, ft⟩, r0, x0, a0, c0, id0⟩ : ∃ (b : Body Term) (anc : Term), b.short = true ∧
      (x.head = (coreAt (symOps lt) P Hs low ar).head b ∧ ∀ f ∈ b.facts (symOps lt) P anc,
        ∃ y, (f, y) ∈ wits w) ∧ ∃ r x0, w.plan? r = some x0 ∧ x0.closed = true ∧ x0.id = some x.head.txid := by
    cases ls with
    | nil => cases wc; cases mx
    | cons l ls =>
      rw [wc.tail.2.2.1] at mx
      obtain ⟨b, mb, rfl⟩ := List.mem_map.1 mx
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 mb
      cases wc with
      | cons _ _ _ ap cv tb _ _ cl _ =>
        obtain ⟨s, e, q⟩ := Option.map_eq_some_iff.1 ap
        cases q
        have := ((apply_iff hP).1 (ok_of e)).2.1 y my _ (.head _)
        obtain ⟨k, mk, yk⟩ := List.mem_flatten.1 my
        refine ⟨y.1, y.2.2, (Bool.and_eq_true_iff.1 this).2, ⟨rfl, fun f mf => ?_⟩, cl.2 _ pl⟩
        obtain ⟨u, _, mu⟩ := cv.look (List.mem_flatMap.2 ⟨k, mk, List.mem_flatMap.2 ⟨y, yk, mf⟩⟩)
        exact ⟨u, (tb _ mu).1⟩
  obtain ⟨b0, _, _, po⟩ := i.plan r0 x0 a0
  obtain ⟨_, D, ss, sg, tx⟩ := po.of_id id0
  obtain ⟨ck, q⟩ := LedgerRules.ite_some sg
  cases q
  have eh : x0.plan.q.hd = b.toHd := Cx.hd ⟨nc_sym lt _, numInj_sym lt, hP⟩ (List.subset_append_left _ _)
    (List.subset_append_right _ _) (by have := List.all_eq_true.1 ck _ (.tail _ (.head _)); rwa [hP.on] at this) sh (by rw [hd] at tx; exact tx)
  obtain ⟨_, _, _, m⟩ := i.made a0
  obtain ⟨_, _, d, _, od, p, e1, _, e2, eq, s, _⟩ := made_K m
  obtain ⟨_, _, tm, ne, cz, as⟩ := close_dr e2
  rw [← eq, eh] at as
  have lt1 : b.As.length - 1 < b.As.length := by
    have := List.length_pos_iff.2 ne
    rw [as, List.length_map, eq]; omega
  -- its last cell, and the secret coin z
  obtain ⟨c, mc, ec⟩ := List.mem_map.1 (getD_mem (zero (symOps lt)) as lt1)
  obtain ⟨j, ez⟩ := cz c (eq ▸ mc)
  have hz := ez.trans (show co3 _ d od _ = _ by unfold co3; rw [(draft_ck e1).2.1])
  have same : ∀ {d' od' k}, co3 (symOps lt) d' od' k = c.z → co3 (symOps lt) d' od' 2 = x0.plan.tmp := fun e => by
    have := H_inj lt (e.trans ez)
    simp only [List.cons.injEq] at this
    rw [s c0]; refine Eq.trans ?_ tm.symm
    unfold co3; rw [this.2.1, this.1]
  have op : Open (symOps lt) P Hs (Fee c.z) :=
    ⟨fun _ _ t => fee_tag hz t.2, fun _ _ => fee_co fun e => (by cases e.trans hz), fun _ _ q => ⟨nofun, nofun,
      fun e => (by cases e.trans hz), fun _ e => by cases e; exact q.2.2.1 rfl⟩, (fee_closed (lt := lt) hz).num,
      fun mk j => (by obtain ⟨t, _, u, e⟩ := nf mk j; exact e ▸ fee_tag hz (by simp only [DomainTagNumber.nf, DomainTagNumber.ck, DomainTagNumber.co, DomainTagNumber.al] at *; omega)),
      fun on => nomatch hv.symm.trans on⟩
  have kn := fun K x (h : ∀ k ∈ K, Fee c.z k) => (fee_known hz h x).1
  have sl := run_sealed (op.seal (E := symEnv accts roles lt) (low := low) (t0 := x0.plan.tmp) hv kn
    (fun _ _ => fee_atom hz (fun _ _ e => by injection e; omega) nofun) (fun _ => fee_atom hz (fun _ _ e => by injection e; omega) nofun)
    (fun _ _ _ => fee_tag hz (by decide)) (fun _ _ => fee_co fun e => by
      have := H_inj lt (e.trans ez)
      simp only [List.cons.injEq] at this
      have := congrArg UInt64.toNat ((numInj_sym lt).n this.2.2.1)
      simp only [UInt64.toNat_ofNat'] at this; omega)
    (fun _ _ _ t => fee_co fun e => t (same e)) (st _ (fee_closed hz))) r (fun _ _ => fee_atom hz nofun nofun)
    fun y _ u a c o e => nomatch o.symm.trans (all (u, y.r) (mem_plansOf.2 ⟨a, (tmp_inj hP i a a0 c c0 e).trans id0⟩)).1.2
  -- the proof of the last cell
  obtain ⟨y, my⟩ := ft (.v (b.vpub (symOps lt) P anc (b.As.length - 1))) (List.mem_flatMap.2 ⟨_, List.mem_range.2 lt1, by simp [hP.on]⟩)
  obtain ⟨_, rr, _⟩ := i.good _ my
  cases y with
  | s => cases rr
  | d => cases rr
  | v ls v =>
    obtain ⟨a, _, rr⟩ := Option.bind_eq_some_iff.1 rr
    have vo := (V_ok hP.on (Bool.and_eq_true_iff.1 (LedgerRules.ite_some rr).1).2).2.cell
    rcases from_v sl.K kn (i.orig _ my) _ _ _ rfl with q | ⟨r', u, fee, e, b', a', k, p1, p2, p3, p4, p5, p6, p7, p8⟩
    · exact q.2.2.2 _ (List.head_eq_of_cons_eq (H_inj lt (List.head_eq_of_cons_eq (H_inj lt (vo.symm.trans ec.symm)))))
    obtain ⟨_, p2⟩ := Option.isSome_iff_exists.1 p2
    have cu := i.closed p1 (i.id_of p1 p2)
    obtain ⟨_, _, _, m'⟩ := i.made p1
    obtain ⟨_, _, d', _, od', p', _, _, e2', eq', s', _⟩ := made_K m'
    obtain ⟨_, _, tm', _, cz', as'⟩ := close_dr e2'
    rw [← eq', ← p6] at as'
    have l1 : (b.As.length - 1 + 1 == b.As.length) = true := by simp only [beq_iff_eq]; omega
    have l2 : (k + 1 == b'.As.length) = true := (congrArg VPub.last p8).symm.trans l1
    have fe := congrArg VPub.fee p8
    simp only [Body.vpub, l1, l2, ite_true, p7] at fe
    obtain ⟨c', mc', ec'⟩ := List.mem_map.1 (getD_mem (k := k) (zero (symOps lt)) as' (by simp only [beq_iff_eq] at l2; omega))
    obtain ⟨_, ez'⟩ := cz' c' (eq' ▸ mc')
    have : u.plan.tmp = x0.plan.tmp := by
      rw [s' cu]; exact tm'.trans (same (ez'.symm.trans (cell_z (ec'.trans ((congrArg VPub.A p8).symm.trans ec.symm)))))
    have := (all (u, r') (mem_plansOf.2 ⟨p1, (tmp_inj hP i p1 a0 cu c0 this).trans id0⟩)).2 e p3
    have f : fee = x.head.fee := by
      rw [hd]; show fee = b.fee.toNat
      rw [fe, UInt64.toNat_ofNat', Nat.mod_eq_of_lt p5]
    cases e <;> cases p4
    simp [f] at this

theorem meets_refee (hP : P.Ok) (hv : P.vt.on = false) {two} (hl : two = true → P.lag = 0) (K mde) :
    Solo (design P two K) mde .refee := fun lt _ _ _ _ t r =>
  refee_K hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) (fun _ c ch a => (archOk hP (hGap_sound _ two hP K
    ⟨t.1, t.2.1, fun a b n => (t.2.2 a b).resolve_left n⟩ (numInj_sym lt) hl) ch).storeQ c (hGap_pub two K) (archQ a).1 (archQ a).2) r
end LedgerRules.ChainCircuits.Key
#print axioms LedgerRules.ChainCircuits.Key.meets_refee
