import DevicePrivacy.LedgerRules.PrivacyWordOpacity
import DevicePrivacy.LedgerRules.PrivacyStepGrowth
import DevicePrivacy.LedgerRules.PlayTrace
import DevicePrivacy.LedgerRules.WalletDerivability
import DevicePrivacy.LedgerRules.HonestPackSources
import DevicePrivacy.LedgerRules.LiveDuty
import DevicePrivacy.LedgerRules.RecursiveGames
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! What the coalition knows in a plain run. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits List
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p : KP P two R accts roles} {h h' k : Nat} {u v : KW p}
theorem Out.up {r f e} (l : h ≤ h') : Out p h r f e → Out p h' r f e := fun ⟨k, j, v, k', an, a, b⟩ => ⟨k, j, v, k', an, by omega, b⟩
theorem Shown.up {ν} (l : h ≤ h') (s : Shown p h ν) : Shown p h' ν := by
  have n : ∀ {Q : Nat → Prop}, (∃ k < h, Q k) → ∃ k < h', Q k := fun ⟨k, a, b⟩ => ⟨k, by omega, b⟩
  cases ν with
  | A | cm => exact let ⟨f, e, o⟩ := s; ⟨f, e, o.up l⟩
  | memo => exact let ⟨⟨f, e, o⟩, t⟩ := s; ⟨⟨f, e, o.up l⟩, t⟩
  | nf => exact let ⟨f, e, o, t⟩ := s; ⟨f, e, o.up l, t⟩
  | pad => exact s.imp (fun ⟨f, e, o⟩ => ⟨f, e, o.up l⟩) n
  | rcm => exact s.imp (fun ⟨f, e, m, o, t⟩ => ⟨f, e, m, o.up l, t⟩) n
  | cmF => exact let ⟨e, o⟩ := s; ⟨e, o.up l⟩
  | rcmF => exact let ⟨f, e, m, o, t⟩ := s; ⟨f, e, m, o.up l, t⟩
  | rel => exact let ⟨k, e, t⟩ := s; ⟨k, e, t.imp n (.imp (fun ⟨a, b⟩ => ⟨by omega, b⟩) (.imp_right n))⟩
  | pk => exact n s
  | pw => exact let ⟨k, e, t⟩ := s; ⟨k, e, n t⟩
abbrev DV (p : KP P two R accts roles) (h : Nat) := Der (Vals p h)
theorem DV.up {a} (l : h ≤ h') (d : DV p h a) : DV p h' a := d.mono fun _ ⟨ν, s, v⟩ => .base ⟨ν, s.up l, v⟩
theorem dv {ν a} (v : Val p ν a) (s : Shown p h ν) : DV p h a := .base ⟨ν, s, v⟩
theorem closedV {V lt} : Closed (symOps lt) (Der V) := ⟨fun t _ h => Der.h t h, Der.num⟩
theorem At.grow {m e} (a : At p k u m v e) : Grow (env p) u v m := let ⟨_, i⟩ := Upto.inv a.pre; step_grow i (fun pl f n m => by
  change n ∈ (Option.toList _).map _ at m; change ((Option.toList _).map _).head? = _
  generalize SReq.chg .. = o at m ⊢; cases o
  · cases m
  · cases mem_singleton.1 m; rfl) a.step
theorem upto_ind (I : KW p → Prop) (z : I (World.start _)) (st : ∀ j u m v e, At p j u m v e → I u → I v) (a : Upto p k u) : I u :=
  Classical.byContradiction fun n => let ⟨j, _, u, m, v, e, b, x, y⟩ := first (¬ I ·) (not_not_intro z) a n
    y (st j u m v e b (Classical.not_not.1 x))
theorem upto_K (a : Upto p k u) {x} (m : x ∈ u.K) : ∃ j < k, x ∈ (ent p j).words := by
  obtain ⟨j, l, u, _, v, _, b, n, y⟩ := first (x ∈ ·.K) nofun a m
  obtain ⟨d, e, i⟩ := b.grow.K
  cases e.symm.trans b.view.1
  exact ⟨j, l, ((i x).1 y).resolve_right n⟩
theorem chain_K (a : Upto p k u) : ∀ n ∈ u.nodes, ∀ b ∈ n.chain, ∀ x ∈ (dl dPack b).words, x ∈ u.K := by
  refine upto_ind (fun u => ∀ n ∈ u.nodes, ∀ b ∈ n.chain, ∀ x ∈ (dl dPack b).words, x ∈ u.K) (forall_mem_singleton.2 nofun) (fun _ u _ v _ b i => ?_) a
  have up := fun n a c d x e => b.le.1.K.subset (i n a c d x e)
  rcases b.grow.nodes with e | ⟨_, n, _, _, _, _, _, _, _, _, hn, e, _, w⟩ <;> rw [e]
  · exact up
  · exact all_app up (all_one (forall_mem_cons.2 ⟨w, up n (mem_of_getElem? hn)⟩))
theorem inp_eq {m} (e : p.ms[k]? = some m) : inp p k = m.input := by simp [inp, e]
theorem inp_der (ih : ∀ j < h, DQ (DV p (j + 1)) (ent p j)) (l : k ≤ h) : DQ (DV p h) (inp p k) := by
  by_cases c : k < p.ms.length
  · obtain ⟨u, m, v, e, a⟩ := at_of c
    rw [inp_eq a.mv]
    exact fun x q => (der_of_known (input_known a.step x q)).mono fun y t =>
      let ⟨j, s, t⟩ := upto_K a.pre t; (ih j (by omega) y t).up (by omega)
  · rw [inp, getD_eq_getElem?_getD, getElem?_eq_none (by simpa using c)]; exact dq_nil
theorem root_der {V lt t} (n : ∀ a, ¬ V (.h t a)) : ∀ d a l, Der V (root (symOps lt) t d (a :: l)) → Der V a
  | 0, _, _, h => h
  | d + 1, a, l, h => by
    have := (Der.hash h).resolve_left (n _) (root (symOps lt) t d ((a :: l).take (2 ^ d))) (.head _)
    obtain ⟨j, e⟩ : ∃ j, 2 ^ d = j + 1 := ⟨2 ^ d - 1, by have := Nat.two_pow_pos d; omega⟩
    rw [show (a :: l).take (2 ^ d) = a :: l.take j by rw [e]; rfl] at this
    exact root_der n d a _ this
theorem acct_pk {x a} (e : acct p x = some a) : Val p (.pk a) x := by
  have := beq_iff_eq.1 (find?_some (p := fun a => pkOf _ (env p) a == x) e); exact this ▸ .pk a
variable (g : ∀ e ∈ p.w.ev, pe e = true)
include g
theorem got_at (a : Upto p k u) {i : Nat} {n} (e : u.got[i]? = some n) :
    ∃ j < k, ∃ u' b tip v y, At p j u' (.deliver b n tip) v (.deliver b y tip) ∧ u'.got.length = i ∧ ent p j = dNote n := by
  obtain ⟨j, l, u, m, v, ev, b, x, y⟩ := first (·.got[i]? = some n) nofun a e
  have d := b.did g
  change (sk v).got[i]? = _ at y
  generalize sk v = s, hd : ent p j = z at d y
  cases d with
  | deliver => obtain ⟨rfl, rfl⟩ := (get_snoc y).resolve_left x; exact ⟨j, l, u, _, _, v, _, b, rfl, hd⟩
  | _ => exact absurd y x
theorem blk_at {m an par ep vs fs hon} (a : At p k u m v (.block an par ep vs fs hon true)) : an < v.nodes.length := by
  have d := a.did g
  show an < (sk v).nodes.length
  generalize sk v = s, ent p k = z at d
  cases d <;> simp
variable (hP : P.Ok) (hl : two = true → P.lag = 0)
include hP hl
omit g in
theorem node_spec {an : Nat} {nd} (e : p.w.nodes[an]? = some nd) : nd.chain.length < 2 ^ 62 ∧
    ∀ V, (∀ b ∈ nd.chain, DQ (Der V) (dl dPack b)) → Der V (anchor p nd) := by
  have ch := node_chain (run_inv p.ok) e
  have A := archOk hP (hGap_sound _ two hP R (Safe.ord_of p.ord) (numInj_sym p.lt) hl) nd.chain
  refine ⟨?_, fun V q => ?_⟩
  · have a := A.spec.n; have b := A.spec.room
    replace a : _ = nd.chain.length := a.trans ((congrArg length ch.arch.2.1).trans ((length_map _).trans length_reverse))
    exact Nat.lt_of_lt_of_le (a ▸ b) (Nat.pow_le_pow_right (by decide) hP.d.2)
  · unfold anchor
    cases x : nd.st.ancs.head? with
    | none => exact .num 0
    | some y =>
      have m := mem_of_head? x
      rw [← ch.arch.1, A.spec.ancs, mem_reverse] at m
      obtain ⟨z, m', rfl⟩ := mem_map.1 m
      exact A.wordQ closedV (hGap_pub two R) (archQ q).1 (archQ q).2 (mem_filter.1 m').1
omit hP hl in
theorem chain_seen {an : Nat} {nd} (e : p.w.nodes[an]? = some nd) (o : Before p h an) :
    ∀ b ∈ nd.chain, ∀ x ∈ (dl dPack b).words, ∃ i < h, x ∈ (ent p i).words := by
  have key : ∀ {j u}, j ≤ h → Upto p j u → an < u.nodes.length → ∀ b ∈ nd.chain, ∀ x ∈ (dl dPack b).words, ∃ i < h, x ∈ (ent p i).words := fun {j u} l a c => by
    obtain ⟨_, r⟩ := a.top
    cases (pre_get (run_ok (run_inv a) r).1.le.nodes (getElem?_eq_getElem c)).symm.trans e
    exact fun b m x q => let ⟨i, s, t⟩ := upto_K a (chain_K a _ (getElem_mem c) b m x q); ⟨i, by omega, t⟩
  rcases o with rfl | ⟨j, l, _, _, _, _, _, x⟩
  · exact key (j := 0) (u := World.start _) (Nat.zero_le _) rfl Nat.one_pos
  · obtain ⟨u, m, v, a⟩ := at_ex x; exact key l a.post (blk_at g a)
theorem anchor_der (ih : ∀ j < h, DQ (DV p (j + 1)) (ent p j)) {an : Nat} {nd} (e : p.w.nodes[an]? = some nd) (o : Before p h an) : DV p h (anchor p nd) :=
  (node_spec hP hl e).2 _ fun b m x q => let ⟨i, s, t⟩ := chain_seen g e o b m x q; (ih i s x t).up s
omit g hP hl
theorem Before.up {b} (l : h ≤ h') (o : Before p h b) : Before p h' b := o.imp_right fun ⟨j, a, t⟩ => ⟨j, by omega, t⟩
theorem rigid_app {C} : ∀ {x y : List Ev}, rigid C (x ++ y) = true → rigid C y = true
  | [], _, h => h | _ :: _, _, h => rigid_app (Bool.and_eq_true_iff.1 h).2
theorem rigid_ev (rg : rigid roles p.w.ev = true) {e} (x : p.x[k]? = some e) {w} (m : w ∈ argsE e) : ∃ j < k, ∃ e', p.x[j]? = some e' ∧ pubMined roles e w e' = true := by
  obtain ⟨u, mv, v, a⟩ := at_ex x
  obtain ⟨z, q⟩ := a.le.2.ev
  rw [← q, a.ev.2.1] at rg
  obtain ⟨e', s, t⟩ := any_eq_true.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 (rigid_app rg)).1 w m)
  exact let ⟨j, l, s⟩ := a.mem.1 s; ⟨j, l, e', s, t⟩
variable (F : Forms p) (S : Shapes p) (M : More p) (rg : rigid roles p.w.ev = true)
include F
theorem ver_lt {j w k' r f an e} (a : PackAt p k j w) (b : Ver p k' w r f an e) : k' < k := by
  obtain ⟨y, _, _, _, _, x, _⟩ := F.ver _ _ _ _ _ _ b
  obtain ⟨i, l, c⟩ := F.pack _ _ _ _ a x
  exact F.once _ _ w c (.inl ⟨_, _, _, _, b⟩) ▸ l
include g rg
/-- an argument of a stranger: a version shown before, an offer, or an older aggregate -/
theorem arg_cases {v tip op args w} (a : Agg p k v tip op args) (m : w ∈ args) : ∃ i < k,
    (∃ j < k, ∃ r f an e, Sent p j w ∧ Ver p i w r f an e) ∨ (∃ l, p.x[i]? = some (.offer w l)) ∨ ∃ tip op args, Agg p i w tip op args := by
  obtain ⟨_, _, _, _, _, _, _, _, _, md, _⟩ := F.agg _ _ _ _ _ a
  obtain ⟨i, l, c⟩ := md w m
  refine ⟨i, l, c.imp_left fun ⟨r, f, an, e, c⟩ => ?_⟩
  obtain ⟨_, x⟩ := a
  obtain ⟨j, lj, e', s, t⟩ := rigid_ev rg x (w := w) m
  have no : ∀ {e}, p.x[j]? = some e → j = i → ∃ a b, e = .prove w r f a an _ b true := fun s q => let ⟨a, b, c⟩ := c; ⟨a, b, Option.some.inj (s.symm.trans (q ▸ c))⟩
  refine ⟨j, lj, ?_⟩
  cases e' <;> simp only [pubMined_agg, pubE, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at t
  · obtain ⟨rfl, t⟩ := t; exact ⟨r, f, an, e, ⟨_, s, t⟩, c⟩
  · subst t
    cases (g _ (mem_reverse.1 (mem_of_getElem? s)) : _ = true)
    obtain ⟨_, _, q⟩ := no s (F.once _ _ _ (.inr (.inr ⟨_, _, _, _, s⟩)) (.inl ⟨_, _, _, _, c⟩)); cases q
  · subst t; obtain ⟨_, _, q⟩ := no s (F.once _ _ _ (.inr (.inl ⟨_, s⟩)) (.inl ⟨_, _, _, _, c⟩)); cases q
/-- the release word of an aggregate is its own, or that of a public pack -/
theorem agg_rel : ∀ k {v tip op args y}, Agg p k v tip op args → p.w.pack? v = some y → ∃ i ≤ k, y.rel = i + 1 ∧
    ((∃ j < k, ∃ t w r f an e, PackAt p j t w ∧ Ver p i w r f an e) ∨ (∃ w l, p.x[i]? = some (.offer w l)) ∨ ∃ w tip op args, Agg p i w tip op args) :=
  by
  intro k; induction k using Nat.strongRecOn with | _ k ih =>
  intro v tip op args y a e
  obtain ⟨y', ks, _, _, _, e', mk, _, _, _, _, _, _, rl, _⟩ := F.agg _ _ _ _ _ a
  cases e.symm.trans e'
  cases q : ks.find? fun x => dPP x.pack == dPP y.pack with
  | none => rw [q] at rl; exact ⟨k, Nat.le_refl _, rl, .inr (.inr ⟨_, _, _, _, a⟩)⟩
  | some z =>
    rw [q] at rl; replace rl : y.rel = z.rel := rl
    obtain ⟨w, mw, ez⟩ := mapM_mem mk z (mem_of_find?_eq_some q)
    obtain ⟨i, l, ⟨j, lj, r, f, an, x, s, c⟩ | ⟨_, c⟩ | ⟨_, _, _, c⟩⟩ := arg_cases g F rg a mw
    · obtain ⟨_, _, _, _, _, u, _, _, _, _, er, _⟩ := F.ver _ _ _ _ _ _ c
      cases ez.symm.trans u
      exact ⟨i, by omega, rl.trans er, .inl ⟨j, lj, _, w, r, f, an, x, s.at, c⟩⟩
    · obtain ⟨_, _, u, _, er, _⟩ := F.ent _ _ c
      cases ez.symm.trans u
      exact ⟨i, by omega, rl.trans er, .inr (.inl ⟨_, _, c⟩)⟩
    · obtain ⟨i', l', er, o⟩ := ih i l c ez
      exact ⟨i', by omega, rl.trans er, o.imp_left fun ⟨j, lj, t⟩ => ⟨j, by omega, t⟩⟩
include hP hl in
/-- the words of an aggregate come from shown versions, offers and accepted blocks -/
theorem agg_cl {Q} (c : Closed (symOps p.lt) Q) (sh : ∀ j < h, ∀ w y i r f an e, Sent p j w → Ver p i w r f an e → p.w.pack? w = some y → DQ Q (dPP y.pack))
    (off : ∀ i < h, ∀ w l y, p.x[i]? = some (.offer w l) → p.w.pack? w = some y → DQ Q (dPP y.pack))
    (ch : ∀ an nd, p.w.nodes[an]? = some nd → Before p h an → ∀ b ∈ nd.chain, DQ Q (dl dPack b)) :
    ∀ k, k ≤ h → ∀ {v tip op args y}, Agg p k v tip op args → p.w.pack? v = some y → DQ Q (dPP y.pack) :=
  fun k => Nat.strongRecOn k fun k ih lk v tip op args y a e => by
  obtain ⟨y', ks, nd, l, st, e', mk, en, bf, _, ag, ep, _, _, e2⟩ := F.agg _ _ _ _ _ a
  cases e.symm.trans e'
  have q := ch _ _ en (bf.up lk)
  suffices z : ∀ z ∈ ks, DQ Q (dPP z.pack) by
    have := aggQ (fun _ => (archOk hP (hGap_sound _ two hP R (Safe.ord_of p.ord) (numInj_sym p.lt) hl) nd.chain).wordQ c (hGap_pub two R) (archQ q).1 (archQ q).2)
      (forall_mem_map.2 fun x m => (cl_pp.1 (z x m)).1) ag
    exact cl_pp.2 ⟨ep ▸ dq_pack.2 fun t m => dq_pack.1 this t (mem_sortOn.1 m), e2 ▸ cl_pT (forall_mem_map.2 fun x m => (cl_pp.1 (z x m)).2)⟩
  intro z mz
  obtain ⟨w, mw, ez⟩ := mapM_mem mk z mz
  obtain ⟨i, li, ⟨j, lj, r, f, an, x, s, c⟩ | ⟨_, c⟩ | ⟨_, _, _, c⟩⟩ := arg_cases g F rg a mw
  · exact sh j (by omega) _ _ _ _ _ _ _ s c ez
  · exact off i (by omega) _ _ _ c ez
  · exact ih i li (by omega) c ez
omit g rg
theorem note_out {r q pl i n} (s : Shut p r q pl) (e : noteAt p.w (.out r i) = some n) : ∃ t, OutAt p r t n := by
  obtain ⟨ins, outs, _, _, _, _, _, _, ord, I⟩ := F.plan _ _ _ s
  have l : i < outs.length := Nat.lt_of_not_le fun c => by rw [I.none i c] at e; cases e
  obtain ⟨t, x⟩ := mem_iff_getElem?.1 (I.perm.1.mem_iff.2 (mem_range.2 (Nat.add_lt_add_left l ins.length)))
  have y := getElem?_eq_getElem (I.perm.2.1 ▸ (List.getElem?_eq_some_iff.1 x).1 : t < (wired pl).length)
  obtain ⟨a, b, _⟩ := I.out t i _ _ x y
  exact ⟨t, q, pl, _, _, s, y, a, Option.some.inj (b.symm.trans e)⟩
include hP S
theorem tree_K {r q pl} (s : Shut p r q pl) (d : DV p h (tree (symOps p.lt) DomainTagNumber.ta pl.q.hd.As)) : ∃ f e, Out p h r f e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, I⟩ := F.plan _ _ _ s
  obtain ⟨_, _, _, _, x⟩ := I.chg
  cases e : pl.q.hd.As with
  | nil => rw [e] at x; cases x
  | cons a l =>
    rw [e] at d
    exact seen_K S hP (.A (j := 0) s (by rw [e]; rfl)) (root_der (fun _ => not_val S (by simp only [tg]; decide)) _ a l d) (.inl ⟨_, _, rfl⟩)
include M
theorem out_born {r f e k0} (o : Out p h r f e) (b : Born p k0 r) : k0 < h := by
  obtain ⟨_, _, _, _, _, l, x, y⟩ := o
  have := ver_lt F x y; have := M.time _ _ _ b (.inl ⟨_, _, _, _, y⟩); omega
theorem owed_der (ih : ∀ j < h, DQ (DV p h) (inp p j)) {b : Blk Term} (q : DQ (DV p h) (dl dPack b)) {l : List (Note Term)}
    (o : ∀ n ∈ l, n ∈ owed (env p) p.w (b.flatten.map (·.1))) : DQ (DV p h) (.bag (l.map dNote)) := by
  refine (dq_dl (f := dNote)).2 fun n m => ?_
  obtain ⟨t, mt, m⟩ := mem_flatMap.1 (o n m)
  obtain ⟨m, hk⟩ := mem_filter.1 m
  obtain ⟨y, my, rfl⟩ := mem_map.1 mt
  obtain ⟨z, mz, my⟩ := mem_flatten.1 my
  have d := (closedV (lt := p.lt)).m (P := P) (dq_body.1 (dq_pack.1 (dq_dl.1 q z mz) y my).1).1
  obtain ⟨r, a, pl, s, e⟩ : ∃ r a pl, Shut p r a pl ∧ y.1.m (symOps p.lt) P = pl.q.hd.m (symOps p.lt) P :=
    Classical.byContradiction fun c => by rw [F.free _ fun r a pl s e => c ⟨r, a, pl, s, e⟩] at m; cases m
  rw [e] at d
  obtain ⟨f, x, w⟩ := tree_K hP F S s ((Der.hash d).resolve_left (not_val S (by simp only [tg]; decide)) _ (by rw [args_list]; simp))
  obtain ⟨k0, _, _, _, _, _, sh⟩ := S _ _ _ s
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, I⟩ := sh.born
  obtain ⟨n0, c, _⟩ := I.chg
  have l0 := out_born hP F S M w sh.ck.1
  rw [I.made _ _ e c] at m
  rcases mem_append.1 m with m | m
  · obtain ⟨⟨a', j⟩, m', rfl⟩ := mem_map.1 m
    obtain ⟨t, et⟩ := mem_iff_getElem?.1 (mem_filter.1 m').1
    have oa : OutAt p r t a'.nt := ⟨a, pl, a', j, s, et, by simpa using (mem_filter.1 m').2, rfl⟩
    have no := Option.isNone_iff_eq_none.1 ((F.hostile _ ⟨r, .inr ⟨t, oa⟩⟩ 0).2 ▸ hk)
    exact dq_note.2 ⟨ih _ l0 _ (M.hk _ _ _ sh.ck.1 (.inr ⟨t, oa⟩) no), dv (.pad oa) (.inl ⟨f, x, w⟩), dv (.rcm oa) (.inl ⟨f, x, _, w, oa, no⟩)⟩
  · cases mem_singleton.1 m
    have oc : ChgOf p r n0 := ⟨a, pl, s, c⟩
    have no := Option.isNone_iff_eq_none.1 ((F.hostile _ ⟨r, .inl oc⟩ _).1 ▸ hk)
    obtain ⟨⟨j, va⟩, _⟩ := chg_shape S oc
    exact dq_note.2 ⟨ih _ l0 _ (M.hk _ _ n0 sh.ck.1 (.inl oc) no), dv va ⟨f, x, w⟩, (dv (.rcmF oc) ⟨f, x, _, w, oc, no⟩ :)⟩
include g hl
theorem ver_der (ih : ∀ j < k, DQ (DV p (j + 1)) (ent p j)) {j w y i r f an x} (a : PackAt p k j w) (e : p.w.pack? w = some y) (c : Ver p i w r f an x) :
    DQ (DV p (k + 1)) (relW (env p) y.rel) ∧ DQ (DV p (k + 1)) (dPack y.pack.1) := by
  · have l := ver_lt F a c
    obtain ⟨y', q, pl, n, nd, e', s, oc, en, ep, er, _, _, _, o, _⟩ := F.ver _ _ _ _ _ _ c
    cases e.symm.trans e'
    have w : Out p (k + 1) r f x := ⟨k, j, w, i, an, by omega, a, c⟩
    obtain ⟨_, _, _, _, _, len, _, _, _, I⟩ := F.plan _ _ _ s
    refine ⟨dq_w.2 (er ▸ dv (.rel _) ⟨i, rfl, .inl ⟨k, by omega, _, _, _, _, _, _, a, c⟩⟩), ep ▸ dq_pack.2 (all_one ⟨dq_body.2 ⟨dq_hd.2
      ⟨?_, fun a m => ?_, fun a m => ?_⟩, dv (.cmF f oc) ⟨x, w⟩, forall_mem_map.2 fun ⟨a, j⟩ m => ?_⟩,
      (anchor_der g hP hl ih en (o.up (by omega))).up (by omega)⟩)⟩
    · show DV _ _ pl.q.hd.lane; rw [I.hd]; exact .num 0
    · exact let ⟨_, m⟩ := mem_iff_getElem?.1 m; dv (.A s m) ⟨f, x, w⟩
    · have m : a ∈ pl.q.hd.memo := m
      have hm : pl.q.hd.memo = (range len).map ((env p).memo (2 * r)) := by rw [I.hd]
      obtain ⟨i, m', rfl⟩ := mem_map.1 (hm ▸ m)
      exact dv (.memo r i) ⟨⟨f, x, w⟩, q, pl, s, by simpa [hm] using m'⟩
    · obtain ⟨t, m⟩ := mem_iff_getElem?.1 m
      unfold pairOf; split
      · exact ⟨dv (.nf x s m ‹_›) ⟨f, x, w, .inl rfl⟩, dv (.nf (x + 1) s m ‹_›) ⟨f, x, w, .inr rfl⟩⟩
      · have oa : OutAt p r t a.nt := ⟨q, pl, a, j, s, m, Bool.eq_false_iff.2 ‹_›, rfl⟩
        exact ⟨dv (.cm oa) ⟨f, x, w⟩, dv (.pad oa) (.inl ⟨f, x, w⟩)⟩
theorem ver_part (ih : ∀ j < k, DQ (DV p (j + 1)) (ent p j)) {w y i r f an x} (a : Sent p k w) (e : p.w.pack? w = some y) (c : Ver p i w r f an x) :
    DQ (DV p (k + 1)) (dPP y.pack) := by
  have d := (ver_der g hP hl F S M ih a.at e c).2
  obtain ⟨y', q, pl, n, nd, e', _, _, _, ep, _, _, _, _, _, _, e2⟩ := F.ver _ _ _ _ _ _ c
  cases e.symm.trans e'
  refine cl_pp.2 ⟨d, e2 ▸ cl_parts.2 (all_one (cl_piece.2 ⟨dv (.pw _) ⟨i, rfl, k, by omega, _, _, _, _, _, a, c⟩, all_one ?_, nofun⟩))⟩
  exact (closedV (lt := p.lt)).m (P := P) (dq_body.1 (dq_pack.1 (ep ▸ d) _ (.head _)).1).1
include rg
theorem pack_der (ih : ∀ j < k, DQ (DV p (j + 1)) (ent p j)) {j w y} (a : PackAt p k j w) (e : p.w.pack? w = some y) :
    DQ (DV p (k + 1)) (relW (env p) y.rel) ∧ DQ (DV p (k + 1)) (dPack y.pack.1) ∧ (Sent p k w → DQ (DV p (k + 1)) (dPP y.pack)) := by
  have up : ∀ {A : Prop}, A ∧ DQ (DV p (k + 1)) (dPP y.pack) → A ∧ DQ (DV p (k + 1)) (dPack y.pack.1) ∧ (Sent p k w → DQ (DV p (k + 1)) (dPP y.pack)) :=
    fun z => ⟨z.1, (cl_pp.1 z.2).1, fun _ => z.2⟩
  have off : ∀ i < k, ∀ w l y, p.x[i]? = some (.offer w l) → p.w.pack? w = some y →
      DQ (DV p (k + 1)) (relW (env p) y.rel) ∧ DQ (DV p (k + 1)) (dPP y.pack) := fun i l w _ y c e => by
    obtain ⟨y', _, e', _, er, d⟩ := F.ent _ _ c
    cases e.symm.trans e'
    have := ih i l; rw [d, ← er] at this
    exact dq_cons.1 fun x m => (this x m).up (by omega)
  obtain ⟨i, l, ⟨r, f, an, x, c⟩ | ⟨_, c⟩ | ⟨_, _, _, c⟩⟩ := F.pack _ _ _ _ a e
  · exact (ver_der g hP hl F S M ih a e c).imp_right fun z => ⟨z, fun s => ver_part g hP hl F S M ih s e c⟩
  · exact up (off i l _ _ _ c e)
  · obtain ⟨i', l', er, o⟩ := agg_rel g F rg i c e
    refine up ⟨dq_w.2 (dv (.rel _) ⟨i', er, o.imp (fun ⟨j, lj, t⟩ => ⟨j, by omega, t⟩) (.imp (fun t => ⟨by omega, t⟩) fun t => ⟨t, k, by omega, _, _, _, a, e, er⟩)⟩),
      agg_cl (h := k) g hP hl F rg closedV (fun j lj _ _ _ _ _ _ _ s c e x m => (ver_part g hP hl F S M (fun i li => ih i (by omega)) s e c x m).up (by omega))
        (fun i l _ _ _ c e => (off i l _ _ _ c e).2) (fun _ _ en o b m x q => let ⟨i, s, t⟩ := chain_seen g en o b m x q; (ih i s x t).up (by omega)) i (by omega) c e⟩
theorem ent_der : ∀ k, DQ (DV p (k + 1)) (ent p k) := fun k => Nat.strongRecOn k fun k ih => by
  have ip : ∀ j < k + 1, DQ (DV p (k + 1)) (inp p j) := fun j l x m => (inp_der ih (by omega) x m).up (by omega)
  have rl : ∀ l, DQ (DV p (k + 1)) (rolesD (roles := roles) l) := fun _ => (dq_dl (f := Role.doc)).2 fun r _ => by cases r <;> exact nofun
  by_cases c : k < p.ms.length
  case neg => rw [ent, getD_eq_getElem?_getD, getElem?_eq_none (by simpa [F.len.2] using c)]; exact dq_nil
  obtain ⟨u, m, v, e, a⟩ := at_of c
  have E := M.owed _ _ a.ev.1
  have D := a.did g
  have I := ip k (by omega)
  have X := a.ev.1
  rw [inp_eq a.mv] at I
  generalize sk v = s, hd : ent p k = d at D E
  cases D with
  | send =>
    rw [← hd] at E ⊢; unfold EntIs at E; dsimp only at E
    split at E
    · split at E
      · rw [E]; exact dq_cons.2 ⟨rl _, dq_n⟩
      · obtain ⟨_, ⟨l, rfl, o⟩, E⟩ := E
        have := pack_der g hP hl F S M rg ih (.inl ⟨_, X, ‹_›, rfl⟩) ‹_›
        rw [E]; refine dq_cons.2 ⟨rl _, dq_list.2 ?_⟩
        simp only [forall_mem_cons]
        exact ⟨dq_n, this.1, this.2.2 ⟨_, X, ‹_›⟩, owed_der hP F S M ip (dq_dl.2 (all_one this.2.1)) o, nofun⟩
    · rw [E]; exact dq_nil
  | mine =>
    rw [← hd] at E ⊢
    obtain ⟨ks, _, x, ⟨l, rfl, o⟩, E⟩ := E
    have : ∀ y ∈ ks, _ := fun y m => let ⟨w, m, e⟩ := mapM_mem x y m; let ⟨j, m⟩ := mem_iff_getElem?.1 m
      (pack_der g hP hl F S M rg ih (j := j) (.inr ⟨_, _, _, _, _, X, m⟩) e).imp_right And.left
    have b := (dq_dl (f := dPack) (l := Doc.sortOn p.lt (kP (symOps p.lt) P) (ks.map (·.pack.1)))).2 fun z q =>
      let ⟨y, m, e⟩ := mem_map.1 (mem_mergeSort.1 q); e ▸ (this y m).2
    rw [E]; refine dq_list.2 ?_
    simp only [forall_mem_cons]
    exact ⟨dq_n, dq_list.2 (forall_mem_map.2 fun y m => (this y m).1), b, owed_der hP F S M ip b o, nofun⟩
  | forge =>
    rw [← hd] at E ⊢
    obtain ⟨b, st, x, _, ⟨l, rfl, o⟩, E⟩ := E
    cases a.mv.symm.trans x
    have b := dq_tup.1 I _ (.tail _ (.head _))
    rw [E]; refine dq_list.2 ?_
    simp only [forall_mem_cons]
    exact ⟨dq_n, dq_nil, b, owed_der hP F S M ip b o, nofun⟩
  | refused => exact dq_cons.2 ⟨dq_n, dq_cons.2 ⟨dq_tup.1 I _ (.tail _ (.head _)), dq_nil⟩⟩
  | offer => exact dq_cons.2 ⟨dq_w.2 (dv (.rel _) ⟨k, a.t, .inr (.inl ⟨by omega, _, _, X⟩)⟩), dq_tup.1 I _ (.head _)⟩
  | deliver => exact dq_tup.1 I _ (.tail _ (.head _))
  | answer => exact dq_tup.1 I _ (.tail _ (.tail _ (.head _)))
  | credit => exact cl_ite cl_n cl_nil
  | pk => exact dq_w.2 (dv (.pk _) ⟨k, by omega, .inl X⟩)
  | ask => exact cl_shown (dq_dl.2 fun _ _ => dq_n)
  | @note i =>
    cases i with
    | chg => cases a.pe g
    | got i =>
      refine cl_getD fun n e => ?_
      obtain ⟨j, l, _, _, _, _, _, _, _, x⟩ := got_at g a.pre e
      exact fun y m => (ih j l y (x ▸ m)).up (by omega)
    | out r i =>
      rw [← hd] at E ⊢
      obtain ⟨⟨q, pl, sh⟩, E⟩ := E
      rw [E]; refine cl_getD fun n e => ?_
      obtain ⟨t, o⟩ := note_out F sh e
      have na : NoteAt p k r t n := ⟨i, X, e, o⟩
      refine dq_note.2 ⟨?_, dv (.pad o) (.inr ⟨k, by omega, n, na⟩), dv (.rcm o) (.inr ⟨k, by omega, n, na⟩)⟩
      cases x : acct p n.pk with
      | some b => exact dv (acct_pk x) ⟨k, by omega, .inr ⟨r, t, n, na, x⟩⟩
      | none =>
        obtain ⟨k0, b, _⟩ := M.opn _ _ _ e
        exact ip k0 (by have := M.time _ _ _ b (.inr ⟨i, X⟩); omega) _ (M.hk _ _ _ b (.inr ⟨t, o⟩) x)
  | _ => exact dq_nil
theorem know_K (h k a) (x : k < h ∧ a ∈ (ent p k).words ∨ k ≤ h ∧ a ∈ (inp p k).words) : DV p h a :=
  x.elim (fun ⟨l, m⟩ => (ent_der g hP hl F S M rg k a m).up l) fun ⟨l, m⟩ => inp_der (fun j _ => ent_der g hP hl F S M rg j) l a m
theorem known_der (a : Upto p k u) {x} (d : Der (· ∈ u.K) x) : DV p k x :=
  d.mono fun y t => let ⟨j, s, t⟩ := upto_K a t; know_K g hP hl F S M rg k j y (.inl ⟨s, t⟩)
end DevicePrivacy.LedgerRules.Criterion
