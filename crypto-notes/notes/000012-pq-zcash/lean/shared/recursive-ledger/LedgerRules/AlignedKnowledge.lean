import LedgerRules.AlignedWideDefs
import LedgerRules.PrivacyDistinctNames
/-! What the coalition knows. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.Criterion.UnseenPacks
open LedgerRules.ChainCircuits
section
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p : KP P two R accts roles}
variable (S : Shapes p)
include S
variable {h : Nat}
theorem not_val {a} (t : tg a ∉ [DomainTagNumber.A, DomainTagNumber.nf, DomainTagNumber.cm, DomainTagNumber.pad, DomainTagNumber.rcm, DomainTagNumber.co, 1000, DomainTagNumber.pk]) : ¬ Vals p h a := fun ⟨ν, _, v⟩ =>
  t (by rw [val_tg S v]; cases ν <;> simp [N.cls])
omit S in
theorem opq_h {V g xs x} (m : x ∈ xs) (s : ¬ Der V x) : Opaque V (hT g xs) := ⟨x, by rwa [args_list], s⟩
theorem sec_in {g xs x} (s : ¬ Der (Vals p h) x) (m : x ∈ xs := by simp) (t : g ∉ [DomainTagNumber.A, DomainTagNumber.nf, DomainTagNumber.cm, DomainTagNumber.pad, DomainTagNumber.rcm, DomainTagNumber.co, 1000, DomainTagNumber.pk] := by decide) :
    ¬ Der (Vals p h) (hT g xs) := (opq_h m s).secret (not_val S t)
theorem sec_ky (q r j) : ¬ Der (Vals p h) (kyT q r j) :=
  sec_in S (x := vrT q) (sec_in S (x := .seed q) fun d => not_val S (a := .seed q) (by simp only [tg]; decide) d.seed)
theorem sec_coin (t i) : ¬ Der (Vals p h) (.coin (3 * t) i) := fun d => by
  obtain ⟨ν, _, v⟩ := d.coin
  have g := val_tg S v
  generalize e : Term.coin (3 * t) i = a at v
  cases v <;> first | tagne g | (injection e; omega)
theorem sec_ck {k ck} (c : CK k ck) : ¬ Der (Vals p h) ck := by obtain ⟨_, _, rfl⟩ := c; exact sec_in S (sec_coin S _ _) (.tail _ (.head _))
theorem co_val {xs} (v : Vals p h (hT DomainTagNumber.co xs)) : ∃ r n, Shown p h (.rcmF r) ∧ ChgOf p r n ∧ n.rcm = hT DomainTagNumber.co xs := by
  obtain ⟨ν, s, v⟩ := v
  have g := val_tg S v
  generalize e : hT DomainTagNumber.co xs = a at v
  cases v <;> first | tagne g | exact ⟨_, _, s, ‹_›, rfl⟩
theorem rcm_val {xs} (v : Vals p h (hT DomainTagNumber.rcm xs)) : ∃ r t n, Shown p h (.rcm r t) ∧ OutAt p r t n ∧ n.rcm = hT DomainTagNumber.rcm xs := by
  obtain ⟨ν, s, v⟩ := v
  have g := val_tg S v
  generalize e : hT DomainTagNumber.rcm xs = a at v
  cases v <;> first | tagne g | exact ⟨_, _, _, s, ‹_›, rfl⟩
theorem sec_co {k ck l} (c : CK k ck) (n : ∀ d, l ≠ [d, nT 0]) : ¬ Der (Vals p h) (hT DomainTagNumber.co (ck :: l)) :=
  (opq_h (.head _) (sec_ck S c)).secret fun v => by
    obtain ⟨_, _, _, o, e⟩ := co_val S v
    obtain ⟨_, _, _, _, _, _, x⟩ := chg_shape S o
    rw [x] at e; exact n _ (List.cons.inj (hT_inj.1 e).2).2.symm
theorem rcm_shown {r t n} (o : OutAt p r t n) (d : Der (Vals p h) n.rcm) : Shown p h (.rcm r t) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ := out_shape S o
  refine Classical.byContradiction fun c => ((x ▸ opq_h (.head _) (sec_coin S _ _) : Opaque _ n.rcm).secret fun v => c ?_) d
  obtain ⟨_, _, _, s, o', e⟩ := rcm_val S (x ▸ v)
  obtain ⟨rfl, rfl⟩ := rcm_inj S o o' (x.trans e.symm); exact s
theorem rcmF_shown {r n} (o : ChgOf p r n) (d : Der (Vals p h) n.rcm) : Shown p h (.rcmF r) := by
  obtain ⟨_, _, _, _, _, c', x⟩ := chg_shape S o
  refine Classical.byContradiction fun c => ((x ▸ opq_h (.head _) (sec_ck S c') : Opaque _ n.rcm).secret fun v => c ?_) d
  obtain ⟨_, _, s, o', e⟩ := co_val S (x ▸ v)
  obtain rfl := rcmF_inj S o o' (x.trans e.symm); exact s
theorem opq_K (hP : P.Ok) {ν a} (v : Val p ν a) (c : ∀ r t, ν = .cm r t → ¬ Shown p h (.rcm r t)) (f : ∀ r f, ν = .cmF r f → ¬ Shown p h (.rcmF r)) :
    Opaque (Vals p h) a := by
  cases v with
  | A s e =>
    obtain ⟨_, _, _, _, _, _, _, k, l, rfl⟩ := a_shape S (.A s e)
    refine opq_h (.head _) (sec_in S (sec_in S (sec_co S k fun d e => ?_) (.head _)) (.head _))
    have := nT_eq (by omega) (by omega) (List.cons.inj (List.cons.inj e).2).1; omega
  | nf => rw [nf_eq hP]; exact opq_h (.head _) (sec_in S (sec_ky S _ _ _) (.head _))
  | cm o => exact opq_h (.head _) (sec_in S (fun d => c _ _ rfl (rcm_shown S o d)) (.head _))
  | cmF _ o => exact opq_h (.head _) (sec_in S (fun d => f _ _ rfl (rcmF_shown S o d)) (.head _))
  | pad o =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, sh, _, _, x, _⟩ := out_shape S o
    rw [x]; exact opq_h (.tail _ (.head _)) (sec_co S sh.ck.2 nofun)
  | rcm o => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ := out_shape S o; rw [x]; exact opq_h (.head _) (sec_coin S _ _)
  | rcmF o => obtain ⟨_, _, _, _, _, k, x⟩ := chg_shape S o; rw [x]; exact opq_h (.head _) (sec_ck S k)
  | memo | rel => trivial
  | pk => rw [pk_eq hP]; exact opq_h (.tail _ (.head _)) (sec_in S (sec_ky S _ _ _) (.head _))
theorem seen_K (hP : P.Ok) {ν a} (v : Val p ν a) (d : Der (Vals p h) a) (k : (∃ r j, ν = .A r j) ∨ ∃ b, ν = .pk b) : Shown p h ν := by
  refine Classical.byContradiction fun c => (opq_K S hP v ?_ ?_).secret (fun ⟨μ, s, w⟩ => c ?_) d
  · rcases k with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact nofun
  · rcases k with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact nofun
  have g := (val_tg S v).symm.trans (val_tg S w)
  rcases k with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> cases μ <;> first | tagne g | skip
  · exact (a_inj S v w).1 ▸ s
  · cases v; generalize e : pkOf _ _ _ = a at w; cases w
    rw [pk_eq hP, pk_eq hP] at e; exact pkT_inj e ▸ s
end
open List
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
abbrev DV (p : KP P two R accts roles) (h : Nat) := Der (Vals p h)
theorem DV.up {a} (l : h ≤ h') (d : DV p h a) : DV p h' a := d.mono fun _ ⟨ν, s, v⟩ => .base ⟨ν, s.up l, v⟩
theorem dv {ν a} (v : Val p ν a) (s : Shown p h ν) : DV p h a := .base ⟨ν, s, v⟩
theorem inp_der (ih : ∀ j < h, DQ (DV p (j + 1)) (ent p j)) (l : k ≤ h) : DQ (DV p h) (inp p k) := by
  by_cases c : k < p.ms.length
  · obtain ⟨u, m, v, e, a⟩ := at_of c
    rw [inp_eq a.mv]
    exact fun x q => (der_of_known (input_known a.step x q)).mono fun y t =>
      let ⟨j, s, t⟩ := upto_K a.pre t; (ih j (by omega) y t).up (by omega)
  · rw [inp, getD_eq_getElem?_getD, getElem?_eq_none (by simpa using c)]; exact dq_nil
variable (g : ∀ e ∈ p.w.ev, pe e = true) (hP : P.Ok) (hl : two = true → P.lag = 0)
include g hP hl in
theorem anchor_der (ih : ∀ j < h, DQ (DV p (j + 1)) (ent p j)) {an : Nat} {nd} (e : p.w.nodes[an]? = some nd) (o : Before p h an) : DV p h (anchor p nd) :=
  (node_spec hP hl e).2 _ fun b m x q => let ⟨i, s, t⟩ := chain_seen g e o b m x q; (ih i s x t).up s
variable (F : Forms p) (S : Shapes p) (M : More p)
include F
theorem via_lt {Q j w k' r f an e} (a : Via p Q k j w) (b : Ver p k' w r f an e) : k' < k := by
  rcases a with a | ⟨⟨k0, l, _, _, _, _, c, m⟩, _⟩
  · exact ver_lt F a b
  · obtain ⟨_, _, _, _, _, _, _, _, _, md, _⟩ := F.agg _ _ _ _ _ c
    obtain ⟨i, l', z⟩ := md w m
    have := F.once _ _ w z (.inl ⟨_, _, _, _, b⟩); omega
/-- the release word of an aggregate is its own, or that of an argument below it -/
theorem agg_rel : ∀ k {v tip op args y}, Agg p k v tip op args → p.w.pack? v = some y → ∃ i ≤ k, y.rel = i + 1 ∧
    ((∃ j ≤ k, ∃ w r f an e, Arg p j w ∧ Ver p i w r f an e) ∨ (∃ w l, p.x[i]? = some (.offer w l)) ∨ ∃ w tip op args, Agg p i w tip op args) := by
  intro k; induction k using Nat.strongRecOn with | _ k ih =>
  intro v tip op args y a e
  obtain ⟨y', ks, _, _, _, e', mk, _, _, md, _, _, _, rl⟩ := F.agg _ _ _ _ _ a
  cases e.symm.trans e'
  cases q : ks.find? fun x => dPack x.pack == dPack y.pack with
  | none => rw [q] at rl; exact ⟨k, Nat.le_refl _, rl, .inr (.inr ⟨_, _, _, _, a⟩)⟩
  | some z =>
    rw [q] at rl; replace rl : y.rel = z.rel := rl
    obtain ⟨w, mw, ez⟩ := mapM_mem mk z (mem_of_find?_eq_some q)
    obtain ⟨i, l, ⟨r, f, an, x, c⟩ | ⟨_, c⟩ | ⟨_, _, _, c⟩⟩ := md w mw
    · obtain ⟨_, _, _, _, _, u, _, _, _, _, er, _⟩ := F.ver _ _ _ _ _ _ c
      cases ez.symm.trans u
      exact ⟨i, by omega, rl.trans er, .inl ⟨k, Nat.le_refl _, w, r, f, an, x, ⟨_, _, _, _, a, mw⟩, c⟩⟩
    · obtain ⟨_, _, u, _, er, _⟩ := F.ent _ _ c
      cases ez.symm.trans u
      exact ⟨i, by omega, rl.trans er, .inr (.inl ⟨_, _, c⟩)⟩
    · obtain ⟨i', l', er, o⟩ := ih i l c ez
      exact ⟨i', by omega, rl.trans er, o.imp_left fun ⟨j, lj, t⟩ => ⟨j, by omega, t⟩⟩
include hP hl in
/-- an entry of an aggregate: a public anchor, and the body of an offer or of a version that a stranger read -/
theorem agg_src {Q} (c : Closed (symOps p.lt) Q) (sh : ∀ an nd, p.w.nodes[an]? = some nd → Before p h an → Q (anchor p nd))
    (off : ∀ i < h, ∀ w l y, p.x[i]? = some (.offer w l) → p.w.pack? w = some y → DQ Q (dPack y.pack))
    (ch : ∀ an nd, p.w.nodes[an]? = some nd → Before p h an → ∀ b ∈ nd.chain, DQ Q (dl dPack b)) :
    ∀ k, k ≤ h → ∀ {v tip op args y}, Agg p k v tip op args → p.w.pack? v = some y → ∀ z ∈ (id y.pack : Pack Term), Q z.2.2 ∧
      (DQ Q (dBody z.1) ∨ ∃ j ≤ k, ∃ w i r f an e y0 z0, Arg p j w ∧ Ver p i w r f an e ∧ p.w.pack? w = some y0 ∧ y0.pack = [z0] ∧ z.1 = z0.1) :=
  fun k => Nat.strongRecOn k fun k ih lk v tip op args y a e z mz => by
  obtain ⟨y', ks, nd, l, st, e', mk, en, bf, md, ag, ep, _⟩ := F.agg _ _ _ _ _ a
  cases e.symm.trans e'
  have q := ch _ _ en (bf.up lk)
  obtain ⟨z', m', e1, e2⟩ := agg_inv ag z (mem_sortOn.1 (ep ▸ mz :))
  obtain ⟨_, m1, m'⟩ := mem_flatten.1 m'; obtain ⟨x, mx, rfl⟩ := mem_map.1 m1
  obtain ⟨w, mw, ez⟩ := mapM_mem mk x mx
  rw [← e1]
  refine And.imp_left (fun (t : Q z'.2.2) => e2.elim (· ▸ t) fun ⟨_, an, _, u, s⟩ => s ▸
    (archOk hP (hGap_sound _ two hP R (Safe.ord_of p.ord) (numInj_sym p.lt) hl) nd.chain).wordQ c (hGap_pub two R) (archQ q).1 (archQ q).2 (mem_of_getElem? u)) ?_
  obtain ⟨i, li, ⟨r, f, an, t, c⟩ | ⟨_, c⟩ | ⟨_, _, _, c⟩⟩ := md w mw
  · obtain ⟨_, _, _, _, n0, u, _, _, en, ep, _, _, _, _, o, _⟩ := F.ver _ _ _ _ _ _ c
    cases ez.symm.trans u; rw [ep] at m'; cases mem_singleton.1 m'
    exact ⟨sh _ _ en (o.up (by omega)), .inr ⟨k, Nat.le_refl _, w, _, _, _, _, _, _, _, ⟨_, _, _, _, a, mw⟩, c, u, ep, rfl⟩⟩
  · exact (dq_pack.1 (off i (by omega) _ _ _ c ez) z' m').symm.imp_right .inl
  · exact (ih i li (by omega) c ez z' m').imp_right (.imp_right fun ⟨j, lj, t⟩ => ⟨j, by omega, t⟩)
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
  have := via_lt F x y; have := M.time _ _ _ b (.inl ⟨_, _, _, _, y⟩); omega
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
theorem body_der {j w y z i r f an x} (a : Seen p k j w) (e : p.w.pack? w = some y) (c : Ver p i w r f an x) (ez : y.pack = [z]) :
    DQ (DV p (k + 1)) (dBody z.1) := by
  · obtain ⟨y', q, pl, n, nd, e', s, oc, en, ep, er, _, _, _, o, _⟩ := F.ver _ _ _ _ _ _ c
    cases e.symm.trans e'; cases ez.symm.trans ep
    have w : Out p (k + 1) r f x := ⟨k, j, w, i, an, by omega, a, c⟩
    obtain ⟨_, _, _, _, _, len, _, _, _, I⟩ := F.plan _ _ _ s
    refine dq_body.2 ⟨dq_hd.2 ⟨?_, fun a m => ?_, fun a m => ?_⟩, dv (.cmF f oc) ⟨x, w⟩, forall_mem_map.2 fun ⟨a, j⟩ m => ?_⟩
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
theorem pack_der (ih : ∀ j < k, DQ (DV p (j + 1)) (ent p j)) {j w y} (a : PackAt p k j w) (e : p.w.pack? w = some y) :
    DQ (DV p (k + 1)) (relW (env p) y.rel) ∧ DQ (DV p (k + 1)) (dPack y.pack) := by
  have off : ∀ i < k, ∀ w l y, p.x[i]? = some (.offer w l) → p.w.pack? w = some y →
      DQ (DV p (k + 1)) (relW (env p) y.rel) ∧ DQ (DV p (k + 1)) (dPack y.pack) := fun i l w _ y c e => by
    obtain ⟨y', _, e', _, er, d⟩ := F.ent _ _ c
    cases e.symm.trans e'
    have := ih i l; rw [d, ← er] at this
    exact dq_cons.1 fun x m => (this x m).up (by omega)
  obtain ⟨i, l, ⟨r, f, an, x, c⟩ | ⟨_, c⟩ | ⟨_, _, _, c⟩⟩ := F.pack _ _ _ _ a e
  · have l := ver_lt F a c
    obtain ⟨y', q, pl, n, nd, e', s, oc, en, ep, er, _, _, _, o, _⟩ := F.ver _ _ _ _ _ _ c
    cases e.symm.trans e'
    exact ⟨dq_w.2 (er ▸ dv (.rel _) ⟨i, rfl, .inl ⟨k, by omega, _, _, _, _, _, _, .inl a, c⟩⟩), ep ▸ dq_pack.2 (all_one
      ⟨body_der g hP hl F S M (.inl a) e c ep, (anchor_der g hP hl ih en (o.up (by omega))).up (by omega)⟩)⟩
  · exact off i l _ _ _ c e
  · obtain ⟨i', l', er, o⟩ := agg_rel F i c e
    refine ⟨dq_w.2 (dv (.rel _) ⟨i', er, o.imp (fun ⟨j', lj, w', r, f, an, x, t, vr⟩ => ?a) (.imp (fun t => ⟨by omega, t⟩) fun t => ⟨t, k, by omega, _, _, _, a, e, er⟩)⟩),
      dq_pack.2 fun z mz => ?_⟩
    case a =>
      obtain ⟨y', _, _, _, _, e', _, _, _, _, er', _⟩ := F.ver _ _ _ _ _ _ vr
      exact ⟨k, by omega, j, w', r, f, an, x, .inr ⟨⟨j', by omega, t⟩, .inr ⟨_, _, _, a, e, e', er.trans er'.symm⟩⟩, vr⟩
    obtain ⟨t, u⟩ := agg_src (h := k) (Q := DV p (k + 1)) hP hl F closedV (fun _ _ en o => (anchor_der g hP hl ih en o).up (by omega))
      (fun i l _ _ _ c e => (off i l _ _ _ c e).2) (fun _ _ en o b m x q => let ⟨i, s, t⟩ := chain_seen g en o b m x q; (ih i s x t).up (by omega)) i (by omega) c e z mz
    refine ⟨u.elim id fun ⟨j', lj, w', _, _, _, _, _, y0, z0, ar, vr, e0, ep, ez⟩ => ?_, t⟩
    exact ez ▸ body_der g hP hl F S M (j := j) (.inr ⟨⟨j', by omega, ar⟩, .inr ⟨_, _, _, a, e, e0, fun b mb => ⟨z, mz, by
      erw [ep] at mb; cases mem_singleton.1 mb; exact ez⟩⟩⟩) e0 vr ep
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
        have := pack_der g hP hl F S M ih (.inl ⟨_, X, ‹_›, rfl⟩) ‹_›
        rw [E]; refine dq_cons.2 ⟨rl _, dq_list.2 ?_⟩
        simp only [forall_mem_cons]
        exact ⟨dq_n, this.1, this.2, owed_der hP F S M ip (dq_dl.2 (all_one this.2)) o, nofun⟩
    · rw [E]; exact dq_nil
  | mine =>
    rw [← hd] at E ⊢
    obtain ⟨ks, _, x, ⟨l, rfl, o⟩, E⟩ := E
    have : ∀ y ∈ ks, _ := fun y m => let ⟨w, m, e⟩ := mapM_mem x y m; let ⟨j, m⟩ := mem_iff_getElem?.1 m
      pack_der g hP hl F S M ih (j := j) (.inr ⟨_, _, _, _, _, X, m⟩) e
    have b := (dq_dl (f := dPack) (l := Doc.sortOn p.lt (kP (symOps p.lt) P) (ks.map (·.pack)))).2 fun z q =>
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
  x.elim (fun ⟨l, m⟩ => (ent_der g hP hl F S M k a m).up l) fun ⟨l, m⟩ => inp_der (fun j _ => ent_der g hP hl F S M j) l a m
theorem known_der (a : Upto p k u) {x} (d : Der (· ∈ u.K) x) : DV p k x :=
  d.mono fun y t => let ⟨j, s, t⟩ := upto_K a t; know_K g hP hl F S M k j y (.inl ⟨s, t⟩)
end LedgerRules.Criterion.UnseenPacks
