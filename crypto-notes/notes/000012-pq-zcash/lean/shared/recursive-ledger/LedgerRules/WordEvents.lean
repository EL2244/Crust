import LedgerRules.SafeSplit
import LedgerRules.QuorumAuthority
/-! Events on words: read from the accepted chain and from what honest parties hold; no witness is named in them. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)
/-- an honest note with its keys -/
abbrev HN (W : Type) := PK W × Note W
def HN.nf (x : HN W) (j : Nat) : W := Hs.Nf (val o) (x.1.mkk o P x.2) (.ofNat j)
/-- pair g shows a nullifier of x, of an index below J -/
def HN.hit (J : Nat) (x : HN W) (g : W × W) : Bool := (range J).any fun j => g.1 == x.nf o P Hs j || g.2 == x.nf o P Hs j
variable {o P Hs} in
def HN.calls (N : SC o P Hs) (J : Nat) (x : HN W) : List (Call W) :=
  openC o x.1 x.2 ++ keyC o x.1 ++ (range J).flatMap fun j => N.nfC (x.1.mkk o P x.2) (.ofNat j)
/-- the display of q agrees with body b, on public words -/
structure Agree (b : Body W) (q : SReq W) : Prop where
  hd : q.hd = b.toHd
  sub : ∀ k ∈ rng q, k < b.As.length
  outs : (q.acts false ++ q.conds.map (·.nt)).map (fun n => (n.cm o, n.psi)) <+~ b.pairs
  chg : ∀ n, q.chg o P = some n → b.cmF = (atFee n b.fee.toNat).cm o ∧ b.fee.toNat ≤ (q.display o P).cap ∧ b.fee ≤ n.v
  last : (q.chg o P).isSome = true ↔ b.As.length - 1 ∈ rng q
  pay : 0 < q.net o P → b.As.length - 1 ∈ rng q
  win : ∀ x ∈ q.cells, b.x ≤ x.x1
  cnt : (q.cells.flatMap (·.acts)).length + q.conds.length ≤ b.n.toNat      -- rest is a true count
  whole : (q.display o P).rest = 0 → q.net o P = sumV (q.conds.map (·.nt)) + toInt b.vbal
/-- a device run under au, with its calls listed -/
def Ran (D : List (Call W)) (p : W × SReq W) : Prop :=
  (∃ ks, Dev o P D (p.2.tau.getD p.1) p.2 ks) ∧ ∀ n ∈ p.2.acts false ++ p.2.conds.map (·.nt), noteC o n ⊆ D
/-- Sg passes a message of b under au that no run signed -/
def Forged (Sg : W × W → Prop) (Lg : List (W × SReq W)) (au : W) (b : Body W) : Prop :=
  ∃ lo hi, Sg (au, msgOf (val o) P (b.m o P) lo hi) ∧ ∀ p ∈ Lg, p.2.tau = none → p.2.msg o P ≠ msgOf (val o) P (b.m o P) lo hi
/-- some run under x's au agrees with b and lists x's note at value v -/
def Okayed (Lg : List (W × SReq W)) (x : HN W) (v : U) (b : Body W) : Prop :=
  ∃ p ∈ Lg, p.1 = x.1.au ∧ p.2.tau = none ∧ Agree o P b p.2 ∧ { x.2 with v } ∈ p.2.acts true
/-- Sg passes a message of b under x's au, and every run on that message was under au, agrees with b and lists x's note at value v -/
def Signed (Sg : W × W → Prop) (Lg : List (W × SReq W)) (x : HN W) (v : U) (b : Body W) : Prop :=
  ∃ lo hi, Sg (x.1.au, msgOf (val o) P (b.m o P) lo hi) ∧ ∀ p ∈ Lg, p.2.tau = none → p.2.msg o P = msgOf (val o) P (b.m o P) lo hi →
    p.1 = x.1.au ∧ Agree o P b p.2 ∧ { x.2 with v } ∈ p.2.acts true
def leafs (ch : List (Blk W × List (Mt W))) : List W := (leavesM (ch.map (mb o))).flatten
def pairsOf (ch : List (Blk W × List (Mt W))) : List (W × W) := (bodies (ch.map (·.1))).flatMap (·.pairs)
/-- the pool's counter -/
def counter (ch : List (Blk W × List (Mt W))) : Int :=
  (((mints ch).map (·.2.2.toNat)).sum : Nat) - ((bodies (ch.map (·.1))).map fun b => toInt b.vbal + b.fee.toNat).sum
/-- None of the events. Hn: honest notes, Lg: device runs. -/
structure Words (Sg : W × W → Prop) (J : Nat) (ch : List (Blk W × List (Mt W))) (Hn : List (HN W)) (Lg : List (W × SReq W)) : Prop where
  short : ∀ l ⊆ Hn, (l.map (·.2)).Nodup → (∀ x ∈ l, x.2.cm o ∈ leafs o ch ∧ ∀ g ∈ pairsOf ch, x.hit o P Hs J g = false) →
    (((l.map (·.2.v.toNat)).sum : Nat) : Int) ≤ counter ch
  theft : ∀ x ∈ Hn, x.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.hit o P Hs J g = true →
    Signed o P Sg Lg x x.2.v b
  tile : ∀ b ∈ bodies (ch.map (·.1)), ∀ p ∈ Lg, p.2.hd.m o P = b.m o P → Agree o P b p.2 ∧
    ∀ p' ∈ Lg, p'.2.hd.m o P = b.m o P → ∀ k ∈ rng p.2, k ∈ rng p'.2 → rng p.2 = rng p'.2
  /-- runs on disjoint ranges count each output and input once -/
  joint : ∀ b ∈ bodies (ch.map (·.1)), ∀ l ⊆ Lg, (∀ p ∈ l, p.2.hd.m o P = b.m o P) → (l.flatMap (rng ·.2)).Nodup →
    (l.flatMap (·.2.acts false)).map (fun n => (n.cm o, n.psi)) <+~ b.pairs ∧ (l.flatMap (·.2.acts true)).Nodup
  /-- a listed input is a leaf, and is spent here -/
  listed : ∀ b ∈ bodies (ch.map (·.1)), ∀ p ∈ Lg, p.2.hd.m o P = b.m o P → ∀ n ∈ p.2.acts true, n.cm o ∈ leafs o ch ∧
    ∀ x ∈ Hn, x.2 = n → ∃ g ∈ b.pairs, x.hit o P Hs J g = true
  respend : ∀ x ∈ Hn, ((pairsOf ch).filter (x.hit o P Hs J)).length ≤ 1
  replay : ((bodies (ch.map (·.1))).map (·.m o P)).Nodup
  twin : ∀ x ∈ Hn, ∀ y ∈ Hn, x.2.cm o ∈ leafs o ch → y.2.cm o ∈ leafs o ch → x.2.psi = y.2.psi ∨ x.1.mkk o P x.2 = y.1.mkk o P y.2 → x.2 = y.2
  cmOnce : ∀ x ∈ Hn, (leafs o ch).count (x.2.cm o) ≤ 1

variable {o P Hs} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)} {z : WB W} {J : Nat} {x : HN W} {Lg : List (W × SReq W)}
  {ch : List (Blk W × List (Mt W))}
/-- one signer: approved or forged -/
theorem Signed.or {v b} (h : Signed o P Sg Lg x v b) : Okayed o P Lg x v b ∨ Forged o P Sg Lg x.1.au b :=
  let ⟨lo, hi, s, g⟩ := h
  (Classical.em (∃ p ∈ Lg, p.2.tau = none ∧ p.2.msg o P = msgOf (val o) P (b.m o P) lo hi)).imp
    (fun ⟨p, m, t, e⟩ => ⟨p, m, (g p m t e).1, t, (g p m t e).2⟩) fun u => ⟨lo, hi, s, fun p m t e => u ⟨p, m, t, e⟩⟩
theorem sumV_nat (l : List (Note W)) : sumV l = ((l.map (·.v.toNat)).sum : Nat) := by unfold sumV; induction l <;> simp_all
theorem sum_le_of {l m : List (W × Nat)} (h : l <+~ m) : (l.map (·.2)).sum ≤ (m.map (·.2)).sum := by
  obtain ⟨u, p, s⟩ := h
  rw [← (p.map _).sum_nat]; clear p
  induction s <;> simp only [map_cons, sum_cons, Nat.le_refl] <;> omega
theorem leafs_perm : leafs o ch ~ (bodies (ch.map (·.1))).flatMap (·.leaves) ++ (mints ch).map (mintCm o) := by
  induction ch with
  | nil => exact .refl _
  | cons l r ih =>
    simp only [leafs, leavesM, bodies, mints, map_cons, reverse_cons, map_append, flatten_append, flatMap_append, flatMap_singleton, map_nil,
      flatten_singleton, flatMap_map] at ih ⊢
    refine (ih.append_right _).trans ?_
    rw [append_assoc, append_assoc]; refine Perm.append_left _ ?_
    rw [← append_assoc, ← append_assoc]; exact Perm.append_right _ perm_append_comm
variable (c : Cx o P D)
include c
theorem Cx.ran {P' Hs' chk sd q out} {Au : Auth} {N : Slot o P' Hs'} (c' : Cx o P' D) (h : ChainCircuits.sign o P' Au chk sd q = some out)
    (k : devC N.sc (Au.au o sd) q ⊆ D) : Ran o P D (Au.au o sd, q) := by
  refine ⟨⟨_, c.dev c' (c'.sign (Dp := out.1) (ss := out.2) h k).2.2⟩, fun n m => ?_⟩
  simp only [devC, append_subset] at k
  rcases mem_append.1 m with m | m
  · obtain ⟨a, ma, rfl⟩ := mem_map.1 m
    obtain ⟨mb, s⟩ := mem_filter.1 ma
    obtain ⟨y, my, mc⟩ := mem_flatMap.1 mb
    obtain ⟨i, e⟩ := getElem?_of_mem mc
    refine fun _ t => k.1.2 (mem_flatMap.2 ⟨y, my, mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨(a, i), mem_zipIdx_iff_getElem?.2 e, ?_⟩))⟩)
    simp only [actC, Option.isNone_iff_eq_none.1 (Bool.and_eq_true_iff.1 s).1]; exact .tail _ t
  · obtain ⟨a, ma, rfl⟩ := mem_map.1 m
    exact fun _ t => k.2 (mem_flatMap.2 ⟨a, ma, .tail _ (.tail _ (mem_append_right _ t))⟩)
section
variable (h : F.B Sg D z)
include h
theorem Fam.shown {p} (r : Ran o P D p) (e : p.2.hd.m o P = z.b.m o P) : p.2.hd = z.b.toHd ∧ Shown o (F.at' z.t) z p.2 :=
  let ⟨_, v⟩ := r.1; let hd := c.hd v.hd.1 (mC_sub h.hd) v.hd.2 h.short e; ⟨hd, (cx c z.t).shown h ((cx c _).dev c v) hd⟩
theorem Fam.pairs_of {l : List (Note W)} (nc : ∀ n ∈ l, noteC o n ⊆ D) (s : l.map (svn o) <+~ (F.mv z).outs) :
    l.map (fun n => (n.cm o, n.psi)) <+~ z.b.pairs := by
  have c' := cx (F := F) c z.t
  refine subperm_of_subset (.of_map Prod.fst ?_) fun y m => ?_
  · obtain ⟨u, a, b⟩ := s
    have := (a.map Prod.fst).nodup_iff.1 (.sublist (b.map Prod.fst) (by
      simpa [WB.mv, Function.comp_def] using (nodup_append.1 ((h.words c').1 ▸ (h.loc c').1)).1))
    rw [map_map] at this ⊢; exact this
  · obtain ⟨n, mn, rfl⟩ := mem_map.1 m
    obtain ⟨a, ma, e⟩ := mem_map.1 (s.subset (mem_map_of_mem mn))
    obtain ⟨mb, t⟩ := mem_filter.1 ma
    obtain ⟨_, _, p⟩ := h.ap mb
    obtain ⟨e0, e1, _⟩ := p.out c' t
    have e : a.g.1 = n.cm o := congrArg Prod.fst e
    have : a.g = (n.cm o, n.psi) := Prod.ext e (e1.trans (c.cm (p.pos (.head _)) (nc n mn (.head _)) (e0.symm.trans e)).2.1)
    exact this ▸ h.aps_pairs c' ▸ mem_map_of_mem mb
theorem Fam.agree {p} (r : Ran o P D p) (e : p.2.hd.m o P = z.b.m o P) : Agree o P z.b p.2 := by
  obtain ⟨hd, s⟩ := Fam.shown c h r e
  refine ⟨hd, s.sub, Fam.pairs_of c h r.2 s.conds, fun n e => ?_, s.last, s.pay, s.win, ?_, fun t => ?_⟩
  · obtain ⟨a, b, d, _⟩ := s.chg n e
    exact ⟨congrArg Prod.fst (cons.inj d).1, a, b⟩
  · have n := s.rest; have a := s.inz.length_le; have b := s.conds.length_le
    simp only [length_map, length_append] at b; omega
  · obtain ⟨a, b, d⟩ := s.complete hd t
    obtain ⟨n, d⟩ := Option.isSome_iff_exists.1 d
    obtain ⟨_, f, g, _⟩ := s.chg n d
    have d : p.2.chg o P = some n := d
    have g := congrArg Prod.snd (cons.inj g).1
    have a := (a.map (·.v.toNat)).sum_nat; have b := (b.map (·.2)).sum_nat; have k := h.bal (cx c _)
    have := n.v.toNat_lt
    simp only [SReq.net, sumV_nat, d, WB.mv, map_map, Function.comp_def, svn, AP.note, atFee, map_append, sum_append, Option.toList, map_cons,
      map_nil, sum_cons, sum_nil, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at a b g f ⊢
    omega
theorem Fam.insN : (F.mv z).ins.Nodup := by
  have c' := cx (F := F) c z.t
  have n := ((nodup_cons.1 h.nodup).2.sublist (fst_sub _).1)
  rw [← h.aps_pairs c', map_map] at n
  refine pairwise_map.2 (((pairwise_map.1 n).filter _).imp_of_mem fun {a b} ma mb r e => r ?_)
  obtain ⟨m1, s⟩ := mem_filter.1 ma; obtain ⟨m2, s'⟩ := mem_filter.1 mb
  obtain ⟨_, _, p⟩ := h.ap m1; obtain ⟨_, _, p'⟩ := h.ap m2
  obtain ⟨f1, f2, f3, f4, _⟩ := c'.scm (r := a.rho) (r' := b.rho) p.pos p'.pos s s' ((note_cm s).symm.trans ((congrArg (Note.cm o) e).trans (note_cm s')))
  exact (p.shows c' s).1.trans (Eq.trans (by simp only [AP.mkk, Pos.mkk, f1, f2, f3, f4]) (p'.shows c' s').1.symm)
theorem Fam.joint {l : List (W × SReq W)} (r : ∀ p ∈ l, Ran o P D p) (e : ∀ p ∈ l, p.2.hd.m o P = z.b.m o P) (n : (l.flatMap (rng ·.2)).Nodup) :
    (l.flatMap (·.2.acts false)).map (fun n => (n.cm o, n.psi)) <+~ z.b.pairs ∧ (l.flatMap (·.2.acts true)).Nodup := by
  have s := fun p m => (Fam.shown c h (r p m) (e p m)).2
  have u := subperm_flatMap (z.ks o (F.at' z.t)) (subperm_of_subset n fun j m => let ⟨p, a, b⟩ := mem_flatMap.1 m; mem_range.2 ((s p a).sub j b))
  rw [flatMap_assoc] at u
  refine ⟨Fam.pairs_of c h (fun x m => let ⟨p, a, b⟩ := mem_flatMap.1 m; (r p a).2 x (mem_append_left _ b)) ?_, ?_⟩
  · rw [(cx c _).mv_outs h, map_flatMap, flatMap_congr fun p m => (s p m).outs]
    exact filterMap_flatMap ▸ subperm_fm _ u
  · have : l.flatMap (·.2.acts true) <+~ (F.mv z).ins := by
      rw [mv_ins, flatMap_congr fun p m => (s p m).ins]; exact filterMap_flatMap ▸ subperm_fm _ u
    obtain ⟨_, a, b⟩ := this; exact a.nodup_iff.1 ((Fam.insN c h).sublist b)
variable (pk : x.2.pk = x.1.pk o P) (k : x.calls (F.N 0).sc J ⊆ D)
include pk k
/-- an action that shows a nullifier of x spends x's note, at some value -/
theorem Fam.hit {a} (m : a ∈ F.aps z) (e : x.hit o P Hs J a.g = true) :
    a ∈ F.sps z ∧ a.mkk o P = x.1.mkk o P x.2 ∧ a.note o P = { x.2 with v := a.p.v } := by
  simp only [HN.hit, any_eq_true, Bool.or_eq_true, beq_iff_eq] at e
  simp only [HN.calls, append_subset] at k
  obtain ⟨j, mj, e⟩ := e
  have q : (F.N 0).nfC (x.1.mkk o P x.2) (.ofNat j) ⊆ D := fun _ t => k.2 (mem_flatMap.2 ⟨j, mj, t⟩)
  have km : x.1.mkk o P x.2 = o.H DomainTagNumber.mk [x.1.nk, x.1.hd o, x.2.rcm, x.2.psi] := by simp [PK.mkk, mkOf, u_on c.ok.on]
  rcases h.word (cx c _) m (e.imp Eq.symm Eq.symm) with ⟨s, _, j', q', e'⟩ | ⟨_, ⟨_, t⟩ | ⟨_, t⟩⟩ | ⟨_, w⟩
  · have sp := (mem_filter.1 s).2
    obtain ⟨_, _, p⟩ := h.ap m
    have mk := nf_eq c q q' e'
    have := (c.nc.args (k.1.1 (by simp [openC])) (p.pos (by simp [posC, sp])) (km.symm.trans (mk.trans (sp_eq c.ok.on sp a.rho).2.2.2))).2
    simp only [cons.injEq, and_true] at this
    obtain ⟨e1, e2, e3, e4⟩ := this
    refine ⟨s, mk.symm, ?_⟩
    simp only [PK.pk] at pk
    simp [AP.note, Pos.y, sp, pk, e1, e2, e3, e4]
  · exact absurd (nf_t c q rfl t) (by decide)
  · exact absurd (nf_t c q rfl t) (by decide)
  · exact (nf_v c ⟨_, k.1.1 (by simp [openC]), km⟩ q rfl w).elim
theorem Fam.theft (lg : ∀ p ∈ Lg, Ran o P D p) {a} (m : a ∈ F.aps z) (e : x.hit o P Hs J a.g = true) :
    Signed o P Sg Lg x a.p.v z.b := by
  obtain ⟨s, _, n⟩ := Fam.hit c h pk k m e
  obtain ⟨_, _, lo, hi, _, sg, g⟩ := Fam.authority (K := x.1) c h s (fun _ t => k (mem_append_left _ (mem_append_right _ t))) (n ▸ pk)
  refine ⟨lo, hi, sg, fun p mp t e => ?_⟩
  obtain ⟨ks, v⟩ := (lg p mp).1
  obtain ⟨e1, e2, e3, _⟩ := g _ _ _ v t e
  exact ⟨by simpa [t] using e1, Fam.agree c h (lg p mp) (by rw [e2]), n ▸ e3⟩
end
omit c
/-- the whole chain. J: above the last index. -/
theorem WitS.words {Hn : List (HN W)} (w : WitS F Sg D ch) (hn : ∀ x ∈ Hn, x.2.pk = x.1.pk o P ∧ x.calls (F.N 0).sc J ⊆ D)
    (lg : ∀ p ∈ Lg, Ran o P D p) (hJ : P.x ch.length < J) : Words o P Hs Sg J ch Hn Lg := by
  obtain ⟨c, Z, eb, H, L⟩ := w
  have oc : ∀ x ∈ Hn, openC o x.1 x.2 ⊆ D := fun x m _ t => (hn x m).2 (mem_append_left _ (mem_append_left _ t))
  have nc : ∀ x ∈ Hn, noteC o x.2 ⊆ D := fun x m _ t => oc x m (by simp only [noteC, openC, mem_cons, not_mem_nil, or_false] at t ⊢; exact t.imp_right .inl)
  have md := fun x (m : x ∈ Hn) (l : x.2.cm o ∈ leafs o ch) => let ⟨_, a, b⟩ := mem_flatten.1 l; H.leaf_made c (oc x m) a b
  have ep : pairsOf ch = (Z.flatMap F.aps).map (·.g) := by
    rw [pairsOf, ← eb, flatMap_map, map_flatMap]; exact flatMap_congr fun z m => ((H.body z m).1.aps_pairs (cx c _)).symm
  have em := (mkM_eq (o := o) (P := P) (ch := ch)).1
  refine ⟨fun l s n g => ?_, fun x m l b mb g mg e => ?_, fun b mb p mp e => ?_, fun b mb l s e n => ?_, fun b mb p mp e n m => ?_, fun x m => ?_, by rw [← eb, map_map]; exact L.oneTx,
    fun x m y m' l l' e => ?_, fun x m => ?_⟩
  · have := sum_le_of (subperm_of_subset (l₁ := l.map fun x => (x.2.cm o, x.2.v.toNat)) (l₂ := ((Z.flatMap F.mks ++ (mkM o P ch).map (·.2)).filter
        fun n => n.cm o ∉ (Z.flatMap F.sps).map (·.cm o P)).map fun n => (n.cm o, n.v.toNat))
      (pairwise_map.2 ((pairwise_map.1 n).imp_of_mem fun a b r e => r (c.note (nc _ (s a)) (nc _ (s b)) (congrArg Prod.fst e)))) fun y my => by
        obtain ⟨x, mx, rfl⟩ := mem_map.1 my
        obtain ⟨t, u, mu, e1, _, e2, _⟩ := md x (s mx) (g x mx).1
        refine mem_map.2 ⟨u, mem_filter.2 ⟨mem_append.2 (mu.imp (fun ⟨z, a, _, b⟩ => mem_flatMap.2 ⟨z, a, b⟩) mem_map_of_mem), decide_eq_true fun q => ?_⟩, by rw [e1, e2]⟩
        obtain ⟨a, ma, e⟩ := mem_map.1 q
        obtain ⟨z, mz, ma⟩ := mem_flatMap.1 ma
        obtain ⟨d, md, le, e⟩ := H.spent_shows c (oc x (s mx)) (hn x (s mx)).1 mz ma (e.trans e1)
        rw [H.acts] at md
        obtain ⟨y, my, md⟩ := mem_flatMap.1 md; obtain ⟨i, mi, rfl⟩ := mem_map.1 md
        have := any_eq_false.1 ((g x mx).2 i (mem_flatMap.2 ⟨_, eb ▸ mem_map_of_mem my, mi⟩)) y.b.x.toNat (mem_range.2 (by simp [viewsM] at le; omega))
        exact this (Bool.or_eq_true_iff.2 (.inl (beq_iff_eq.2 e))))
    have u := L.supply
    have v := congrArg (fun l => (l.map (·.2.2.toNat)).sum) em
    simp only [map_map, Function.comp_def, counter, ← eb] at this u v ⊢; omega
  · obtain ⟨z, mz, rfl⟩ := mem_map.1 (eb ▸ mb)
    obtain ⟨h, an⟩ := H.body z mz
    obtain ⟨a, ma, rfl⟩ := h.pair (cx c _) mg
    obtain ⟨s, _, n⟩ := Fam.hit c h (hn x m).1 (hn x m).2 ma e
    obtain ⟨_, _, u, mu, _, _, v, f, _⟩ := H.birth c h an s
    obtain ⟨_, u', mu', _, f', v', _⟩ := md x m l
    cases H.psi c mu mu' (f.trans ((congrArg Note.psi n :).trans f'.symm))
    exact v' ▸ v ▸ Fam.theft c h (hn x m).1 (hn x m).2 lg ma e
  · obtain ⟨z, mz, rfl⟩ := mem_map.1 (eb ▸ mb)
    have h := (H.body z mz).1
    refine ⟨Fam.agree c h (lg p mp) e, fun p' mp' e' k a b => ?_⟩
    obtain ⟨_, v⟩ := (lg p mp).1; obtain ⟨_, v'⟩ := (lg p' mp').1
    exact (cx c z.t).ranges h ((cx c _).dev c v) ((cx c _).dev c v') (Fam.agree c h (lg p mp) e).hd (Fam.agree c h (lg p' mp') e').hd a b
  · obtain ⟨z, mz, rfl⟩ := mem_map.1 (eb ▸ mb)
    exact Fam.joint c (H.body z mz).1 (fun p m => lg p (s m)) e n
  · obtain ⟨z, mz, rfl⟩ := mem_map.1 (eb ▸ mb)
    obtain ⟨h, an⟩ := H.body z mz
    obtain ⟨a, ma, rfl⟩ := mem_map.1 ((Fam.shown c h (lg p mp) e).2.inz.subset m)
    obtain ⟨m1, s⟩ := mem_filter.1 ma
    obtain ⟨_, _, q⟩ := h.ap m1
    obtain ⟨_, l, el, u, _⟩ := H.under c an q.lt (q.path (cx c _) s).1 q.len (q.path (cx c _) s).2 (c.nz q.cmT)
    obtain ⟨i, _, li, ex, _⟩ := an _ q.lt
    refine ⟨note_cm s ▸ mem_flatten.2 ⟨l, mem_of_getElem? el, u⟩, fun x mx e => ⟨_, h.aps_pairs (cx c _) ▸ mem_map_of_mem m1,
      any_eq_true.2 ⟨z.b.x.toNat, mem_range.2 ?_, Bool.or_eq_true_iff.2 (.inl (beq_iff_eq.2 ((q.shows (cx c _) s).1.trans
        (congrArg (Hs.Nf (val o) · _) (mk_of c (oc x mx) (hn x mx).1 s q.pos (e ▸ (note_cm s).symm))))))⟩⟩⟩
    have := P.x_mono li; simp [viewsM] at this; omega
  · rw [ep, filter_map, length_map]
    have g : ∀ a ∈ (Z.flatMap F.aps).filter (x.hit o P Hs J ∘ (·.g)), a.p.sp = true ∧ a.mkk o P = x.1.mkk o P x.2 := fun a t =>
      let ⟨t, e⟩ := mem_filter.1 t; let ⟨z, mz, t⟩ := mem_flatMap.1 t
      let ⟨s, q, _⟩ := Fam.hit c (H.body z mz).1 (hn x m).1 (hn x m).2 t e; ⟨(mem_filter.1 s).2, q⟩
    have u := (filter_sublist (p := x.hit o P Hs J ∘ (·.g)) (l := Z.flatMap F.aps)).filter fun a : AP W => a.p.sp
    rw [filter_eq_self.2 fun a t => (g a t).1, filter_flatMap (f := fun a : AP W => a.p.sp)] at u
    have n := L.oneKey.sublist (u.map _)
    rwa [map_congr_left fun a t => (g a t).2, map_const', nodup_replicate] at n
  · obtain ⟨_, u, mu, e1, f, _⟩ := md x m l; obtain ⟨_, u', mu', e1', f', _⟩ := md y m' l'
    have e : x.2.psi = y.2.psi := e.elim id fun e => by
      simp only [PK.mkk, mkOf, u_on c.ok.on] at e
      have := (c.nc.args (oc x m (by simp [openC])) (oc y m' (by simp [openC])) e).2
      simp only [cons.injEq] at this; exact this.2.2.2.1
    cases H.psi c mu mu' (f.trans (e.trans f'.symm))
    exact c.note (nc x m) (nc y m') (e1.symm.trans e1')
  · have u := nodup_iff_count_le_one.1 L.oneBirth (x.2.cm o)
    have v : (mints ch).map (mintCm o) = ((mkM o P ch).map (·.2)).map (·.cm o) := by
      have := congrArg (map fun y => cmOf (val o) y.2.1 y.1 y.2.2) em
      simp only [map_map] at this ⊢; exact this.symm
    rw [leafs_perm.count_eq, v, ← eb, flatMap_map, count_append]; rw [map_append, count_append] at u
    refine Nat.le_trans (Nat.add_le_add_right ?_ _) u
    have b := fun z m => (H.body z m).1
    clear u L H ep md eb
    induction Z with
    | nil => exact Nat.le_refl _
    | cons z Z ih =>
      simp only [flatMap_cons, map_append, count_append]
      refine Nat.add_le_add ?_ (ih fun y m => b y (.tail _ m))
      by_cases q : x.2.cm o ∈ z.b.leaves
      · have n : z.b.leaves.Nodup := (perm_append_singleton ..).nodup_iff.2 ((b z (.head _)).nodup.sublist ((fst_sub _).1.cons_cons _))
        exact Nat.le_trans (nodup_iff_count_le_one.1 n _) (count_pos_iff.2 (mem_map.2 ((b z (.head _)).leaf (cx c _) q ⟨_, oc x m (.head _), rfl⟩)))
      · rw [count_eq_zero.2 q]; exact Nat.zero_le _
theorem WitClean.words {D2} {Hn : List (HN W)} (w : WitClean F Sg ch D D2) (hn : ∀ x ∈ Hn, x.2.pk = x.1.pk o P ∧ x.calls (F.N 0).sc J ⊆ D)
    (lg : ∀ p ∈ Lg, Ran o P D p) (hJ : P.x ch.length < J) : Words o P Hs Sg J ch Hn Lg := w.elim fun _ w => w.words hn lg hJ
/-- No roadblock. z is a version that an honest party holds with its witnesses. If one of its real words is on chain, a nullifier of
    one of its inputs is shown (so theft applies), or its coin is used. -/
theorem WitS.road (w : WitS F Sg D ch) (h : F.B Sg D z) (an : Anch o P Hs (leavesM (ch.map (mb o))) (viewsM o P (ch.map (mb o))) z)
    {g g' y} (mg : g ∈ z.b.pairs) (mg' : g' ∈ pairsOf ch) (e : y = g.1 ∨ y = g.2) (e' : y = g'.1 ∨ y = g'.2) (nv : ¬ F.virt z y) :
    ∃ b ∈ bodies (ch.map (·.1)), (∃ a ∈ F.sps z, ∃ u ∈ b.pairs, u.1 = Hs.Nf (val o) (a.mkk o P) (.ofNat b.x.toNat)) ∨
      z.b.coin ≠ 0 ∧ b.coin = z.b.coin := by
  obtain ⟨c, Z, eb, H, _⟩ := w
  obtain ⟨b, mb, mg'⟩ := mem_flatMap.1 mg'
  refine ⟨b, mb, ?_⟩
  obtain ⟨v, mv, rfl⟩ := mem_map.1 (eb ▸ mb)
  obtain ⟨h', an'⟩ := H.body v mv
  obtain ⟨r, q, q'⟩ := (H.word_share c h an h' an' mg mg' e e').resolve_right fun x => nv x.1
  refine (H.root_cases c h an h' an' q q').imp_left fun ⟨n, a, b⟩ => ?_
  obtain ⟨a, ma, e1⟩ := mem_map.1 a; obtain ⟨a', ma', e2⟩ := mem_map.1 b
  obtain ⟨m1, s⟩ := mem_filter.1 ma; obtain ⟨m2, s'⟩ := mem_filter.1 ma'
  obtain ⟨_, _, p⟩ := h.ap m1; obtain ⟨_, _, p'⟩ := h'.ap m2
  obtain ⟨f1, f2, f3, f4, _⟩ := c.scm (r := a.rho) (r' := a'.rho) p.pos p'.pos s s'
    ((note_cm s).symm.trans ((congrArg (Note.cm o) (e1.trans e2.symm)).trans (note_cm s')))
  exact ⟨a, ma, _, h'.aps_pairs (cx c _) ▸ mem_map_of_mem m2, (p'.shows (cx c _) s').1.trans
    (congrArg (Hs.Nf (val o) · _) (show a'.mkk o P = a.mkk o P by simp only [AP.mkk, Pos.mkk, f1, f2, f3, f4]))⟩

/-- the history with no chain behind it, and its slot: only Nf and the virtual words are left -/
def dead (Hs : Hist) : Hist := { Hs with step := fun _ _ _ _ => .error .room }
def Slot.dead (N : Slot o P Hs) : Slot o P (dead Hs) :=
  ⟨⟨N.cut, N.nfC, fun _ _ _ _ => [], fun _ => [], N.exp, N.nf_tag, N.nf_inj, fun r _ _ _ => by
    cases r with
    | nil => exact .nil
    | snoc _ _ e => cases e⟩, N.aC, N.gC, N.va, N.vg⟩
/-- One bundle. y passes the native checks, X witnesses its facts; no other bundle, no anchor, no history call is read. -/
theorem theft_one {Au} {N : Slot o P Hs} (hP : P.Ok) (num : NumInj o) {as t y} (b : BodyOk o P Hs as t y) {X : List (Fact W × Wit W)}
    {B} (pk : x.2.pk = x.1.pk o P) {g} (mg : g ∈ y.1.pairs) (e : x.hit o P Hs J g = true) :
    let C := hdC o y.1.toHd ++ x.calls N.sc J ++ B; let D := C ++ X.flatMap (witC N.sc.core)
    (NC o.H (zero o) D → (∀ p ∈ Lg, Ran o P D p) ∧ ∀ f ∈ y.1.facts o P y.2.2, ∃ w, (f, w) ∈ X ∧ True1 o P Hs Au Sg (f, w)) →
    OrBad o.H (zero o) C X (witC N.sc.core) (∃ v, Signed o P Sg Lg x v y.1) := by
  classical
  intro C D k
  refine orBad fun nc => ?_
  have c : Cx o P D := ⟨nc, num, hP⟩
  have h : BOk Au N.dead Sg D (wbOf o P (fun f => if h : ∃ w, (f, w) ∈ X ∧ True1 o P Hs Au Sg (f, w) then some h.choose else none) y.1 y.2.2 0 0) :=
    wb_body hP b.count b.nodup b.vbal b.short (fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q))) fun f mf => by
      have g := (k nc).2 f mf
      refine ⟨_, dite_eq_left g, g.choose_spec.2.1, fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, g.choose_spec.1, ?_⟩), g.choose_spec.2.2⟩
      generalize g.choose = w at q; cases f <;> cases w <;> exact q
  obtain ⟨a, ma, rfl⟩ := h.pair c mg
  exact ⟨_, Fam.theft (F := .const Au N.dead hP) (J := J) c h pk (fun _ q => mem_append_left _ (mem_append_left _ (mem_append_right _ q)))
    (k nc).1 ma e⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.theft_one
#print axioms LedgerRules.Safe.WitS.road
#print axioms LedgerRules.Safe.WitS.words
