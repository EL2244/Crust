import LedgerRules.QuorumAccountExample
import LedgerRules.QuadScheduledFormats
/-! The 2-of-3 account of QuorumAccountExample at the standard dials (Par.stdFour, trees of keys of depth 4, 16 signature rows), inside the first epoch,
    for any hash and family: decidable premises give the premises and results of node_end_two_lists, Hon.words, Hon.safe, theft_one, road, account and endQuad.
    The witnesses are built with no history rows and padded with idle rows (padIdle). -/
namespace LedgerRules.Safe.Demo.Standard
open LedgerRules.ChainCircuits List Fam
set_option linter.unusedSectionVars false
abbrev Pst := Par.stdFour
variable (o : Ops W4) {Hs : Hist} (F : Fam o Pst Hs)
def RQ : Roster W4 := let R : Roster W4 := ⟨o.num 5, zero o, 2, (sds o).map (myLeaf o (KL o) · (o.num 5)), []⟩
  { R with cs := (sds o).map (myShare o · R) }
def kq (j : Nat) : PK W4 := pakV o (((RQ o).quo o).au o 4) ((RQ o).vr o) j
abbrev LbQ := lane1 o Pst (readsGap o) (fun _ _ => true) valQ issQ (laneW o)
def chkPayee (_ _ : W4) (q : SReq W4) : Option (List (ChainCircuits.Shown W4)) := some ((q.paid o Pst).map fun y => ⟨y.pk, zero o, false, false⟩)
abbrev prN (x : Pr W4) := pressN o (F.at' x.t) 4 x.sd (readsGap o) (chkPayee o) x.c x.en none x.q (some (xo o))
/-- After a first block with no bundle, deposit 60 and 30 to the account and mint 40 to it; four blocks on, members 0 and 2 press a payment from the 60; it is lifted.
    From the lane: input id, the two section digests, the mint, the lane bytes of the chain. -/
def accG (coin : Nat) (d0 d1 : W4) (ms : List (Mt W4)) (lb : List (Blk W4 × List (Mt W4)) → List Bytes) : Option Acc := do
  let hot (j : Nat) := pak o (F.Au 1) (o.num 1) j; let pk (j : Nat) := (kq o j).pk o Pst
  let ar (ch : List (Blk W4 × List (Mt W4))) := archS o Pst Hs F.sch (ch.map (mb o))
  let own (t : Nat) (l : List (Stp W4)) := l.filterMap fun | .own f w => some (t, f, w) | _ => none
  let d ← draft o (F.at' 1) (fun _ => true) (hot ·.2) 0 (pay kit4 [] [(pk 1, 60), (pk 2, 30)] (-100) 10 ((hot 0).pk o Pst) coin) (o.num 77) [] none d0
  let p ← d.close o (F.at' 1) (F.Au 1) low [0, 1]
  let r0 ← ChainCircuits.prove o (F.at' 1) (upH Hs (F.h 1)) (ar [([], [])]) (hot · |>.nk) p ((F.Au 1).sign o p.tmp p.tmp) 3 1
  let m : Note W4 := ⟨pk 3, mintPsi o (← ms.head?).1, o.num 6, 40⟩; let n ← d.outs[0]?
  let ch := replicate 3 ([], []) ++ [([r0.1], ms), ([], [])]
  let e ← draft o (F.at' 6) (fun _ => true) (kq o ·.2) 0 (pay kit4 [(1, n)] [((hot 1).pk o Pst, 41), (pk 0, 10)] 4 5 (pk 0) 0) (o.num 78) [] none d1
  let q ← e.close o (F.at' 6) (F.Au 6) low (range e.acts.length)
  let Lg ← [0, 2].mapM fun i => do
    let sd ← (sds o)[i]?; let c ← enrol o Pst (KL o) 16 4 sd (RQ o)
    pure (⟨6, sd, c.1, c.2, q.q⟩, (← press o (F.at' 6) 4 sd (chkPayee o) c.1 c.2 none q.q).2.2)
  let pr (fee : Nat) := ChainCircuits.prove o (F.at' 6) (upH Hs (F.h 6)) (ar ch) (kq o · |>.nk) q (((RQ o).quo o).rows o 16 4 [0, 2]) fee 5
  let r1 ← pr 2; let r2 ← pr 1
  let u ← agg o (F.at' 6) (ar (([], []) :: ch)) (.lift 0) [r1.1]
  let ops := (u.2.take 1).filterMap fun | .via op _ => some op | _ => none
  let up := ops.flatMap fun op => (own 6 r1.2).filterMap fun x => (post o (F.at' 6) op [x.2]).map (6, ·)
  let ch := ([u.1], []) :: ([], []) :: ch
  pure ⟨(lb ch).zip ch, own 1 r0.2 ++ own 6 (r1.2 ++ r2.2) ++ up, Lg, o.H DomainTagNumber.key [p.tmp], ← u.1.head?, ← r2.1.head?, n,
    [(2, ← d.outs[1]?), (3, m)], ops.map (·.2)⟩
def kM : W4 := kOf (val o) (o.num 6) ((kq o 3).pk o Pst)
def accQ : Option Acc := let x := (40, [3], [], [(kM o, 40)]); let d := (readsGap o).dig
  accG o F 2 (d (100, [2], [], [])) (d (xo o)) ((readsGap o).mints (d x) 0 x) fun _ =>
    (([some (xo o)], []) :: replicate 4 ([], []) ++ [([some (100, [2], [], [])], [x]), ([], [(140, [], [(o.num 86, 100), (o.num 87, 40)], [])])]).map lbC.enc
variable (s : Acc) (Lb : LaneB W4)
def built : List (Blk W4 × List (Mt W4)) → Bool
  | [] => true
  | l :: r => built r && l.1.flatten.all fun y => (y.1.facts o (F.at' r.length) y.2.2).all fun f => (X0 s).any fun x => x.1 == r.length &&
    (x.2.1 == f || match f, x.2.1 with | .v a, .v b => b == { a with anc := b.anc } && unlift o Pst a.anc s.ls == some b.anc | _, _ => false)
def xq : HN W4 := (kq o 1, s.n)
def left : List (HN W4) := s.hn.map fun x => (kq o x.1, x.2)
def hon : Hon W4 := ⟨(xq o s :: left o s).map (·, (RQ o).quo o), s.Lg.map fun x => ((6, x.1.c.key), (kq o 0).au, x.1.q)⟩
abbrev runs := (hon o s).runs.map (·.2)
abbrev lvQ := lblks o Pst (s.cl.map (·.1)) s.ch
def secs := (lvQ o s).flatMap fun y => ((readsGap o).secs y).map (·.1)
/-- lane outputs are stored under txid + place, those of the coinbase under 2 + place -/
def made (x : (readsGap o).Sec × W4 × Int) : List (Nat × Nat) := x.1.2.2.1.zipIdx.map fun y => ((if x.1.2.1.isEmpty && x.2.2 == 0 then 2 else x.2.1.toNat) + y.2, y.1.2.toNat)
def allQ (l : List (LBlk W4)) := l.flatMap (fun y => ((readsGap o).secs y).flatMap (made o))
def BQ : List (Call W4) := (secs o s).map (fun a => (DomainTagNumber.ln, .z :: toWords (secC.enc a))) ++ rosterC o 4 (RQ o) ++ hdC o s.y.1.toHd ++ hdC o s.v.1.toHd ++
  s.Lg.flatMap fun x => devC (F.N x.1.t).sc (x.1.c.avk o 4 x.1.sd) x.1.q ++ cardC o 4 x.1.sd x.1.c
abbrev JQ := Pst.x s.ch.length + 2
abbrev LQ (_ : Nat) : Lim := {}
abbrev DQ := clear1 F s.ch ++ (stmtC (o := o) F.at' LQ s.ch ++ BQ o F s ++ (hon o s).calls 4 F (JQ s)) ++ (UQ s).flatMap (cl1 4 F)
abbrev EQ := clear2 F s.ch ++ (UQ s).flatMap (cl2 F)
abbrev B1 := (runs o s).flatMap fun r => devC (F.N 6).sc r.1 r.2
abbrev D1Q := hdC o s.y.1.toHd ++ (xq o s).calls (F.N 6).sc (JQ s) ++ B1 o F s ++ (X6 s).flatMap (witC (F.N 6).sc.core)
abbrev D0 := clear1 F s.ch ++ (BQ o F s ++ (hon o s).calls 4 F (JQ s)) ++ (U0 s).flatMap (cl1 4 F)
abbrev E0 := clear2 F s.ch ++ (U0 s).flatMap (cl2 F)
abbrev SQ := SgQ o 4 1 (Ver s) (DQ o F s)
def chkQ (t : Nat) (its : List W4) (_ : Bytes) : Bool := its.all fun y => s.X.any fun x => x.1 == t && x.2.1.item o == y
/-- header, lane bytes, pool bytes -/
def blkQ (b : Bytes × Blk W4 × List (Mt W4)) (r : List (Bytes × Blk W4 × List (Mt W4))) : ((W4 × W4) × W4) × Bytes × Bytes :=
  ((header (F.at' r.length) o (archS o Pst Hs F.sch ((b :: r).map (mb o ·.2))).st (b.2.1.map (·, [7])) b.2.2, Lb.word b.1), b.1,
    printBlk (F.at' r.length) (b.2.1.map (·, [7])) b.2.2)
def xsQ : List (Bytes × Blk W4 × List (Mt W4)) → List (((W4 × W4) × W4) × Bytes × Bytes)
  | [] => [] | b :: r => blkQ o F Lb b r :: xsQ r
def runQ : List (Bytes × Blk W4 × List (Mt W4)) → Option (St W4 (Hs.S W4) × Lb.S)
  | [] => some (genesis o Pst Hs, Lb.init)
  | b :: r => (runQ r).bind fun st => match checkNode (Pst.re (F.sch st.1.n).1) o (Hs.re (F.sch st.1.n).2) {} Lb
      (chkQ o s st.1.n) st (blkQ o F Lb b r).1 b.1 (blkQ o F Lb b r).2.2 with
    | .ok y => if y.2 = b.2 then some y.1 else none | .error _ => none
abbrev prtQ := (xsQ o F (LbQ o) s.cl).map (·.2.2)
abbrev asQ := (archS o Pst Hs F.sch (s.ch.map (mb o))).ancs
abbrev zQ (y : Body W4 × Nat × W4) := wbOf o (F.at' 6) (lk (X6 s)) y.1 y.2.2 6 0
/-- native checks at height 6, and a witness for each fact -/
def Fit (y : Body W4 × Nat × W4) : Prop := let P := F.at' 6; let n := y.1.n.toNat
  ((0 < n ∧ n ≤ P.maxN ∧ y.1.pairs.length = n ∧ y.1.As.length = P.cells n) ∧ (y.1.cmF :: y.1.pairs.flatMap fun g => [g.1, g.2]).Nodup ∧
  (y.1.vbal ≤ P.MAX ∨ 0 - y.1.vbal ≤ P.MAX) ∧ y.1.branch = P.branch ∧ y.1.till = 0 ∧ y.1.x.toNat ≤ P.x y.2.1 ∧
  ((asQ o F s)[y.2.1]?.any (·.word o P == y.2.2)) = true ∧ 6 ≤ Hs.exp y.1.x.toNat ∧ y.1.short = true) ∧ y.2.1 ≤ 6 ∧
  ∀ f ∈ y.1.facts o P y.2.2, f ∈ (X6 s).map (·.1)
def PreQ : Prop := ((runQ o F s (LbQ o) s.cl).isSome = true ∧ Tg (BQ o F s) ∧ Fit o F s s.y ∧ Fit o F s s.v ∧ (s.ch.length = 7 ∧ (mints s.ch).length = 1 ∧ s.y.1.fee ≠ s.v.1.fee ∧ (0, (xq o s).nf o Pst Hs 0) ∈ ChainCircuits.shown (ChainCircuits.acts (viewsM o Pst (s.ch.map (mb o))))) ∧
    (built o F s s.ch = true ∧ ∃ f ∈ s.y.1.facts o (F.at' 6) s.y.2.2, f ∉ (X0 s).map (·.2.1))) ∧
  ((∀ x ∈ xq o s :: left o s, x.2.pk = x.1.pk o Pst ∧ x.2.cm o ∈ leafs o s.ch) ∧ ((left o s).map (·.2)).Nodup ∧
    ((left o s).map (·.2.v.toNat)).sum = 70 ∧ (∀ x ∈ left o s, ∀ g ∈ pairsOf s.ch, x.hit o Pst Hs (JQ s) g = false) ∧
    s.y.1 ∈ bodies (s.ch.map (·.1)) ∧ (∃ g ∈ s.y.1.pairs, (xq o s).hit o Pst Hs (JQ s) g = true) ∧ (∃ g ∈ s.v.1.pairs, g ∈ pairsOf s.ch ∧
      ∀ a ∈ F.aps (zQ o F s s.v), a.isV o (F.at' 6) = true → ¬ (g.1 = a.g.1 ∨ g.1 = a.g.2)) ∧
    ∃ a ∈ F.sps (zQ o F s s.y), a.note o Pst = s.n) ∧
  ((((allQ o (lvQ o s)).map (·.1)).Nodup ∧ (allQ o (lvQ o s)).length = 3 ∧ sufAll (fun y r => (∀ i ∈ (readsGap o).ins y, (i, valQ i) ∈ allQ o (y :: r)) ∧
      ∀ x ∈ (readsGap o).secs y, ((made o x).map (·.2)).sum = (readsGap o).out x.1) (lvQ o s) = true) ∧ (secs o s).length = 4 ∧
    ((secs o s).all fun a => secC.parse (secC.enc a) == some a && (secC.enc a).length < 2 ^ 256) = true ∧
    (s.X.any fun | (6, .v a, .v (_ :: _) _) => a.anc == s.y.2.2 | _ => false) = true ∧ ∀ x ∈ s.Lg, (prN o F x.1).isSome = true ∧ x.1.q.fee.isSome = true ∧ x.1.q.hd = s.y.1.toHd) ∧ s.tk ∉ (RQ o).ks.map (·.1) ∧ (s.Lg.map (·.1.sd)).Nodup ∧ s.Lg.length = 2 ∧ ∀ x ∈ s.Lg, enrol o Pst (KL o) 16 4 x.1.sd (RQ o) = some (x.1.c, x.1.en) ∧
    (press o (F.at' x.1.t) 4 x.1.sd (chkPayee o) x.1.c x.1.en none x.1.q).any (·.2.2 == x.2) = true ∧ (x.1.c.n < 2 ^ 256 ∧ x.1.c.place < 2 ^ 256) ∧
    (sign o (F.at' 6) byWord (fun _ _ => true) (kq o 0).au x.1.q).isSome = true
/-- every witness is true, and the signatures that it reports were given -/
def TrQ : Prop := ∀ x ∈ s.X, (R o (F.at' x.1) (upH Hs (F.h x.1)) (F.Au x.1) x.2.1 x.2.2).any (·.all (Ver s ·)) = true ∧
  (match x.2.1 with | .d .. => false | _ => true) = true
instance : Decidable (TrQ o F s) := by unfold TrQ; infer_instance
instance (y) : Decidable (Fit o F s y) := by unfold Fit; infer_instance
set_option synthInstance.maxSize 1000 in
instance : Decidable (PreQ o F s) := by unfold PreQ Tg; infer_instance

structure ResQ : Prop where
  acc : ∃ st, AcceptedN o Pst Hs F.sch LQ (LbQ o) (chkQ o s) (xsQ o F (LbQ o) s.cl) s.ch st
  pre : AllTrue F (Ver s) (UQ s) ∧ Tg (BQ o F s) ∧ (hon o s).Ok 4 F ∧ Fresh s.ch ∧ Knows o F.at' LQ (chkQ o s) (prtQ o F s) s.ch (Ans o (UQ s) LQ) ∧
    Knows o F.at' LQ (chkQ o s) (prtQ o F s) s.ch (Has F (SQ o F s) LQ (DQ o F s) (EQ o F s))
  nc : NC o.H (zero o) (DQ o F s) ∧ NC o.H (zero o) (EQ o F s)
  node : AllTrue F (Ver s) (U0 s) ∧ (NC o.H (zero o) (D0 o F s) ∧ NC o.H (zero o) (E0 o F s)) ∧ (∃ f ∈ s.y.1.facts o (F.at' 6) s.y.2.2, f ∉ (X0 s).map (·.2.1)) ∧
    ∀ l r, l :: r <:+ s.ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2, Backed F (U0 s) r.length f
  lift : ∃ x l ls w, (6, .v x, .v (l :: ls) w) ∈ s.X ∧ ∃ m ≤ s.y.2.1, ∃ am : Anc W4, (asQ o F s)[m]? = some am ∧
    (R o (F.at' 6) (upH Hs (F.h 6)) (F.Au 6) (.v { x with anc := am.word o (F.at' 6) }) (.v [] w)).isSome = true
  dig : ∀ a ∈ secs o s, ∀ b ∈ secs o s, (readsGap o).dig a ≠ zero o ∧ ((readsGap o).dig a = (readsGap o).dig b → a = b)
  wit : WitClean F (SQ o F s) s.ch (DQ o F s) (EQ o F s)
  safe : (hon o s).Safe o Pst Hs 4 (Ver s) (JQ s) s.ch
  theft : Met ((RQ o).quo o) fun k => ∃ r ∈ (hon o s).runs, r.1.2 = k ∧ r.2.1 = (kq o 1).au ∧ Agree o Pst s.y.1 r.2.2 ∧ s.n ∈ r.2.2.acts true
  short : 70 ≤ counter s.ch
  one : ∃ v, Signed o (F.at' 6) (SQ o F s) (runs o s) (xq o s) v s.y.1
  road : s.y.1.fee ≠ s.v.1.fee ∧ ∃ b ∈ bodies (s.ch.map (·.1)), (∃ a ∈ F.sps (zQ o F s s.v), ∃ u ∈ b.pairs,
    u.1 = Hs.Nf (val o) (a.mkk o Pst) (.ofNat b.x.toNat)) ∨ s.v.1.coin ≠ 0 ∧ b.coin = s.v.1.coin
  acct : Met ((RQ o).quo o) fun k => ∃ x ∈ s.Lg, x.1.c.key = k ∧ x.1.q.hd = s.y.1.toHd ∧ s.n ∈ x.1.q.acts true ∧ Shown o (F.at' 6) (zQ o F s s.y) x.1.q
  roster : (s.Lg.map (·.1.sd)).Nodup ∧ s.Lg.length = 2 ∧ ∀ x ∈ s.Lg, enrol o Pst (KL o) 16 4 x.1.sd (RQ o) = some (x.1.c, x.1.en) ∧
    x.1.c.avk o 4 x.1.sd = ((RQ o).quo o).au o 4 ∧ ∀ K sd R c en, enrol o Pst K 16 4 sd R = some (c, en) → rosterC o 4 R ⊆ DQ o F s →
      x.1.c.avk o 4 x.1.sd = c.avk o 4 sd → RQ o = R
variable {o F s Lb}
theorem runQ_ok {ch st} (h : runQ o F s Lb ch = some st) : AcceptedN o Pst Hs F.sch LQ Lb (chkQ o s) (xsQ o F Lb ch) (ch.map (·.2)) st := by
  induction ch generalizing st with
  | nil => cases h; exact .nil
  | cons b ch ih =>
    obtain ⟨s0, a, e⟩ := Option.bind_eq_some_iff.1 h
    split at e
    · next r q => obtain ⟨p, g⟩ := Option.ite_none_right_eq_some.1 e; cases g; exact .cons (ih a) (q.trans (congrArg (Except.ok <| Prod.mk r.1 ·) p))
    · cases e
theorem Fit.body {y} (h : Fit o F s y) : BodyOk o (F.at' 6) (upH Hs (F.h 6)) (asQ o F s) 6 y :=
  let ⟨⟨a, b, c, d, e, f, g, i, j⟩, _⟩ := h; let ⟨an, p, q⟩ := (Option.any_eq_true ..).1 g
  ⟨a, b, c, d, .inl e, f, ⟨an, p, beq_iff_eq.1 q⟩, i, j⟩
theorem built_ok {ch} (h : built o F s ch = true) : ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2,
    Backed F (U0 s) r.length f := fun l r e y my f mf => by
  induction ch with
  | nil => cases eq_nil_of_suffix_nil e
  | cons b ch ih =>
    simp only [built, Bool.and_eq_true, all_eq_true, any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    refine (suffix_cons_iff.1 e).elim (fun e => ?_) (ih h.1)
    cases e; obtain ⟨x, mx, q, g⟩ := h.2 y my f mf
    refine ⟨.inr x.2, x.2, mem_append_left _ (mem_map.2 ⟨x, mx, by rw [q]⟩), .head _, g.imp_right fun g => ?_⟩
    split at g; swap; cases g
    next a b e _ => simp only [Bool.and_eq_true, beq_iff_eq] at g; exact ⟨a, _, _, rfl, e.trans (congrArg _ g.1), g.2, fun _ m => mem_append_right _ (mem_map_of_mem m)⟩
theorem resQ (num : NumInj o) (ord : Gap.Ord o.lt) (hA : ∀ t, F.Au t = quorum 16 4) (h : PreQ o F s) (tr : TrQ o F s)
    (ncs : ∀ D ∈ [DQ o F s, EQ o F s, D1Q o F s, D0 o F s, E0 o F s], NC o.H (zero o) D) : ResQ o F s := by
  obtain ⟨⟨r, hB, fy, fv, ⟨_, _, fee, _⟩, bt, nb⟩, ⟨pk, nd, sm, nh, my, ⟨g, mg, hg⟩, ⟨u, mu, mu', nv⟩, a, ma, ea⟩, ⟨_, _, so, lf, _⟩, tk, sn, l2, lg⟩ := h
  have nc := ncs _ (.head _); have nc2 := ncs _ (.tail _ (.head _)); have c : Cx o Pst (DQ o F s) := ⟨nc, num, stdFour_ok⟩
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.1 r; have an : AcceptedN _ _ _ _ _ _ _ _ s.ch _ := runQ_ok r; have ac := an.split.1
  have u1 : ∀ x ∈ s.X, laneC (F.N x.1).sc.core x.2 ⊆ DQ o F s ∧ authC 4 o x.2 ⊆ DQ o F s ∧ slotC (F.N x.1).sc x.2 ⊆ EQ o F s := fun x m =>
    have : cl1 4 F (.inl (x.1, .inr x.2)) ⊆ DQ o F s := fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem m, q⟩)
    ⟨(append_subset.1 this).1, fun _ q => (append_subset.1 this).2 (mem_flatMap.2 ⟨_, .head _, q⟩),
      fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem m, q⟩)⟩
  have rr := fun x m => (Option.any_eq_true ..).1 (tr x m).1
  have t1 : ∀ x ∈ s.X, True1 o (F.at' x.1) (upH Hs (F.h x.1)) (F.Au x.1) (SQ o F s) x.2 := fun ⟨i, f, w⟩ m => by
    obtain ⟨l, e, v⟩ := rr _ m
    refine ⟨Option.isSome_of_eq_some e, fun x y p q => ?_⟩
    cases p; cases q; rw [hA] at e
    exact (true_quorum (cx c i) (by decide) e (fun y m => of_decide_eq_true (all_eq_true.1 v y m)) (u1 _ m).2.1).2 _ _ rfl rfl
  have k0 : Knows o F.at' LQ (chkQ o s) (prtQ o F s) s.ch fun t y => Ans o (UQ s) LQ t y ∧ Has F (SQ o F s) LQ (DQ o F s) (EQ o F s) t y := fun ⟨i, _, _⟩ _ k y m => by
    obtain ⟨x, mx, q⟩ := any_eq_true.1 (all_eq_true.1 k y m)
    simp only [Bool.and_eq_true, beq_iff_eq] at q; obtain ⟨rfl, q⟩ := q
    have d : ∀ i l, x.2.1 ≠ .d i l := fun _ _ e => by simpa [e] using (tr x mx).2
    exact ⟨⟨.inr x.2, mem_map_of_mem mx, rfl, q, d⟩, .inr x.2, ⟨rfl, q, t1 x mx, d⟩, (u1 x mx).1, (u1 x mx).2.2⟩
  have kn := k0.imp fun _ _ => And.right
  have sub : stmtC (o := o) F.at' LQ s.ch ++ BQ o F s ++ (hon o s).calls 4 F (JQ s) ⊆ DQ o F s := fun _ q => mem_append_left _ (mem_append_right _ q)
  simp only [BQ, append_subset] at sub
  obtain ⟨⟨s1, ⟨⟨⟨s0, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := sub
  have ho : (hon o s).Ok 4 F := ⟨forall_mem_map.2 fun x m => ⟨(pk x m).1, by
      rcases mem_cons.1 m with rfl | m; rfl; obtain ⟨_, _, rfl⟩ := mem_map.1 m; rfl⟩,
    forall_mem_map.2 fun x m => let ⟨_, e⟩ := Option.isSome_iff_exists.1 (lg x m).2.2.2; ⟨byWord, _, _, _, e, rfl⟩⟩
  have fr : Fresh s.ch := (lane1_fresh stdFour_ok.on an.split.2).2.1
  have w := ((node_end_two_lists (Sg := SQ o F s) stdFour_ok num _ (cl1 4 F) (cl2 F) ac.toNode fun _ => ⟨fr, ac.cover c s1 kn⟩).of_nc nc2).of_nc nc
  have wd := Hon.words ho s6 (Nat.lt_add_of_pos_right (by decide)) w
  have e0 : (hon o s).notes.map (·.1) = xq o s :: left o s := by simp [hon, Function.comp_def]
  have po : ∀ x ∈ s.Lg, x.1.Ok F (DQ o F s) 4 x.2 := fun x m =>
    let ⟨y, p, q⟩ := (Option.any_eq_true ..).1 (lg x m).2.1
    have := append_subset.1 fun _ q => s5 (mem_flatMap.2 ⟨x, m, q⟩)
    ⟨⟨_, _, y.1, y.2.1, p.trans (by rw [← beq_iff_eq.1 q])⟩, this.1, this.2, (lg x m).2.2.1⟩
  have m6 : ∀ {y}, y ∈ X6 s → (6, y) ∈ s.X := fun m => by
    obtain ⟨⟨_, _⟩, p, rfl⟩ := mem_map.1 m; obtain ⟨q, e⟩ := mem_filter.1 p; cases beq_iff_eq.1 e; exact q
  have sp := ac.toNode.split.1.spec F.sch_ok (F.at' 6) (upH Hs (F.h 6))
  have aD : ancsC o (F.at' 6) (asQ o F s) ⊆ DQ o F s := fun _ q =>
    mem_append_left _ (mem_append_left _ (by simp only [clear1, clear, mem_append]; exact .inl (.inl (.inl (.inl q)))))
  have sk : ∀ a ∈ secs o s, secC.ok a ∧ (secC.enc a).length < 2 ^ 256 := fun a m =>
    (Bool.and_eq_true_iff.1 (all_eq_true.1 so a m)).imp (fun e => (Codec.enc_parse _ (beq_iff_eq.1 e)).1) of_decide_eq_true
  have zb : ∀ y, Fit o F s y → hdC o y.1.toHd ⊆ DQ o F s → (F.split _ nc2).B (SQ o F s) (DQ o F s) (zQ o F s y) ∧
      Anch o Pst Hs (leavesM (s.ch.map (mb o))) (viewsM o Pst (s.ch.map (mb o))) (zQ o F s y) := fun y f hd => by
    obtain ⟨g1, g2⟩ := wb_ok (Au := F.Au 6) (N := (F.N 6).split _ nc2) (Sg := SQ o F s) (look := lk (X6 s)) (lv := leavesM (s.ch.map (mb o))) (id := 0)
      (cx c 6) sp.anc (sp.n ▸ sp.room) aD (by simp only [viewsM, leavesM, map_map]; rfl) f.body f.2.1 hd fun x m => by
        obtain ⟨z, mz, ez⟩ := mem_map.1 (f.2.2 x m)
        cases q : (X6 s).find? (·.1 == x) with
        | none => simpa [ez] using find?_eq_none.1 q z mz
        | some v =>
          have e : v.1 = x := by simpa using find?_some q
          have mv := m6 (mem_of_find?_eq_some q)
          exact ⟨v.2, by simp only [lk, q]; rfl, e ▸ (t1 _ mv).1, e ▸ witC_split (nc2 := nc2) (u1 _ mv).2.2 ▸ (append_subset.1 (u1 _ mv).1).2, e ▸ (t1 _ mv).2⟩
    exact ⟨g1, fun k lt => let ⟨n, a, b, d, e, sn, r, q⟩ := g2 k lt; ⟨n, a, b, d, e, sn, Run.down (Q := F.at' 6) (G := upH Hs (F.h 6)) r, q⟩⟩
  have xc := append_subset.1 fun _ q => s6 (mem_append_left _ (mem_flatMap.2 ⟨_, .head _, q⟩))
  have al : AllTrue F (Ver s) (UQ s) := fun i e m y q => by
    obtain ⟨x, mx, ⟨⟩⟩ := mem_map.1 m; cases mem_singleton.1 q
    exact (rr x mx).imp fun _ v => ⟨v.1, fun y m => of_decide_eq_true (all_eq_true.1 v.2 y m)⟩
  refine ⟨⟨_, an⟩, ⟨al, hB, ho, fr, k0.imp fun _ _ => And.left, kn⟩, ⟨nc, nc2⟩, ⟨fun i e m => al i e ((mem_append.1 m).elim
    (map_subset _ filter_sublist.subset ·) (by simp)), ⟨ncs _ (by simp), ncs _ (by simp)⟩, nb, built_ok bt⟩, ?_,
    fun a m b m' => digToy nc (s0 (mem_map_of_mem m)) (s0 (mem_map_of_mem m')) (sk a m) (sk b m'), w, Hon.safe ho wd, ?_,
    ?_, (theft_one (Au := F.Au 6) (N := F.N 6) (B := B1 o F s) (X := X6 s) (F.ok 6) num fy.body (pk _ (.head _)).1 mg hg fun k => ⟨forall_mem_map.2 (forall_mem_map.2 fun x m => ?_),
      fun f m => ?_⟩).of_nc (ncs _ (by simp)), ⟨fee, w.elim fun _ w => w.road (zb _ fv s4).1 (zb _ fv s4).2 mu mu' (.inl rfl) (.inl rfl)
      fun ⟨a, m, v, e⟩ => nv a m v e⟩, ?_, sn, l2, fun x m => ⟨(lg x m).1, (enrol_ok stdFour_ok ord (lg x m).1).2.1,
      fun _ _ _ _ _ e k => c.roster (lg x m).1 e s2 k⟩⟩
  · obtain ⟨x, mx, e⟩ := any_eq_true.1 lf
    split at e; swap; cases e
    obtain ⟨an, k1, k2⟩ := fy.body.known; obtain ⟨_, q, _⟩ := rr _ mx
    have d := append_subset.1 (append_subset.1 (u1 _ mx).1).2
    exact ⟨_, _, _, _, mx, (lift_sound (cx c 6) sp.anc aD k1 ((beq_iff_eq.1 e).trans k2.symm) d.1 (d.2 (.head _)) q).imp fun _ =>
      And.imp_right fun ⟨am, a, b⟩ => ⟨am, a, Option.isSome_of_eq_some b⟩⟩
  · obtain ⟨_, l, a1, a2, a3, k⟩ := (Hon.safe ho wd).2 _ (.head _) (pk _ (.head _)).2 _ my g mg hg
    refine ⟨l, a1, a2, a3, fun i m => (k i m).imp fun y ⟨p, v, q⟩ => ⟨p, q.resolve_right fun no => v.elim
      (fun q => tk (mem_map.2 ⟨y, mem_of_getElem? p, q⟩)) fun ⟨x, m, q⟩ => ?_⟩⟩
    have := (po x m).dev c q
    exact no _ (mem_map_of_mem m) (congrArg Prod.fst this.2.2.1).symm this.2.1 (congrArg Prod.snd this.2.2.1).symm
  · have := wd.short (left o s) (e0 ▸ subset_cons_self ..) nd fun x m => ⟨(pk x (.tail _ m)).2, nh x m⟩
    rwa [sm] at this
  · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (lg x m).2.2.2
    exact Cx.ran (N := F.N 6) ⟨k, num, F.ok 6⟩ ⟨k, num, F.ok 6⟩ e fun _ q => mem_append_left _ (mem_append_right _
      (mem_flatMap.2 ⟨_, mem_map_of_mem (mem_map_of_mem m), q⟩))
  · obtain ⟨z, mz, rfl⟩ := mem_map.1 (fy.2.2 f m); exact ⟨z.2, mz, t1 _ (m6 mz)⟩
  · obtain ⟨l, a1, a2, a3, k⟩ := account (F := F.split _ nc2) (K := kq o 1) (iss := fun sd => (s.Lg.filter (·.1.sd == sd)).map (·.1.c))
      (bad := (· = s.tk)) c po (fun _ => forall_mem_map.2 fun x m => let ⟨m, e⟩ := mem_filter.1 m; beq_iff_eq.1 e ▸ (po x m).2.2) (zb _ fy s3).1 ma
      (append_subset.1 (append_subset.1 xc.1).1).2 (ea ▸ (pk _ (.head _)).1) xc.2 rfl
    refine ⟨l, a1, a2, a3, fun i m => (k i m).imp fun y ⟨p, q⟩ => ⟨p, q.elim (fun q => (tk (mem_map.2 ⟨y, mem_of_getElem? p, q⟩)).elim) ?_⟩⟩
    exact fun ⟨x, m, b1, _, b2, b3, b4, _⟩ => ⟨x, m, b1, b2, ea ▸ b3, b4⟩
/-! The closed instance with K history rows. -/
def dialS (K _ : Nat) : Dial := { p := Pst, d := 13, m := 8, R := K, r := 16 }
theorem okS (K) : DialOk Pst (dialS K) := ⟨⟨stdFour_ok, by decide⟩, fun _ => ⟨{ stdFour_ok with }, by show 16 < _; decide⟩⟩
abbrev FS (K : Nat) := famQ 1 .z .z QuadByteHash.p12 4 (okS K)
/-- FS, written for any function equal to the hash -/
def FH (K H) (e : H = oQ.H) : Fam (oH H) Pst ((dialS K 0).h Pst) where
  p := (FS K).p
  h := (FS K).h
  Au := (FS K).Au
  N t :=
    let N := hQuad_sound (two := false) (oH H) ((okS K).each t).1 nofun 13 8 K (opsQuad_ord 1 .z .z QuadByteHash.p12) (opsQuad_num 1 .z .z QuadByteHash.p12)
      (by subst e; exact opsQuad_split _ _ _ _ ((okS K).each t).1)
    (dialS K t).slot ⟨N.cut, N.nfC, N.chkC, N.fileC, N.exp, N.nf_tag, N.nf_inj, by subst e; exact ((FS K).N t).once⟩
  nf _ := rfl
  ok := (FS K).ok
def padW (o : Ops W4) (j : Nat) : Wit W4 → Wit W4
  | .v ls w => .v ls { w with hist := w.hist ++ .replicate j (idleQuad o 13 8) }
  | w => w
/-- j idle rows under every witness of V -/
def pad (o : Ops W4) (j : Nat) (s : Acc) : Acc := { s with X := s.X.map fun x => (x.1, x.2.1, padW o j x.2.2) }
theorem R_pad {j t f w l} (h : R oQ ((FS 0).at' t) (upH ((dialS 0 0).h Pst) ((FS 0).h t)) ((FS 0).Au t) f w = some l) :
    R oQ ((FS j).at' t) (upH ((dialS j 0).h Pst) ((FS j).h t)) ((FS j).Au t) f (padW oQ j w) = some l ∧
    slotC ((FS j).N t).sc (f, padW oQ j w) ⊆ slotC ((FS 0).N t).sc (f, w) ++ rowCQuad oQ 13 (idleQuad oQ 13 8) := by
  cases f <;> cases w <;> try exact ⟨h, nil_subset _⟩
  next x ls w =>
    simp only [R, padW, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true, V, ok_appQ, VWit.shape, beq_iff_eq] at h ⊢
    obtain ⟨a, u, ⟨⟨g, ⟨p, q⟩, sh⟩, ⟨v1, v2⟩, v3⟩, e⟩ := h
    have k := padIdle (two := false) (cv := true) (d := 13) (m := 8) (K := 0) oQ ((FS 0).ok t) (s := (⟨[], [], [], [], []⟩, ⟨none, none, some w.hr⟩)) (x := w.e.toNat)
      (ps := hin oQ ((FS 0).at' t) x w) (rows := w.hist) j (by simp [hin, VPub.on, g, p]) ⟨sh, by rw [UInt64.ofNat_toNat]; exact v3⟩
    rw [Nat.zero_add] at k
    obtain ⟨⟨k1, k2⟩, k3⟩ := k
    rw [UInt64.ofNat_toNat] at k2
    exact ⟨⟨a, u, ⟨⟨g, ⟨p, q⟩, k1⟩, ⟨v1, v2⟩, k2⟩, e⟩, k3⟩
theorem tr_pad {j s} (h : TrQ oQ (FS 0) s) : TrQ oQ (FS j) (pad oQ j s) := forall_mem_map.2 fun x m =>
  let ⟨_, e, v⟩ := (Option.any_eq_true ..).1 (h x m).1
  ⟨(Option.any_eq_true ..).2 ⟨_, (R_pad e).1, v⟩, (h x m).2⟩
theorem slot_pad {j s} (h : TrQ oQ (FS 0) s) : (UQ (pad oQ j s)).flatMap (cl2 (FS j)) ⊆ (UQ s).flatMap (cl2 (FS 0)) ++ rowCQuad oQ 13 (idleQuad oQ 13 8) := fun c m => by
  obtain ⟨_, u1, m⟩ := mem_flatMap.1 m; obtain ⟨_, u2, rfl⟩ := mem_map.1 u1; obtain ⟨x, u, rfl⟩ := mem_map.1 u2
  obtain ⟨_, e, _⟩ := (Option.any_eq_true ..).1 (h x u).1
  exact (mem_append.1 ((R_pad e).2 m)).elim (fun q => mem_append_left _ (mem_flatMap.2 ⟨_, mem_map_of_mem u, q⟩)) (mem_append_right _)
variable (o) {Hs0 : Hist} (F0 : Fam o Pst Hs0) (F) (j : Nat)
/-- the history calls before padding, and those of one idle row -/
abbrev EP := clear2 F (pad o j s).ch ++ ((UQ s).flatMap (cl2 F0) ++ rowCQuad o 13 (idleQuad o 13 8))
def lists : List (List (Call W4)) := [DQ o F (pad o j s), EP o F F0 j (s := s), D1Q o F (pad o j s), D0 o F (pad o j s)]
def okP (t : BT W4) : Bool := (accQ o F0).any fun s => PreQ o F (pad o j s) && TrQ o F0 s && (lists o F F0 j (s := s)).all (clean o o.H t)
def tabP : BT W4 := ((accQ o F0).map fun s => tabOf o.H (lists o F F0 j (s := s)).flatten).getD .nil
theorem resP {j t} (h : okP oQ (FS j) (FS 0) j t = true) : ∃ s, accQ oQ (FS 0) = some s ∧ PreQ oQ (FS j) (pad oQ j s) ∧ ResQ oQ (FS j) (pad oQ j s) := by
  obtain ⟨s, e, h⟩ := (Option.any_eq_true ..).1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq, lists, all_cons, all_nil, and_true] at h
  obtain ⟨⟨p, q⟩, n1, n2, n3, n4⟩ := h
  have sub : ∀ {D D'}, NC oQ.H (zero oQ) D' → D ⊆ D' → NC oQ.H (zero oQ) D := fun n u => ⟨fun a x b y => n.inj a (u x) b (u y), fun a x => n.nz a (u x)⟩
  have e2 : NC oQ.H (zero oQ) (EQ oQ (FS j) (pad oQ j s)) := sub (clean_nc n2) (append_subset.2 ⟨subset_append_left .., (slot_pad q).trans (subset_append_right ..)⟩)
  refine ⟨s, e, p, resQ (opsQuad_num _ _ _ _) (opsQuad_ord _ _ _ _) (fun _ => rfl) p (tr_pad q) ?_⟩
  simp only [forall_mem_cons]
  refine ⟨clean_nc n1, e2, clean_nc n3, clean_nc n4, sub e2 (append_subset.2 ⟨subset_append_left .., fun c m => mem_append_right _ ?_⟩), nofun⟩
  obtain ⟨x, u, m⟩ := mem_flatMap.1 m
  refine (mem_append.1 u).elim (fun u => mem_flatMap.2 ⟨x, map_subset _ filter_sublist.subset u, m⟩) fun u => ?_
  obtain ⟨_, _, rfl⟩ := mem_map.1 u; cases m
end LedgerRules.Safe.Demo.Standard
