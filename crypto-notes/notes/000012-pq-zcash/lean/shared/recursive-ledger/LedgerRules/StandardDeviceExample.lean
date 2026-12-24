import LedgerRules.StandardAccountExample
import LedgerRules.JoinedLiveness
/-! The premises of dev_words at the standard dials, for any hash and family: two enrolments, a deposit, and a payment in the default memo format that the device
    releases on the user's test and that is mined. The KEM is a stand-in with the lengths of ML-KEM-1024 (correct, not secret). -/
namespace LedgerRules.Safe.Demo.Standard
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.DevicePress List Fam
set_option linter.unusedSectionVars false
def mx (t : Nat) (xs : List W4) : W4 := .ofNat (fp t xs)
def ekT (s : W4) : List W4 := (range 49).map fun i => mx 300 [s, .ofNat i]
def kemT : PS W4 := ⟨0, 0, 0, 0, fun s => ekT s.1, (·.length == 49), fun ek m => (m.xr (mx 301 ek) :: .replicate 48 .z, mx 302 (m :: ek)),
  fun s c => mx 302 ((c.headD .z).xr (mx 301 (ekT s.1)) :: ekT s.1), W4.xr, W4.toNat, fun _ c => c.length == 49⟩
abbrev Y := vsDf kemT
def tabS : Table W4 := ⟨[{ par := Pst, au := .sc, r := 16, tmax := 16, cc := false, shares := false, memo := [(Y, true)], pin := .z }], ps1 kemT, 8⟩
def RS : ChainCircuits.Reads W4 := ⟨Unit, fun _ => .ofNat 1, fun _ => [], fun _ => 0, fun _ => 0, fun _ _ _ => [], fun _ => ([], [])⟩
variable (o : Ops W4) {Hs Hs0 : Hist} (F : Fam o Pst Hs) (F0 : Fam o Pst Hs0) (j : Nat)
def card (sd : Nat) : Option (Card W4 × W4) := tabS.enrol o (fun _ => KL o) (o.num sd) 1 (fun _ => .z) (fun _ _ => true) (.inl 0)
def enr (sd : Nat) (c : Card W4 × W4) : Enr W4 := ⟨tabS, o.num sd, c.2, 1, fun _ => .z, fun _ _ => true, .inl 0, c.1⟩
structure Tale where
  s : Acc
  I : List (Enr W4)
  ρ : Rel RS
  N : List (HN W4 × Quo W4)
/-- Account 1 deposits 100 at fee 3, finds its two notes by a scan, and pays 30 to an address of account 2 at fee 2. -/
def tale : Option Tale := (card o 1).bind fun a => (card o 2).bind fun b =>
  let sd := o.num (1 : Nat); let au := a.1.avk o 4 sd; let vr := a.1.view o sd; let nk (i : Nat) := (pakV o au vr i).nk
  let ar (ch : List (Blk W4)) := archS o Pst Hs F.sch (ch.map (·, []))
  let own (t : Nat) (l : List (Stp W4)) := l.filterMap fun | .own f w => some (t, f, w) | _ => none
  (Vs.build o Pst (F.Au 0) Y low (fun _ => true) au vr 0 ⟨[], [], -100, 10, 90, { coin := 2 }, .z, o.num 77⟩).bind fun p =>
  (ChainCircuits.prove o (F.at' 0) (upH Hs (F.h 0)) (ar []) nk p.1 ((F.Au 0).sign o p.1.tmp p.1.tmp) 3 0).bind fun r0 =>
  let ins := DefaultFormat.found o Pst tabS.tab [[r0.1]] [] au vr; let vb := b.1.view o (o.num (2 : Nat))
  let m : DefaultFormat.Mean W4 := ⟨Y, b.1.avk o 4 (o.num (2 : Nat)), vb, Y.s.issue o (Y.s.key o vb 0 0) (o.num 5), 30⟩; let tx := [o.num 7, o.num 8]
  (DefaultFormat.build o Pst (F.Au 2) Y low (fun _ => true) au vr 0
    ⟨ins.map fun g => ((0, g.j), g.nt), [(Y.adr o Pst m.au m.vr m.j, 30, tx)], 0, 5, 42, { till := 64 }, .z, o.num 78⟩ [20]).bind fun q =>
  (tabS.press o sd RS (fun _ _ _ => true) (fun _ => true) (fun _ => true) q.2 [] a.1 a.2 none false ⟨q.1.q, [], none, false⟩ none).bind fun r =>
  let Q := (enr o 1 a).quo o (fun _ => KL o) 1
  (ChainCircuits.prove o (F.at' 2) (upH Hs (F.h 2)) (ar [[], [r0.1]]) nk q.1 (Q.rows o 16 4 [0]) 2 2).bind fun r1 =>
  r1.1.head?.bind fun y => ins.head?.map fun n =>
  ⟨⟨[([], [r1.1], []), ([], [], []), ([], [r0.1], [])], own 0 r0.2 ++ own 2 r1.2, [(⟨2, sd, a.1, a.2, q.1.q⟩, r.1.2.1)], o.H DomainTagNumber.key [p.1.tmp], y, y, n.nt, [], []⟩,
    [enr o 1 a, enr o 2 b], ⟨2, tabS, sd, a.2, a.1, fun _ _ _ => true, fun _ => true, fun _ => true, q.2, [], none, false, ⟨q.1.q, [], none, false⟩, none, r,
      { src := au, cells := 2, pay := [((m.pg o Pst).1, 30, tx)], cap := 5, out := 0, tip := 0, till := 64, last := -1, lane := .z }, [m], Y, []⟩,
    ins.map fun g => ((pakV o au vr g.j, g.nt), Q)⟩
variable (x : Tale)
def runL : List (Blk W4 × List (Mt W4)) → Option (St W4 (Hs.S W4) × (lane0 Pst : Lane W4).S)
  | [] => some (genesis o Pst Hs, (lane0 Pst : Lane W4).init)
  | b :: r => (runL r).bind fun s => (applyL o (Pst.re (F.sch s.1.n).1) (Hs.re (F.sch s.1.n).2) (lane0 Pst) s b.1 b.2).toOption
abbrev BD := finC o 4 x.I [x.ρ] ++ relC F 4 (Safe.bodies (x.s.ch.map (·.1))) (JQ x.s) x.N [x.ρ]
abbrev DD := clear1 F x.s.ch ++ BD o F x ++ (UQ x.s).flatMap (cl1 4 F)
/-- accepted, every fact has a witness, the user's test passes, the payment is mined and spends the two named notes -/
def PreD : Prop := (runL o F x.s.ch).isSome = true ∧ (OneUse (x.s.ch.map (·.1)) ∧ ((mints x.s.ch).map (·.1)).Nodup) ∧
  sufAll (fun l r => l.1.flatten.all fun y => (y.1.facts o (F.at' r.length) y.2.2).all fun f => x.s.X.any fun u => u.1 == r.length && u.2.1 == f) x.s.ch = true ∧
  consents x.ρ.M x.ρ.r.2 = true ∧ x.ρ.F.q.hd.branch = 1 ∧ x.ρ.F.q.hd.memo.head? = some (Y.s.par o) ∧ (∀ m ∈ x.ρ.who, Y.s.has m.j = true) ∧
  (∀ e ∈ x.I, e.c.n < 2 ^ 256 ∧ e.c.place < 2 ^ 256) ∧ (x.ρ.c.n < 2 ^ 256 ∧ x.ρ.c.place < 2 ^ 256) ∧
  (∀ n ∈ x.N, n.1.2.pk = n.1.1.pk o Pst ∧ n.2.au o 4 = n.1.1.au ∧ n.1.2.cm o ∈ leafs o x.s.ch ∧ n.1.2 ∈ x.ρ.F.q.acts true) ∧ x.N.length = 2 ∧ x.ρ.M.pay.length = 1 ∧ x.ρ.who.length = 1 ∧
  x.s.y.1 ∈ Safe.bodies (x.s.ch.map (·.1)) ∧ x.ρ.F.q.hd.m o Pst = x.s.y.1.m o Pst
set_option synthInstance.maxSize 1000 in
instance : Decidable (PreD o F x) := by unfold PreD OneUse; infer_instance
def Tale.pad (x : Tale) : Tale := { x with s := Standard.pad o j x.s }
def listsD : List (List (Call W4)) := [DD o F (x.pad o j), EP o F F0 j (s := x.s)]
def okD (t : BT W4) : Bool := (tale o F0).any fun x => PreD o F (x.pad o j) && TrQ o F0 x.s && (listsD o F F0 j x).all (clean o o.H t)
def tabD : BT W4 := ((tale o F0).map fun x => tabOf o.H (listsD o F F0 j x).flatten).getD .nil
variable {o F x}
theorem runL_ok {ch s} (h : runL o F ch = some s) : NodeO o Pst Hs F.sch (lane0 Pst) ch s.1 := by
  induction ch generalizing s with
  | nil => cases h; exact .nil
  | cons b ch ih =>
    obtain ⟨s0, a, e⟩ := Option.bind_eq_some_iff.1 h
    refine .cons (l := s0.2) (ih a) ?_
    cases q : applyL o (Pst.re (F.sch s0.1.n).1) (Hs.re (F.sch s0.1.n).2) (lane0 Pst) s0 b.1 b.2 <;> rw [q] at e <;> cases e; first | exact q | rfl
theorem lawS (h : ∀ n : Nat, n < 2 ^ 256 → (o.num n).toNat = n) : Lawful o tabS :=
  have a : ∀ V ∈ DefaultFormat.all tabS.tab, V = Y := fun _ m => mem_singleton.1 m
  ⟨by decide +kernel, fun V m => by rw [a V m]; exact ⟨fun a k => by simp [Vs.s, vsDf, psB, W4.xr, UInt64.xor_assoc], h⟩, fun V m Z n _ => (a V m).trans (a Z n).symm⟩
theorem tale_ok (h : tale o F = some x) : (∀ e ∈ x.I, e.T = tabS ∧ e.T.enrol o (fun _ => KL o) e.sd e.br e.LZ e.lz e.a = some (e.c, e.en)) ∧ x.ρ.T = tabS ∧ x.ρ.t = 2 ∧ x.ρ.Y = Y ∧
    (∀ m ∈ x.ρ.who, m.Z = Y) ∧ x.ρ.T.press o x.ρ.sd RS x.ρ.occ x.ρ.one x.ρ.sole x.ρ.ys x.ρ.gs x.ρ.c x.ρ.en x.ρ.ln x.ρ.own x.ρ.F x.ρ.x = some x.ρ.r := by
  simp only [tale, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, _, _, _, _, _, _, r, hr, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨forall_mem_cons.2 ⟨⟨rfl, ha⟩, forall_mem_cons.2 ⟨⟨rfl, hb⟩, nofun⟩⟩, rfl, rfl, rfl, forall_mem_singleton.2 rfl, hr⟩
theorem tale_named (h : tale o F = some x) : ∀ y ∈ x.ρ.M.pay, ∀ u ∈ x.ρ.who, (u.pg o Pst).1 = y.1 := by
  simp only [tale, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact forall_mem_singleton.2 (forall_mem_singleton.2 rfl)
theorem kemT_ok (ik j k f c p h) : ¬ Y.Bad o ik j k f c p h := fun b => b (by simp [psB, kemT, W4.xr, UInt64.xor_assoc])
variable (o x) in
/-- the named payee has the fingerprint meant and finds the payment, and it is a row of the payer's Sent on the mined body -/
def PaidD : Prop := ∀ y ∈ x.ρ.M.pay, ∀ u ∈ x.ρ.who, (u.pg o Pst).1 = y.1 ∧ ∃ g ∈ DefaultFormat.found o Pst tabS.tab (x.s.ch.map (·.1)) [] u.au u.vr,
  hx o (g.fp, g.nt.v, g.text) = hx o y ∧ g ∈ x.ρ.Y.s.sent o Pst (x.ρ.c.view o x.ρ.sd) x.s.y.1
variable (o F x) in
/-- the premises of dev_words, its result, and what it gives for the mined payment -/
def ResD : Prop := ∃ st D2 la ti ok io nt k hJ cs fr w, type_of% (dev_words (o := o) (F := F) (A := tabS) (d := 4) (KL := fun _ => KL o) (al := 1) (Ver := Ver x.s) (D := DD o F x) (D2 := D2)
    (J := JQ x.s) (ch := x.s.ch) (N := x.N) (s := st) (ms := []) (I := x.I) (L := [x.ρ]) la ti ok io nt k hJ cs fr w) ∧
  x.s.y.1 ∈ Safe.bodies (x.s.ch.map (·.1)) ∧ x.ρ.Did o Pst 4 (Kept F tabS (JQ x.s) x.s.ch []) x.s.y.1
theorem resD {j t} (h : okD oQ (FS j) (FS 0) j t = true) : ∃ x, PreD oQ (FS j) x ∧ ResD oQ (FS j) x ∧ PaidD oQ x := by
  obtain ⟨x0, e, h⟩ := (Option.any_eq_true ..).1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq, listsD, all_cons, all_nil, and_true] at h
  obtain ⟨⟨p, q⟩, n1, n2⟩ := h
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ : type_of% (tale_ok (x := x0) e) := tale_ok e
  have tr := tr_pad (j := j) q
  have e2 : NC oQ.H (zero oQ) (EQ oQ (FS j) (pad oQ j x0.s)) := have n := clean_nc n2
    have u := append_subset.2 ⟨subset_append_left .., (slot_pad (j := j) q).trans (subset_append_right (clear2 (FS j) (pad oQ j x0.s).ch) _)⟩
    ⟨fun a x b y => n.inj a (u x) b (u y), fun a x => n.nz a (u x)⟩
  refine ⟨x0.pad oQ j, p, ?_⟩
  have nc := clean_nc n1
  replace t1 : ∀ e ∈ (x0.pad oQ j).I, _ := t1
  replace tr : TrQ oQ (FS j) (x0.pad oQ j).s := tr
  replace e2 : NC oQ.H (zero oQ) (EQ oQ (FS j) (x0.pad oQ j).s) := e2
  have ok : ∀ ρ ∈ [(x0.pad oQ j).ρ], ρ.Ok (FS j) tabS 4 ∧ Small ρ.c := forall_mem_singleton.2 (by
    obtain ⟨_, _, _, a, b, c, d, _, s, _⟩ := p
    refine ⟨⟨t6, a, fun B m _ => ?_, ?_, t2 ▸ Subset.refl _, fun m u => ?_⟩, s⟩
    · cases mem_singleton.1 (show B ∈ tabS.rows from t2 ▸ m); exact ⟨rfl, rfl⟩
    · show BranchPress.pick oQ (DefaultFormat.row x0.ρ.T.tab) x0.ρ.F.q.hd = some (x0.ρ.Y, true)
      replace b : x0.ρ.F.q.hd.branch = 1 := b; replace c : x0.ρ.F.q.hd.memo.head? = _ := c
      rw [t2, t4]; simp [BranchPress.pick, b, c, DefaultFormat.row, tabS, Table.tab, Par.stdFour, Par.stdWin, Par.stdLag]
    · rw [t5 m u]; exact ⟨.head _, d m u⟩)
  replace t4 : (x0.pad oQ j).ρ.Y = Y := t4
  have t7 : ∀ y ∈ (x0.pad oQ j).ρ.M.pay, ∀ u ∈ (x0.pad oQ j).ρ.who, (u.pg oQ Pst).1 = y.1 := tale_named (x := x0) e
  generalize x0.pad oQ j = x at *
  obtain ⟨r, fr, cv, _, _, _, _, sm, _, nt, _, _, _, my, tx⟩ := p
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.1 r
  have nd := runL_ok r
  have c : Cx oQ Pst (DD oQ (FS j) x) := ⟨nc, opsQuad_num _ _ _ _, stdFour_ok⟩
  have w : WitClean (FS j) (SgQ oQ 4 1 (Ver x.s) (DD oQ (FS j) x)) x.s.ch (DD oQ (FS j) x) (EQ oQ (FS j) x.s) :=
    ((node_end_two_lists stdFour_ok (opsQuad_num _ _ _ _) _ (cl1 4 (FS j)) (cl2 (FS j)) nd fun _ => ⟨fr, fun l r e y my f mf => by
      obtain ⟨⟨i, g, w⟩, mu, k⟩ := any_eq_true.1 (all_eq_true.1 (all_eq_true.1 (sufAll_ok cv e) y my) f mf)
      simp only [Bool.and_eq_true, beq_iff_eq] at k; obtain ⟨rfl, rfl⟩ := k
      have s : cl1 4 (FS j) (.inl (r.length, .inr (g, w))) ⊆ DD oQ (FS j) x := fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem mu, q⟩)
      obtain ⟨l, e, v⟩ := (Option.any_eq_true ..).1 (tr _ mu).1
      refine ⟨w, ⟨Option.isSome_of_eq_some e, fun a b p q => ?_⟩, (append_subset.1 (append_subset.1 s).1).2,
        fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem mu, q⟩)⟩
      cases p; cases q
      exact (true_quorum (cx c _) (r := 16) (by decide) e (fun y m => of_decide_eq_true (all_eq_true.1 v y m))
        fun _ q => (append_subset.1 s).2 (mem_flatMap.2 ⟨_, .head _, q⟩)).2 _ _ rfl rfl⟩).of_nc e2).of_nc nc
  have la := lawS (o := oQ) fun n l => by
    show (W4.ofNat ((n : Int) % 2 ^ 256).toNat).toNat = n
    have e : ((n : Int) % 2 ^ 256).toNat = n := by omega
    exact e.symm ▸ W4.toNat_ofNat l
  have ti : TiedBase (FS j) tabS 4 1 := fun B m => by cases mem_singleton.1 m; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  have io : ∀ e ∈ x.I, e.Ok oQ tabS fun _ => KL oQ := fun e m => ⟨(t1 e m).1 ▸ prefix_refl _, (t1 e m).2, sm e m⟩
  have k : BD oQ (FS j) x ⊆ DD oQ (FS j) x := fun _ q => mem_append_left _ (mem_append_right _ q)
  have d := dev_words (ms := []) la ti ok io (fun n m => ⟨(nt n m).1, (nt n m).2.1⟩) k (Nat.lt_add_of_pos_right (by decide)) nd.split.1 fr w
  exact ⟨⟨_, _, la, ti, ok, io, fun n m => ⟨(nt n m).1, (nt n m).2.1⟩, k, Nat.lt_add_of_pos_right (by decide), nd.split.1, fr, w, d, my, ((d.1 _ my).1 _ (.head _) tx).1.1⟩,
    fun y m u v => ⟨t7 y m u v, dev_found d my (.head _) tx (fun _ _ _ _ _ => by rw [t4]; exact kemT_ok _ _ _ _ _ _ _) y m u v (t7 y m u v)⟩⟩
end LedgerRules.Safe.Demo.Standard
