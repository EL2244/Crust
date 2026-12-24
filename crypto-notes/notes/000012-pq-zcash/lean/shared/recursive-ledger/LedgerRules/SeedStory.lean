import LedgerRules.QuorumAccountExample
import LedgerRules.SeedSpendable
/-! A story for whole_seed (so whole_payS, whole_live): decidable premises, for any hash and family; read at opsQuad. -/
namespace LedgerRules.Safe.Demo.SeedStory
open LedgerRules.ChainCircuits List Fam
set_option linter.unusedSectionVars false
/-- toy KEM (no secrecy): one word -/
def toyS : PS W4 := ⟨1, 1, 1, 1, fun s => [s.1], fun _ => true, fun ek m => ([m.xr (ek.headD .z)], m), fun s c => (c.headD .z).xr s.1, W4.xr, W4.toNat, fun _ _ => true⟩
section
variable (o : Ops W4) {Hs : Hist} (F : Fam o P0 Hs)
abbrev rowsL (c : Card W4) := (⟨1, [KL o (c.seed o (o.num 11))], o.H DomainTagNumber.hv [c.view o (o.num 11)]⟩ : Quo W4).rows o 2 2 [0]
abbrev askL (g : ChainCircuits.Got W4) : PS.Ask W4 := ⟨[((0, g.j), g.nt)], [], 0, 2, 58, {}, zero o, o.num 78⟩
abbrev nkL (c : Card W4) (j : Nat) := (pakV o (c.avk o 2 (o.num 11)) (c.view o (o.num 11)) j).nk
abbrev bldL (ch : List (Blk W4 × List (Mt W4))) (c : Card W4) (g : ChainCircuits.Got W4) := toyS.build o (F.at' ch.length) (F.Au ch.length) false low
  ((now F ch).live o P0 Hs) (c.avk o 2 (o.num 11)) (c.view o (o.num 11)) ((ch.length - 1) / P0.E) (askL o g)
/-- A stranger deposits 60 to the account of seed 11 under the static memo; four empty blocks; the wallet finds the note and moves it. -/
def styL : Option (Acc × ChainCircuits.Got W4) := do
  let c ← enrol1 o (F.at' 5) (KL o) 2 (o.num 11) 0; let au := c.1.avk o 2 (o.num 11); let vr := c.1.view o (o.num 11)
  let own (t : Nat) (l : List (Stp W4)) := l.filterMap fun | .own f w => some (t, f, w) | _ => none
  let x := (100, [2], [], [])
  let p ← toyS.build o (F.at' 0) (F.Au 0) false low (fun _ => true) (o.num 21) (o.num 22) 0
    ⟨[], [(toyS.adr o P0 au vr (toyS.idx (o.num 5)), 60, [o.num 7])], -100, 10, 30, { coin := 2 }, (readsGap o).dig x, o.num 77⟩
  let r0 ← ChainCircuits.prove o (F.at' 0) (upH Hs (F.h 0)) (now F []) (fun _ => zero o) p.1 ((F.Au 0).sign o p.1.tmp p.1.tmp) 3 0
  let ch := replicate 4 ([], []) ++ [([r0.1], [])]
  let g ← (found o P0 [toyS] au vr (ch.map (·.1))).head?
  let r1 ← ChainCircuits.prove o (F.at' 5) (upH Hs (F.h 5)) (now F ch) (nkL o c.1) (← bldL o F ch c.1 g).1 (rowsL o c.1) 1 5
  let y ← r1.1.head?
  pure (⟨((replicate 4 ([], []) ++ [([some x], [])]).map lbC.enc).zip ch, own 0 r0.2 ++ own 5 r1.2, [], zero o, y, y, g.nt, [], []⟩, g)
variable (s : Acc) (g : ChainCircuits.Got W4) (c : Card W4) (p : Plan W4) (q : Req (Note W4) W4)
abbrev XL := UQ s ++ ownU s.ch.length (ChainCircuits.prove o (F.at' s.ch.length) (upH Hs (F.h s.ch.length)) (now F s.ch) (nkL o c) p (rowsL o c) 1 s.ch.length)
abbrev ksL (a : Acct) := pakV o (c.avk o 2 (o.num 11)) (c.view o (o.num 11)) a.2
abbrev CL := clear1 F s.ch ++ (stmtC (o := o) F.at' LQ s.ch ++ ([] ++ versC (F.N s.ch.length).sc.core (ksL o c) (nkL o c) { q with memo := p.q.hd.memo }
  (buildCk o (F.at' s.ch.length) ((now F s.ch).live o P0 Hs) (ksL o c) ((s.ch.length - 1) / P0.E) (askL o g).z (askL o g).lane q) p (now F s.ch)
  (rowsL o c) 1 s.ch.length))
abbrev DL := CL o F s g c p q ++ (XL o F s c p).flatMap (cl1 2 F)
abbrev EL := clear2 F s.ch ++ (XL o F s c p).flatMap (cl2 F)
def noAdv : Advice W4 := ⟨fun _ => none, fun _ => none, fun _ => false⟩
abbrev lb1 := lbC.enc ([none], [])
/-- the premises, and what Lives asks of lane, room, back end and size -/
def preL : Bool := s.ch.length == 5 && (s.X.all fun x => (R o (F.at' x.1) (upH Hs (F.h x.1)) (F.Au x.1) x.2.1 x.2.2).isSome &&
    match x.2.1 with | .d .. => false | _ => true) &&
  accept o P0 Hs (now F s.ch) (ksL o c (0, g.j)) g.nt && g.nt.v == 60 && P0.x s.ch.length - (now F s.ch).born P0 (g.nt.cm o) == 2 &&
  (credit o P0 Hs [toyS] (c.avk o 2 (o.num 11)) (c.view o (o.num 11)) (now F s.ch) (s.ch.map (·.1))).contains g.nt &&
  (runQ o F s (LbQ o) s.cl).any fun st =>
    (proveC o (F.at' s.ch.length) (upH Hs (F.h s.ch.length)) noAdv (now F s.ch) (nkL o c) p (rowsL o c) 1 s.ch.length).all fun r =>
    ((LbQ o).block st.2 st.1.n lb1 (Blk.heads o P0 [r.1]) []).toBool && (Blk.leaves [r.1]).length ≤ 16 &&
    chkQ o s s.ch.length (Pack.stmt o (F.at' s.ch.length) {} r.1) [7] && Lim.fits {} (printBlk (F.at' s.ch.length) [(r.1, [7])] []).length [(r.1, [7])]
def ncL (t : BT W4) : Bool := clean o o.H t (DL o F s g c p q) && clean o o.H t (EL o F s c p) && (t.get (oneQuad (val o)).toNat).isNone
def runL {α} (f : Acc → ChainCircuits.Got W4 → Card W4 → Plan W4 → Req (Note W4) W4 → α) : Option α := do
  let y ← styL o F; let c ← enrol1 o (F.at' y.1.ch.length) (KL o) 2 (o.num 11) 0; let p ← bldL o F y.1.ch c.1 y.2
  let q ← toyS.req o (F.at' y.1.ch.length) false (c.1.avk o 2 (o.num 11)) (c.1.view o (o.num 11)) ((y.1.ch.length - 1) / P0.E) (askL o y.2)
  pure (f y.1 y.2 c.1 p.1 q.2.2.2)
def okA : Bool := runL o F (fun s g c p _ => preL o F s g c p) == some true
def okB (t : BT W4) : Bool := runL o F (ncL o F · · · · · t) == some true
omit s g c p q in
theorem ok_inv {o} {F : Fam o P0 Hs} {t} (a : okA o F = true) (b : okB o F t = true) : ∃ s g c en p ys c0 j0 ys' q, styL o F = some (s, g) ∧
    enrol1 o (F.at' s.ch.length) (KL o) 2 (o.num 11) 0 = some (c, en) ∧ bldL o F s.ch c g = some (p, ys) ∧
    toyS.req o (F.at' s.ch.length) false (c.avk o 2 (o.num 11)) (c.view o (o.num 11)) ((s.ch.length - 1) / P0.E) (askL o g) = some (c0, j0, ys', q) ∧
    preL o F s g c p = true ∧ ncL o F s g c p q t = true := by
  simp only [okA, okB, beq_iff_eq, runL, Option.bind_eq_bind] at a b
  obtain ⟨⟨s, g⟩, e1, a⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨⟨c, en⟩, e2, a⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨⟨p, ys⟩, e3, a⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨⟨c0, j0, ys', q⟩, e4, a⟩ := Option.bind_eq_some_iff.1 a
  rw [e1, Option.bind_some, e2, Option.bind_some, e3, Option.bind_some, e4, Option.bind_some] at b
  exact ⟨s, g, c, en, p, ys, c0, j0, ys', q, e1, e2, e3, e4, Option.some.inj a, Option.some.inj b⟩
def tabL : BT W4 := (runL o F fun s g c p q => tabOf o.H (DL o F s g c p q ++ EL o F s c p)).getD .nil
end
/-! Window 2, no slot. -/
def dialSeed (_ : Nat) : Dial := { p := { P0 with C := 4, own := false, win := 2 }, d := 1, m := 4, R := 3, r := 2 }
theorem dial_ok : DialOk P0 dialSeed := ⟨⟨P0_ok, by decide⟩, fun _ => ⟨{ P0_ok with C := by show 0 < 4 ∧ 4 ≤ 60; decide }, by show 2 < _; decide⟩⟩
abbrev FSeal := famQ 1 .z .z QuadByteHash.p12 2 dial_ok
def FHSeal (H) (e : H = oQ.H) : Fam (oH H) P0 ((dialSeed 0).h P0) where
  p := FSeal.p
  h := FSeal.h
  Au := FSeal.Au
  N t :=
    let N := hQuad_sound (two := false) (oH H) (dial_ok.each t).1 nofun 1 4 3 (opsQuad_ord 1 .z .z QuadByteHash.p12) (opsQuad_num 1 .z .z QuadByteHash.p12)
      (by subst e; exact opsQuad_split _ _ _ _ (dial_ok.each t).1)
    (dialSeed t).slot ⟨N.cut, N.nfC, N.chkC, N.fileC, N.exp, N.nf_tag, N.nf_inj, by subst e; exact (FSeal.N t).once⟩
  nf _ := rfl
  ok := FSeal.ok
theorem break_nc {W U β} [DecidableEq W] {G : β → W} {enc H z B} {us : List U} {f Q} (h : OrBreak G enc H z B us f Q)
    (n : NC H z (B ++ us.flatMap f)) : Q := h.resolve_right fun ⟨J, s, _, b, e, _⟩ => by
  rw [find_none.2 (n.mono fun _ m => mem_append.2 ((mem_append.1 m).imp_right fun m =>
    let ⟨u, a, b⟩ := mem_flatMap.1 m; mem_flatMap.2 ⟨u, s a, b⟩))] at e
  cases e
/-- found by the memo, two epochs old, built, pressed once, alive, accepted as header and bytes -/
def Seeded : Prop := ∃ s g c en, ∃ st : St W4 (Win W4 × Ch W4) × (LbQ oQ).S, styL oQ FSeal = some (s, g) ∧
  AcceptedN oQ P0 ((dialSeed 0).h P0) FSeal.sch LQ (LbQ oQ) (chkQ oQ s) (xsQ oQ FSeal (LbQ oQ) s.cl) s.ch st ∧ enrol1 oQ (FSeal.at' s.ch.length) (KL oQ) 2 (oQ.num 11) 0 = some (c, en) ∧
  g.nt ∈ credit oQ P0 ((dialSeed 0).h P0) [toyS] (c.avk oQ 2 (oQ.num 11)) (c.view oQ (oQ.num 11)) (now FSeal s.ch) (s.ch.map (·.1)) ∧
  P0.x s.ch.length - (now FSeal s.ch).born P0 (g.nt.cm oQ) = 2 ∧ ∃ p ys t, bldL oQ FSeal s.ch c g = some (p, ys) ∧
    pressL oQ (FSeal.at' s.ch.length) 2 (oQ.num 11) (readsGap oQ) (toyS.chk oQ (FSeal.at' s.ch.length) ys) c en none false p.q none = some t ∧
    Lives 1 .z .z QuadByteHash.p12 2 dial_ok s.ch {} (LbQ oQ) (chkQ oQ s s.ch.length) st (nkL oQ c) p (rowsL oQ c) 1 s.ch.length ∧
    ∃ (y : Ent W4) (hd x s' : _), y.1.toHd = p.q.hd ∧
      checkNode (FSeal.at' s.ch.length) oQ (upH ((dialSeed 0).h P0) (FSeal.h s.ch.length)) {} (LbQ oQ) (chkQ oQ s s.ch.length) st hd lb1 x = .ok (s', [[y]], [])
theorem seeded {t} (a : okA oQ FSeal = true) (b : okB oQ FSeal t = true) : Seeded := by
  obtain ⟨s, g, c, en, p, ys, c0, j0, ys', q, e1, e2, e3, e4, a, b⟩ := ok_inv a b
  simp only [preL, ncL, Bool.and_eq_true, beq_iff_eq, all_eq_true, contains_iff_mem, Option.any_eq_true] at a b
  obtain ⟨⟨⟨⟨⟨⟨ln, rr⟩, ac⟩, v⟩, age⟩, cr⟩, st, rn, fin⟩ := a
  have an := runQ_ok rn
  have L := (PS.law_bytes (o := oQ) rfl (g := 1) (t := 1) (K := toyS) (by decide))
  obtain ⟨p', _, _, _, q', u, f1, f2, pr, _, lv⟩ := whole_seed dial_ok (Ver := fun _ => True) (X := UQ s) (fun i e m y q => by
      obtain ⟨x, mx, ⟨⟩⟩ := mem_map.1 m; cases mem_singleton.1 q
      exact (Option.isSome_iff_exists.1 (rr x mx).1).imp fun _ v => ⟨v, fun _ _ => trivial⟩) Tg_nil an
    ⟨by show P0.branch.toNat < _; decide, by show 4 - 1 ≤ 24; decide, by show 16 < _; decide⟩ (Nat.le_refl 4)
    (fun _ _ => by show 16 ≤ wideQuad P0 false 1; decide) ⟨rfl, by show 2 ≤ 6; decide, by show 2 < _; decide, by show 0 < 2; decide, by decide⟩
    (by show s.ch.length + 1 < _; rw [ln]; decide) (Y := toyS) ⟨L.xor, L.un, by decide, by decide⟩ ⟨fun _ _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩ e2 (cap := 2) (chg := 58)
    false low (oQ.num 78) (readsGap oQ) ac (by rw [v]; decide) (Nat.le_trans (Nat.le_of_eq age) (by show 2 ≤ 3; decide))
  cases e3.symm.trans f1; cases e4.symm.trans f2
  have lv := (break_nc (break_nc (lv 1 (by decide) (fun _ h => (lane1_fresh P0_ok.on h).2.1) fun _ _ _ k y m => by
    obtain ⟨x, mx, e⟩ := any_eq_true.1 (all_eq_true.1 k y m)
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    exact ⟨.inr x.2, e.1 ▸ mem_map_of_mem mx, rfl, e.2, fun i l d => by have := (rr x mx).2; rw [d] at this; cases this⟩)
    (clean_nc b.1.2)) (clean_nc b.1.1)).resolve_left fun ⟨a, m, e⟩ => by
      have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 (all_eq_true.1 b.1.1 a m)).2
      rw [show oQ.H a.1 a.2 = _ from e, Option.isNone_iff_eq_none.1 b.2] at this; cases this
  refine ⟨s, g, c, en, st, e1, an, e2, cr, age, p, _, u, e3, pr, lv, ?_⟩
  obtain ⟨y, hd, _, _, pv, go⟩ := lv
  obtain ⟨_, pv, _⟩ := pv noAdv
  have fin := (Option.all_eq_true ..).1 fin _ pv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at fin
  cases k : (LbQ oQ).block st.2 st.1.n lb1 (Blk.heads oQ P0 [[y]]) [] with
  | error => have := fin.1.1.1; rw [k] at this; cases this
  | ok l => exact let ⟨_, r⟩ := go lb1 [] l [7] k nofun (show _ ≤ 16 by simpa [Blk.leaves] using fin.1.1.2) fin.1.2 (by decide) fin.2; ⟨y, _, _, _, hd, r⟩
end LedgerRules.Safe.Demo.SeedStory
