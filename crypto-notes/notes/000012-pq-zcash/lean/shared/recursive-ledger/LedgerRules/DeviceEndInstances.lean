import LedgerRules.DeviceEnrolmentLemmas
import LedgerRules.KeyLeaf
import LedgerRules.SeedStory
/-! Instances of own_end and one_end, in the kernel: the device enrols an account, the first coinbase pays its address, and what the device releases is mined.
    Pool and lane use the toy hash mix, and a toy signature is the key, the context and the message in clear. -/
namespace LedgerRules.Safe.Demo.DeviceEnds
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.SingleDevice List
set_option maxRecDepth 100000
abbrev o := kit4.o
abbrev P := Par.stdFour
def N : Prim := { id := 1, v0 := 3, wait := 1, H := o.H, keygen := fun a b => b ++ a, sign := fun _ _ pk cx m _ => pk ++ cx ++ m, verify := fun pk cx m s => s == pk ++ cx ++ m }
def KL := leafK o (fun s => o.H 0 [s]) (fun s => (o.H 0 [s, o.num 0], o.H 0 [s, o.num 1])) 1
def TT : Table W4 := ⟨[{ par := P, au := .sc, r := 2, tmax := 2, cc := false, shares := false, memo := [(.inl SeedStory.toyS, true)], pin := .z }], SeedStory.toyS, 8⟩
abbrev c := cfNet N 900 []
abbrev rel := release N o TT (fun _ => KL) c fun _ _ _ => true
structure Dat where
  ρ : OutRelease
  z : Text
  vr : W4
  e : _root_.Lane.Ent Nat
  bs : List (Bytes × Blk W4)
def dat : Option Dat := do
  let br := P.branch; let L := laneNet N o c
  let .card (k, en) ← rel 1 (.see 8 [o.num 0]) br (.one 0) | none
  let au := k.avk o 4 (acctSeed N 1)
  let .words [_, vr, _, _] ← rel 1 (.see 5 [au]) br (.view k en) | none
  let z := single N 1 k.label; let v := view N o z vr
  let (b1, _) ← mine N o c L.init 0 [] [] (v.addr N 0)
  let s1 ← (L.block L.init 0 b1 [] []).toOption
  let her : _root_.Lane.Out Nat := ⟨0, 100, 3, 55⟩
  let x := v.draft N (v.coins N s1.1) [v.addr N 1 790, her] 41 [0] 0
  let act := Act.move au ⟨900, 41, [her], 10, [], [(1, 0)]⟩ none; let a := Ask.lane k en ⟨2, x, [], none, [0], .replicate 16 0⟩
  let .sigs ps g ← rel 1 act br a | none
  let (b2, _) ← mine N o c s1 1 [] [fill N x g] (⟨0, ·, 0, 77⟩)
  pure ⟨⟨1, act, br, a, ps, g⟩, z, vr, ← (v.coins N s1.1).head?, [b2, b1].map fun b => ((cutG b).1, [])⟩
abbrev ls (bs : List (Bytes × Blk W4)) := bs.map (·.1)
abbrev ch (bs : List (Bytes × Blk W4)) : List (Blk W4 × List (Mt W4)) := bs.map (·.2, [])
def runL : List (Bytes × Blk W4) → Option (_root_.Lane.St Nat)
  | [] => some (laneBuilt o c).init
  | b :: r => (runL r).bind fun s => ((laneBuilt o c).block s r.length b.1 (b.2.heads o P) []).toOption
theorem runL_ok : ∀ {bs s}, runL bs = some s → LaneRun o P (laneBuilt o c) (ls bs) (ch bs) s
  | [], _, h => by cases h; exact .nil
  | b :: r, s, h => by
    obtain ⟨u, a, e⟩ := Option.bind_eq_some_iff.1 h
    refine .cons (runL_ok a) ?_
    rw [length_map]
    cases q : (laneBuilt o c).block u r.length b.1 (b.2.heads o P) [] <;> rw [q] at e <;> cases e; rfl
def signed (ρ : OutRelease) : Bool := match rel ρ.seed ρ.act ρ.br ρ.a with | some (.sigs a b) => a == ρ.ps && b == ρ.ls | _ => false
theorem signed_ok {ρ} (h : signed ρ = true) : rel ρ.seed ρ.act ρ.br ρ.a = some (.sigs ρ.ps ρ.ls) := by
  unfold signed at h; split at h
  · next a b e => obtain ⟨p, q⟩ := Bool.and_eq_true_iff.1 h; rw [e, beq_iff_eq.1 p, beq_iff_eq.1 q]
  · cases h
section
variable (d : Dat)
abbrev Sh := (d.ρ.a.scr o P c).toList
abbrev lv := lblks o P (ls d.bs) (ch d.bs)
abbrev B := laneB o c (Sh d) (viewC N o d.z d.vr 0 ++ d.ρ.calls o P c) (lv d)
/-- the effect of the first coinbase -/
def cb : _root_.Lane.Eff Nat := ⟨0, [], [(view N o d.z d.vr).addr N 0 900], 0, 0, 1, 0⟩
def Pre (t : BT W4) : Prop := (runL d.bs).isSome = true ∧ clean o N.H t ((B d).map toW) = true ∧ signed d.ρ = true ∧ (d.ρ.ls.length = 1 ∧ ∃ s ∈ d.ρ.a.scr o P c, ∃ u ∈ d.ρ.ls, (laneMsg c s.1.1 s.1.2.2 s.2.1 s.2.2 u.1.2).isSome = true) ∧
  d.z.keys ≠ [] ∧ d.z.keys.Nodup ∧ (∀ a ∈ d.z.less ++ d.z.keys, a < 2 ^ 256) ∧
  (∃ y ∈ lv d, ∃ x ∈ (reads (c.lim (B d))).secs y, d.e.id ∈ (reads (c.lim (B d))).ids x.1) ∧
  (∃ mu ∈ _root_.Lane.hMu (c.lim (B d)).P (cb d), (c.lim (B d)).P.h _root_.Lane.tId [mu, 0] = some d.e.id) ∧
  (cb d).outs[0]? = some ⟨0, d.e.v, d.e.d, d.e.w⟩ ∧ d.e.w = ((view N o d.z d.vr).addr N 0 0).w ∧ d.e.v = 900
set_option synthInstance.maxSize 1000 in
instance (t) : Decidable (Pre d t) := by unfold Pre; infer_instance
def tab : BT W4 := eval% (dat.map fun d => tabOf N.H ((B d).map toW)).getD .nil
/-- All the hypotheses of own_end hold together: a coin of 900 at the account's address leaves under the one signature that the device released. -/
theorem own_met : ∃ B Sh ls ch st, ∃ ρ : OutRelease, ∃ z vr y x e, c.P.h = hB N.H (fun _ => true) ∧ c.P.num = id ∧ (∀ t k m e, c.P.vf t 255 k m e = false) ∧ (∀ k, P.off k = false) ∧
    LaneSafe o P c (c.lim B) Sh ls ch st ∧ (rel ρ.seed ρ.act ρ.br ρ.a = some (.sigs ρ.ps ρ.ls) ∧ (∀ s ∈ ρ.a.scr o P c, s ∈ Sh) ∧ ρ.calls o P c ⊆ B) ∧
    viewC N o z vr 0 ⊆ B ∧ z.keys ≠ [] ∧ z.keys.Nodup ∧ (∀ a ∈ z.less ++ z.keys, a < 2 ^ 256) ∧ y ∈ lblks o P ls ch ∧ x ∈ (reads (c.lim B)).secs y ∧
    _root_.Lane.Fil (c.lim B).P e ∧ e.id ∈ (reads (c.lim B)).ids x.1 ∧ e.w = ((view N o z vr).addr N 0 0).w ∧ e.v = 900 ∧ ρ.ls.length = 1 ∧ ∃ key msg, ρ.gave o P c key msg := by
  obtain ⟨d, -, h⟩ := (Option.any_eq_true ..).1 (by decide +kernel : dat.any (Pre · tab) = true)
  obtain ⟨r, n, sg, ⟨l, s0, ms, u, mu0, gv⟩, k1, k2, k3, ⟨y, my, x, mx, ie⟩, ⟨mu, m1, m2⟩, m3, w, v⟩ := of_decide_eq_true h
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.1 r
  have s : viewC N o d.z d.vr 0 ++ d.ρ.calls o P c ⊆ B d := subset_append_right ..
  exact ⟨B d, Sh d, _, _, st, d.ρ, d.z, d.vr, y, x, d.e, rfl, rfl, fun _ _ _ _ => no_view_sig, stdFour_ok.on,
    lane_safe (H := N.H) ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ stdFour_ok.on (runL_ok r) (clean_nc n), ⟨signed_ok sg, fun _ => Option.mem_toList.2, (append_subset.1 s).2⟩,
    (append_subset.1 s).1, k1, k2, k3, my, mx, ⟨mu, 0, cb d, m2, m1, m3⟩, ie, w, v, l, _, _, s0, ms, u, mu0, rfl, (Option.some_get gv).symm⟩
end

/-- a deposit of 400 from the coin, then a withdrawal of 100 from the two notes that the deposit made -/
structure Wd where
  (k : Card W4) (en : W4) (ys : List (ChainCircuits.Payee W4)) (q : SReq W4) (l : Lq) (M : Means W4) (L : LMeans) (ps : List (W4 × W4))
  r : Reply (reads c) × List (Pg W4)
  b : Body W4
  bs : List (Bytes × Blk W4)
def wd : Option Wd := do
  let br := P.branch; let L := laneNet N o c; let Hs := hGap P false 8
  let .card (k, en) ← rel 1 (.see 8 [o.num 0]) br (.one 0) | none
  let au := k.avk o 4 (acctSeed N 1)
  let .words [_, vr, _, _] ← rel 1 (.see 5 [au]) br (.view k en) | none
  let v := view N o (single N 1 k.label) vr
  let (b1, _) ← mine N o c L.init 0 [] [] (v.addr N 0)
  let s1 ← (L.block L.init 0 b1 [] []).toOption
  let bld r := DefaultFormat.build o P box (.inl SeedStory.toyS) (fun w => .ofNat w.toNat) (fun _ => true) au vr 0 r []
  let x2 := v.draft N (v.coins N s1.1) [v.addr N 4 495] 41
  let p2 ← bld ⟨[], [], -400, 5, 395, ⟨(x2.head c).2, 60⟩, (x2.head c).1, o.num 77⟩
  let M2 : Means W4 := { src := au, pay := [], keys := [0, -1], cap := 5, out := -400, tip := 5, till := 60, last := -1, lane := .z }
  let .sigs _ g2 ← rel 1 (.pay M2 (some ⟨900, 41, [], 5, [], [(1, 0)]⟩) none) br (.press k en p2.2 p2.1.q (some ⟨2, x2, [], none, [0], .replicate 16 0⟩)) | none
  let k2 ← ChainCircuits.prove o P Hs (arch o P Hs []) (fun _ => zero o) p2.1 (box.sign o p2.1.tmp p2.1.tmp) 3 0
  let h2 := Blk.heads o P [k2.1]
  let (b2, _) ← mine N o c s1 1 (h2.map (·, some (fill N x2 g2))) [] (⟨0, ·, 0, 77⟩)
  let s2 ← (L.block s1 1 b2 h2 []).toOption
  let her : _root_.Lane.Out Nat := ⟨0, 100, 3, 55⟩
  let x3 := v.draft N [] [her] 41; let l3 : Lq := ⟨3, x3, [], none, [], .replicate 16 0⟩
  let p3 ← bld ⟨(DefaultFormat.found o P TT.tab [[k2.1]] [] au vr).map fun g => ((0, g.j), g.nt), [], 100, 5, 292, ⟨0, 60⟩, (x3.head c).1, o.num 78⟩
  let M3 := { M2 with keys := [], out := 100, tip := 0 }; let m3 : LMeans := ⟨0, 41, [her], 0, [], []⟩
  let .sigs q3 [] ← rel 1 (.pay M3 m3 none) br (.press k en p3.2 p3.1.q (some l3)) | none
  let r ← pool N o TT c (fun _ _ _ => true) 1 k en p3.2 p3.1.q (some l3)
  let k3 ← ChainCircuits.prove o P Hs (arch o P Hs [[k2.1], []]) (fun j => (pakV o au vr j).nk) p3.1 [] 2 2
  let (b3, _) ← mine N o c s2 2 ((Blk.heads o P [k3.1]).map (·, some x3)) [] (⟨0, ·, 0, 77⟩)
  pure ⟨k, en, p3.2, p3.1.q, l3, M3, m3, q3, r, (← k3.1.head?).1, [((cutG b3).1, [k3.1]), ((cutG b2).1, [k2.1]), ((cutG b1).1, [])]⟩
variable (w : Wd)
def Wd.rel : DevicePress.Rel (reads c) :=
  { t := 2, T := TT, sd := acctSeed N 1, en := w.en, c := w.k, occ := fun _ _ _ => true, one := TransparentLane.one c, sole := fun _ => true, ys := w.ys, gs := []
    ln := none, own := false, F := ⟨w.q, [], none, false⟩, x := some (w.l.y, false, w.l.x), r := w.r, M := { w.M with lane := w.q.hd.lane }, who := [], Y := .inl SeedStory.toyS }
abbrev Wd.out : OutRelease := ⟨1, .pay w.M w.L none, P.branch, .press w.rel.c w.rel.en w.rel.ys w.rel.F.q w.l, w.ps, []⟩
abbrev Wd.Sh := (w.out.a.scr o P c).toList
abbrev Wd.B := laneB o c w.Sh [] (lblks o P (ls w.bs) (ch w.bs))
/-- the rows that the account (au, vr) finds on the chain -/
abbrev Wd.found (au vr : W4) := DefaultFormat.found o P TT.tab (w.bs.map (·.2)) [] au vr
def Wd.Pre (t : BT W4) : Prop := let ρ := w.rel; let M := ρ.M; let q := w.q; let b := w.b; let G := w.found M.src (ρ.c.view o ρ.sd)
  ((runL w.bs).isSome = true ∧ clean o N.H t (w.B.map toW) = true ∧ signed w.out = true ∧ (∀ s ∈ w.out.a.scr o P c, (s.1.2.2.dig c).isSome = true) ∧
    b ∈ Safe.bodies ((ch w.bs).map (·.1)) ∧ q.hd.m o P = b.m o P ∧ ∀ b' ∈ Safe.bodies ((ch w.bs).map (·.1)), q.hd.m o P = b'.m o P → b' = b) ∧
  (ρ.c.avk o 4 ρ.sd = M.src ∧ q.hd = b.toHd ∧ laneKeys ρ.ln ρ.own = M.keys ∧ b.lane = M.lane ∧ toInt b.vbal = M.out ∧ (b.fee.toNat : Int) ≤ M.cap ∧
    (b.till ≠ 0 ∧ b.till.toNat ≤ M.till ∨ b.x.toNat ≤ M.last) ∧ (∃ s ∈ (reads c).surplus o P b.toHd ρ.x, s ≤ M.tip) ∧ (M.into = some M.src ∨ ρ.c.own o P ρ.ln q = true) ∧
    (q.display o P).rest = 0 ∧ q.hd.As.length ≤ M.cells) ∧
  (∃ g ∈ G, b.cmF = g.nt.cm o ∧ sumV (q.acts true) = sumV (q.acts false) + g.nt.v.toNat + b.fee.toNat + M.out) ∧
  (q.acts false).map (fun n => (n.cm o, n.psi)) <+~ b.pairs ∧ (∀ n ∈ q.acts false, (∃ g ∈ G, g.nt = n) ∨ n.v = 0 ∧ n.pk = zero o) ∧ M.pay = [] ∧
  (q.acts true).Nodup ∧ (∀ n ∈ q.acts true, n.cm o ∈ leafs o (ch w.bs)) ∧ sumV (q.acts true) = 397 ∧ b.vbal = 100 ∧ b.fee = 2
set_option synthInstance.maxSize 2000 in
instance (t) : Decidable (w.Pre t) := by unfold Wd.Pre; infer_instance
def tabW : BT W4 := eval% (wd.map fun w => tabOf N.H (w.B.map toW)).getD .nil
theorem Wd.did {w : Wd} {t} (h : w.Pre t) : w.rel.Did o P 4 (fun au vr g => g ∈ w.found au vr) w.b := by
  obtain ⟨-, d, ⟨g, mg, e1, e2⟩, sp, fd, np, -⟩ := h
  refine ⟨d, g, [], w.q.acts false, e1, mg, Perm.refl _, sp, fun n m => (fd n m).imp_left (·.imp fun _ h => h.symm), ?_, fun _ m => (nomatch m), ?_⟩
  · rw [np]; exact .nil
  · rw [np, map_nil, sum_nil, Int.zero_add]; exact e2
theorem Wd.screened {w : Wd} {t} (h : w.Pre t) (Hs Ver J) : DevicePress.Screened o P Hs 4 (fun au vr g => g ∈ w.found au vr) Ver J (ch w.bs) [] [w.rel] := fun b m => by
  have d := Wd.did h
  obtain ⟨⟨-, -, -, -, -, -, un⟩, -, -, -, -, -, nd, lf, -⟩ := h
  refine ⟨fun ρ mρ e => ?_, fun _ m => (nomatch m)⟩
  rw [mem_singleton.1 mρ] at e ⊢; rw [un b m e]
  exact ⟨⟨d, fun _ m => (nomatch m), fun _ m => (nomatch m)⟩, nd, fun n m => ⟨lf n m, fun _ m => (nomatch m)⟩⟩
theorem rows_up : ∀ b ∈ TT.rows, ∃ Q, b.par = upP P Q := fun b m => by rw [mem_singleton.1 m]; exact ⟨P, rfl⟩
/-- All the hypotheses of one_end hold together, for the withdrawal: notes of 397 go in, 100 leaves the pool and the fee is 2. -/
theorem one_met (Hs Ver J) : ∃ (w : Wd) (st : _), let ρ := w.rel
    DevicePress.Screened o P Hs 4 (fun au vr g => g ∈ w.found au vr) Ver J (ch w.bs) [] [ρ] ∧ LaneSafe o P c (c.lim w.B) w.Sh (ls w.bs) (ch w.bs) st ∧
    (∀ b ∈ TT.rows, ∃ Q, b.par = upP P Q) ∧ rel 1 (.pay w.M w.L none) P.branch (.press ρ.c ρ.en ρ.ys ρ.F.q w.l) = some (.sigs w.ps []) ∧
    (ρ.M = { w.M with lane := ρ.F.q.hd.lane } ∧ ρ.sd = acctSeed N 1) ∧ (∀ s ∈ (Ask.press ρ.c ρ.en ρ.ys ρ.F.q w.l).scr o P c, s ∈ w.Sh ∧ (s.1.2.2.dig c).isSome) ∧
    w.b ∈ Safe.bodies ((ch w.bs).map (·.1)) ∧ ρ.F.q.hd.m o P = w.b.m o P ∧ sumV (ρ.F.q.acts true) = 397 ∧ w.b.vbal = 100 ∧ w.b.fee = 2 := by
  obtain ⟨w, -, h⟩ := (Option.any_eq_true ..).1 (by decide +kernel : wd.any (·.Pre tabW) = true)
  replace h := of_decide_eq_true h
  have sc := Wd.screened h Hs Ver J
  obtain ⟨⟨r, n, sg, dg, mb, tx, -⟩, -, -, -, -, -, -, -, v⟩ := h
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.1 r
  have ls := lane_safe (H := N.H) (c := c) (Sh := w.Sh) (Bx := []) ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ stdFour_ok.on (runL_ok r) (clean_nc n)
  have s := signed_ok sg
  dsimp only [Wd.out] at s
  exact ⟨w, st, sc, ls, rows_up, s, ⟨rfl, rfl⟩, fun s m => ⟨Option.mem_toList.2 m, dg s m⟩, mb, tx, v⟩
end LedgerRules.Safe.Demo.DeviceEnds
#print axioms LedgerRules.Safe.Demo.DeviceEnds.own_met
#print axioms LedgerRules.Safe.Demo.DeviceEnds.one_met
