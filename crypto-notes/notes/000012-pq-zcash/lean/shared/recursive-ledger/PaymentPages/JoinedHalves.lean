import PaymentPages.JoinStrings
import PaymentPages.LaneHalf
/-! LawL.page on the net of S: the halves joined, for one ask of the device. -/
set_option linter.unusedSimpArgs false
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.ChainCircuits.DevicePress LedgerRules.ChainCircuits.DefaultFormat LedgerRules.ChainCircuits.SingleDevice
variable (S : Setup) (k : Key)
def PageAt (strs : List (List W4)) (c : List Blk) (b : Blk) (y : Tx × Box (net S)) (z : Pay W4) : Prop :=
  let gone := (y.2.map (·.1)).filter (hit S k c b y.1); let new := (made S k c b y.1).filter fun i => y.2.all (·.1.id != i.id)
  let due := z.to.filter fun t => t.2.1 != 0 && strs.any fun s => fpOf S s == t.1 && owns S k s
  sub due (new.map (·.to)) = true ∧ (z.src = k.au → sumV (N := net S) gone - sumV (N := net S) new + (due.map fun t => (t.2.1 : Int)).sum ≤ z.cost ∧
    new.countP (fun e => e.to.2.1 != 0 && e.kind == 0) ≤ due.length + 3 ∧ ∀ t ∈ z.total, sumV (N := net S) gone ≤ t) ∧ c.length ≤ z.till ∧ y.1.pub = z.out
variable {S k}
theorem halves {strs c b z l l' e e' s s'} {y : Tx × Box (net S)} (p : Half S k (z.src = k.au) strs (y.2.map (·.1)) (goneP S k c b y) (madeP S k c b y.1) l e s)
    (q : Half S k (z.src = k.au) strs (y.2.map (·.1)) (goneL S k c b y) (madeL S k c b y.1) l' e' s') (et : z.to = l ++ l') (cap : e + e' ≤ z.cap) (n : s + s' ≤ 3)
    (t : c.length ≤ z.till) (o : y.1.pub = z.out) (m : made S k c b y.1 = madeP S k c b y.1 ++ madeL S k c b y.1)
    (v : z.src = k.au → ∀ t : Nat, t ∈ z.total → sumV (N := net S) (goneP S k c b y) + sumV (N := net S) (goneL S k c b y) ≤ t) : PageAt S k strs c b y z := by
  have g := psum ((filter_append_perm (·.kind == 0) ((y.2.map (·.1)).filter (hit S k c b y.1))).map fun x : Item W4 => (x.to.2.1 : Int))
  simp only [Half, all_map, Function.comp_def, HushGames.sumV, goneP, goneL, bne] at p q v
  simp only [PageAt, m, et, Pay.cost, HushGames.sumV, filter_append, map_append, sum_append, countP_append, length_append, bne] at g ⊢
  refine ⟨?_, fun w => ?_, t, o⟩
  · have k {a b : List (To W4)} (h : HushGames.sub a b = true) (x) : a.count x ≤ b.count x := (Decidable.em (x ∈ a)).elim (fun u => of_decide_eq_true (all_eq_true.1 h x u)) fun u => by rw [count_eq_zero.2 u]; omega
    exact all_eq_true.2 fun x _ => decide_eq_true (by rw [count_append, count_append]; exact Nat.add_le_add (k p.1 x) (k q.1 x))
  · have := p.2 w; have := q.2 w; exact ⟨by omega, by omega, fun t u => g ▸ v w t u⟩
variable (S k) (F : Fam S.o S.b0.par S.Hs) (KL : Nat → W4 → W4 × W4) (occ : W4 → Card W4 → SReq W4 → Bool) (seed : Nat)
def tAt (br : U) : Nat := ((0 :: S.rowFrom).find? fun t => (OnceLinks.br S t).par.branch == br).getD 0
def relOf (cd : Card W4) (en : W4) (ys : List (ChainCircuits.Payee W4)) (q : SReq W4) (l : Option Lq) (r : Reply (TransparentLane.reads S.c) × List (Pg W4)) (M : Means W4) (who : List (Mean W4)) (Y : Vs W4) : Rel (TransparentLane.reads S.c) := ⟨tAt S q.hd.branch, S.T, acctSeed S.net seed, en, cd, occ, TransparentLane.one S.c, fun _ => true, ys, [],
  if cd.single && SingleDevice.own l then some cd.label.toNat else none, SingleDevice.own l, ⟨q, [], none, false⟩, l.map fun l => (l.y, false, l.x), r, M, who, Y, []⟩
def txA : Ask → W4 | .press _ _ _ q _ => q.hd.m S.o S.b0.par | .lane _ _ l => (l.x.head S.c).1 | _ => .z
def digC (x : Sec Bytes) : List (_root_.Lane.Cl Nat) := (_root_.Lane.hMu S.c.P ⟨x.vin, x.ins.map (·.id), x.outs, 0, 0, x.exp, x.memo⟩).toList.map (15, [·])
def askD (strs : List (List W4)) (bd : Body W4) : Ask → List (Safe.Call W4)
  | .press cd en ys q l => (SingleDevice.pool S.net S.o S.T S.c occ seed cd en ys q l).toList.flatMap fun r => (BranchPress.pick S.o (DefaultFormat.row S.T.tab) q.hd).toList.flatMap fun Y =>
      relC1 S F (relOf S occ seed cd en ys q l r ⟨.z, 0, 0, 0, trips r.2, [], none, [], 0, 0, 0, 0, 0, .z, none⟩ (whoOf S k strs) Y.1) bd
  | _ => []
/-- KEM calls: only for a press that the device answered, on the body with its txid -/
def askX (strs : List (List W4)) (b : Blk) : Ask → List Call
  | .press cd en ys q l => (SingleDevice.pool S.net S.o S.T S.c occ seed cd en ys q l).toList.flatMap fun _ => (BranchPress.pick S.o (DefaultFormat.row S.T.tab) q.hd).toList.flatMap fun Y =>
      ((bodies S b).filter (·.m S.o S.b0.par == q.hd.m S.o S.b0.par)).flatMap (kemX S Y.1 (cd.view S.o (acctSeed S.net seed)) (whoOf S k strs))
  | _ => []
def askM : Ask → List (Safe.Call W4) | .press _ _ _ q _ => mC S.o q.hd | _ => []
/-- the calls of one key, act, block and ask -/
def pageC (strs : List (List W4)) (c : List Blk) (b : Blk) (a : Ask) : Cs where
  D := chainC S k F (b :: c) ++ strD S strs ++ askM S a ++ (bodies S b).flatMap fun bd => mC S.o bd.toHd ++ covD S k c.length bd ++ askD S k F occ seed strs bd a
  B := strB strs ++ a.lq.toList.flatMap fun l => lfC l.x.outs ++ digC S l.x ++ cSec S.c ((l.y, false, l.x), .z, 0)
  X := askX S k occ seed strs b a
/-- the card is k's (card_tie) -/
def TieAt (br : U) (a : Ask) : Prop := ∀ u ∈ a.card, u.1.view S.o (acctSeed S.net seed) = k.vr ∧ ∀ l ∈ a.lq, ∀ B ∈ S.T.at? br, ∀ t ∈ l.text S.net S.o seed B u.1 u.2, t.keys = [] ∨ k.z = some t
/-- all that page asks of the setup -/
structure PgOk : Prop where
  (b0 : S.b0 ∈ S.T.rows) (num : S.o.num = numW) (la : Lawful S.o S.T) (lo : LaneOkP S)
  len : ∀ s : List W4, s.length = 3 → adrOf S s = none      -- keys have a word at least (len_of)
  reach : ∀ B ∈ S.T.rows, ∃ t ∈ 0 :: S.rowFrom, OnceLinks.br S t = B
variable {S k F KL occ seed}
theorem tx_bd {b x t} (m : x ∈ txsOf S b) (e : x.body = some t) : t ∈ bodies S b ∧ x.id = t.m S.o S.b0.par := by
  obtain m | m := mem_append.1 ((order_perm_P ..).subset m) <;> obtain ⟨z, u, rfl⟩ := mem_map.1 m <;> cases e
  exact ⟨(of_mem_zip (a := z.1) (b := z.2) u).1, rfl⟩
theorem m_call {D} {h : Hd W4} (u : mC S.o h ⊆ D) : ∃ x ∈ D, h.m S.o S.b0.par = S.o.H x.1 x.2 :=
  ⟨_, u (.head _), by simp only [Hd.m, uN_on S.b0.on, u_on S.b0.on]⟩
theorem row_at (h : PgOk S) {B} (m : B ∈ S.T.rows) : OnceLinks.br S (tAt S B.par.branch) = B ∧ B.d = S.b0.d := by
  have ok := h.la.ok; have b0 := h.b0
  simp only [Table.ok, tabOk, Table.dev, pairwise_map, Bool.and_eq_true, all_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨t, mt, e⟩ := h.reach B m
  obtain ⟨u, f⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨t, mt, by rw [e]; exact beq_self_eq_true _⟩ : ((0 :: S.rowFrom).find? fun t => (OnceLinks.br S t).par.branch == B.par.branch).isSome)
  have mu : OnceLinks.br S u ∈ S.T.rows := by unfold OnceLinks.br; rw [getD_eq_getElem?_getD]; cases g : S.T.rows[row S u]?; exact b0; exact mem_of_getElem? g
  refine ⟨?_, by have := ok.2.1.1.1.1 B m _ b0; tauto⟩
  rw [tAt, f]; exact Classical.byContradiction fun n => (Pairwise.forall_of_forall_of_flip (R := fun a b : Branch W4 => a ≠ b → a.par.branch ≠ b.par.branch) (fun _ _ u => (u rfl).elim) (ok.1.2.imp fun u _ => u.1) (ok.1.2.imp fun u _ => u.1.symm) mu m n) (by simpa using find?_some f)
theorem page_at {a Sg Sh strs c b br A s ans str z} {y : Tx × Box (net S)} (h : PgOk S) (g : Good S a) (G : Ground S Sg a.D a.D2 a.B Sh (b :: c)) (my : y ∈ walk (N := net S) k 0 c b)
    (lc : TransparentLane.laneC S.o S.c (lvOf S (b :: c)) ⊆ a.B) (sub : (pageC S k G.F occ seed strs c b A).Sub a) (dv : SingleDevice.device S.net S.o S.T KL S.c occ seed br A = some (s, ans)) (rd : read S (s, str) = some (.pay z 0)) (tx : txA S A = y.1.id)
    (tie : z.src = k.au → TieAt S k seed br A) (st : ∀ t ∈ z.to, t.2.1 ≠ 0 → ∃ s ∈ strs, fpOf S s = t.1) : PageAt S k strs c b y z := by
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ : ((_ ⊆ a.D ∧ _ ⊆ a.D) ∧ _ ⊆ a.D) ∧ _ ⊆ a.D := by simpa only [pageC, append_subset] using sub.D
  obtain ⟨sb, b3⟩ := append_subset.1 sub.B
  have z0 : zero S.o = .z := by show S.o.num _ = _; rw [h.num]; show numW (limbs 0 0 0 0 : Nat) = _; decide +kernel
  have cx : Cx S.o S.b0.par a.D := G.w.elim fun _ w => w.1
  have mx := (walk_coin my).1
  have mi : Mints S k (b :: c) := fun _ _ e _ u => by cases u; rw [show mintN S k _ = mintG S k from funext fun _ => mintG_eq]; exact mints_sub h.lo G lc e
  have ci := fun i m => coin_id (k := k) h.lo G lc (suffix_refl _) i ((walk_coin my).2.subset m)
  have xp {i w : W4} (u : ∃ x ∈ a.D, i = S.o.H x.1 x.2) (v : ∃ y ∈ a.B, w = .ofNat (hN S.net y.1 y.2)) : w ≠ i := fun e =>
    let ⟨_, p, q⟩ := u; let ⟨_, r, t⟩ := v; g.cross p r (q.symm.trans (e.symm.trans t))
  have nz {w : W4} (v : ∃ y ∈ a.B, w = .ofNat (hN S.net y.1 y.2)) : w ≠ .z := fun e =>
    let ⟨_, r, t⟩ := v; g.ncL.ne (mem_map_of_mem r) (by rw [z0, ← e, t]; exact (W4.ofNat_toNat _).symm)
  have co : ∀ e ∈ y.2, e.1.kind ≠ 0 → ∀ r ∈ notes0 S k c.length y.1, e.1.id ≠ r.nt.cm S.o := fun e m n r u =>
    xp (new_id d1 my u) (ci _ (mem_append_left _ (mem_filter.2 ⟨mem_map_of_mem m, bne_iff_ne.2 n⟩)))
  have md : made S k c b y.1 = madeP S k c b y.1 ++ madeL S k c b y.1 := by
    have ⟨_, n1, n2⟩ := notes_eq G h.la mi d1 my
    refine (prefix_iff_eq_append.1 ?_).symm; rw [madeP, made, made, n1, n2]
    simp only [Tx.rows, Option.toList_none, flatMap_nil, filter_nil, map_nil, append_nil, filter_append, map_append, append_assoc]; exact prefix_append ..
  have lane {B cd en v m cl u} {l : Lq} (eB : B ∈ S.T.at? br) (ec : A.card = some (cd, en)) (el : A.lq = some l) (r : l.run S.net S.o S.T S.c seed B cd en v m cl = some u) (sz : laneTo S (u.1, l.mm) ⊆ z.to)
      (f : ∀ w L, Meant S.net w L l.x v → ∃ x, y.1.sec = some x ∧ Meant S.net w L x.2.2 y.1.pub) :
      Half S k (z.src = k.au) strs (y.2.map (·.1)) (goneL S k c b y) (madeL S k c b y.1) (laneTo S (u.1, l.mm)) (u.1.rest - y.1.pub) 0 ∧ 1 + c.length ≤ u.1.exp ∧ sumV (N := net S) (goneL S k c b y) ≤ u.1.vin := by
    obtain ⟨t, mt, me, -⟩ := run_ok (m' := m.getD .z) r (lm_ok (u.1, l.mm)) (by rintro _ ⟨⟩; rfl)
    have ⟨_, _, _, _, _, p1, _, p2, _⟩ := me
    have ns : lfC u.1.named ⊆ a.B := fun _ q => b3 (by rw [el]; simpa using .inl (map_subset _ (fun _ j => p1.subset (mem_append_right _ (p2.symm.subset j))) q))
    obtain ⟨x, ex, me⟩ := f _ _ me
    refine And.imp_right (·.imp_right (·.2)) <| lane_half h.lo G lc my ex me (fun o => ?_) (by rw [lfC, map_append]; exact append_subset.2 ⟨ns, sb⟩) (fun s ms o q mq => Ne.symm ?_) (fun s _ => h.len s)
      h.la d1 (fun _ u _ v => g.cross u v) fun _ q j n => st _ (sz (mem_append_left _ (mem_map_of_mem j))) n
    · obtain ⟨e1, e2⟩ := tie o _ ec; exact (e2 l el B eB t mt).imp_right fun e => ⟨t, e, by rw [← e1]; rfl⟩
    · have v : ∃ y ∈ a.B, lfp S q = .ofNat (hN S.net y.1 y.2) := ⟨_, ns (mem_map_of_mem mq), rfl⟩
      cases e : adrOf S s with
      | none => rw [fpOf, o, e]; exact nz v
      | some w => exact xp ⟨_, d2 (mem_flatMap.2 ⟨s, ms, by rw [e]; exact .head _⟩), by rw [fpOf, o, e]; rfl⟩ v
  have cs {l} (el : A.lq = some l) : digC S l.x ⊆ a.B ∧ cSec S.c ((l.y, false, l.x), .z, 0) ⊆ a.B := ⟨fun _ q => b3 (by rw [el]; simp [q]), fun _ q => b3 (by rw [el]; simp [q])⟩
  simp only [SingleDevice.device, Option.bind_eq_some_iff, Option.filter_eq_some_iff] at dv
  obtain ⟨B, ⟨eB, -⟩, dv⟩ := dv
  by_cases k0 : s.kind = 0
  · obtain ⟨M, e, x1, m1, m2, m3, m4, m5, -, few, ⟨tr, li, tot⟩, tl, cs'⟩ := read0 k0 rd
    cases A <;> simp only [Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, DevicePress.gd, beq_iff_eq] at dv
    any_goals first | (obtain ⟨_, _, rfl, _⟩ := dv; cases k0) | (obtain ⟨_, rfl, _⟩ := dv; cases k0)
    rename_i cd en ys q l
    obtain ⟨_, rfl, r, p, u, ru, rfl, -⟩ := dv
    obtain ⟨_, _, _, _, pk, wh, _⟩ := Table.press_inv p
    obtain ⟨_, _, _, _, _, ⟨Y, pi⟩, _⟩ := pressK_whole Table.dev_on pk wh
    cases eb : y.1.body with
    | none => exact (xp (m_call d3) (free_id h.lo G lc (suffix_refl _) mx eb) tx.symm).elim
    | some bd =>
    obtain ⟨mb, ei⟩ := tx_bd mx eb
    obtain ⟨e2, e3⟩ := append_subset.1 (fun _ j => d4 (mem_flatMap.2 ⟨bd, mb, j⟩)); replace e2 := (append_subset.1 e2).2
    simp only [askD, p, pi, Option.toList_some, flatMap_singleton] at e3
    obtain ⟨f1, f2, f3, f4, pay, f6, f7, f8, cap, out, f9, f10, f11, f12, f13⟩ := M; cases tr
    let ρ := relOf S occ seed cd en ys q l r ⟨f1, f2, f3, f4, trips r.2, f6, f7, f8, cap, out, f9, 0, x1, f12, f13⟩ (whoOf S k strs) Y
    have ok : ρ.Ok G.F S.T S.b0.d := ⟨p, cs' 0 x1 (.inr (Int.le_refl _)), fun B m e => ⟨by rw [G.par]; exact congrArg (·.par) ((show B.par.branch = q.hd.branch from e) ▸ (row_at h m).1.symm), (row_at h m).2⟩, pi, Subset.refl _, who_ok⟩
    have pf := pay_fp ok rfl fun _ j => e3 (mem_append_left _ (mem_append_left _ (mem_append_right _ j)))
    obtain ⟨hp, hd, vb, t1, t2, gp⟩ := pool_half G h.la mi my eb ok (tx.trans ei) (append_subset.2 ⟨d1, e3⟩) (fun o => (tie (m1.symm.trans o) _ rfl).1) few
      (fun s ms o t mt e => hw_of g z0 sb ms o (pf t mt) e) (fun i j m => by
        obtain ⟨t, mt, e⟩ := mem_map.1 m
        have n : i.to.2.1 ≠ 0 := by
          obtain ⟨r, j', rfl⟩ := mem_madeP j; exact fun w => (bne_iff_ne.1 (mem_filter.1 j').2 : r.nt.v ≠ 0) (UInt64.toNat_inj.1 w)
        obtain ⟨s, ms, f⟩ := st i.to (m3 ▸ mem_append_left _ m) n
        exact any_eq_true.2 ⟨s, ms, by simp [f, cov_of g z0 sb cx.num h.la d2 eb e2 j (e ▸ pf t mt) ms f]⟩)
      (nb_of g h.la ok.mem fun _ j => sub.X (mem_flatMap.2 ⟨r, Option.mem_toList.2 p, mem_flatMap.2 ⟨_, Option.mem_toList.2 pi, mem_flatMap.2 ⟨bd, mem_filter.2 ⟨mb, beq_iff_eq.2 (tx.trans ei).symm⟩, j⟩⟩⟩)) fun e m n i j => by
        obtain ⟨r, j', rfl⟩ := mem_madeP j; exact co e m n r (notes_split.1 ▸ mem_append_left _ j')
    dsimp only [ρ, relOf] at hp hd vb t2 m1 m2 m3 m4 m5 tl li tot gp
    have pb : y.1.pub = out := by rw [Tx.pub, eb]; exact vb
    have lf := li _ _ (shows pk).1
    obtain ⟨rfl, lg⟩ := cons.inj lf
    obtain ⟨cl, mc, ex1⟩ := mem_map.1 (min?_mem (Option.mem_toList.1 (lg ▸ mem_singleton_self x1 :)))
    rw [← ex1] at tl; dsimp only at tl
    have := t2 cl mc; replace t1 := t1.imp_left (congrArg UInt64.toNat); rw [UInt64.toNat_zero] at t1; rw [m1] at hp; rw [hd] at tl
    have on := (G.F.ok ρ.t).on
    have pl := pressL_inv _ _ _ _ _ (on _) (press_inv ok.facts.2).1
    obtain ⟨Z, fz, _, pF, _, _, ep⟩ := pressK_iff.1 pk
    have tt := tot _ _ _ (ep ▸ mem_append_right _ (mem_append_right _ (.tail _ (.tail _ (.head _))))); dsimp only at tt
    obtain ⟨sp, su, -⟩ := (pressN_inv _ _ _ _ _ on pl.1).2.1 (Bool.or_eq_true_iff.2 (.inl (whole_shape (Table.dev_on Z (mem_of_find?_eq_some fz)) pF wh).1))
    cases l with
    | none =>
      cases ru
      have w := (Option.ite_none_right_eq_some.1 su).1; simp only [Bool.and_eq_true, beq_iff_eq] at w
      have o0 : out = 0 := by rw [← vb, ← hd, show q.hd.vbal = 0 from w.2]; rfl
      have ns := ((tied (w := ⟨[], [], [], 0, 0⟩) (L := ⟨0, 0, [], 0, [], []⟩) (x := ((0, false, ⟨0, 0, 0, [], []⟩), .z, 0)) h.lo G lc my eb).1 (hd ▸ w.1.1))
      have g0 : goneL S k c b y = [] := by rw [goneL, filter_filter]; exact filter_eq_nil_iff.2 fun i _ => by simp +contextual [hit, Tx.ins, ns]
      refine halves hp (lane_none ns) m3 (by simp at m4; omega) (by omega) ?_ (pb.trans m2) md fun _ t u => by cases tt.symm.trans u; rw [g0]; show _ + (0 : Int) ≤ _; omega
      rw [tl]; split <;> simp only [Option.map_none, Option.map_some, Option.toList_none, Option.toList_some, map_nil, map_cons, nil_append, cons_append, foldl_cons, foldl_nil, Int.toNat_natCast] <;> omega
    | some l =>
      obtain ⟨_, g', ⟨⟩⟩ := Option.map_eq_some_iff.1 ru; obtain ⟨u, j, rfl⟩ := Option.map_eq_some_iff.1 g'
      have w := (Option.ite_none_right_eq_some.1 su).1; simp only [Bool.and_eq_true, beq_iff_eq] at w
      have dg : (l.x.dig S.c).isSome := by
        have := pl.2.1 _ rfl; cases e : l.x.dig S.c; swap; rfl
        exact (this (by simp only [TransparentLane.reads, e, h.lo.builtLane.num.2, z0]; rfl)).elim
      obtain ⟨hl, ex, gl⟩ := lane eB rfl rfl j (fun _ i => m3 ▸ mem_append_right _ (by simpa using i)) fun w' L me =>
        (tied h.lo G lc my eb).2 (cs rfl).2 dg (hd ▸ w.1.1) _ (by rw [pb, ← vb, ← hd]; exact me)
      refine halves hp hl (m3.trans (congrArg _ (append_nil _))) (by simp at m4; omega) (by omega) ?_ (pb.trans m2) md fun _ t u => by cases tt.symm.trans u; simp only [Option.map_some, Option.getD_some]; omega
      rw [tl]; split <;> simp only [Option.map_none, Option.map_some, Option.toList_none, Option.toList_some, map_nil, map_cons, nil_append, cons_append, foldl_cons, foldl_nil, Int.toNat_natCast] <;> omega
  · obtain ⟨k1, u, mu, _, _, _, -, ln, m3, m2, m4, tl, tt⟩ := read1 k0 rd
    cases A <;> simp only [Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.filter_eq_some_iff] at dv
    any_goals first | (obtain ⟨_, _, rfl, _⟩ := dv; cases k1; done) | (obtain ⟨_, rfl, _⟩ := dv; cases k1) | (obtain ⟨_, _, _, _, _, _, rfl, _⟩ := dv; cases k1)
    rename_i cd en l
    obtain ⟨v, ⟨j, -⟩, rfl, -⟩ := dv; cases mu
    have hd : (l.x.head S.c).1 ≠ .z → (l.x.dig S.c).isSome ∧ ∃ y ∈ a.B, (l.x.head S.c).1 = .ofNat (hN S.net y.1 y.2) := fun n => by
      cases e : l.x.dig S.c with
      | none => exact (n (by simp only [Sec.head, e]; rfl)).elim
      | some w =>
        obtain ⟨mu, p, q⟩ := Option.bind_eq_some_iff.1 e; rw [h.lo.builtLane.h] at q
        exact ⟨rfl, _, (cs rfl).1 (mem_map_of_mem (Option.mem_toList.2 p)), by simp only [Sec.head, e, ← Option.some.inj (Option.ite_none_right_eq_some.1 q).2]; rfl⟩
    cases eb : y.1.body with
    | some bd =>
      obtain ⟨mb, ei⟩ := tx_bd mx eb
      have mc := m_call (fun _ j => d4 (mem_flatMap.2 ⟨bd, mb, mem_append_left _ (mem_append_left _ j)⟩) : mC S.o bd.toHd ⊆ a.D)
      exact (xp mc (hd fun e => let ⟨_, p, q⟩ := mc; g.nc.ne p (by rw [← q, z0, ← e]; exact (tx.trans ei).symm)).2 (tx.trans ei)).elim
    | none =>
      have pb : y.1.pub = 0 := by rw [Tx.pub, eb]; rfl
      obtain ⟨hl, ex, gl⟩ := lane eB rfl rfl j (m3 ▸ Subset.refl _) fun w' L me => lone h.lo G lc my eb (cs rfl).2 (hd fun e => nz (free_id h.lo G lc (suffix_refl _) mx eb) (tx.symm.trans e)).1 tx.symm (pb ▸ me)
      have g0 : goneP S k c b y = [] := filter_eq_nil_iff.2 fun i m z => by have := (mem_filter.1 m).2; simp [hit, eb, beq_iff_eq.1 z] at this
      exact halves (pool_none eb) hl m3 (by dsimp only at m4; omega) (by omega) (by dsimp only at tl; omega) (pb.trans m2.symm) md fun _ t u => by cases tt.symm.trans u; rw [g0]; exact Int.zero_add _ ▸ gl
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.page_at
