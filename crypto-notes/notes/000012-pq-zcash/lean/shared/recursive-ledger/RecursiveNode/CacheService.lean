import RecursiveNode.TiedNodes
import RecursiveNode.RowFrames
import RecursiveNode.PayStep
/-! The cache and the service below val, on one world per object: real BLAKE3 off the slices, anything on them. No object is asked to be filled twice. -/
set_option autoImplicit false
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory List
def Off (c : Cf) : Prop := ∀ t lf, lf ≠ 0x1b00000040 ∨ t = 0 → c t lf = realC t lf
def Fill (x : Ob) : Prop := ∃ (Lg : Calls) (c : Cf), Off c ∧ (∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) ∧ x.Sat Lg
section
variable {c : Cf} (o : Off c)
include o
theorem Off.cmp : cmpC c = cmpC realC := by funext n fl k p q; simp only [cmpC, o 0 _ (.inr rfl)]
theorem Off.on (I : Inst) : RealOn I.o c I.cv decW encW := ⟨I.real.1, I.real.2, o.cmp ▸ I.real.3, o.cmp ▸ I.real.4, I.real.5, I.real.6⟩
theorem Off.fv0 : fV c 0 = fV realC 0 := by funext l fl k p q; exact congrArg (fun c => (c k p q).1) (o 0 _ (.inr rfl))
theorem Off.fvl (t) {l fl} (a : l ≤ 64) (b : fl < 27) : fV c t l fl = fV realC t l fl := by
  funext k p q; unfold fV; rw [o _ _ (.inl fun h => ?_)]
  have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat] at this; omega
theorem Off.go (z n m) : ∀ j i s, go (fV c) z n m i j s = go (fV realC) z n m i j s
  | 0, _, _ => rfl
  | j + 1, i, s => by rw [FrameRows.go, FrameRows.go, Off.go z n m j, o.fvl _ (by omega) (by have := Bool.toNat_le (i % 16 == 0); have := Bool.toNat_le (j == 0); omega)]
theorem Off.kx : kx (fV c) = kx (fV realC) := by funext z k m y; simp only [FrameRows.kx, FrameRows.kh, o.fv0, o.go]
end
variable {x : Ob} {I : Inst} {R : Rel Ck} {p : Prog} {L : Lay} {D : Cs W4} {ns r bs : List Nat} {v : Vars W4 U Bool} {P : LedgerRules.ChainCircuits.Par} {E : Nat → W4} {d : Nat}
def Shows (x : Ob) (r : List Nat) (w : W4) : Prop := (grp (r.map x.2)).map decW = [w]
theorem shows {l : List Nat} {w q} (e : (grp (l.map x.2)).map decW = w :: q) : Shows x (l.take 4) w := by
  rw [Shows, map_take]; generalize map x.2 l = z at e
  exact match z, e with | _ :: _ :: _ :: _ :: _, e => congrArg ([·]) (cons.inj e).1
section
variable (s : Fill x)
include s
theorem Fill.frm (k : checkK x.1.g ns x.1.b x.1.cap x.1.p x.1.L = true) (l : 16 < x.1.g.n) : Frm x ns := by
  obtain ⟨_, _, o, hL, s⟩ := s
  have ⟨a, _, _, _, _, b, _, c⟩ := frame_rowsK hL s.1 s.2.1 s.2.2 k
  rw [o 0 _ (.inr rfl)] at b; rw [o.kx] at c; simp only [FrameRows.kh, o.fv0, o.go] at a
  rw [FrameRows.Frm, kx, ite_eq_right (by omega), Ob.Hit, show x.σ 0 = fun i => ev x.2 (x.1.L.var i) from funext fun i => by rw [Ob.σ, Nat.zero_add]]; exact ⟨a, b, c⟩
theorem Fill.leaf (hN : R.Natural) {Gs j gs} (k : R.checkCL I.cv Gs x.1.b x.1.cap j false p L gs = true) : let v := wit L decW x.2
    (∀ c ∈ R.cks (val I.o) v, c.2.ok = true) ∧ Shows x ((p.port.map (·.2)).take 4) (R.out (val I.o) v) := by
  obtain ⟨_, _, o, hL, s⟩ := s
  obtain ⟨_, _, ⟨a, rfl, rfl⟩, e, -⟩ := leaf_rows hL (o.on I) s.1 s.2.1 s.2.2 hN k
  exact ⟨a, shows e⟩
omit s in
/-- the glue is checked (checkX); its ports are the frame's, then r -/
def GX (I : Inst) (R : Rel Ck) (x : Ob) (bs r : List Nat) (v : Vars W4 U Bool) : Prop := ∃ ds es p L, R.checkX I.cv x.1.b x.1.cap bs ds es p L = true ∧ p.port.map (·.2) = x.1.F.take 8 ++ (x.1.F.drop 14).take 4 ++ r ∧ v = wit L decW x.2
theorem Fill.gx (f : Free I.o realC) (hN : R.Natural) (bit : ∀ c ∈ bs, Bit (x.2 c)) (g : GX I R x bs r v) (k : Frm x ns) (n : x.1.g.kids ≤ 2) :
    ∃ y, R.Holds I.o v y (decW (d4 (x.σ 0) 300) :: x.1.g.ks.map (fun o => decW (d4 (x.σ o) 6)) ++ (grp (r.map x.2)).map decW) := by
  obtain ⟨_, c, o, hL, s⟩ := s; obtain ⟨_, _, p, L, g, e, rfl⟩ := g
  have al : (grp ((p.port.map (·.2)).map x.2)).map decW = decW (d4 (x.σ 0) 300) :: x.1.g.ks.map (fun o => decW (d4 (x.σ o) 6)) ++ (grp (r.map x.2)).map decW := by
    rw [e, map_append, map_append, map_take, map_take, map_drop, k.2.2, Cfg.ks]
    match x.1.g.kids, n with | 0, _ | 1, _ | 2, _ => rfl
  obtain ⟨z, u, q⟩ := check_sat hL (extH I.o decW encW) s.1 s.2.1 g (tabX_holds s.1 s.2.2 bit)
  obtain ⟨a, -, b⟩ := hN (homX (ρ := L.env x.2 c (extH I.o decW encW)) (cv := I.cv) (o.on I) rfl (show Free I.o c by unfold Free; rw [o.cmp]; exact f)) vars
  refine ⟨_, ?_, rfl, ?_⟩ <;> rw [← wit_eq L x.2 c (extH I.o decW encW)]
  · rw [a]; simpa only [Rel.stmX, forall_mem_flatMap, forall_mem_map, zeros_iff (ρ := L.env x.2 c (extH I.o decW encW)) (o.on I)] using z
  · rw [b, ← al, ← q]; simp only [Rel.stmX, grp_flat, map_map]; rfl
omit s in
/-- the opening with whole words is checked on the columns r, then bs; its call is in D -/
def Opn (I : Inst) (t : Nat) (D : Cs W4) (x : Ob) (bs r : List Nat) : Prop := ∃ pc p L, (opnR t).checkC I.cv x.1.b x.1.cap pc p L = true ∧ pc.take 4 = r ∧ (∀ c ∈ bs, ∃ i < 8, pc[4 * (i + 1) + 1]? = some c) ∧
  let v := wit L decW x.2; (t, (if t = 1041 then [v.w 1, v.w 2, (val I.o).n (v.n 1)] else [v.w 1]) ++ (range 8).flatMap fun j => [v.w (10 + 12 * j), v.w (11 + 12 * j)]) ∈ D
theorem Fill.bits (nc : NC I.o.H (zero I.o) D) {t hr l} {ports : List (LedgerRules.ChainCircuits.Row W4 U Bool)} (h : Opn I t D x bs r) (n : (if t = 1041 then 3 else 1) = l.length) (b : (t, l ++ (wordsQuad (val I.o) hr ports).tail) ∈ D)
    (e : Shows x r (I.o.H t (l ++ (wordsQuad (val I.o) hr ports).tail))) : ∀ c ∈ bs, Bit (x.2 c) := fun z m => by
  obtain ⟨_, _, o, hL, s⟩ := s; obtain ⟨pc, p, L, c, rfl, f, a⟩ := h
  have r := (relC_sound hL (o.on I) s.1 s.2.1 s.2.2 (opn_nat t) c).2.2
  obtain ⟨i, lt, q⟩ := f z m
  obtain ⟨w, y, g⟩ := be_tie nc (by rw [← n]; split <;> rfl) a b (cons.inj ((shows r.symm).symm.trans e)).1 i lt
  have t := congrArg (·[i + 1]?) r
  simp only [opnR, getElem?_cons_succ, getElem?_map, getElem?_range lt, Option.map_some, g] at t
  obtain ⟨u, p, t⟩ := Option.map_eq_some_iff.1 t.symm
  have := grp_b _ _ p; rw [getElem?_map, q] at this
  have o := congrArg encW (t.trans (I.real.num ⟨w.1, ((val I.o).bits [y]).1, 0, 0⟩)); rw [I.real.ed, I.real.ed] at o
  rw [Option.some.inj this, o]; cases y; exacts [.inl rfl, .inr rfl]
omit s
variable (I P E D x) in
/-- hs, hv but for the child: r = columns of the file's word, u = the file's variables -/
def Bot (sv : Bool) (r : List Nat) (u : Vars W4 U Bool) : Prop := let t := if sv then 1042 else 1040; x.1.g.kids = 0 ∧ (t, (hR sv).port (val I.o) u) ∈ D ∧
  ∃ m bs v, GX I (hsR P E sv m) x bs r v ∧ Opn I t D x bs r ∧ (t, v.w 1 :: pws (val I.o) v) ∈ D ∧ HsC P D v I.o sv m
variable (I E D x) in
def Up : Prop := x.1.g.kids = 2 ∧ ∃ v, GX I (upR E) x [] [] v ∧ UpC D v I.o
variable (I P E D x) in
def Bd : Prop := x.1.g.kids = 1 ∧ ∃ m < 2 ^ 20, ∃ v, GX I (bdR E m) x [] [] v ∧ BdC P D E v I.o m
variable (f : Free I.o realC) (k : Frm x ns) (hE : ∀ k ≤ 8, CachedHistory.cw (val I.o) E k = emp I.o k)
include s f k hE
theorem Up.keeps (h : Up x I D E) : x.Keeps (CachedHistory.Der I.o P true d 5 D) := fun t => by
  obtain ⟨n, v, g, a, b, c, e, f', g', i, j⟩ := h
  obtain ⟨y, h⟩ := s.gx f (up_nat _) (bs := []) nofun g k (by omega)
  rw [Cfg.ks, n] at h t; have q := cons.inj (cons.inj h.2.2).2
  obtain ⟨z, u, w⟩ := up_step hE h (by rw [q.1]; exact t _ (.head _)) (by rw [(cons.inj q.2).1]; exact t _ (.tail _ (.head _))) a b c e f' g' i j
  exact (cons.inj u).1 ▸ w
theorem Bd.keeps (h : Bd x I D P E) : x.Keeps (CachedHistory.Der I.o P true d 5 D) := fun t => by
  obtain ⟨n, m, l, v, g, a, b, c, e, f'⟩ := h
  obtain ⟨y, h⟩ := s.gx f (bd_nat _ _) (bs := []) nofun g k (by omega)
  rw [Cfg.ks, n] at h t; have q := cons.inj (cons.inj h.2.2).2
  obtain ⟨z, u, w⟩ := bd_step hE l h (by rw [q.1]; exact t _ (.head _)) a b c e f'
  exact (cons.inj u).1 ▸ w
theorem Bot.keeps (hP : P.Ok) (nc : NC I.o.H (zero I.o) D) {sv u} (h : Bot x I D P E sv r u) (e : Shows x r ((hR sv).out (val I.o) u)) (kid : CachedHistory.Kid I.o P true d D (u.w 0) ((range 8).map (frow u)) sv) :
    x.Keeps (CachedHistory.Der I.o P true d 5 D) := fun _ => by
  obtain ⟨n, b, m, bs, v, g, op, a, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨y, h⟩ := s.gx f (hs_nat _ _ _ _) (s.bits nc (l := [u.w 0]) (hr := u.w 0) (ports := (range 8).map (frow u)) op (by cases sv <;> rfl) b e) g k (by omega)
  rw [Cfg.ks, n, e] at h
  have t := hs_tie I.num nc a b (cons.inj (cons.inj h.2.2).2).1
  obtain ⟨z, u, w⟩ := hs_step hP hE h (t.1 ▸ t.2 ▸ kid) a1 a2 a3 a4 a5
  exact (cons.inj u).1 ▸ w
end
/-- hs: file H and its rows on I, the glue on I.x -/
theorem Bot.hs (s : Fill x) (f : Free I.x.o realC) (k : Frm x ns) (hE : ∀ k ≤ 8, CachedHistory.cw (val I.x.o) E k = emp I.x.o k) (hP : P.Ok) (nc : NC I.x.o.H (zero I.o) D) {Gs j gs K rs}
    (b : Bot x I.x D P E false ((p.port.map (·.2)).take 4) (wit L decW x.2)) (a : (hR false).checkCL I.cv Gs x.1.b x.1.cap j false p L gs = true)
    (i : (cutQuad P false true d 8 K).inn I.o ((hR false).port (val I.o) (wit L decW x.2)) rs) (r : rowsC I.x.o d rs ⊆ D) : x.Keeps (CachedHistory.Der I.x.o P true d 5 D) :=
  b.keeps s f k hE hP nc (s.leaf (h_nat false) a).2 ⟨rs, (inn_x i).2 _ _ rfl rfl, r⟩
/-- downInj for a property T of roots -/
theorem keptF {T : W4 → Prop} {ka} {hs : List (Nat × (Nat → K))} (inj : ∀ a ∈ hs, ∀ b ∈ hs, kx (fV realC) 0 a.1 a.2 ka = kx (fV realC) 0 b.1 b.2 ka → d4 a.2 6 = d4 b.2 6) :
    ∀ l : List O2, (∀ y ∈ l, Frm y.1 y.2.1 ∧ y.1.1.g.ka = ka ∧ y.1.1.pub ∧ y.1.Keeps T ∧ ¬ y.1.Hit) → Links (l.map (·.1)) → heads2 l ⊆ hs →
    ∀ a ∈ hs, ∀ y ∈ l.map (·.1), kx (fV realC) 0 a.1 a.2 ka = d4 y.2 169 → T (decW (d4 a.2 6))
  | [], _, _, _ => fun _ _ _ => nofun
  | x :: l, g, k, h => by
    have h := append_subset.1 h; have ih := keptF inj l (forall_mem_cons.1 g).2 k.2 h.2
    obtain ⟨f, rfl, b, a, t⟩ := g x (.head _)
    refine fun z m => forall_mem_cons.2 ⟨fun e => ?_, ih z m⟩
    rw [inj z m _ (h.1 (.head _)) (e.trans f.1), f.2.1.resolve_right t]
    refine a fun o m => ?_
    have j := k.1 b; rw [Link, f.2.2] at j
    obtain ⟨y, u, e⟩ := j _ (ten_mem _ m)
    simp only [Leaf.D.l, cons_append, cons.injEq] at e
    exact ih _ (h.1 (.tail _ (mem_map_of_mem m))) y u (Leaf.D.ext e.1 e.2.1 e.2.2.1 e.2.2.2.1)
variable {sg lk rr : W4 → W4 → Bool} {a : Nat} {alg : U}
variable (I P D d x) in
/-- val: file O on I, the glue on I.x; i = the V input read off -/
def Vl (i : VIn W4 U Bool) : Prop := x.1.g.kids = 1 ∧ ∃ R j p L bs v, (oR P d R).checkCL I.cv [] x.1.b x.1.cap j false p L [] = true ∧ i = (cutQuad P false true d 8 R).inp (wit L decW x.2) ∧ let r := (p.port.map (·.2)).take 4
  GX I.x (valR P) x bs r v ∧ Opn I.x 1041 D x bs r ∧ ValC P D v I.x.o ∧ (1041, i.1.D (val I.o) :: i.1.anc :: (val I.o).n i.2.e :: (wordsQuad (val I.o) i.2.hr (i.2.hist.take 8)).tail) ∈ D
theorem Vl.app (s : Fill x) (f : Free I.x.o realC) (k : Frm x ns) (nc : NC I.x.o.H (zero I.o) D) (hP : P.Ok) (vt : P.vt.Nat) {i} (h : Vl x I D P d i) :
    App2 I P (outQuad P true d 8) sg lk rr a alg x [.baseStep (.v i.1 i.2)] ∧ (CachedHistory.Der I.x.o P true d 5 D (decW (d4 (x.σ 1000) 6)) → CachedHistory.Val I.x.o P true d 5 D i.1.anc i.2.e (i.2.hist.take 8)) := by
  obtain ⟨n, R, j, p, L, bs, v, c, rfl, g, op, u, b⟩ := h
  have ⟨a, w⟩ := s.leaf (o_nat vt) c
  obtain ⟨y, h⟩ := s.gx f (val_nat _) (s.bits (I := I.x) nc (l := [_, _, _]) op rfl b w) g k (by omega)
  rw [Cfg.ks, n, w] at h
  have q1 := cons.inj h.2.2; have q2 := cons.inj q1.2; have q3 := (cons.inj q2.2).1; have z := cons.inj (nc.args u.2.2.2 b q3).2
  exact ⟨one (q1.1.symm.trans (by rw [z.1, (cons.inj z.2).1]; rfl)) fun _ _ => Option.isSome_iff_exists.2 ⟨_, (R_v P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(VIn.shape_iff P _ _).2 (Tr.vin.unit_ofVars _ _), (live_ok P).1 a⟩))⟩,
    fun t => (val_tie (o := I.x.o) I.num nc u.2.2.2 b q3 (val_step hP h (by rw [q2.1]; exact t) u.1 u.2.1 u.2.2.1).2).2⟩
/-- pay_app2 on one world -/
theorem Fill.pay (s : Fill x) {m R Gs j gs} (k : Frm x ns) (vt : P.vt.Nat) (c : (cutQuad P false true d m R).R.checkCL I.cv Gs x.1.b x.1.cap j false p L gs = true) (f : (p.port.map (·.2)).take 4 = x.1.F.take 4) :
    let u := cutQuad P false true d m R; let v := wit L decW x.2; let i := u.inp v
    App2 I P (outQuad P true d m) sg lk rr a alg x [.baseStep (.v i.1 i.2)] ∧ ∀ rs, u.inn I.o (u.R.port (val I.o) v) rs → rowsC I.o d rs ⊆ D → CachedHistory.Kid I.o P true d D i.2.hr (i.2.hist.take m) false := by
  intro u v i
  have ⟨a, w⟩ := s.leaf (cutQuad_ok (o := I.o) vt).natural c
  rw [f, Shows, map_take, k.2.2] at w
  have sh : i.shape P u.out = true := (VIn.shape_iff P _ _).2 (Tr.vin.unit_ofVars _ _)
  refine ⟨one (cons.inj w).1 fun _ _ => Option.isSome_iff_exists.2 ⟨_, (R_v P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨sh, (live_ok P).1 a⟩))⟩, fun rs n z => ⟨rs, n.2 _ _ ?_ rfl, z⟩⟩
  simp only [VIn.shape, VWit.shape, u, cutQuad, hQuad, Bool.and_eq_true, beq_iff_eq, replicate_zero, append_nil] at sh
  have l : i.2.hist.length = m + P.C := by simpa using congrArg length sh.2.2
  rw [length_take]; omega
end CompiledCircuits.FrameRows
