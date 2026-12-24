import CellCircuit.CallRelationSpec
/-! Builders with worlds for assignments: the builder looks rows up and returns what they imply in every world. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Leaf
open TowerField RowChecker
def cp (f : T → K) (l : Lc) : Lc := l.map fun e => (e.1, kT (f e.2))
def split (r : RowChecker.Row) : List RowChecker.Row := if r.ps.all (fun p => cp T.c0 p.1 = p.1) then [T.c0, T.c1, T.c2].map fun f => ⟨r.ps.map fun p => (p.1, cp f p.2), cp f r.c⟩ else [r]
def raw (g : Glue) : List RowChecker.Row := ⟨[], []⟩ :: (g.mul.map (fun r => mulR r.1 r.2.1 r.2.2) ++ g.dot.map (fun r => ⟨r.1, r.2⟩) ++ g.lin.map fun l => ⟨[], l⟩)
/-- the K-components of all rows whose left factors lie in K, and every other row whole, normalised -/
def tableK (g : Glue) : Array RowChecker.Row := (((raw g).flatMap split).map normR).toArray
theorem split_holds (w) (r : RowChecker.Row) (h : r.Holds w) : ∀ s ∈ split r, s.Holds w := by
  intro s hs; unfold split at hs; split at hs
  · next a =>
    have k : ∀ ps : List (Lc × Lc), ps.all (fun p => cp T.c0 p.1 = p.1) → dotv w (ps.map fun p => (p.1, cp T.c0 p.2)) = kT (dotv w ps).c0 ∧
        dotv w (ps.map fun p => (p.1, cp T.c1 p.2)) = kT (dotv w ps).c1 ∧ dotv w (ps.map fun p => (p.1, cp T.c2 p.2)) = kT (dotv w ps).c2 := by
      intro ps; induction ps with
      | nil => intro _; exact ⟨rfl, rfl, rfl⟩
      | cons p l ih =>
        intro a; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at a
        have e : lcv w p.1 = kT (lcv w p.1).c0 := by conv_lhs => rw [← a.1]; exact (comps w p.1).1
        have c := comps w p.2
        simp only [List.map_cons, dotv, ih a.2]; unfold cp; rw [c.1, c.2.1, c.2.2, e]; simp [kT, fadd, fmul]
    have k := k _ a; have c := comps w r.c; unfold RowChecker.Row.Holds at h
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> unfold RowChecker.Row.Holds <;> simp only [k, h] <;> simp only [cp, c]
  · simp only [List.mem_singleton] at hs; exact hs ▸ h
theorem tableK_holds {g : Glue} {w} (h : g.Sat w) : ∀ r ∈ tableK g, r.Holds w := by
  intro r hr
  simp only [tableK, List.mem_toArray, List.mem_map, List.mem_flatMap] at hr
  obtain ⟨r, ⟨s, hs, hr⟩, rfl⟩ := hr
  rw [holds_norm]; refine split_holds w s ?_ r hr
  simp only [raw, List.mem_cons, List.mem_append, List.mem_map] at hs
  rcases hs with rfl | (⟨r, m, rfl⟩ | ⟨r, m, rfl⟩) | ⟨l, m, rfl⟩
  · rfl
  · exact (holds_mul ..).2 (h.1 r m)
  · exact h.2.2 r m
  · exact (h.2.1 l m).symm

structure Kv where
  c : K
  t : List (Nat × K)
deriving Inhabited
/-- an assignment and a world -/
structure Wv where
  f : Nat → K
  E : SealedCell.Env
  Q : SealedCell.Qy → Prop
  Lg : Calls
instance : CoeFun Wv fun _ => Nat → K := ⟨Wv.f⟩
instance : Coe Wv (Nat → K) := ⟨Wv.f⟩
def kmF (a b : K) : K := (kU ⟨a⟩ ⟨b⟩).toBitVec
@[csimp] theorem kmul_fast : @kmul = @kmF := by funext a b; exact (kU_eq ⟨a⟩ ⟨b⟩).symm
def evl (w : Wv) : List (Nat × K) → K
  | [] => 0
  | e :: l => kmul e.2 (w e.1) ^^^ evl w l
@[irreducible] def Kv.e (x : Kv) (w : Wv) : K := x.c ^^^ evl w x.t
def km (a b : K) : K := if a = 1 then b else (kU ⟨a⟩ ⟨b⟩).toBitVec
theorem km_eq (a b) : km a b = kmul a b := by unfold km; split; · next h => subst h; exact (one_kmul _).symm
                                              · exact kU_eq _ _
def ck (a : K) : Kv := ⟨a, []⟩
def vr (c : Nat) : Kv := ⟨0, [(c, 1)]⟩
instance : XorOp Kv := ⟨fun a b => ⟨a.c ^^^ b.c, a.t ++ b.t⟩⟩
def Kv.sc (x : Kv) (a : K) : Kv := ⟨km x.c a, x.t.map fun e => (e.1, km e.2 a)⟩
macro "kf" : tactic => `(tactic| (apply iK_inj; simp only [iK_xor, iK_mul, iK_zero, iK_one, BitVec.ofNat_eq_ofNat]))
@[simp] theorem e_ck (a w) : (ck a).e w = a := by unfold Kv.e; simp [ck, evl]
theorem e_vr (a w) : (vr a).e w = w a := by unfold Kv.e; simp [vr, evl]
@[simp] theorem e_xor (a b : Kv) (w) : (a ^^^ b).e w = a.e w ^^^ b.e w := by
  have : ∀ l m, evl w (l ++ m) = evl w l ^^^ evl w m := by intro l m; induction l <;> simp_all [evl, BitVec.xor_assoc]
  unfold Kv.e; show (a.c ^^^ b.c) ^^^ evl w (a.t ++ b.t) = _; rw [this]; kf; ring
@[simp] theorem e_sc (x : Kv) (a w) : (x.sc a).e w = kmul (x.e w) a := by
  have : ∀ l, evl w (l.map fun e => (e.1, km e.2 a)) = kmul (evl w l) a := by
    intro l; induction l with
    | nil => simp [evl]
    | cons e l ih => simp only [List.map_cons, evl, ih]; rw [km_eq]; kf; ring
  unfold Kv.e; simp only [Kv.sc, this]; rw [km_eq]; kf; ring
def D.e (x : D Kv) (w : Wv) : Dg := ⟨x.a.e w, x.b.e w, x.c.e w, x.d.e w⟩
def cd (x : Dg) : D Kv := ⟨ck x.a, ck x.b, ck x.c, ck x.d⟩
@[simp] theorem e_cd (x w) : (cd x).e w = x := by simp [cd, D.e]
def ev (w : Wv) (l : List Kv) : List K := l.map (·.e w)
@[simp] theorem ev_l (x : D Kv) (w) : ev w x.l = (x.e w).l := rfl
@[simp] theorem ev_app (w a b) : ev w (a ++ b) = ev w a ++ ev w b := List.map_append
@[simp] theorem ev_cons (w a b) : ev w (a :: b) = a.e w :: ev w b := rfl
@[simp] theorem ev_nil (w) : ev w [] = [] := rfl
@[simp] theorem ev_len (w a) : (ev w a).length = a.length := List.length_map _
@[simp] theorem ev_drop (w a n) : ev w (a.drop n) = (ev w a).drop n := List.map_drop
theorem ev_flat (w) (f : Nat → List Kv) (l : List Nat) : ev w (l.flatMap f) = l.flatMap fun i => ev w (f i) := List.map_flatMap

class Ctx where
  (o zb cap : Nat)
  R : Array RowChecker.Row
  cols : Array Nat
  find : RowChecker.Row → Nat
  P : Cell.Par
  key : String → Dg
  Γ : Gd
structure St where
  (i nh na : Nat)
  used : Array Bool
abbrev M := StateT St (Except String)
variable [X : Ctx]
def V (w : Wv) : Prop := w X.o = 1#64 ∧ (∀ b, X.zb ≤ b → b < X.cap → BK w.Lg (blk w b)) ∧ (∀ r ∈ X.R, r.Holds w) ∧ Law X.P X.key X.Γ w.Lg w.E w.Q
abbrev G (α : Type) (P : α → Wv → Prop) := M {a : α // ∀ w, V w → P a w}
abbrev C (P : Wv → Prop) := M (PLift (∀ w, V w → P w))
open Lean Elab Tactic Meta in
/-- intro w hw and specialise every fact of the form ∀ w, V w → _ -/
elab "sp" : tactic => do
  let (fs, g) ← (← getMainGoal).introN 2 [`w, `hw]
  let mut g := g
  for d in ← g.withContext getLCtx do
    if d.isImplementationDetail then continue
    if let .forallE _ _ (.forallE _ t _ _) _ := (← instantiateMVars d.type).headBeta then
      if t.isAppOf ``V then
        let e := mkApp2 d.toExpr (.fvar fs[0]!) (.fvar fs[1]!)
        let ty ← g.withContext do Core.betaReduce (← inferType e)
        let (_, g') ← (← g.assert d.userName ty e).intro1P
        g ← g'.tryClear d.fvarId
  replaceMainGoal [g]
  evalTactic (← `(tactic| try dsimp only at *))
def toL (x : Kv) : Lc := (X.o, kT x.c) :: x.t.map fun e => (e.1, kT e.2)
theorem lcv_toL {w} (h : V w) (x) : lcv w (toL x) = kT (x.e w) := by
  have : ∀ l : List (Nat × K), lcv w (l.map fun e => (e.1, kT e.2)) = kT (evl w l) := by
    intro l; induction l with
    | nil => rfl
    | cons e l ih => rw [List.map_cons, lcv_cons, ih, kT_mul, kT_add]; rfl
  unfold Kv.e; rw [toL, lcv_cons, this, kT_mul, kT_add, h.1, kmul_one]
def dot (w : Wv) : List (Kv × Kv) → K
  | [] => 0
  | p :: l => kmul (p.1.e w) (p.2.e w) ^^^ dot w l
def req (ps : List (Kv × Kv)) (c : Kv) : C fun w => dot w ps = c.e w := do
  let r := normR ⟨ps.map fun p => (toL p.1, toL p.2), toL c⟩
  let j := X.find r
  if h : X.R[j]? = some r then
    modify fun s => { s with used := s.used.setIfInBounds j true }
    pure ⟨fun w hw => by
      have := (holds_norm w _).1 (hw.2.2.1 r (Array.mem_of_getElem? h))
      unfold RowChecker.Row.Holds at this; rw [lcv_toL hw] at this; apply kT_inj; rw [← this]; clear this h
      induction ps with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons, dotv, dot, lcv_toL hw, ← ih, kT_mul, kT_add]⟩
  else let s ← get; throw s!"row missing at word {s.i} hash {s.nh} alu {s.na}"
omit X in theorem xz {a b : K} : a ^^^ b = 0#64 ↔ a = b := BitVec.xor_eq_zero_iff
def nw : M Kv := modifyGet fun s => (vr (X.cols.getD s.i 0), { s with i := s.i + 1 })
def nd : M (D Kv) := do let a ← nw; let b ← nw; let c ← nw; let d ← nw; pure ⟨a, b, c, d⟩
def eqk (a b : Kv) : C fun w => a.e w = b.e w := do let ⟨h⟩ ← req [] (a ^^^ b); pure ⟨by sp; simpa [dot, xz] using h.symm⟩
def enf (a b c : Kv) : C fun w => kmul (a.e w) (b.e w) = c.e w := do let ⟨h⟩ ← req [(a, b)] c; pure ⟨by sp; simpa [dot] using h⟩
def eqd (x y : D Kv) : C fun w => x.e w = y.e w := do
  let ⟨a⟩ ← eqk x.a y.a; let ⟨b⟩ ← eqk x.b y.b; let ⟨c⟩ ← eqk x.c y.c; let ⟨d⟩ ← eqk x.d y.d; pure ⟨by sp; simp [D.e, a, b, c, d]⟩
def mulk (a b : Kv) : G Kv fun r w => r.e w = kmul (a.e w) (b.e w) := do let r ← nw; let ⟨h⟩ ← enf a b r; pure ⟨r, by sp; exact h.symm⟩
def vd (n : Nat) : D Kv := ⟨vr n, vr (n+1), vr (n+2), vr (n+3)⟩
def okf (len fl : Nat) (c : K) : Bool := c.getLsbD 56 && c &&& 0xff000000ff == n64 (len + 2 ^ 32 * fl)
/-- one block: its output, and its cur words -/
def block (t ctl : Kv) (k p q : D Kv) : G (D Kv × D Kv) fun r w => (∀ len fl, okf len fl (ctl.e w) → ∃ hi, w.Lg (t.e w) (n64 (len + 2 ^ 32 * fl)) (k.e w) (p.e w) (q.e w) (r.1.e w) hi ∧ ((ctl.e w).getLsbD 63 → r.2.e w = hi)) ∧
    ∀ u < 12, (ctl.e w).getLsbD (57 + u / 2) → ((k.e w).l ++ (p.e w).l ++ (q.e w).l).getD u 0 = (r.2.e w).l.getD (u % 4) 0 := do
  let b ← modifyGet fun s => (s.nh, { s with nh := s.nh + 1 })
  if hb : X.zb ≤ b ∧ b < X.cap then
    let ⟨hk⟩ ← eqd (vd (256*b+176)) k; let ⟨hp⟩ ← eqd (vd (256*b+168)) p; let ⟨hq⟩ ← eqd (vd (256*b+172)) q
    let ⟨ht⟩ ← eqk (vr (256*b+166)) t; let ⟨hc⟩ ← eqk (vr (256*b+167)) ctl
    pure ⟨(vd (256*b+184), vd (256*b+180)), by
      sp; rw [← hk, ← hp, ← hq, ← ht, ← hc]; simp only [vd, D.e, e_vr, D.l]
      have s := hw.2.1 b hb.1 hb.2
      refine ⟨fun len fl hc => ?_, fun u hu x => ?_⟩
      · simp only [okf, Bool.and_eq_true, beq_iff_eq] at hc
        rw [← hc.2]; exact s.1 hc.1
      · have := (s.2.1 u hu x).symm
        interval_cases u <;> exact this⟩
  else throw "block"
def lD (m : List Kv) : D Kv := ⟨m.getD 0 (ck 0), m.getD 1 (ck 0), m.getD 2 (ck 0), m.getD 3 (ck 0)⟩
omit X in theorem e_lD (m w) : (lD m).e w = ofL (ev w m) := by
  have : ∀ i, (m.getD i (ck 0)).e w = (ev w m).getD i 0 := by intro i; simp only [ev, List.getD_eq_getElem?_getD, List.getElem?_map]; cases m[i]? <;> simp
  simp only [lD, D.e, ofL, this]
def cmpG (t : K) (len fl : Nat) (k : D Kv) (m : List Kv) : G (D Kv) fun r w => ∃ hi, C1 w.Lg t len fl (k.e w) (ev w m) (r.e w) hi := do
  let c := n64 (1 <<< 56 + fl <<< 32 + len)
  if hc : okf len fl c then
    let ⟨r, h⟩ ← block (ck t) (ck c) k (lD m) (lD (m.drop 4))
    pure ⟨r.1, by sp; obtain ⟨hi, a, -⟩ := h.1 len fl (by simpa using hc); rw [e_lD, e_lD, ev_drop, e_ck] at a; exact ⟨hi, a⟩⟩
  else throw "ctl"
def xofG (k : D Kv) (m : List Kv) : G (D Kv × D Kv) fun r w => C1 w.Lg 0 33 27 (k.e w) (ev w m) (r.1.e w) (r.2.e w) := do
  let ⟨r, h⟩ ← block (ck 0) (ck 0x8100001b00000021) k (lD m) (lD (m.drop 4))
  pure ⟨r, by sp; obtain ⟨hi, a, b⟩ := h.1 33 27 (by rw [e_ck]; decide); rw [e_lD, e_lD, ev_drop, e_ck, ← b (by rw [e_ck]; decide)] at a; exact a⟩
def krG (nb : Nat) : (n : Nat) → (f : Bool) → (c : D Kv) → (m : List Kv) → G (D Kv) fun r w => KR w.Lg nb n f (c.e w) (ev w m) (r.e w)
  | 0, f, c, m => cmpG 0 nb (26 + f.toNat) c m
  | n + 1, f, c, m => do
    let ⟨y, hy⟩ ← cmpG 0 64 (16 + f.toNat) c m; let ⟨r, h⟩ ← krG nb n false y (m.drop 8)
    pure ⟨r, by sp; obtain ⟨hi, a⟩ := hy; exact ⟨_, hi, a, by rwa [ev_drop] at h⟩⟩
/-- q was evaluated and has the value y -/
def Is (w : Wv) (q : SealedCell.Qy) (y : Dg) : Prop := w.Q q ∧ y = SealedCell.ev w.E q
def HG (d : String) (m : List Kv) : G (D Kv) fun r w => Is w (d, ev w m) (r.e w) :=
  if hd : d ∈ names ∧ m.length ≤ 128 then do
    let ⟨r, h⟩ ← krG (8 * (m.length - 8 * ((m.length - 1) / 8))) ((m.length - 1) / 8) true (cd (X.key d)) m
    pure ⟨r, by sp; exact hw.2.2.2.kh _ _ _ hd.1 (by simpa using hd.2) (by simpa only [KH1, ev_len, e_cd] using h)⟩
  else throw "name"
def alu (x y cin : Kv) : G (Kv × Kv × Kv) fun r w => r.2.2.e w = x.e w &&& y.e w ∧ ∀ c : Bool, cin.e w = bitK c →
    (r.1.e w).toNat = ((x.e w).toNat + (y.e w).toNat + c.toNat) % 2 ^ 64 ∧ r.2.1.e w = bitK (decide ((x.e w).toNat + (y.e w).toNat + c.toNat ≥ 2 ^ 64)) := do
  let b ← modifyGet fun s => (s.na, { s with na := s.na + 1 })
  if hb : X.zb ≤ b ∧ b < X.cap then
    let ⟨hx⟩ ← eqk (vr (256*b+188)) x; let ⟨hy⟩ ← eqk (vr (256*b+189)) y
    let co := vr (256*b+191) ^^^ cin.sc 2; let ⟨hc⟩ ← enf co co co
    pure ⟨(vr (256*b+188) ^^^ vr (256*b+189) ^^^ vr (256*b+190), co, vr (256*b+192)), by
      sp; rw [← hx, ← hy]; simp only [co, e_xor, e_sc, e_vr, kmul_idem] at hc ⊢
      obtain ⟨a1, a2, -, a4⟩ := (hw.2.1 b hb.1 hb.2).2.2
      simp only [blk, Block.cin] at a1 a2 a4
      refine ⟨a4, fun c e => ?_⟩; rw [e] at hc ⊢; rw [a1]
      have s : ∀ k a, w (256*b+191) ^^^ a = k → w (256*b+191) = k ^^^ a := fun k a x => by rw [← x, BitVec.xor_assoc]; simp
      have t : (w (256*b+191)).getLsbD 1 = c ∧ w (256*b+191) ^^^ kmul (bitK c) 2 = bitK ((w (256*b+191)).getLsbD 0) := by
        rcases hc with hc | hc <;> rw [s _ _ hc] <;> cases c <;> decide +kernel
      obtain ⟨rfl, t⟩ := t; refine ⟨?_, t.trans (congrArg bitK a2)⟩; cases (w (256*b+191)).getLsbD 1 <;> simp [BitVec.toNat_add]⟩
  else throw "alu"
omit X in theorem kmul_pow (x : K) (n : Nat) (hn : n < 64) (h : x.toNat < 2 ^ (64 - n)) : kmul x (.twoPow 64 n) = x <<< n := by
  induction n with
  | zero => exact (kmul_one x).trans (by simp)
  | succ n ih =>
    have t : ∀ n < 63, BitVec.twoPow 64 (n + 1) = xt (.twoPow 64 n) := by decide +kernel
    have u : ∀ a, kmul x (xt a) = xt (kmul x a) := fun a => iK_inj (by
      have := io_xt _ k2 (root_adj fK dvd_rfl); rw [iK_mul]; unfold iK; rw [this, this, io_mul _ k2 (root_adj fK dvd_rfl)]; ring)
    rw [t n (by omega), u, ih (by omega) (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))), xt]
    have : (x <<< n).getLsbD 63 = false := by
      rw [BitVec.getLsbD_shiftLeft, ← BitVec.testBit_toNat, Nat.testBit_lt_two_pow (by rwa [show 63 - n = 64 - (n + 1) by omega])]; simp
    rw [this, BitVec.shiftLeft_add]; simp
omit X in theorem mask_lt (x : K) (n : Nat) (m : K) (hm : ∀ i < 64, n ≤ i → m.getLsbD i) (h : x &&& m = 0) : x.toNat < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit; intro i hi; rw [BitVec.testBit_toNat]
  by_cases a : i < 64
  · have := congrArg (·.getLsbD i) h; simpa [hm i a hi] using this
  · exact BitVec.getLsbD_of_ge _ _ (by omega)
structure Bit where
  v : Kv
  b : Wv → Bool
  h : ∀ w, V w → v.e w = bitK (b w)
def asBit (v : Kv) : G Bit fun r _ => r.v = v := do
  let ⟨h⟩ ← enf v v v; pure ⟨⟨v, fun w => v.e w == 1, by sp; rcases (kmul_idem _).1 h with e | e <;> rw [e] <;> rfl⟩, fun _ _ => rfl⟩
def bit : M Bit := do let v ← nw; let ⟨b, _⟩ ← asBit v; pure b
def bz : Bit := ⟨ck 0, fun _ => false, fun _ _ => e_ck ..⟩
instance : Inhabited Bit := ⟨bz⟩
def Bit.not (a : Bit) : Bit := ⟨a.v ^^^ ck 1, fun w => !a.b w, fun w hw => by rw [e_xor, e_ck, a.h w hw]; cases a.b w <;> rfl⟩
def Bit.xor (a b : Bit) : Bit := ⟨a.v ^^^ b.v, fun w => a.b w ^^ b.b w, fun w hw => by rw [e_xor, a.h w hw, b.h w hw]; cases a.b w <;> cases b.b w <;> rfl⟩
@[simp] theorem not_b (a : Bit) (w) : a.not.b w = !a.b w := rfl
@[simp] theorem xor_b (a b : Bit) (w) : (a.xor b).b w = (a.b w ^^ b.b w) := rfl
@[simp] theorem bz_b (w) : bz.b w = false := rfl
def gate (b : Bit) (x : Kv) : G Kv fun r w => r.e w = if b.b w then x.e w else 0 := do
  let ⟨r, h⟩ ← mulk b.v x; pure ⟨r, by sp; rw [h, b.h w hw]; cases b.b w <;> simp [bitK]⟩
def gateIs (b : Bit) (x y : Kv) : C fun w => y.e w = if b.b w then x.e w else 0 := do
  let ⟨h⟩ ← enf b.v x y; pure ⟨by sp; rw [← h, b.h w hw]; cases b.b w <;> simp [bitK]⟩
def andB (a b : Bit) : G Bit fun r w => r.b w = (a.b w && b.b w) := do
  let ⟨r, h⟩ ← gate a b.v; pure ⟨⟨r, fun w => a.b w && b.b w, by sp; rw [h, b.h w hw]; cases a.b w <;> rfl⟩, fun _ _ => rfl⟩
def eqIf (g : Bit) (x y : Kv) : C fun w => g.b w → x.e w = y.e w := do
  let ⟨h⟩ ← gateIs g (x ^^^ y) (ck 0); pure ⟨by sp; intro a; simpa [a, xz] using h.symm⟩
def nand (a b : Bit) : C fun w => a.b w → b.b w = false := do
  let ⟨h⟩ ← eqIf a b.v (ck 0); pure ⟨by sp; intro x; have := h x; rw [b.h w hw, e_ck] at this; revert this; cases b.b w <;> decide⟩
def imp (a b : Bit) : C fun w => a.b w → b.b w := do let ⟨h⟩ ← nand a b.not; pure ⟨by sp; simpa using h⟩
def isB (a : Bit) (c : Bool) : C fun w => a.b w = c := do
  let ⟨h⟩ ← eqk a.v (ck (bitK c)); pure ⟨by sp; rw [a.h w hw, e_ck] at h; revert h; cases a.b w <;> cases c <;> decide⟩
def eqIfD (g : Bit) (x y : D Kv) : C fun w => g.b w → x.e w = y.e w := do
  let ⟨a⟩ ← eqIf g x.a y.a; let ⟨b⟩ ← eqIf g x.b y.b; let ⟨c⟩ ← eqIf g x.c y.c; let ⟨d⟩ ← eqIf g x.d y.d
  pure ⟨by sp; intro e; exact D.ext (a e) (b e) (c e) (d e)⟩
def selk (b : Bit) (x y : Kv) : G Kv fun r w => r.e w = if b.b w then y.e w else x.e w := do
  let ⟨m, h⟩ ← gate b (x ^^^ y); pure ⟨m ^^^ x, by sp; rw [e_xor, h]; cases b.b w <;> simp; kf; ring_nf; simp [k2]⟩
def andc (x : Kv) (m : K) : G Kv fun r w => r.e w = x.e w &&& m := do let ⟨r, h⟩ ← alu x (ck m) (ck 0); pure ⟨r.2.2, by sp; simpa using h.1⟩
def below (x : Kv) (n : Nat) : C fun w => (x.e w).toNat < 2 ^ n := do
  let ⟨e, he⟩ ← andc x (BitVec.allOnes 64 <<< n); let ⟨h⟩ ← eqk e (ck 0)
  pure ⟨by sp; exact mask_lt _ n (BitVec.allOnes 64 <<< n) (fun i a b => by rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]; simp; omega) (by rw [← he, h, e_ck])⟩
def zi (x : Kv) (w : Wv) : Int := (x.e w).toNat
def add (x y : Kv) : G Kv fun r w => zi r w = (zi x w + zi y w) % 2 ^ 64 := do
  let ⟨r, h⟩ ← alu x y (ck 0); pure ⟨r.1, by sp; have := (h.2 false (e_ck ..)).1; simp only [zi, Bool.toNat_false] at *; omega⟩
def carry (x y : Kv) (c : Bit) : G (Kv × Bit) fun r w => zi r.1 w = (zi x w - zi y w - 1 + (c.b w).toNat) % 2 ^ 64 ∧ (r.2.b w = true ↔ zi x w + (c.b w).toNat > zi y w) := do
  let ⟨r, h⟩ ← alu x (y ^^^ ck (.allOnes 64)) c.v
  pure ⟨(r.1, ⟨r.2.1, _, fun w hw => ((h w hw).2 _ (c.h w hw)).2⟩), by
    sp; have := (h.2 _ (c.h w hw)).1; have := (y.e w).isLt
    simp only [zi, e_xor, e_ck, BitVec.xor_allOnes, BitVec.toNat_not, decide_eq_true_eq] at *; omega⟩
def b1 : Bit := ⟨ck 1, fun _ => true, fun _ _ => e_ck ..⟩
def sub (x y : Kv) : G Kv fun r w => zi r w = (zi x w - zi y w) % 2 ^ 64 := do
  let ⟨r, h⟩ ← carry x y b1; pure ⟨r.1, by sp; have := h.1; simp only [b1, Bool.toNat_true] at this; omega⟩
def lt (x y : Kv) : G Bit fun r w => r.b w = decide (x.e w < y.e w) := do
  let ⟨r, h⟩ ← carry x y b1
  pure ⟨r.2.not, by sp; have := h.2; simp only [b1, Bool.toNat_true, zi, not_b, BitVec.lt_def] at *; revert this; cases r.2.b w <;> simp <;> omega⟩
def upd {α} (g : Nat → α) (n : Nat) (a : α) : Nat → α := fun i => if i = n then a else g i
/-- a loop with an invariant on the state and a record of every state -/
def trace {α} (R : Nat → α → α → Wv → Prop) (a : α) (f : ∀ i, (x : α) → G α (R i x)) : (n : Nat) → G (Nat → α) fun g w => g 0 = a ∧ ∀ i < n, R i (g i) (g (i + 1)) w
  | 0 => pure ⟨fun _ => a, fun _ _ => ⟨rfl, by simp⟩⟩
  | n+1 => do
    let ⟨g, hg⟩ ← trace R a f n; let ⟨y, hy⟩ ← f n (g n)
    pure ⟨upd g (n + 1) y, by
      sp; refine ⟨hg.1, fun i hi => ?_⟩; unfold upd; rw [if_neg (by omega)]
      split
      · next e => obtain rfl : i = n := by omega
                  exact hy
      · exact hg.2 i (by omega)⟩
def each {α} [Inhabited α] (R : Nat → α → Wv → Prop) (f : ∀ i, G α (R i)) (n : Nat) : G (Nat → α) fun g w => ∀ i < n, R i (g i) w := do
  let ⟨g, h⟩ ← trace (fun i _ y => R i y) default (fun i _ => f i) n; pure ⟨fun i => g (i + 1), by sp; exact h.2⟩
def allC (R : Nat → Wv → Prop) (f : ∀ i, C (R i)) (n : Nat) : C fun w => ∀ i < n, R i w := do
  let ⟨_, h⟩ ← each (α := Unit) (fun i _ => R i) (fun i => do let ⟨h⟩ ← f i; pure ⟨(), h⟩) n; pure ⟨h⟩
def renL (ρ : Nat → Nat) (l : Lc) : Lc := l.map fun e => (ρ e.1, e.2)
def ren (ρ : Nat → Nat) (r : RowChecker.Row) : RowChecker.Row := ⟨r.ps.map fun p => (renL ρ p.1, renL ρ p.2), renL ρ r.c⟩
omit X in theorem ren_holds (ρ) (w : Nat → K) (r) : (ren ρ r).Holds w ↔ r.Holds (fun c => w (ρ c)) := by
  have a : ∀ l, lcv w (renL ρ l) = lcv (fun c => w (ρ c)) l := by intro l; induction l with
    | nil => rfl
    | cons e l ih => simp only [renL, List.map_cons, lcv] at *; rw [ih]
  have b : ∀ ps : List (Lc × Lc), dotv w (ps.map fun p => (renL ρ p.1, renL ρ p.2)) = dotv (fun c => w (ρ c)) ps := by intro l; induction l with
    | nil => rfl
    | cons e l ih => simp only [List.map_cons, dotv, a, ih]
  unfold RowChecker.Row.Holds ren; rw [a, b]
omit X in theorem sc_nat (x : K) (n) (hn : n < 64) (h : x.toNat < 2 ^ (64 - n)) : (kmul x (.twoPow 64 n)).toNat = x.toNat * 2 ^ n := by
  rw [kmul_pow x n hn h, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt
  calc _ < 2 ^ (64 - n) * 2 ^ n := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
omit X in theorem n64_of (x : K) (n) (h : x.toNat = n) : x = n64 n := by subst h; simp
omit X in theorem xadd (a b k : Nat) (h : a < 2 ^ k) : a ^^^ b * 2 ^ k = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.add_comm, Nat.testBit_xor, Nat.testBit_mul_two_pow, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ h]
  by_cases c : i < k
  · simp [c, Nat.not_le.2 c]
  · simp [c, Nat.not_lt.1 c, Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (Nat.not_lt.1 c)))]
def vrd (x : D Nat) : D Kv := ⟨vr x.a, vr x.b, vr x.c, vr x.d⟩
def gadG (ak msg : D Nat) : G (Nat → Nat) fun ρ w => X.Γ.Sat (BK w.Lg) ((vrd ak).e w) ((vrd msg).e w) (fun c => w (ρ c)) := do
  let (i, nh, na) ← modifyGet fun s => ((s.i, s.nh, s.na), { s with i := s.i + X.Γ.nw, nh := s.nh + X.Γ.nh, na := s.na + X.Γ.na })
  let ρ := fun c => if c < 256 then (X.o :: ak.l ++ msg.l).getD c 0 else if c < 2 ^ 24 then 256 * ((if c % 256 < 188 then nh else na) + c / 256 - 1) + c % 256 else X.cols.getD (i + c - 2 ^ 24) 0
  let rs := X.Γ.rows.map fun r => let r := normR (ren ρ r); (r, X.find r)
  if h : (X.zb ≤ nh ∧ nh + X.Γ.nh ≤ X.cap ∧ X.zb ≤ na ∧ na + X.Γ.na ≤ X.cap ∧ X.cap < 65535) ∧ rs.all fun p => X.R[p.2]? = some p.1 then
    modify fun s => { s with used := rs.foldl (fun u p => u.setIfInBounds p.2 true) s.used }
    pure ⟨ρ, fun w hw => ⟨hw.1, by simp [ρ, vrd, D.e, D.l, e_vr], by simp [ρ, vrd, D.e, D.l, e_vr],
      fun k hk => ⟨_, hw.2.1 (nh + k) (by omega) (by omega), fun j hj => by
        simp only [ρ, blk]; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]; congr 1; omega⟩,
      fun k hk => ⟨_, hw.2.1 (na + k) (by omega) (by omega), fun j hj hj' => by
        simp only [ρ, blk]; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]; congr 1; omega⟩,
      fun r hr => by
        have := List.all_eq_true.1 h.2 _ (List.mem_map_of_mem (f := fun r => let r := normR (ren ρ r); (r, X.find r)) hr)
        exact (ren_holds ..).1 ((holds_norm w _).1 (hw.2.2.1 _ (Array.mem_of_getElem? (of_decide_eq_true this))))⟩⟩
  else throw s!"gadget rows missing: {(rs.filter fun p => X.R[p.2]? ≠ some p.1).length}"
abbrev nn (x : Kv) (w : Wv) : Nat := (x.e w).toNat
def ltN (x y : Kv) : G Bit fun r w => r.b w = decide (nn x w < nn y w) := do let ⟨r, h⟩ ← lt x y; pure ⟨r, by sp; simpa only [BitVec.lt_def] using h⟩
def isGe (x y : Kv) : C fun w => nn y w ≤ nn x w := do let ⟨r, h⟩ ← ltN x y; let ⟨e⟩ ← isB r false; pure ⟨by sp; simpa [h] using e⟩
def geIf (g : Bit) (x y : Kv) : C fun w => g.b w → nn y w ≤ nn x w := do let ⟨r, h⟩ ← ltN x y; let ⟨e⟩ ← nand g r; pure ⟨by sp; intro a; simpa [h] using e a⟩
def zeroOr (g : Kv) (x y : D Kv) : C fun w => g.e w = 0 ∨ x.e w = y.e w := do
  let ⟨a⟩ ← enf g (x.a ^^^ y.a) (ck 0); let ⟨b⟩ ← enf g (x.b ^^^ y.b) (ck 0); let ⟨c⟩ ← enf g (x.c ^^^ y.c) (ck 0); let ⟨d⟩ ← enf g (x.d ^^^ y.d) (ck 0)
  pure ⟨by
    sp; simp only [e_ck, e_xor, BitVec.ofNat_eq_ofNat, kmul_eq_zero, xz] at *; by_cases z : g.e w = 0#64
    · exact .inl z
    · exact .inr (D.ext (a.resolve_left z) (b.resolve_left z) (c.resolve_left z) (d.resolve_left z))⟩
omit X in theorem kh_pair {Lg : Calls} {k p q r hi} (c : Lg 0 (n64 (64 + 2 ^ 32 * 27)) k p q r hi) : KH1 Lg k (p.l ++ q.l) r := by
  rw [KH1, show (p.l ++ q.l).length = 8 from rfl]; exact ⟨hi, c⟩
/-- one binary level under a constant key: bit, sibling, node -/
def binG (d : String) (cur : D Kv) : G (Bit × (Wv → Dg) × D Kv) fun r w => Is w (SealedCell.pairQ d (r.1.b w) (cur.e w) (r.2.1 w)) (r.2.2.e w) :=
  if hd : d ∈ names then do
    let b ← bit; let p ← nd; let q ← nd
    let ⟨r, h⟩ ← block (ck 0) (ck 0x100001b00000040 ^^^ (ck 12 ^^^ b.v.sc 60).sc 0x200000000000000) (cd (X.key d)) p q
    let ⟨hc⟩ ← eqd r.2 cur
    pure ⟨(b, fun w => if b.b w then p.e w else q.e w, r.1), by
      sp; simp only [e_xor, e_sc, e_ck, e_cd, b.h w hw, hc] at h
      have a : ∀ b : Bool, let c : K := 0x100001b00000040 ^^^ kmul (12 ^^^ kmul (bitK b) 60) 0x200000000000000
        okf 64 27 c ∧ ∀ u < 4, c.getLsbD (57 + (4 + 4 * b.toNat + u) / 2) = true := by decide +kernel
      obtain ⟨hi, c, -⟩ := h.1 _ _ (a _).1
      have k := hw.2.2.2.kh d ((p.e w).l ++ (q.e w).l) _ hd (by simp [D.l]) (kh_pair c)
      have s := fun u (hu : u < 4) => h.2 _ (by have := (b.b w).toNat_le; omega) ((a _).2 u hu)
      revert s; cases b.b w <;> intro s <;>
        (have e := D.ext (s 0 (by omega)) (s 1 (by omega)) (s 2 (by omega)) (s 3 (by omega)) (y := cur.e w); rw [← e]; exact k)⟩
  else throw "name"
abbrev MK := D Kv × D Kv × D Kv
def MK.l (s : MK) : List Kv := s.1.l ++ s.2.1.l ++ s.2.2.l
def MK.e (s : MK) (w : Wv) : Cell.Mask := (s.1.e w, s.2.1.e w, s.2.2.e w)
def nm : M MK := do let a ← nd; let b ← nd; let c ← nd; pure (a, b, c)
def hankK (P : Cell.Par) (q : Nat) : List Kv → Kv
  | [] => ck 0
  | x :: s => x.sc (P.a q) ^^^ hankK P (q + 1) s
omit X in theorem e_hank (P w) (s : List Kv) : ∀ q, (hankK P q s).e w = Cell.hank P q (ev w s) := by
  induction s with
  | nil => intro q; exact e_ck ..
  | cons x s ih => intro q; rw [hankK, ev_cons, Cell.hank, e_xor, e_sc, ih]; congr 1; kf; ring
/-- y = the four fresh first words -/
def comG (d : String) (m y : D Kv) (s : MK) : G (D Kv) fun r w => Is w (SealedCell.comQ w.E d (m.e w) (s.e w)) (r.e w) := do
  let ⟨r, h⟩ ← HG d (y.l ++ s.l)
  let ⟨t⟩ ← eqd ⟨m.a ^^^ hankK X.P 0 s.l, m.b ^^^ hankK X.P 1 s.l, m.c ^^^ hankK X.P 2 s.l, m.d ^^^ hankK X.P 3 s.l⟩ y
  pure ⟨r, by sp; rw [ev_app, ev_l, ← t] at h; rw [SealedCell.comQ, hw.2.2.2.T]; simp only [D.e, e_xor, e_hank] at h ⊢; exact h⟩
def comN (d : String) (m : D Kv) : G (D Kv × MK) fun r w => Is w (SealedCell.comQ w.E d (m.e w) (r.2.e w)) (r.1.e w) := do
  let y ← nd; let s ← nm; let ⟨r, h⟩ ← comG d m y s; pure ⟨(r, s), h⟩
/-- wired mask: the tie reads the blocks' own input words -/
def comW (d : String) (m : D Kv) (s : MK) : G (D Kv) fun r w => Is w (SealedCell.comQ w.E d (m.e w) (s.e w)) (r.e w) := do
  let y ← nd; let b := (← get).nh; let t : MK := (vd (256*b+172), vd (256*b+424), vd (256*b+428))
  let ⟨a1⟩ ← eqd t.1 s.1; let ⟨a2⟩ ← eqd t.2.1 s.2.1; let ⟨a3⟩ ← eqd t.2.2 s.2.2; let ⟨r, h⟩ ← comG d m y t
  pure ⟨r, fun w hw => by beta_reduce at *; have := h w hw; rw [MK.e, a1 w hw, a2 w hw, a3 w hw] at this; exact this⟩
def com2G (d : String) (m : List Kv) : G (D Kv × MK) fun r w => SealedCell.All w.Q (SealedCell.com2Q w.E d (ev w m) (r.2.e w)) ∧ r.1.e w = SealedCell.ev w.E (SealedCell.com2 w.E d (ev w m) (r.2.e w)) := do
  let ⟨a, ha⟩ ← HG d m; let ⟨r, h⟩ ← comN d a
  pure ⟨r, by sp; rw [ha.2] at h; exact ⟨List.forall_mem_cons.2 ⟨h.1, List.forall_mem_singleton.2 ha.1⟩, h.2⟩⟩
def xorK (x y : D Kv) : D Kv := ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d⟩
omit X in theorem e_xorK (x y w) : (xorK x y).e w = Cell.xorD (x.e w) (y.e w) := by simp only [xorK, Cell.xorD, D.e, e_xor]
def nfmG (nk rcm bl lam : D Kv) : G MK fun r w => r.e w = w.E.nfm (nk.e w) (rcm.e w) (bl.e w) (lam.e w) := do
  let ⟨k0, h0⟩ ← cmpG 0 33 27 nk (lam.l ++ [ck 0]); let ⟨k1, h1⟩ ← cmpG 0 33 27 rcm (lam.l ++ [ck 1]); let ⟨k2, h2⟩ ← cmpG 0 33 27 bl (lam.l ++ [ck 2])
  let ⟨a, ha⟩ ← xofG (xorK (xorK k0 k1) k2) (lam.l ++ [ck 3]); let ⟨b, hb⟩ ← cmpG 1 33 27 (xorK (xorK k0 k1) k2) (lam.l ++ [ck 3])
  pure ⟨(a.1, a.2, b), by sp; simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, e_xorK] at *; exact hw.2.2.2.nf _ _ _ _ _ ⟨_, _, _, h0, h1, h2, ha, hb⟩⟩
def jump (j : Nat × Nat × Nat) : M Unit := modify fun s => { s with i := j.1, nh := j.2.1, na := j.2.2 }
/-- selection: fresh outputs -/
def self (b : Bit) (x y : Kv) : G Kv fun r w => r.e w = if b.b w then y.e w else x.e w := do
  let m ← nw; let ⟨h⟩ ← gateIs b (x ^^^ y) (m ^^^ x)
  pure ⟨m, by
    sp; simp only [e_xor] at h; revert h; cases b.b w <;> simp [xz]
    intro h; rw [BitVec.xor_comm] at h; simpa using h⟩
def selD (g : Bit) (x y : D Kv) : G (D Kv) fun r w => r.e w = if g.b w then y.e w else x.e w := do
  let ⟨a, ha⟩ ← self g x.a y.a; let ⟨b, hb⟩ ← self g x.b y.b; let ⟨c, hc⟩ ← self g x.c y.c; let ⟨d, hd⟩ ← self g x.d y.d
  pure ⟨⟨a, b, c, d⟩, by sp; simp only [D.e, ha, hb, hc, hd]; cases g.b w <;> rfl⟩
def climbK (d : Nat → String) (leaf : D Kv) : (n : Nat) → G (D Kv × List Bit × (Wv → List (Bool × Dg))) fun r w => (r.2.2 w).map (·.1) = r.2.1.map (·.b w) ∧ (r.2.2 w).length = n ∧
    ∀ t, SealedCell.climb w.E d (leaf.e w) (fun l => (r.2.2 w ++ t).getD l default) n = r.1.e w ∧ SealedCell.All w.Q (SealedCell.climbQ w.E d (leaf.e w) (fun l => (r.2.2 w ++ t).getD l default) n)
  | 0 => pure ⟨(leaf, [], fun _ => []), fun _ _ => ⟨rfl, rfl, fun _ => ⟨rfl, nofun⟩⟩⟩
  | n+1 => do
    let ⟨x, hx⟩ ← climbK d leaf n; let ⟨y, hy⟩ ← binG (d n) x.1
    pure ⟨(y.2.2, x.2.1 ++ [y.1], fun w => x.2.2 w ++ [(y.1.b w, y.2.1 w)]), by
      sp; refine ⟨by simp [hx.1], by simp [hx.2.1], fun t => ?_⟩
      have e : (x.2.2 w ++ ([(y.1.b w, y.2.1 w)] ++ t)).getD n default = (y.1.b w, y.2.1 w) := by rw [← hx.2.1]; simp
      rw [SealedCell.climb, SealedCell.climbQ, List.range_succ, List.map_append, List.append_assoc, List.map_singleton, (hx.2.2 _).1, e]
      exact ⟨hy.2.symm, List.forall_mem_append.2 ⟨(hx.2.2 _).2, List.forall_mem_singleton.2 hy.1⟩⟩⟩
end Leaf
