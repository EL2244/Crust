import RecursiveVerifier.NativeCheckRun
import RecursiveVerifier.RowsToNode
import RecursiveVerifier.AllTranscriptsDecode
/-! THE JOIN, one step: the native check names an accepted object; the step opens it to rows; rows give accepted children of lower rank, or a bad event on listed calls. -/
set_option linter.deprecated false
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField RecursiveVerifier.Tag ProductDecider
open Leaf hiding Out
open TowerProofs.Rows (In Out)
/-- the id table: key, block data, compiled circuits, texts, shape of each id and of its children, advice -/
structure Rg where
  key : DD
  ka : Dg
  k : ByteArray
  C : ℕ → ByteArray
  ids : List ℕ
  nd : ℕ → Nd
  (sy ky : ℕ → Fin 3)
  (nb ib : ℕ)
  cap : ℕ → ℕ
  p : ℕ → Prog
  L : ℕ → CompiledCircuits.Lay
  dm : Fin 3 → Fin 256
  di : Function.Injective dm
  fo : ℕ → Tag.Fo
  fk : ∀ i, (fo i).ok
/-- a name: height, header words, their digest, the calls that are shown with it -/
structure Nm where
  t : ℕ
  m : ℕ → K
  d : DD
  cl : List (In × Out)
/-- an object: height, id, words -/
structure Ob where
  (t id : ℕ)
  w : ℕ → K
def Nm.id (n : Nm) : ℕ := (n.m 0).toNat
def Nm.rk (n : Nm) : ℕ := (n.m 1).toNat
def Nm.x (n : Nm) : List K := 1 :: n.d.l ++ [n.m 0, n.m 1, 0]
def Fn (D : Finset (In × TowerProofs.ChildLayoutSteps.Cell)) : Prop := ∀ z c c', (z, c) ∈ D → (z, c') ∈ D → c = c'
theorem ever_log {Qy Ent α} {I : TowerProofs.Ideal Qy Ent} {P ω} (A : TowerProofs.OP Qy Ent α) : ∀ D, P (I.log ω A D) → I.Ever P ω A D := by induction A with | ret => exact fun _ => id | ask q k i => exact fun _ h => .inr (i _ _ h)
theorem rare_fn {xo Q b} {P : Finset (In × TowerProofs.ChildLayoutSteps.Cell) → Prop} (h : (bun xo).ideal.Rare (¬ P ·) ∅ Q b) : (bun xo).ideal.Rare (fun D => ¬ (P D ∧ Fn D)) ∅ Q b := TowerProofs.Ideal.rare _ (fun _ => id) fun A a =>
  (TowerProofs.Ideal.PrC_mono _ fun ω _ e => ever_log A _ fun p => e ⟨p, have g := (bun xo).ideal.log_gr ω A ∅ fun _ m => (Finset.notMem_empty _ m).elim; fun _ _ _ m m' => (g _ m).symm.trans (g _ m')⟩).trans (h _ A a)
theorem V2_cg {ρ S mb A B f q v} (e : ∀ i < 32, A i = B i) (h : V2 ρ S mb A f q v) : V2 ρ S mb B f q v := h.trans (congrArg _ (funext fun _ => Finset.sum_congr rfl fun i m => by rw [e i (Finset.mem_range.1 m)]))
namespace Rg
variable (R : Rg) (x : Ob) (n : Nm)
/-- closed tests on the byte arrays -/
def Ok : Prop := kOk R.k = true ∧ LedgerRules.BackendDecider.blkEq R.k = true ∧ 12 ≤ R.nb ∧ (∀ i, 0 < i → i < 2 ^ R.ib → ∃ zb nb, nb ≤ R.nb ∧ cOk (R.C i) zb nb = true) ∧ ∀ i ∈ R.ids, let N := R.nd i; let s := RecursiveVerifier.sp (R.sy i)
  (N.id = i ∧ N.ka = R.ka ∧ N.nb = R.nb ∧ N.ib = R.ib) ∧ check N (R.C i) (R.cap i) (R.p i) (R.L i) = true ∧ cOk (R.C i) s.zb s.nb = true ∧ R.cap i + s.zb ≤ 2 ^ s.nb ∧
  N.Ok (RecursiveVerifier.sp (R.ky i)) (R.dm (R.ky i)) (R.fo i) ∧ ∀ c ∈ N.kids, ∀ j ∈ c.1, j ∈ R.ids ∧ R.sy j = R.ky i ∧ 0 < j
def pt : ℕ := R.nb + 2 + R.nb + 8 + (5 + R.ib)
def F (y : Fin 3) (x : List K) : ByteArray := if (x.getD 5 0).toNat ∈ R.ids ∧ R.sy (x.getD 5 0).toNat = y then R.C (x.getD 5 0).toNat else .empty
noncomputable def M : ℕ → FF := Mx (R.nb + 2) R.nb (Mt R.k R.C)
noncomputable def V (y : Fin 3) := (RecursiveVerifier.sp y).VL (kr R.k) fun x => Gm (R.F y x)
/-- accepted on the calls shown, both claims and the accumulator true -/
def Acc : Prop := (∀ c ∈ n.cl, ∃ u, c = io realC u) ∧ n.id ∈ R.ids ∧ .of n.m 2 = R.key ∧ (Tag.kh7 1 (10 + 3 * (R.pt + 1)) (cD R.ka) n.m).Runs (· ∈ n.cl) n.d ∧ Dec R.pt R.M n.m ∧
  ∃ (h : n.rk < 256) (e : List K), (lay R.dm R.di h R.key).Acc (· ∈ n.cl) (R.sy n.id) (R.V (R.sy n.id)) (n.x, e)
/-- words that satisfy the rows of the file of n's id, with n's statement -/
def Opens : Prop := x.t = n.t ∧ x.id = n.id ∧ (∀ j < 8, x.w (168 + j) = n.x.getD j 0) ∧ (∀ j < R.cap x.id, BK RealLg (RowChecker.blk x.w j)) ∧ (glueC (R.C x.id)).Sat x.w
def ρ : Env := (R.L x.id).env x.w realC fun _ _ => []
/-- the real calls that the rows hold for owner o -/
def own (o : ℕ) : List (In × Out) := ((run (R.nd x.id)).2.c.filter (·.1 = o)).map fun c => io realC (c.2 (R.ρ x))
/-- child j as the rows name it -/
def kidN (j : ℕ) : Nm := ⟨x.t, Hw (R.ρ x) (R.nd x.id) (1000 * j + 1000), ((run (R.nd x.id)).1.2[j]?.map fun y => D4 (R.ρ x) y.h).getD default, R.own x j ++ R.own x 99⟩
/-- FOLD or two strings under one digest, on the calls B -/
def Ev (B : In × Out → Prop) : Prop := (∃ x o d e a, (Tag.fl R.fo R.fk R.key).D2 B x o d e ∧ (fL R.fo R.fk R.key).Ex B x ((R.fo x.2).V d e) 0 R.key o (wds o) [] false a ∧
    ¬ (R.fo x.2).Tru ((RecursiveVerifier.sp (R.ky x.2)).fr fun q r => mbL (kr R.k q r)) (R.nb + 2) R.nb R.M d a) ∨ ∃ r u v d, (fL R.fo R.fk R.key).Pa B r u d ∧ (fL R.fo R.fk R.key).Pa B r v d ∧ u ≠ v
def Tp : Prop := ∃ c, (⟨c, ctD 0 (lfK 33 27), cD (R.nd x.id).kt, ⟨255, 0, 0, 0⟩⟩, ⟨cD (R.nd x.id).t0, cD (R.nd x.id).t1⟩) ∈ R.own x 98
def BadEvent : Prop := R.Tp x ∨ R.Ev (· ∈ n.cl ++ R.own x 99)
/-- x holds THE table (NarrowIop.Dec.one) that the extractor reads off a run in the log D -/
def Named {r} (h : r < 256) (D : Finset (In × TowerProofs.ChildLayoutSteps.Cell)) : Prop := let y := R.sy n.id; let s := RecursiveVerifier.sp y; let Z := s.builtIop fun q r => mbL (kr R.k q r); let G := (lay R.dm R.di h R.key).fmt
  ∃ tr, ∃ o : Ou, ∃ f, G.Acc (· ∈ D) y (Tag.ver (s.VN (kr R.k) fun x => Gm (R.F y x))) [] tr o ∧ o.1.1 = n.x ∧ Z.Dec (G.tabs (· ∈ D) y tr) (o.1, o.2.1, o.2.2.1, fun j => o.2.2.2.1 j, o.2.2.2.2) f ∧ ∀ i, Z.wd f (i + 256 * s.zb) = TowerProofs.HiddenFolds.ek (x.w i)
/-- the good events of the two games; Step: no collision in a class, EVERY accepted transcript decodes (step_all), one answer a call -/
def Step {r} (h : r < 256) (D : Finset (In × TowerProofs.ChildLayoutSteps.Cell)) : Prop := (lay R.dm R.di h R.key).KnowA (fun y => (RecursiveVerifier.sp y).VN (kr R.k) fun x => Gm (R.F y x)) (fun y => (RecursiveVerifier.sp y).DecN (kr R.k) fun x => Gm (R.F y x)) D ∧ Fn D
def Last (D : Finset (In × TowerProofs.ChildLayoutSteps.Cell)) : Prop := (Tag.fl R.fo R.fk R.key).Know (fun x => (R.fo x.2).V) (fun x d _ => (R.fo x.2).Tru ((RecursiveVerifier.sp (R.ky x.2)).fr fun q r => mbL (kr R.k q r)) (R.nb + 2) R.nb R.M d) D ∧ (Tag.fl R.fo R.fk R.key).Bind D
theorem last_rare {Q : ℕ} (q : Q ≤ 2 ^ 131) : (bun xoF).ideal.Rare (¬ R.Last ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 152) + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  fold_rare R.key R.fo R.fk (fun i => (RecursiveVerifier.sp (R.ky i)).fr fun q r => mbL (kr R.k q r)) _ _ _ q
variable {R n x}
theorem own_of {o c} (h : BB (R.ρ x) (Lists (R.ρ x) (R.nd x.id)) o c) : c ∈ R.own x o := let ⟨_, ⟨u, m, a, b⟩, e⟩ := h; List.mem_map.2 ⟨u, List.mem_filter.2 ⟨m, decide_eq_true a⟩, by rw [e, ← b]; rfl⟩
theorem ev_mono {B B' : In × Out → Prop} (s : ∀ z y, SlF z.ct → B (z, y) → B' (z, y)) : R.Ev B → R.Ev B' := Or.imp
  (fun ⟨x, o, d, e, a, p, q, t⟩ => ⟨x, o, d, e, a, ⟨fun j => by have a := p.1 j; split_ifs at a ⊢; exacts [have ⟨z, m, b, c, d, w, t, e⟩ := a; ⟨z, m, b, c, d, w, Lay.Pa.sl s t, e⟩, a],
    fun j => by have a := p.2 j; split_ifs at a ⊢; exacts [Lay.Pa.sl s a, a]⟩, Lay.Ex.sl s (fun i _ z k j l => by
      have b := k.2.1 ▸ ((fL R.fo R.fk R.key).ok _ _ k.1).2.2.1; obtain ⟨a1, a2, a3⟩ : SlF z.ct := k.sl; have := z.ct.c.isLt
      have c : (xt z j).ct.c.toNat = z.ct.c.toNat + j := sc_c _ (by omega)
      exact ⟨a1, by omega, by simp only [un] at a3 ⊢; omega⟩) q, t⟩) fun ⟨r, u, v, d, p, q, t⟩ => ⟨r, u, v, d, Lay.Pa.sl s p, Lay.Pa.sl s q, t⟩
/-- an event Ev whose calls of roles 6, 7 are in the log is the bad event of the last game -/
theorem ev_last {B D} (s : ∀ z y, SlF z.ct → B (z, y) → prim xoF (· ∈ D) (z, y)) (e : R.Ev B) : ¬ R.Last D := fun l =>
  (ev_mono s e).elim (fun ⟨x, o, d, e, a, p, q, t⟩ => t (l.1 x o d e a p q)) fun ⟨r, u, v, d, p, q, t⟩ => t (l.2 r u v d p q)
theorem bad_log {D} (l : R.Last D) (s : ∀ z y, SlF z.ct → (z, y) ∈ n.cl ++ R.own x 99 → prim xoF (· ∈ D) (z, y)) (e : R.BadEvent x n) : R.Tp x := e.resolve_right fun e => ev_last s e l
theorem F_x (a : n.id ∈ R.ids) : R.F (R.sy n.id) n.x = R.C n.id := if_pos ⟨a, rfl⟩
variable (h : R.Ok)
include h
theorem step_rare {r} (hr : r < 256) {Q : ℕ} (q : Q ≤ 2 ^ 131) : (bun (xo r)).ideal.Rare (¬ R.Step hr ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 132) + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  rare_fn <| step_all _ _ hr _ _ (hk h.1) (fun y x q r e m => by
    unfold F at m; split at m
    · next c => obtain ⟨c, rfl⟩ := c; exact (hG (h.2.2.2.2 _ c).2.2.1).2.2 q r e m
    · have := (hG cOk_empty).2.2 q r e m; have := (by decide : ∀ y, 256 + 256 * (RecursiveVerifier.sp y).zb ≤ 2 ^ ((RecursiveVerifier.sp y).nb + 8)) y
      omega) q
/-- the native check gives an accepted name -/
theorem nat {m pf} (t) (i : (m.getD 0 0).toNat ∈ R.ids) (ky : .of (m.getD · 0) 2 = R.key) (rk : (m.getD 1 0).toNat < 256) : let N := R.nd (m.getD 0 0).toNat; let y := R.sy (m.getD 0 0).toNat; let s := sp (RecursiveVerifier.sp y) (R.dm y)
    natOk realC N s R.k R.C m pf = true → ∃ g, R.Acc ⟨t, (m.getD · 0), g, (natCalls realC N s R.k R.C m pf).map fun u => io realC u.2⟩ := fun a => by
  obtain ⟨⟨-, e1, e2, e3⟩, -, o, -, k, -⟩ := h.2.2.2.2 _ i
  obtain ⟨-, ⟨g, b, e, c⟩, d⟩ := nat_ok (ok := fun y => ⟨(R.dm y).2, (sh0 y).1.2⟩) (dm := fun _ _ e => R.di (Fin.ext e)) (hr := rk) (sh := fun y => (RecursiveVerifier.sp y).sh (R.dm y)) (fitSp _) rfl (by simp) ⟨k.2.2.2.1, e2 ▸ h.2.2.1⟩ h.1 o
    (F := R.F _) (fun y e => by rw [F, e, if_pos ⟨i, rfl⟩]) a (e2 ▸ e3 ▸ h.2.2.2.1) (B := fun o u => (o, u) ∈ _) (fun _ => id) (ρ := ⟨fun _ => 0, realC, fun _ _ => []⟩) rfl
  simp only [Nd.n, Nd.pt, e1, e2, e3] at b d; rw [ky] at c
  refine ⟨g, List.forall_mem_map.2 fun u _ => ⟨_, rfl⟩, i, ky, b.mono fun _ ⟨u, m, e⟩ => List.mem_map.2 ⟨_, m, e.symm⟩, ?_, rk, e, acc_sl (fun _ _ _ ⟨u, m, e⟩ => List.mem_map.2 ⟨_, m, e.symm⟩) c⟩
  rwa [show dE (m.drop 10) = ac (m.getD · 0) from funext fun i => by simp only [dE, ac, List.getD_eq_getElem?_getD, List.getElem?_drop]] at d
/-- THE STEP: if the calls of X_r shown with n are in the log, the named table opens n -/
theorem opens (a : R.Acc n) {D} {hr : n.rk < 256} (s : R.Step hr D) (hand : ∀ z y, Sl n.rk z.ct → (z, y) ∈ n.cl → prim (xo n.rk) (· ∈ D) (z, y)) : ∃ x, R.Named x n hr D ∧ R.Opens x n := by
  obtain ⟨-, i, -, -, -, _, e, a⟩ := a
  obtain ⟨_, a⟩ := acc_sl hand a
  rw [V, ← Shp.VN_eq] at a
  obtain ⟨tr, u⟩ := a.acc s.2 [] rfl rfl rfl fun _ => .start
  obtain ⟨o, u, t⟩ := Lay.acc_bind _ u
  obtain ⟨f, v, w, q, r⟩ := s.1.2 _ _ _ (.send u)
  obtain ⟨-, -, c, l, -⟩ := h.2.2.2.2 _ i
  have t : o.1.1 = n.x := congrArg Prod.fst t
  simp only [t, F_x i] at r
  have := rows_end h.2.1 c r
  exact ⟨⟨n.t, n.id, _⟩, ⟨_, o, f, .send u, t, v, fun _ => q _⟩, rfl, rfl, this.1, fun j u => this.2.1 j ((Nat.add_lt_add_right u _).trans_le l), this.2.2⟩
/-- THE LINK: rows give a bad event, or n's header, its band, the app's root, and accepted children of lower rank -/
theorem link (a : R.Acc n) (o : R.Opens x n) : let N := R.nd x.id; let σ := R.ρ x
    R.BadEvent x n ∨ (∀ i < N.n, σ.v i = n.m i) ∧ (N.lo ≤ n.rk ∧ n.rk ≤ N.hi) ∧ d4 n.m 6 = d4 σ.v 300 ∧ vk σ (ports N) = ((R.p x.id).port.map (·.2)).map x.w ∧
      ∀ (j : ℕ) c, N.kids[j]? = some c → let m := R.kidN x j; R.Acc m ∧ m.t = n.t ∧ m.id ∈ c.1 ∧ m.rk < n.rk ∧ (∀ t ∈ N.top, m.m 1 = .ofNat 64 t) ∧ ∀ i < N.n, m.m i = σ.v (1000 * j + 1000 + i) := by
  intro N σ
  obtain ⟨-, i, ky, hd, dc, rk, -⟩ := a
  obtain ⟨ot, oi, o⟩ := o
  obtain ⟨⟨e0, e1, e2, e3⟩, ck, -, -, k, ks⟩ := h.2.2.2.2 _ (oi ▸ i)
  obtain ⟨nk, ⟨g, -⟩, po⟩ := node_rows (y := R.ky x.id) (mb := fun q r => mbL (kr R.k q r)) (ok := R.fk) (ok' := fun y => ⟨(R.dm y).2, (sh0 y).1.2⟩) (dm' := fun _ _ e => R.di (Fin.ext e)) (sh := fun y => (RecursiveVerifier.sp y).sh (R.dm y)) (fitSp _) rfl
    (by rw [e0]; exact k) ck (o.1 0 (by omega)) o.2.1 o.2.2
  change NodeOk σ (Lists σ N) N _ _ _ _ _ _ _ _ (run N).1.1 (run N).1.2 at nk
  obtain ⟨-, bd, hr, tp, kd, fo⟩ := nk
  refine or_iff_not_imp_left.2 fun ex => ?_
  have hw : ∀ o i, i < N.n → Hw σ N o i = σ.v (o + i) := fun o i u => by rw [Hw, vk, hdr, map_R, get_R, if_pos u]; rfl
  have pt : N.pt = R.pt := by simp only [Nd.pt, pt, N, e2, e3]
  have l : N.n ≤ 256 := k.2.2.2.1
  have n10 : N.n = 10 + 3 * (R.pt + 1) := pt ▸ rfl
  have r99 : ∀ c, BB σ (Lists σ N) 99 c → c ∈ n.cl ++ R.own x 99 := fun _ m => List.mem_append_right _ (own_of m)
  have hh : ∀ i < N.n, Hw σ N 0 i = n.m i := fun i u => by_contra fun z => by
    rw [Hr, show D4 σ (run N).1.1 = n.d from (congrArg cD g).symm.trans (by simp only [cD, d4, o.1 1 (by omega), o.1 2 (by omega), o.1 3 (by omega), o.1 4 (by omega)]; rfl)] at hr
    refine ex (.inr (.inr ⟨_, _, _, _, kh7_pa (j := i / 128) (by omega) l (hr.mono r99) (by omega) (by omega), kh7_pa (by omega) l ((n10 ▸ hd).mono fun _ => List.mem_append_left _) (by omega) (by omega), fun e => z ?_⟩))
    have := List.map_inj_left.1 e (i % 128) (List.mem_range.2 (by split_ifs <;> omega)); rwa [Nat.div_add_mod] at this
  have hv : ∀ i < N.n, σ.v i = n.m i := fun i u => by rw [← hh i u, hw 0 i u, Nat.zero_add]
  have k2 : D4 σ (FrameRows.v4 2) = R.key := by rw [← ky]; simp only [TowerProofs.Rows.D.of, ← hv 2 (by omega), ← hv (2 + 1) (by omega), ← hv (2 + 2) (by omega), ← hv (2 + 3) (by omega)]; rfl
  refine ⟨hv, by unfold Nm.rk; rwa [← hv 1 (by omega)], Eq.trans (by simp only [d4]; rw [← hv _ (by omega), ← hv _ (by omega), ← hv _ (by omega), ← hv _ (by omega)]) (tp.resolve_right fun t => ex (.inl ⟨_, own_of t.2⟩)), po, fun j c m => ?_⟩
  obtain ⟨y, my, kk⟩ := kd j c m
  obtain ⟨z, o', d, e, a, z1, z2, z3, z4⟩ := fo (by rintro e; rw [show N.kids = [] from e] at m; cases m)
  rw [k2] at z2 z3; rw [show N.nb = R.nb from e2, pt] at z4
  have b := z4 _ (Mt_blk _) (by_contra fun t => ex (.inr (ev_mono (fun _ _ _ => r99 _) (.inl ⟨z, o', d, e, a, z2, z3, by rw [show R.ky z.2 = R.ky x.id from congrArg _ (z1.trans e0)]; exact t⟩))))
    (by unfold Dec at dc ⊢; have : ∀ i ≤ R.pt, NodeText.ac (Hw σ N 0) i = NodeText.ac n.m i := fun i u => by simp only [NodeText.ac]; rw [hh _ (by omega), hh _ (by omega), hh _ (by omega)]
        rw [this _ le_rfl, R_cg fun i u => this i u.le]; exact dc) j y my
  unfold KidOk at kk; unfold kidN; rw [my]
  generalize 1000 * j + 1000 = q at *
  obtain ⟨kk, pk, lt, tq, k3, ac⟩ := kk; obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := ks c (List.mem_of_getElem? m) _ pk
  intro u
  have i0 : u.m 0 = σ.v q := hw _ 0 (by omega)
  have i1 : u.m 1 = σ.v (q + 1) := hw _ 1 (by omega)
  have lt' : u.rk < n.rk := by unfold Nm.rk; rwa [i1, ← hv 1 (by omega)]
  have id : u.id ∈ R.ids := by unfold Nm.id; rwa [i0]
  refine ⟨⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => ⟨_, rfl⟩, List.forall_mem_map.2 fun _ _ => ⟨_, rfl⟩⟩, id, ?_, n10 ▸ e1 ▸ kk.h.mono fun _ m => List.mem_append_right _ (own_of m), b1, ?_⟩, ot, by unfold Nm.id; rwa [i0], lt', i1 ▸ tq, hw _⟩
  · rw [← k2]; show TowerProofs.Rows.D.mk (Hw σ N ..) (Hw σ N ..) (Hw σ N ..) (Hw σ N ..) = _; rw [hw _ _ (by omega), hw _ _ (by omega), hw _ _ (by omega), hw _ _ (by omega)]; exact congrArg cD k3
  have xs : vk σ (cs 1 :: y.h.l ++ [FrameRows.v q, FrameRows.v (q + 1), cs 0]) = u.x := by rw [Nm.x, i0, i1]; rfl
  have fx := F_x id
  have c2 : R.sy u.id = R.ky x.id := by unfold Nm.id; rwa [i0]
  rw [c2] at fx ⊢; rw [k2] at ac; unfold Nm.rk at lt' rk ⊢; rw [i1] at lt' ⊢
  obtain ⟨e, t⟩ := ac (lt'.trans rk) (fun v q r => mgL (256 * (RecursiveVerifier.sp (R.ky x.id)).zb) (Gm (R.F (R.ky x.id) v) q r)) b2 (by
    rw [xs, fx]; exact V2_cg (fun p v => by rw [Mt_id c3 v, ← c2, ← (hG (h.2.2.2.2 _ id).2.2.1).1, Nm.id, i0]) b3)
  exact ⟨_, e, xs ▸ acc_sl (fun _ _ _ m => List.mem_append_left _ (own_of m)) t⟩
omit h in
/-- the ports hold the app's root and the children's roots -/
theorem ports_eq : vk (R.ρ x) (ports (R.nd x.id)) = (d4 (R.ρ x).v 300 :: (List.range (R.nd x.id).kids.length).map fun j => d4 (R.kidN x j).m 6).flatMap D.l := by
  have hw : ∀ o i, i < 10 → Hw (R.ρ x) (R.nd x.id) o i = (R.ρ x).v (o + i) := fun o i u => by rw [Hw, vk, hdr, map_R, get_R, if_pos (by unfold Nd.n; omega)]; rfl
  rw [ports, vk, List.map_append, List.map_flatMap, List.flatMap_cons, List.flatMap_map]; congr 2; funext j
  simp only [kidN, d4]; generalize 1000 * j + 1000 = q; rw [hw _ _ (by omega), hw _ _ (by omega), hw _ _ (by omega), hw _ _ (by omega)]; rfl
#print axioms nat
#print axioms opens
#print axioms link
#print axioms step_rare
#print axioms bad_log
end Rg
end RecursiveVerifier.NodeText
