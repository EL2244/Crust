import Model.AW.Stmt
import Model.AW.Corruption
import Model.AW.Inside
import Model.AW.Tidy
import Model.AW.Data
import Model.PW.TopA
/-! The relation of step L1. -/
namespace E2E.AW.Dl
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2 PW PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab fun3e

abbrev RS (N : Nat) := S3 × Us N × List (Us N → Ob)
section
variable {N : Nat} (O : Bytes → Y) (E : Env) (k : FKey) (n : Nat) (u0 : Us N)
noncomputable def stP : Step (RS N) ((Q2 ⊕ Unit) ⊕ ((Us N → Us N) × (Us N → Ob))) ((A2 ⊕ Hid) ⊕ Ob) :=
  wrap (rest E k n O) (peep (unifT (Us N)) true)
noncomputable def ev {α : Type} (T : SP N α) (x : RS N) (F : α × RS N → Rat) : Rat := (T.run (stP O E k n) x).E F
def hidOf (r : StS) : Hid := (k, r.h.kr.w.getD fun _ => 0, r.h.bats)
/-- The true families. -/
def tru0 (r : StS) : Bool × Nat → Id → Sec
  | (false, m), j => r.tru k u0 m j
  | (true, b), j => match r.h.bats[b]?, r.rd b with
    | some B, some (m, _, V) => ((famB B.f m V).vis u0 (true, b) j).add ((hidB k B.f B.K V.live V.ins B.xk B.d).at V.C j)
    | _, _ => .zero
/-- Batch b is ready, on both sides. -/
structure Rdy (r : StS) (s : SL) (b : Nat) (B : HBat) (m : Nat) (d : Vec) (V : Views) (a : Id → Sec) : Prop where
  l : r.rd b = some (m, d, V)
  s : s.rd b = some (m, d, { V with a := a })
  bat : r.h.bats[b]? = some B
  ok : V.Ok B
  sh : V.C <:+ r.C m ∧ ∃ F, r.shs[m]? = some F ∧ B.f = F.f
structure Sh (r : StS) (s : SL) (u : Us N) : Prop where
  pass : testSum k.s 0 = 1 ∧ testSum k.s 1 = 1
  C : s.C = r.C
  len : s.shs.length = r.shs.length ∧ r.shs.length ≤ N ∧ r.h.bats.length ≤ N
  shs : ∀ (m : Nat) F, r.shs[m]? = some F → r.h.kr.w.isSome ∧ F.f ≤ 63 ∧ F.C0 <:+ r.C m ∧ F.m = m ∧ F.msk = mskS (m = 0) ∧
    ∃ a, s.shs[m]? = some { F with a := a }
  rd : ∀ b, (r.rd b = none ∧ s.rd b = none) ∨ ∃ B m d V a, Rdy r s b B m d V a
  bats : s.bats = r.h.bats.map fun B => (pubB B.f B.H B.d.sh, PB.wsOf E k B)
  bat : ∀ B ∈ r.h.bats, r.h.kr.e.isSome ∧ B.K = 32 ∧ (∀ t c, (B.d.nonceKit t).r c < 16291530649) ∧ B.lt = fun _ => 0
  sd : r.h.kr.w.isSome → s.sd = k.sd
  t : r.h.kr.e.isSome → r.h.kr.w.isSome ∧ s.t = tOf (E.xa k.rho) k.s
  d2 : ∀ V, r.tie = some V → r.h.kr.tied = true ∧ r.h.kr.w.isSome ∧ s.d2 = (V, d2Of k (r.h.kr.w.getD fun _ => 0) V)
  tru : Tru s (hidOf k r) (tru0 k u0 r) u0 u
structure PhRel (sh : Nat → Fq) (B : HBat) (V : Views) (φ : PhH) (p : Ph) (t : P3) : Prop where
  b : p.b = φ.b ∧ t.b = φ.b
  I : p.I = φ.I ∧ t.I = φ.I
  no : phNo φ.I < min nPh (V.vt.length / 3)
  ts : t.ts = (V.vt.drop (3 * phNo φ.I)).take (nonces φ.I).length
  ψ : p.ψ = tab 10 fun e => (B.d.ex (8192 * phNo φ.I + e) : FP)
  rows : t.rows = (Tp.picked O E k sh B V φ.M p.ψ φ.I).map (rowsT k B V φ.I)
  y : p.y = φ.y.map fun cs => (cs, (rowsT k B V φ.I cs).map (·.1), firstChalIx ((rowsT k B V φ.I cs).map (·.2.1)), zOpen (rowsT k B V φ.I cs))
  cs : ∀ cs, φ.y = some cs → Tp.picked O E k sh B V φ.M p.ψ φ.I = some cs ∧ cs.length = 2 * (nonces φ.I).length
def PRel (r : StS) (x : PhH × Ph × P3) : Prop :=
  ∃ B m d V sh, r.h.bats[x.1.b]? = some B ∧ r.rd x.1.b = some (m, d, V) ∧ r.h.kr.e = some sh ∧ PhRel O E k sh B V x.1 x.2.1 x.2.2
structure Ps (r : StS) (s : SL) (z : S3) : Prop where
  kr : z.2.1 = r.h.kr
  msgs : z.2.2 = r.h.msgs
  ret : z.1.ret = r.h.ret
  bats : z.1.bats = r.h.bats
  codes : Bk.Codes z.1.phs z.1.ret
  phs : ∃ l : List (PhH × Ph × P3), r.h.phs = l.map (·.1) ∧ s.phs = l.map (·.2.1) ∧ z.1.phs = l.map (·.2.2) ∧ ∀ x ∈ l, PRel O E k r x
structure Rel (r : StS) (s : SL) (x : RS N) : Prop where
  sh : Sh E k u0 r s x.2.1
  ps : Ps O E k r s x.1
  log : ∀ o ∈ x.2.2, Stable E k r s o
def StepAt (q : QS JL) : Prop := ∀ r s x, Rel O E k u0 r s x → ∀ (f : AS × StS → Rat) (f' : (AS × SL) × RS N → Rat),
  (∀ a r' s' x', Rel O E k u0 r' s' x' → f (a, r') ≤ f' ((a, s'), x')) → (∀ y, 0 ≤ f' y) →
  (under O (funL E k n u0 r q)).E f ≤ ev O E k n (shareS E s q) x f'
/-- What the phases give to the move. -/
def StVals : Prop := ∀ r s (x : RS N), Rel O E k u0 r s x → Vals E k r s ∧
  ∀ b y, s.rd b = some y → ∀ g ∈ s.chalIxs b y.2.2, y.2.2.live (g.2.1 / 2) = true
end
variable {N : Nat} {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat} {u0 u : Us N} {α : Type} {r : StS} {s : SL}
theorem ev_ret (a : α) (x : RS N) (F) : ev O E k n (.ret a) x F = F (a, x) := by simp only [ev, run, E_pure]
theorem ev_nonneg (T : SP N α) (x) {F} (h : ∀ y, 0 ≤ F y) : 0 ≤ ev O E k n T x F := E_nonneg _ h
theorem ev_ask2 (q) (f : A2 → SP N α) (x : RS N) (F) :
    ev O E k n (ask2 q f) x F = (under O (fun3e E k n x.1 q)).E fun y => ev O E k n (f y.1) (y.2, x.2) F := by
  simp only [ev, ask2, run, E_bind, stP, wrap, rest, E_map, E_pure]
theorem ev_askO {mv o} (f : Ob → SP N α) (x : RS N) (F) (h : Valid (unifT (Us N)) x.2.2 mv) :
    ev O E k n (askO mv o f) x F = ev O E k n (f (o (mv x.2.1))) (x.1, mv x.2.1, o :: x.2.2) F := by
  simp only [ev, askO, run, E_bind, stP, wrap, rest, E_map, E_pure, peep, h, if_true]
theorem ev_see {o} (f : Ob → SP N α) (x : RS N) (F) : ev O E k n (askO id o f) x F = ev O E k n (f (o x.2.1)) (x.1, x.2.1, o :: x.2.2) F :=
  ev_askO f x F ⟨fun _ => rfl, fun _ _ _ => rfl⟩
theorem ev_one (y m i w v) (x : RS N) (F) : ev O E k n (one E s y m i w v) x F =
    F ((.a (.vec ((form E (s.vis x.2.1 y i) (s.key x.2.1 y i) w).plus v (s.C m) i)), s), x.1, x.2.1, s.see E y [.w w] :: x.2.2) := by
  unfold one; rw [ev_see, ev_ret]; rfl
theorem Sh.rdy (h : Sh E k u0 r s u) {b m d V} (e : r.rd b = some (m, d, V)) : ∃ B a, Rdy r s b B m d V a := by
  rcases h.rd b with c | ⟨B, m', d', V', a, c⟩
  · rw [c.1] at e; cases e
  · cases c.l.symm.trans e; exact ⟨B, a, c⟩
section
variable (h : Sh E k u0 r s u) {b B m d V a} (c : Rdy r s b B m d V a)
include h c
theorem Rdy.sbat : s.bats[b]? = some (pubB B.f B.H B.d.sh, PB.wsOf E k B) := by rw [h.bats, List.getElem?_map, c.bat]; rfl
theorem Rdy.fam : s.fam (true, b) = some (famB B.f m { V with a := a }) := by simp only [SL.fam, c.sbat h, c.s]; rfl
theorem Rdy.fam0 : ∃ G, s.fam (false, m) = some G ∧ G.f = B.f ∧ G.m = m :=
  let ⟨F, a1, a2⟩ := c.sh.2; let ⟨_, _, _, a3, _, _, a4⟩ := h.shs m F a1; ⟨_, a4, a2.symm, a3⟩
/-- The true output and the true key are the visible ones plus the hidden values at the present set. -/
theorem Rdy.out (j : Id) : (r.full k u0 B.f b m d V).out k B j =
    (s.vis u (true, b) j).add ((hidB k B.f B.K V.live V.ins B.xk B.d).at (s.C m) j) := by
  have t := h.tru.tru _ _ (c.fam h) j
  simp only [tru0, c.bat, c.l, SL.hid, hidOf, c.s] at t
  have z : ∀ x, privAt B.st B.H j x = 0 := fun x => by
    have : ∀ l p q y, B.st l p q y = 0 := fun l p q y => by
      simp only [HBat.st, rdS, (h.bat B (List.mem_of_getElem? c.bat)).2.2.2, dite_eq_ite, ite_self]
    simp only [privAt, keyAmong, rowAt, this, ite_self, MM.lsum_zero]
  simp only [SL.vis, c.fam h, Option.map_some, Option.getD_some]
  refine Eq.trans ?_ t.symm
  unfold Views.out
  rw [show privAt B.st B.H j = fun _ => 0 from funext z]
  exact sz _
theorem Rdy.key (j : Id) : (r.full k u0 B.f b m d V).key k j = (s.key u (true, b) j).add ((hk k).at (s.C m) j) := by
  obtain ⟨G, g, -, e⟩ := c.fam0 h
  have t := h.tru.tru _ _ g j
  rw [e] at t
  simp only [key_full, SL.key, c.s, if_true, Option.map_some, Option.getD_some, SL.vis, g]
  rw [show r.tru k u0 m j = _ from t.symm]
  refine stored_lc _ _ _ _ _ _ (fun x => ?_) fun x => ?_ <;> simp only [SL.hid, hidOf] <;> by_cases q : m = 0 <;>
    simp only [q, if_true, if_false, hidK, hk] <;> grind
theorem Rdy.see {l : List Lin} (o : ∀ φ ∈ l, Opened k r s (true, b) φ) : Stable E k r s (s.see (N := N) E (true, b) l) :=
  let ⟨_, g, _⟩ := c.fam0 h; see_stable (c.fam h) g o
end
/-- Sh reads no phase. -/
theorem Sh.phs (h : Sh E k u0 r s u) (p : List PhH) (t : List (Nat × Nat)) (M : List Bytes) (q : List Ph) :
    Sh E k u0 { r with h := { r.h with phs := p, ret := t, msgs := M } } { s with phs := q } u :=
  ⟨h.pass, h.C, h.len, h.shs, fun b => (h.rd b).imp id fun ⟨B, m, d, V, a, c⟩ => ⟨B, m, d, V, a, c.l, c.s, c.bat, c.ok, c.sh⟩, h.bats, h.bat, h.sd, h.t,
    h.d2, ⟨h.tru.own, fun x F e => by obtain ⟨_ | _, b⟩ := x <;> exact h.tru.tru _ F e, fun x e => by obtain ⟨_ | _, b⟩ := x <;> exact h.tru.new _ e⟩⟩

end E2E.AW.Dl
