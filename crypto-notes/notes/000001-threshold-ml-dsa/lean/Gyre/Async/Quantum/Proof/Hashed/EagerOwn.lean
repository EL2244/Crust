import Gyre.Async.Proof.Keys.CoverOwn
import Gyre.Async.Proof.Signing.ReducePure
import Gyre.Async.Quantum.Proof.Hashed.Loc
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Own
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling.Cover Classical Filter
open Gyre.Async.Base.Cover (Loc keys_loc)
open Gyre.Async.Hashed.Near (quiet params_orc orcC_self params_reads digs_loc see_loc)
open Gyre.Async.Base.CoverRun (bind_loc')
variable {L : Type} [Field L] [Algebra Fq L] {T : Type} {l : Filter T} {t₀ : T} {H : Bytes → Common.Out}
variable {h h' : T → In (V L) → Ans L} {τ τ' : T → Place (V L) → V L} {ς : T → SaltName (V L) → ℕ} {π : T → PadName L → V L}
  (p : Game.Setup L) (u : Public)

def vals (ks : List (List (V L))) (σ : State ℕ (V L)) (c : Ctx Fq (V L) ℕ) (s : Sd L) (i : ℕ) (prev : List Shape) (N : List ℕ)
    (ms : List (V L)) : Val → V L := atZero c s i ⟨prev, N, (c.mkHeader s i prev N ks
      ((σ.procs.findSome? fun x => (x.joinedAt s).filter (·.1 = i)).elim [] (·.2))).roots, ms, []⟩
def turned (φ : ℕ → Form Fq (V L) Val) (a : V L) : Form Fq (V L) Val := ⟨(φ 2).lin + a • .proj (.mask 60), (φ 2).cst⟩
def exForms (τ : Place (V L) → V L) (σ : State ℕ (V L)) (c : Ctx Fq (V L) ℕ) (s : Sd L) (i : ℕ) (prev : List Shape) (N : List ℕ)
    (ro : List (List (Leaf ℕ (V L)))) (ms : List (V L)) (e : ℕ) : Form Fq (V L) Val :=
  let φ := c.forms s i prev N ro ms; let y := vals (keys τ s (prev.length + 1) i) σ c s i prev N ms
  if e = 2 ∧ c.honest s i then turned φ ((φ 0).ev y * (φ 1).ev y - (φ 2).ev y) else φ e
def ex (τ : Place (V L) → V L) (σ : State ℕ (V L)) (c : Ctx Fq (V L) ℕ) : Ctx Fq (V L) ℕ :=
  { p.excused c with forms := exForms τ σ c }
attribute [local irreducible] params in
theorem own_ex (h τ τ' π σ z) : own p u h τ τ' π σ z = ex p τ σ (orc (quiet p u z) (params p u h τ π z fun s b i l key v =>
    if p.pair s i l then τ' (.stream s b i l 0 v) else τ (.stream s b i l key v))) := by
  rw [← params_orc p u h τ π _ (orcC_self z)]
  rfl
theorem own_orc (h τ τ' π σ z) : own p u h τ τ' π σ z = orc (quiet p u z) (own p u h τ τ' π σ z) := rfl
theorem own_auth (h τ τ' π σ z) : (own p u h τ τ' π σ z).auth = (quiet p u z).auth := rfl
theorem own_patch (h τ τ' π σ z) (m : Rec L) : m.circ u (own p u h τ τ' π σ z) = m.circ u (quiet p u z) :=
  (congrArg (m.circ u) (own_orc p u h τ τ' π σ z)).trans (circ_orc u m _ _ rfl)
theorem own_mine (h τ τ' π σ z σ' x s) : mine (own p u h τ τ' π σ z) σ' x s = mine (quiet p u z) σ' x s := by
  rw [own_orc, mine, wires_orc]
  rfl
theorem own_newChunk (h τ τ' π σ z) : (own p u h τ τ' π σ z).newChunk = (quiet p u z).newChunk := rfl
theorem own_newVal (h τ τ' π σ z) : (own p u h τ τ' π σ z).newVal = (quiet p u z).newVal := rfl
theorem own_shapeOn (h τ τ' π σ z) : (own p u h τ τ' π σ z).shapeOn = (quiet p u z).shapeOn := rfl
theorem before_eq (h τ τ' π) (m : Rec L) (x s pub st) :
    before p u H h τ τ' π m x s pub st = before p u H 0 0 0 0 m x s pub st := by
  cases st with
  | coms =>
    simp only [before, own_newChunk, own_newVal, own_shapeOn]
    rw [own_mine, own_mine]
  | _ => simp only [before, Setup.before]
theorem play_other (h h' τ τ' π) (m : Rec L) (way) {a : Act ℕ (V L)} (k : ∀ pid b, a ≠ .loc pid b) (σ) :
    play p u H h h' τ τ' π m way a σ = (quiet p u (p.circuit u H)).step .none a σ := by
  rw [← Reads.step_other (own p u h τ τ' π σ (p.circuit u H)) k, ← own_orc]
  cases a with
  | loc pid b => exact (k pid b rfl).elim
  | _ => rfl
def circFor (m : Rec L) (c : Ctx Fq (V L) ℕ) (z : Circ Fq (V L) ℕ) (σ : State ℕ (V L)) (x : Proc ℕ (V L)) :
    Local ℕ (V L) → Circ Fq (V L) ℕ
  | .arith a => m.circ u c a.sid (mine c σ x a.sid)
      (p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0)) (a matches .toKings _ .coms)
  | _ => z
def forAct (h : In (V L) → Ans L) (τ τ' : Place (V L) → V L) (π : PadName L → V L) (m : Rec L) (c : Ctx Fq (V L) ℕ)
    (σ : State ℕ (V L)) (x : Proc ℕ (V L)) : Local ℕ (V L) → Ctx Fq (V L) ℕ
  | .arith a => own p u h τ τ' π σ (m.circ u c a.sid (mine c σ x a.sid)
      (p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0)) (a matches .toKings _ .coms))
  | _ => c
attribute [local irreducible] own Rec.circ mine in
theorem forAct_eq (h τ τ' π) (m : Rec L) (z σ x b) : forAct p u h τ τ' π m (own p u h τ τ' π σ z) σ x b =
    own p u h τ τ' π σ (circFor p u m (quiet p u z) z σ x b) := by
  have k {c c' : Ctx Fq (V L) ℕ} (e1 : m.circ u c = m.circ u c') (e2 : ∀ s, mine c σ x s = mine c' σ x s) (a) :
      forAct p u h τ τ' π m c σ x (.arith a) = own p u h τ τ' π σ (circFor p u m c' z σ x (.arith a)) :=
    congrArg (own p u h τ τ' π σ) (show m.circ u c a.sid (mine c σ x a.sid) _ _ = m.circ u c' a.sid (mine c' σ x a.sid) _ _ by
      rw [e1, e2])
  cases b with
  | arith a => exact k (own_patch p u h τ τ' π σ z m) (own_mine p u h τ τ' π σ z σ x) a
  | _ => rfl
theorem play_for (h h' τ τ' π) (m : Rec L) (way pid b σ) : play p u H h h' τ τ' π m way (.loc pid b) σ =
    (σ.running pid).bind fun x => (act (digs p h h') (forAct p u h τ τ' π m (own p u h τ τ' π σ (p.circuit u H)) σ x b)
      (if b matches .join _ then .only .joinAnyShare else .none) ((own p u h τ τ' π σ (p.circuit u H)).auth σ) x way b).map
        (σ.add pid x) := by
  cases b <;> rfl
theorem play_act (h h' τ τ' π) (m : Rec L) (way pid b σ) : play p u H h h' τ τ' π m way (.loc pid b) σ =
    (σ.running pid).bind fun x => (act (digs p h h') (own p u h τ τ' π σ (circFor p u m (quiet p u (p.circuit u H)) (p.circuit u H) σ x b))
      (if b matches .join _ then .only .joinAnyShare else .none) ((quiet p u (p.circuit u H)).auth σ) x way b).map (σ.add pid x) := by
  refine (play_for p u h h' τ τ' π m way pid b σ).trans ?_
  generalize p.circuit u H = z
  refine congrArg _ (funext fun x => ?_)
  rw [forAct_eq, own_auth]

variable (hh : ∀ x, Loc l t₀ fun t => h t x) (hh' : ∀ x, Loc l t₀ fun t => h' t x) (hτ : ∀ x, Loc l t₀ fun t => τ t x)
  (hτ' : ∀ x, Loc l t₀ fun t => τ' t x) (hς : ∀ x, Loc l t₀ fun t => ς t x) (hπ : ∀ x, Loc l t₀ fun t => π t x)
theorem vals_loc {sup} {c : Ctx Fq (V L) ℕ} {o : T → Ctx Fq (V L) ℕ} (R : Reads l t₀ sup o) (ks σ s i prev N ms v) :
    Loc l t₀ fun t => vals ks σ (orc c (o t)) s i prev N ms v :=
  Loc.app (fun t (Hd : Header ℕ (V L)) => atZero (orc c (o t)) s i ⟨prev, N, Hd.roots, ms, []⟩ v)
    (R.mkHeader (c := c) i prev N ks _) (atZero_loc (c := c) R s i _ v)
theorem ex_forms (τ σ) (c d : Ctx Fq (V L) ℕ) (s i prev N ro ms e) : exForms τ σ (orc c d) s i prev N ro ms e =
    let φ := d.forms s i prev N ro ms; let y := vals (keys τ s (prev.length + 1) i) σ (orc c d) s i prev N ms
    if e = 2 ∧ c.honest s i then turned φ ((φ 0).ev y * (φ 1).ev y - (φ 2).ev y) else φ e := rfl
theorem reads_forms {sup} {o : T → Ctx Fq (V L) ℕ} {F : T → Sd L → ℕ → List Shape → List ℕ →
    List (List (Leaf ℕ (V L))) → List (V L) → ℕ → Form Fq (V L) Val} (X : Reads l t₀ sup o)
    (h1 : ∀ s i prev N ro ms e, Loc l t₀ fun t => F t s i prev N ro ms e)
    (h2 : ∀ s i prev N ro ms e (x y : Val → V L), (∀ v ∈ sup s prev, x v = y v) →
      (F t₀ s i prev N ro ms e).lin x = (F t₀ s i prev N ro ms e).lin y) : Reads l t₀ sup fun t => { o t with forms := F t } :=
  ⟨X.strm, X.colW, X.coefW, X.masked, h1, X.digestW, X.chkMasked, X.chkForms, X.mulForms, X.weight, X.mulMasked, X.cforms, X.prods, X.runs,
    X.live, X.accepts, X.result, X.pad, X.omega, X.tee, X.bits, X.maskedDealt, h2⟩
include hτ in
theorem ex_reads {sup} {c : Ctx Fq (V L) ℕ} {o : T → Ctx Fq (V L) ℕ} (R : Reads l t₀ sup o) (σ) :
    Reads l t₀ (fun s prev => .mask 60 :: sup s prev) fun t => ex p (τ t) σ (orc c (o t)) := by
  refine reads_forms (F := fun t => exForms (τ t) σ (orc c (o t))) (excused_reads (c := c) p.toSetup R)
    (fun s i prev N ro ms e => ?_) fun s i prev N ro ms e x y he => ?_
  · have hy v : Loc l t₀ fun t => vals (keys (τ t) s (prev.length + 1) i) σ (orc c (o t)) s i prev N ms v :=
      Loc.app (fun t ks => vals ks σ (orc c (o t)) s i prev N ms v) (keys_loc hτ s (prev.length + 1) i)
        (vals_loc R _ σ s i prev N ms v)
    have hx e := (R.ev (s := s) i prev N ro ms e hy).ev
    filter_upwards [hx 0, hx 1, hx 2, (R.forms s i prev N ro ms 2).ev, (R.forms s i prev N ro ms e).ev] with t e0 e1 e2 e3 e4
    simp only [ex_forms, turned, e0, e1, e2, e4]
    rw [e3]
  · have hd e := R.formsDealt s i prev N ro ms e x y fun v hv => he v (List.mem_cons_of_mem _ hv)
    simp only [ex_forms, turned]
    split
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, hd 2, he _ List.mem_cons_self]
    · exact hd e
include hh hτ hτ' hπ
theorem own_reads (σ z) : Reads l t₀ (fun s prev => .mask 60 :: (quiet p u z).layout s prev)
    fun t => own p u (h t) (τ t) (τ' t) (π t) σ z := by
  rw [funext fun t => own_ex p u (h t) (τ t) (τ' t) (π t) σ z]
  exact ex_reads p hτ (params_reads p u hh hτ hπ z (.const z) (fun _ => orcC_self z) fun s b i j key v =>
    Loc.ite (p := p.pair s i j) (hτ' _) (hτ _)) σ
theorem gate_loc (σ z x s st) : Loc l t₀ fun t => (own p u (h t) (τ t) (τ' t) (π t) σ z).gate .none x s st 1 := by
  have := (own_reads p u hh hτ hτ' hπ σ z).gate (c := quiet p u z) (s := s) x st 1
  simpa only [← own_orc] using this
include hh' hς
theorem play_loc (m : Rec L) (way a σ) :
    Loc l t₀ fun t => move p (τ t) (p.open (ς t)) (play p u H (h t) (h' t) (τ t) (τ' t) (π t) m way) a σ := by
  refine Near.move_loc p hτ (open_loc p hς) a σ fun a' => ?_
  by_cases hl : ∃ pid b, a' = .loc pid b
  · obtain ⟨pid, b, rfl⟩ := hl
    simp only [play_act]
    refine Loc.bind (.const (σ.running pid)) fun x => Loc.comp (Option.map (σ.add pid x)) ?_
    generalize circFor p u m (quiet p u (p.circuit u H)) (p.circuit u H) σ x b = z
    generalize (quiet p u (p.circuit u H)).auth σ = au
    have k := (digs_loc p hh hh').act (c := quiet p u z) (own_reads p u hh hτ hτ' hπ σ z) x au way
      (if b matches .join _ then .only .joinAnyShare else .none) b (by cases b <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
    simpa only [← own_orc] using k
  · push Not at hl
    simpa only [play_other p u _ _ _ _ _ m way hl] using Loc.const _
theorem ahead_loc (m : Rec L) (a way) : Loc l t₀ fun t => ahead p u H (h t) (h' t) (τ t) (τ' t) (ς t) (π t) m a way := by
  have start pid s st : Loc l t₀ fun t => ((m.σ.running pid).bind fun x =>
      ((own p u (h t) (τ t) (τ' t) (π t) m.σ (p.circuit u H)).gate .none x s st 1).map fun pub =>
        before p u H (h t) (τ t) (τ' t) (π t) m x s pub st).getD (pure m) :=
    (Loc.bind (.const _) fun x => Loc.omap (gate_loc p u hh hτ hτ' hπ _ _ x s st) fun pub =>
      .of_all fun t => (before_eq p u (h t) (τ t) (τ' t) (π t) m x s pub st).trans
        (before_eq p u (h t₀) (τ t₀) (τ' t₀) (π t₀) m x s pub st).symm).comp fun o => o.getD (pure m)
  unfold ahead
  refine Loc.cond ((play_loc p u hh hh' hτ hτ' hς hπ m way a m.σ).comp Option.isNone) (.const _) ?_
  split
  · exact .const _
  · exact start ..
  · exact start ..
  · exact .const _
theorem answer_loc {σ : Type} (k : (x : Ask) → σ → Coin.P (x.Reply × σ)) (x : Call (V L)) (m : Rec L) (s : σ) :
    Loc l t₀ fun t => (answer p u H (h t) (h' t) (τ t) (τ' t) (ς t) (π t) x m).serve k s := by
  have see' (σ') : Loc l t₀ fun t => see p (digs p (h t) (h' t)) (own p u (h t) (τ t) (τ' t) (π t) σ' (p.circuit u H)) σ' := by
    have := see_loc p (digs_loc p hh hh') (c := quiet p u (p.circuit u H)) (own_reads p u hh hτ hτ' hπ σ' (p.circuit u H)) σ'
    simpa only [← own_orc] using this
  rcases x with _ | x | x | ⟨a, way⟩
  · exact (hτ _).comp fun y => (pure (y, m) : Game.Sim (V L × Rec L)).serve k s
  · exact (hh x).comp fun y => (pure (y, m) : Game.Sim (Ans L × Rec L)).serve k s
  · exact .const _
  · simp only [answer, serve_bind]
    refine bind_loc' ((ahead_loc p u hh hh' hτ hτ' hς hπ m a way).comp fun y => y.serve k s) fun r => ?_
    exact Loc.app (fun t (σ' : Option (State ℕ (V L))) => (pure (σ'.map fun σ' => see p (digs p (h t) (h' t))
        (own p u (h t) (τ t) (τ' t) (π t) σ' (p.circuit u H)) σ', { r.1 with σ := σ'.getD r.1.σ }) :
          Game.Sim (Option (View L) × Rec L)).serve k r.2)
      (play_loc p u hh hh' hτ hτ' hς hπ r.1 way a r.1.σ)
      ((Loc.omap (.const _) see').comp fun v => (pure (v, _) : Game.Sim (Option (View L) × Rec L)).serve k r.2)

end Gyre.Async.Hashed.Own
