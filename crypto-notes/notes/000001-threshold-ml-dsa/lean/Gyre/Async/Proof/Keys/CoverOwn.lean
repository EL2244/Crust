import Gyre.Async.Proof.Keys.CoverText
import Gyre.Async.Proof.Signing.CoverRunNodes
import Gyre.Async.Statement.Game.Simulator
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Cover
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Gyre.Async.Base.Cover Classical Filter
open Gyre.Async.Base.CoverRun (bind_loc' serve_bind)
variable {L : Type} [Field L] [Algebra Fq L] {T : Type} {l : Filter T} {t₀ : T}
variable {H : Bytes → Common.Out}
variable {τ τ' : T → Place (V L) → V L} {υ : T → MulCall (V L) → V L} {ς : T → SaltName (V L) → ℕ} {π : T → PadName L → V L}
  (p : Game.Setup L) (u : Public)

theorem own_orc (τ τ' υ π z) : p.own u τ τ' υ π z = orc (calm p u z) (p.own u τ τ' υ π z) := rfl
theorem own_eq (τ τ' υ π) {z₀ z : Circ Fq (V L) ℕ} (h : z = orcC z₀ z) : p.own u τ τ' υ π z = p.excused
    (orc (calm p u z₀) (prov p τ υ (orc (still p.toSetup u.1 z₀ 0) (padded p u τ π z (ownStrm p.toSetup τ τ'))))) := by
  rw [calm, ← proved_orc, ← padded_orc p u τ π _ h, ← params_eq]
  rfl
theorem own_of (τ τ' υ π) {z₀ z : Circ Fq (V L) ℕ} (h : z = orcC z₀ z) :
    p.own u τ τ' υ π z = orc (calm p u z₀) (p.own u τ τ' υ π z) := by
  rw [h]
  rfl
theorem own_auth (τ τ' υ π z) : (p.own u τ τ' υ π z).auth = (calm p u z).auth := rfl
theorem circ_orc (m : Rec L) (c d : Ctx Fq (V L) ℕ) (h : d.circ = c.circ) : m.circ u (orc c d) = m.circ u c := by
  have e : orc c d = { orc c d with circ := c.circ } := by
    unfold orc
    rw [h]
  rw [e]
  rfl
theorem own_circ (τ τ' υ π z) : (p.own u τ τ' υ π z).circ = (calm p u z).circ := rfl
theorem own_patch (τ τ' υ π z) (m : Rec L) : m.circ u (p.own u τ τ' υ π z) = m.circ u (calm p u z) :=
  (congrArg (m.circ u) (own_orc p u τ τ' υ π z)).trans (circ_orc u m _ _ (own_circ p u τ τ' υ π z))
theorem patch_orc (m : Rec L) (c : Ctx Fq (V L) ℕ) (s y a b) : m.circ u c s y a b = orcC c.circ (m.circ u c s y a b) := rfl
theorem patch_reads (m : Rec L) (c : Ctx Fq (V L) ℕ) (s) {y : T → Wire → V L} (hy : Loc l t₀ y) (a b) :
    CircReads l t₀ fun t => m.circ u c s (y t) a b := by
  have h : Loc l t₀ fun t => m.circ u c s (y t) a b := hy.comp fun y => m.circ u c s y a b
  exact ⟨⟨fun s η ms vals st => h.comp (·.forms s η ms vals st), fun s η vals k => h.comp (·.prods s η vals k),
    fun s η vals st => h.comp (·.runs s η vals st), fun s η vals r => h.comp (·.live s η vals r),
    fun s η vals r => h.comp (·.accepts s η vals r), fun s η ms vals r => h.comp (·.result s η ms vals r),
    fun s prev => h.comp (·.rows s prev)⟩,
    h.comp (·.omega), fun xs => h.comp (·.tee xs), fun s η vals k j => h.comp (·.bits s η vals k j)⟩
theorem own_newChunk (τ τ' υ π z) : (p.own u τ τ' υ π z).newChunk = (calm p u z).newChunk := rfl
theorem own_newVal (τ τ' υ π z) : (p.own u τ τ' υ π z).newVal = (calm p u z).newVal := rfl
theorem own_shapeOn (τ τ' υ π z) : (p.own u τ τ' υ π z).shapeOn = (calm p u z).shapeOn := rfl
theorem own_other (τ τ' υ π z) {a : Act ℕ (V L)} (h : ∀ pid b, a ≠ .loc pid b) (σ) :
    (p.own u τ τ' υ π z).step .none a σ = (calm p u z).step .none a σ := by
  rw [own_orc, Reads.step_other _ h]
theorem play_other (τ τ' υ π) (m : Rec L) {a : Act ℕ (V L)} (h : ∀ pid b, a ≠ .loc pid b) (σ) :
    p.play u H τ τ' υ π m a σ = (calm p u (p.circuit u H)).step .none a σ := by
  rw [← own_other p u τ τ' υ π _ h]
  cases a with
  | loc pid b => exact (h pid b rfl).elim
  | _ => rfl
def forAct (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (π : PadName L → V L) (m : Rec L) (c : Ctx Fq (V L) ℕ) (x : Proc ℕ (V L)) : Local ℕ (V L) → Ctx Fq (V L) ℕ
  | .arith a => p.own u τ τ' υ π (m.circ u c a.sid (mine c x a.sid) (p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0))
      (a matches .toKings _ .coms))
  | _ => c
theorem forAct_arith (τ τ' υ π z) (m : Rec L) (x a) : forAct p u τ τ' υ π m (p.own u τ τ' υ π z) x (.arith a) =
    p.own u τ τ' υ π (m.circ u (calm p u z) a.sid (mine (p.own u τ τ' υ π z) x a.sid)
      (p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0)) (a matches .toKings _ .coms)) := by
  rw [← own_patch p u τ τ' υ π z m]
  rfl
theorem play_act (τ τ' υ π) (m : Rec L) (pid b σ) : p.play u H τ τ' υ π m (.loc pid b) σ =
    (σ.running pid).bind fun x => ((forAct p u τ τ' υ π m (p.own u τ τ' υ π (p.circuit u H)) x b).act
      (if b matches .join _ then .only .joinAnyShare else .none) ((p.own u τ τ' υ π (p.circuit u H)).auth σ) x b).map
        (σ.add pid x) := by
  cases b <;> rfl

variable (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hτ' : ∀ x, Loc l t₀ fun t => τ' t x) (hυ : ∀ x, Loc l t₀ fun t => υ t x)
  (hς : ∀ x, Loc l t₀ fun t => ς t x) (hπ : ∀ x, Loc l t₀ fun t => π t x)
include hτ hτ' hυ hπ
theorem own_reads (z₀) {z : T → Circ Fq (V L) ℕ} (hz : CircReads l t₀ z) (h : ∀ t, z t = orcC z₀ (z t)) :
    Reads l t₀ (fun s prev => .mask 60 :: (calm p u z₀).layout s prev) fun t => p.own u (τ t) (τ' t) (υ t) (π t) (z t) := by
  simp only [fun t => own_eq p u (τ t) (τ' t) (υ t) (π t) (h t)]
  exact excused_reads p.toSetup (proved_reads p hτ hυ (padded_reads p u hτ hπ hz fun s b i j key u =>
    Loc.ite (p := p.pair s i j) (hτ' (.stream s b i j 0 u)) (hτ (.stream s b i j key u))))
theorem own_reads₀ (z) : Reads l t₀ (fun s prev => .mask 60 :: (calm p u z).layout s prev)
    fun t => p.own u (τ t) (τ' t) (υ t) (π t) z :=
  own_reads p u hτ hτ' hυ hπ z (z := fun _ => z) (.const z) fun _ => rfl
theorem mine_loc (z x s) : Loc l t₀ fun t => mine (p.own u (τ t) (τ' t) (υ t) (π t) z) x s := by
  have := wires_loc' (calm p u z) (fun t => p.own u (τ t) (τ' t) (υ t) (π t) z) s
    ⟨(Ctx.gateDeal .none x s 1).toList, [], none, []⟩
    (pt := fun t => atZero (orc (calm p u z) (p.own u (τ t) (τ' t) (υ t) (π t) z)) s)
    fun i H v => atZero_loc (c := calm p u z) (own_reads₀ p u hτ hτ' hυ hπ z) s i H v
  simpa only [← own_orc, mine] using this
theorem own_act (z au x b) : Loc l t₀ fun t => (p.own u (τ t) (τ' t) (υ t) (π t) z).act .none au x b := by
  have := (own_reads₀ p u hτ hτ' hυ hπ z).act (c := calm p u z) x au b
  simpa only [← own_orc] using this
theorem own_join (z au x s F) : Loc l t₀ fun t => (p.own u (τ t) (τ' t) (υ t) (π t) z).act F au x (.join s) := by
  have := (own_reads₀ p u hτ hτ' hυ hπ z).actJoin (c := calm p u z) (s := s) x F
  simpa only [← own_orc, Ctx.act] using this
theorem circ_act (z₀) {z : T → Circ Fq (V L) ℕ} (hz : CircReads l t₀ z) (e : ∀ t, z t = orcC z₀ (z t)) (au x b) :
    Loc l t₀ fun t => (p.own u (τ t) (τ' t) (υ t) (π t) (z t)).act .none au x b := by
  have := (own_reads p u hτ hτ' hυ hπ z₀ hz e).act (c := calm p u z₀) x au b
  simpa only [fun t => (own_of p u (τ t) (τ' t) (υ t) (π t) (e t)).symm] using this
theorem patch_act (m : Rec L) (z s) {y : T → Wire → V L} (hy : Loc l t₀ y) (a f au x b) : Loc l t₀ fun t =>
    (p.own u (τ t) (τ' t) (υ t) (π t) (m.circ u (calm p u z) s (y t) a f)).act .none au x b := by
  have hz := patch_reads u m (calm p u z) s hy a f
  have e t := patch_orc u m (calm p u z) s (y t) a f
  generalize (calm p u z).circ = z₀ at e
  exact circ_act p u hτ hτ' hυ hπ z₀ hz e au x b
theorem act_loc (m : Rec L) (z au x b) : Loc l t₀ fun t =>
    (forAct p u (τ t) (τ' t) (υ t) (π t) m (p.own u (τ t) (τ' t) (υ t) (π t) z) x b).act
      (if b matches .join _ then .only .joinAnyShare else .none) au x b := by
  cases b with
  | arith a =>
    refine Loc.of_ev ((patch_act p u hτ hτ' hυ hπ m z a.sid (mine_loc p u hτ hτ' hυ hπ z x a.sid)
      (p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0)) (a matches .toKings _ .coms) au x (.arith a)).ev.mono
      fun t e => ?_)
    rw [forAct_arith, forAct_arith]
    exact e
  | join s => exact own_join p u hτ hτ' hυ hπ z au x s _
  | _ => exact own_act p u hτ hτ' hυ hπ z au x _
include hς in
theorem play_loc (m : Rec L) (a σ) : Loc l t₀ fun t => p.move (τ t) (ς t) (p.play u H (τ t) (τ' t) (υ t) (π t) m) a σ := by
  refine move_of p hτ hς a σ fun a' => ?_
  by_cases hl : ∃ pid b, a' = .loc pid b
  · obtain ⟨pid, b, rfl⟩ := hl
    simp only [play_act, own_auth]
    generalize p.circuit u H = z
    exact Loc.bind (.const (σ.running pid)) fun x => (act_loc p u hτ hτ' hυ hπ m z _ x b).comp (Option.map (σ.add pid x))
  · push Not at hl
    simpa only [play_other p u _ _ _ _ m hl] using Loc.const _
theorem gate_loc (z x s st) : Loc l t₀ fun t => (p.own u (τ t) (τ' t) (υ t) (π t) z).gate .none x s st 1 := by
  have := (own_reads₀ p u hτ hτ' hυ hπ z).gate (c := calm p u z) (s := s) x st 1
  simpa only [← own_orc] using this
theorem before_loc (m : Rec L) (x s pub st) : Loc l t₀ fun t => p.before u H (τ t) (τ' t) (υ t) (π t) m x s pub st := by
  filter_upwards [(mine_loc p u hτ hτ' hυ hπ (p.circuit u H) x s).ev] with t e
  cases st with
  | coms =>
    simp only [Setup.before, own_newChunk, own_newVal, own_shapeOn]
    rw [e]
  | _ => simp only [Setup.before]
include hς
omit hτ hτ' hυ hπ in
theorem open_loc (x) : Loc l t₀ fun t => p.open (ς t) x := Loc.ite (.const _) (hς x)
theorem ahead_loc (m : Rec L) (a) : Loc l t₀ fun t => p.ahead u H (τ t) (τ' t) (υ t) (ς t) (π t) m a := by
  have start pid s st : Loc l t₀ fun t => ((m.σ.running pid).bind fun x =>
      ((p.own u (τ t) (τ' t) (υ t) (π t) (p.circuit u H)).gate .none x s st 1).map fun pub =>
        p.before u H (τ t) (τ' t) (υ t) (π t) m x s pub st).getD (pure m) :=
    (Loc.bind (.const _) fun x => Loc.omap (gate_loc p u hτ hτ' hυ hπ _ x s st) fun pub =>
      before_loc p u hτ hτ' hυ hπ m x s pub st).comp fun o => o.getD (pure m)
  unfold Setup.ahead
  refine Loc.cond ((play_loc p u hτ hτ' hυ (open_loc p hς) hπ m a m.σ).comp Option.isNone) (.const _) ?_
  split
  · exact .const _
  · exact start ..
  · exact start ..
  · exact .const _
theorem answer_loc {σ : Type} (h : (x : Ask) → σ → Coin.P (x.Reply × σ)) (x : Call₂ (V L)) (m : Rec L) (s : σ) :
    Loc l t₀ fun t => (p.answer u H (τ t) (τ' t) (υ t) (ς t) (π t) x m).serve h s := by
  rcases x with (x | ⟨s', b, i, j, h', x⟩ | x | a) | x | ⟨x, v⟩
  · have : Loc l t₀ fun t => (p.reply H (τ t) (υ t) 0 (fun _ _ => none) (.old (.hash x)) m.σ).1 := by
      cases x <;> first | exact hτ _ | exact .const _
    exact this.comp fun y => (pure (y, m) : Game.Sim (V L × Rec L)).serve h s
  · exact .const _
  · exact .const _
  · simp only [Setup.answer, serve_bind]
    refine bind_loc' ((ahead_loc p u hτ hτ' hυ hς hπ m a).comp fun y => y.serve h s) fun r => ?_
    exact (play_loc p u hτ hτ' hυ (open_loc p hς) hπ r.1 a r.1.σ).comp fun σ' =>
      (pure (σ'.map fun σ' => (p.hide σ', []), { r.1 with σ := σ'.getD r.1.σ }) : Game.Sim (Option (Seen L) × Rec L)).serve h r.2
  · exact (hυ x).comp fun y => (pure (y, m) : Game.Sim (V L × Rec L)).serve h s
  · exact .const _
end Gyre.Async.Coupling.Cover
