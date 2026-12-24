import Gyre.Async.Proof.Fallback.CoverText
import Gyre.Async.Proof.Keygen.CoverActs
import Gyre.Async.Proof.Keygen.CoverLuck
import Gyre.Async.Proof.Keys.CircGood
import Gyre.Async.Proof.Keys.CoverBox
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Cover
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Gyre.Async.Base.Cover Classical Filter
variable {L : Type} [Field L] [Algebra Fq L] {T : Type} {l : Filter T} {t₀ : T}
variable {τ τ' : T → Place (V L) → V L} {υ : T → MulCall (V L) → V L} {ς : T → SaltName (V L) → ℕ} {π : T → PadName L → V L}
  {H : T → Bytes → Common.Out} (p : Game.Setup L) (u : Public)

structure CircReads (l : Filter T) (t₀ : T) (z : T → Circ Fq (V L) ℕ) : Prop extends Base.Cover.CircReads l t₀ z where
  omega : Loc l t₀ fun t => (z t).omega
  tee : ∀ xs, Loc l t₀ fun t => (z t).tee xs
  bits : ∀ s η vals k j, Loc l t₀ fun t => (z t).bits s η vals k j
theorem CircReads.const (z : Circ Fq (V L) ℕ) : CircReads l t₀ fun _ => z :=
  ⟨⟨fun _ _ _ _ _ => .const _, fun _ _ _ _ => .const _, fun _ _ _ _ => .const _, fun _ _ _ _ => .const _,
    fun _ _ _ _ => .const _, fun _ _ _ _ _ => .const _, fun _ _ => .const _⟩, .const _, fun _ => .const _, fun _ _ _ _ _ => .const _⟩
def orcC (z₀ z : Circ Fq (V L) ℕ) : Circ Fq (V L) ℕ :=
  { z₀ with forms := z.forms, prods := z.prods, runs := z.runs, live := z.live, accepts := z.accepts, result := z.result
            omega := z.omega, tee := z.tee, bits := z.bits }
def padded (τ : Place (V L) → V L) (π : PadName L → V L) (circ : Circ Fq (V L) ℕ)
    (strm : Sd L → ℕ → ℕ → ℕ → V L → Use → V L) : Ctx Fq (V L) ℕ :=
  { p.bare τ u.1 circ 0 strm with
    pad := fun q s j r k => (p.draw (π (q, s, j, r, k, false)) (.point (.share k)), p.draw (π (q, s, j, r, k, true)) (.point (.opn k))) }
theorem params_eq (τ υ π circ strm) : p.params u τ υ π circ strm = prov p τ υ (padded p u τ π circ strm) := rfl
theorem padded_orc (τ π strm) {z₀ z : Circ Fq (V L) ℕ} (h : z = orcC z₀ z) :
    padded p u τ π z strm = orc (still p.toSetup u.1 z₀ 0) (padded p u τ π z strm) := by
  rw [h]
  rfl
theorem padded_reads (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hπ : ∀ x, Loc l t₀ fun t => π t x) {z : T → Circ Fq (V L) ℕ}
    (hz : CircReads l t₀ z) {strm : T → Sd L → ℕ → ℕ → ℕ → V L → Use → V L}
    (hs : ∀ s b i j key u, Loc l t₀ fun t => strm t s b i j key u) :
    Reads l t₀ (fun _ _ => []) fun t => padded p u (τ t) (π t) (z t) (strm t) :=
  ⟨fun s b i j key u => (hs s b i j key u).comp (p.draw · u),
    fun s i prev N ro v => Loc.comp₂ (fun (a : V L) (n : ℕ) => colWeight (fun b => diag (nth a (28 + b)))
      (1 + (n + masks s prev + s.f) / (s.f + 1)) v) (hτ (.deal s i 0 ⟨prev, N, ro, [], []⟩)) (hz.rows s prev),
    fun s i prev N ro g => (hτ (.deal s i 3 ⟨prev, N, ro, [], []⟩)).comp fun a => Whole.bitProd 28 (fun b => diag (nth a b)) g,
    fun _ _ _ _ _ _ => .const _, fun _ _ _ _ _ _ _ => .const _,
    fun dg => (hτ (.kings dg)).comp fun a => Whole.bitProd 28 fun b => diag (nth a b),
    fun _ _ _ _ _ _ _ _ => .const _, fun _ _ _ _ _ _ _ => .const _, fun _ _ _ _ _ _ _ => .const _,
    fun _ _ _ _ _ => .const _, fun _ _ _ _ _ _ _ _ => .const _,
    hz.forms, hz.prods, hz.runs, hz.live, hz.accepts, hz.result,
    fun q s j r k => Loc.comp₂ (fun a b => (p.draw a (.point (.share k)), p.draw b (.point (.opn k))))
      (hπ (q, s, j, r, k, false)) (hπ (q, s, j, r, k, true)),
    hz.omega, hz.tee, hz.bits, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩

theorem circuit_orc (G) : p.circuit u G = orcC (p.circuit u 0) (p.circuit u G) := by
  simp only [orcC, Setup.circuit, Plan.circ, Setup.whole, Setup.base]
theorem circuit_reads (hH : ∀ t, H t = H t₀) : CircReads l t₀ fun t => p.circuit u (H t) := by
  have e : (fun t => p.circuit u (H t)) = fun _ => p.circuit u (H t₀) := funext fun t => by rw [hH t]
  rw [e]
  exact CircReads.const _
def calm (z : Circ Fq (V L) ℕ) : Ctx Fq (V L) ℕ := fixed p (still p.toSetup u.1 z 0)
theorem game_eq (τ υ π G) : p.game u G τ υ π = prov p τ υ (orc (still p.toSetup u.1 (p.circuit u 0) 0)
    (padded p u τ π (p.circuit u G) (textStrm p.toSetup τ))) := by
  rw [← padded_orc p u τ π _ (circuit_orc p u G), ← params_eq]
  rfl
theorem game_orc (τ υ π G) : p.game u G τ υ π = orc (calm p u (p.circuit u 0)) (p.game u G τ υ π) := by
  rw [game_eq, calm, ← proved_orc]

theorem resolve_loc (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hς : ∀ x, Loc l t₀ fun t => ς t x) (σ a) :
    Loc l t₀ fun t => p.resolve (τ t) (ς t) σ a := by
  unfold Setup.resolve
  split
  · exact .const _
  · exact .const _
  · exact .const _
  · exact Fallback.Cover.resolve_loc p.toSetup hτ hς _ σ _
theorem move_of (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hς : ∀ x, Loc l t₀ fun t => ς t x) (a σ)
    {step : T → Act ℕ (V L) → State ℕ (V L) → Option (State ℕ (V L))} (h : ∀ a', Loc l t₀ fun t => step t a' σ) :
    Loc l t₀ fun t => p.move (τ t) (ς t) (step t) a σ :=
  Loc.comp (Option.filter _) (Loc.bind (resolve_loc p hτ hς σ a) h)

theorem keys_of {c : T → Ctx Fq (V L) ℕ} (hv : ∀ s pub, Loc l t₀ fun t => (c t).stepVals .none s pub .pub ((c t).truePt s 0))
    (σ) : Loc l t₀ fun t => p.keysIn u (c t) σ := by
  filter_upwards [Loc.list (L := used σ) fun y _ => hv y.1 y.2.2] with t e
  refine List.filterMap_congr fun ⟨s, st, pub⟩ hy => ?_
  cases st <;> first | rfl | simp only [e _ hy]
theorem padded_pre (τ τ' π π' strm strm') {z z' : Circ Fq (V L) ℕ} (h1 : z.prods = z'.prods)
    (h2 : ∀ s η m vals j, z.forms s η m vals (.pre j) = z'.forms s η m vals (.pre j))
    (h3 : z.omega = z'.omega ∧ z.tee = z'.tee ∧ z.bits = z'.bits) :
    Pre (padded p u τ π z strm) (padded p u τ' π' z' strm') := ⟨h1, h2, h3⟩
theorem proved_noLuck (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hυ : ∀ x, Loc l t₀ fun t => υ t x) {c : Ctx Fq (V L) ℕ}
    {o : T → Ctx Fq (V L) ℕ} {sup} (h : Reads l t₀ sup o) (hp : ∀ t, Pre (o t) (o t₀)) (σ) :
    Loc l t₀ fun t => (prov p (τ t) (υ t) (orc c (o t))).NoLuck σ := by
  have hl t s η vals st : Whole.listOf (orc c (o t)) s η vals st = Whole.listOf (orc c (o t₀)) s η vals st := by
    cases st with
    | pre j => exact congrArg (fun f : Sid ℕ (V L) → Shape → _ → ℕ → List _ =>
        (f s η vals j).map fun z => (Whole.firstF z.1, Whole.firstF z.2.1, Whole.firstF z.2.2)) (hp t).1
    | _ => rfl
  have := (proved_reads (c := c) p hτ hυ h).noLuck (c := fixed p c) hp
    (fun s ys ds st j pf e => mulForms_loc p hυ s ys ds st j pf e (fun vals => ⟨ds, [], none, vals⟩) (fun _ => rfl)
      (.of_all fun t => funext fun _ => hl t _ _ _ _))
    (fun s η st j pf e => chkForms_loc p hτ h s η st j pf e id (.of_all fun t => funext fun _ => hl t _ _ _ _)) σ
  simpa only [← proved_orc] using this

variable (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hυ : ∀ x, Loc l t₀ fun t => υ t x) (hς : ∀ x, Loc l t₀ fun t => ς t x)
  (hπ : ∀ x, Loc l t₀ fun t => π t x) (hH : ∀ t, H t = H t₀)
include hτ hυ hπ hH
theorem game_reads : Reads l t₀ (calm p u (p.circuit u 0)).layout fun t => p.game u (H t) (τ t) (υ t) (π t) := by
  simp only [game_eq]
  exact proved_reads p hτ hυ (padded_reads p u hτ hπ (circuit_reads p u hH) (textStrm_loc p.toSetup hτ))
theorem step_loc (a σ) : Loc l t₀ fun t => (p.game u (H t) (τ t) (υ t) (π t)).step .none a σ := by
  refine Loc.of_ev (((game_reads p u hτ hυ hπ hH).step (c := calm p u (p.circuit u 0)) a σ).ev.mono fun t e => ?_)
  rwa [← game_orc, ← game_orc] at e
include hς in
theorem move_loc (a σ) : Loc l t₀ fun t => p.move (τ t) (ς t) ((p.game u (H t) (τ t) (υ t) (π t)).step .none) a σ :=
  move_of p hτ hς a σ fun a' => step_loc p u hτ hυ hπ hH a' σ
include hς in
theorem reply_loc (x σ) : Loc l t₀ fun t =>
    p.reply (H t) (τ t) (υ t) (ς t) ((p.game u (H t) (τ t) (υ t) (π t)).step .none) x σ := by
  rcases x with (x | ⟨s, b, i, j, h, x⟩ | x | a) | x | ⟨x, v⟩
  · cases x <;> first | exact .const _ | exact (hτ _).comp (·, σ)
  · filter_upwards [(keys_loc hτ s b i).ev, (hτ (.offset s b i j)).ev] with t e1 e2
    have e : p.Right (τ t) s b i j h x = p.Right (τ t₀) s b i j h x := by simp only [Setup.Right, e1, e2]
    simp only [Setup.reply, e]
  · exact .of_all fun t => by rw [hH t]; simp only [Setup.reply]
  · exact Loc.app (fun t (r : Option (State ℕ (V L))) => (r.map fun σ' => (p.hide σ', p.bared (τ t) σ'), r.getD σ))
      (move_loc p u hτ hυ hς hπ hH a σ)
      ((Loc.omap (.const _) fun σ' => (bared_loc p.toSetup hτ σ').comp fun z => (p.hide σ', z)).comp (·, _))
  · exact (hυ x).comp (·, σ)
  · exact (hς x).comp fun u => (if p.pair x.1 x.2.2.1 x.2.2.2 ∧ v = u then some (vectorAt σ x) else none, σ)
theorem keysIn_loc (σ) : Loc l t₀ fun t => p.keysIn u (p.game u (H t) (τ t) (υ t) (π t)) σ := by
  have h := game_reads p u hτ hυ hπ hH
  have hv s pub : Loc l t₀ fun t => (p.game u (H t) (τ t) (υ t) (π t)).stepVals .none s pub .pub
      ((p.game u (H t) (τ t) (υ t) (π t)).truePt s 0) := by
    have := h.stepVals (c := calm p u (p.circuit u 0)) (s := s)
      (pt := fun t => (orc (calm p u (p.circuit u 0)) (p.game u (H t) (τ t) (υ t) (π t))).truePt s 0)
      (fun i G v => h.truePt (c := calm p u (p.circuit u 0)) (s := s) 0 i G v) pub .pub
    simpa only [← game_orc] using this
  exact keys_of p u hv σ
theorem noLuck_loc (σ) : Loc l t₀ fun t => (p.game u (H t) (τ t) (υ t) (π t)).NoLuck σ := by
  have e : (fun t => (p.game u (H t) (τ t) (υ t) (π t)).NoLuck σ) = fun t => (p.game u (H t₀) (τ t) (υ t) (π t)).NoLuck σ :=
    funext fun t => by rw [hH t]
  rw [e]
  simp only [game_eq]
  exact proved_noLuck p hτ hυ (padded_reads p u hτ hπ (CircReads.const _) (textStrm_loc p.toSetup hτ))
    (fun t => padded_pre p u _ _ _ _ _ _ rfl (fun _ _ _ _ _ => rfl) ⟨rfl, rfl, rfl⟩) σ
end Gyre.Async.Coupling.Cover
