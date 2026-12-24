import Gyre.Async.Proof.Signing.SignsCtlProb
import Gyre.Async.Witness.Keys.Ok
/-! # A control for `Game.Simulates`: changed handlers and a refuting test

This module defines `SimulatesBy`. It states `Game.Simulates` with other handlers of the adversary's calls, one in the
game and one in the simulator. With the handlers that the game and the simulator of this protocol use, `SimulatesBy`
is `Game.Simulates`.

The lemma `refute` says when the claim fails. A test passes on all tables in the game. In the simulator it passes only
if one entry of its second table takes one value. -/
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Game.Ctl
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
open Gyre.Async.Base.Ctl
open Gyre.Async.Base
open Gyre.Async.Game (K48)
open Gyre.Async.Wit48
open scoped ENNReal

section Claim
variable (L : Type) [Field L] [Algebra Fq L]
/-- A handler of the adversary's calls in the game. It takes the setup, the FIPS 204 hash, the tables for places, products
and salts, and the context of parameters. It maps a call and a state to a reply and the next state. -/
abbrev Server := Setup L → (Bytes → Common.Out) → (Place (V L) → V L) → (MulCall (V L) → V L) → (SaltName (V L) → ℕ) →
  Ctx Fq (V L) ℕ → (x : Call₂ (V L)) → State ℕ (V L) → x.Reply × State ℕ (V L)
/-- A handler of the adversary's calls in the simulator. It takes the setup, the public values, the FIPS 204 hash, two
tables for places, and the tables for products, salts and pads (`PadName L`). It maps a call and the records to a
reply and the next records in `Game.Sim`. -/
abbrev Answerer := Setup L → Public → (Bytes → Common.Out) → (Place (V L) → V L) → (Place (V L) → V L) →
  (MulCall (V L) → V L) → (SaltName (V L) → ℕ) → (PadName L → V L) → (x : Call₂ (V L)) → Rec L → Sim (x.Reply × Rec L)
variable {L} [Fintype L] (sv : Server L) (an : Answerer L) (p : Setup L) (H : Bytes → Common.Out) (Ex : Rho → Arith.Mat)
  (S : Inputs L) (𝒜 : Adv L)
/-- `Game.Setup.real` with the handler `sv`. It draws the public values `u` and the tables uniformly and builds the game.
It serves the adversary with `sv` and runs the test on the hash, the keys and the forgery. -/
def realBy (test : Test) : Coin.P Bool := do
  let u : Public := (← Coin.unif Com, ← Coin.unif (Omega → Rho), Ex)
  let τ := inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L)))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L)))
  let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256))); let π := table S.2 (← Coin.unif (S.2 → V L))
  let c := p.game u H τ υ π
  let (f, σ) ← (𝒜 u).serve (fun x σ => pure (sv p H τ υ ς c x σ)) .init
  test (fun x => pure (H x)) (p.keysIn u c σ) f
/-- The simulator's first records. They hold the initial state, empty lists, no entries and zero counters. -/
abbrev blankRec : Rec L := ⟨.init, fun _ => [], fun _ => [], fun _ _ => none, 0, 0, 0, 0, []⟩
/-- `Game.Setup.sim` with the handler `an`. It draws the tables uniformly, with two independent tables `τ` and `τ'` for
places. It serves the adversary with `an` from `blankRec` and returns the adversary's output. -/
def simBy : User := fun u => do
  let τ := inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L))); let τ' := inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L)))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L))); let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256)))
  let π := table S.2 (← Coin.unif (S.2 → V L))
  Prod.fst <$> (𝒜 u).serve (an p u H τ τ' υ ς π) blankRec
/-- The loss term of `SimulatesBy` for a test with `q` and `a` calls. It is `p.luck q a` plus `q / 2 ^ 256` plus the sum
over `j < p.NC` of the `hides` term of the test on `simBy`. -/
def costBy (test : Test) (q a : ℕ) : ℝ :=
  p.luck q a + q / 2 ^ 256 + ∑ j ∈ Finset.range p.NC, hides H (toHide Ex (simBy an p H S 𝒜) test j)
/-- `Game.Simulates` with the handlers `sv` and `an`. It covers every setup with `p.Ok`, every adversary bounded by `q`
and `a`, and every distinguisher `D`. For all large `S`, the probability that `realBy` accepts, minus `costBy`, is at
most the probability that `D` accepts on the routed, keyed `simBy`. -/
def SimulatesBy : Prop := ∀ (p : Setup L) H Ex (𝒜 : Adv L) (q a i : ℕ) (D : Forgery → Bool), p.Ok →
  Bounded 𝒜 q a → ∀ᶠ S in Filter.atTop,
    Coin.Pr (realBy sv p H Ex S 𝒜 fun _ _ f => pure (D f)) - costBy an p H Ex S 𝒜 (fun _ _ f => pure (D f)) q a ≤
           PrH H (keyed (fun _ _ _ r => pure (D r.1)) Ex (routed Ex (simBy an p H S 𝒜) i))
end Claim

def RareS (𝒮 : Base.Sim Forgery) : Prop := ∀ (σ : Type) (h : (x : Arith.Call) → σ → Coin.P (x.Reply × σ)) s T,
  prob (𝒮.serve h s >>= fun r => pure (decide (r.1.msg = []))) T ≤ 1 / 1000
theorem RareS.unif {β : Type} [Fintype β] [Nonempty β] {f : β → Base.Sim Forgery} (h : ∀ b, RareS (f b)) :
    RareS (Coin.unif β >>= f) := fun σ g s T => by
  rw [serve_unif, bind_assoc]
  exact prob_bind_const (fun b T => h b σ g s T) T
theorem RareS.cell {S : Finset (Place U)} {x : Place U} (hx : x ∈ S) {g : (Place U → U) → K48}
    (hg : ∀ τ v, g (Function.update τ x v) = g τ) {f : (Place U → U) → Base.Sim Forgery}
    (h : ∀ τ r, Arith.Leaf (f τ) r → r.msg = [] → τ x 0 = g τ) :
    RareS (Coin.unif (S → U) >>= fun w => f (inField sidOf (table S w))) := by
  intro σ hd s T
  rw [serve_unif, bind_assoc, Ctl.prob_unif]
  refine le_trans (mean_mono _ (g' := fun w : S → U => ind (inField sidOf (table S w) x 0 = g (inField sidOf (table S w)))) fun w _ =>
    prob_le_ind (fun l => ?_) T) ?_
  · obtain ⟨r, l, e⟩ := leaf_bind.1 l
    exact h _ _ (leaf_serve l) (of_decide_eq_true (leaf_pure.1 e).symm)
  have up (w : S → U) (c : field K48 (degree (sidOf x).committee)) :
      inField sidOf (table S (w + Pi.single ⟨x, hx⟩ fun _ => (c : K48))) =
      Function.update (inField sidOf (table S w)) x (inField sidOf (table S w) x + fun _ => (c : K48)) := by
    funext y
    by_cases e : y = x
    · subst e
      funext i
      simp [table, hx, inField, onto_coe]
    · rw [Function.update_of_ne e]
      refine inField_congr _ ?_
      unfold table
      split_ifs with hy
      · simp [Pi.single_eq_of_ne (show (⟨y, hy⟩ : S) ≠ ⟨x, hx⟩ from fun h => e (congrArg Subtype.val h))]
      · rfl
  refine (mean_line (C := field K48 (degree (sidOf x).committee)) (fun c => Pi.single ⟨x, hx⟩ fun _ => (c : K48)) _
    fun w c c' h h' => ?_).trans ?_
  · rw [up, hg, Function.update_self] at h h'
    exact Subtype.ext (add_left_cancel (h.trans h'.symm))
  · exact ENNReal.div_le_div_left (by exact_mod_cast card_big _) _
theorem stock_rare {𝒮 : Attacker} (h : ∀ rho A t ws, RareS (𝒮 rho A t ws)) (H : Bytes → Common.Out) (Ex : Rho → Arith.Mat) :
    PrH H (keyed (fun _ _ _ r => pure (decide (r.1.msg = []))) Ex 𝒮) ≤ 1 / 1000 := by
  refine (ENNReal.toReal_mono (b := 1 / 1000) (by simp) ?_).trans (by simp)
  refine prob_bind_const (fun rho T => prob_bind_const (fun s1 T => prob_bind_const (fun s2 T => ?_) T) T) _
  dsimp only
  rw [play, bind_assoc]
  exact prob_bind_const (fun o T => h _ _ _ _ _ _ _ T) T
def bare0 : Setup K48 := { Wit.kgSetup with NG := 0, NC := 0 }
theorem bare0_ok : bare0.Ok := Wit.kgSetup_ok
theorem map_unif {Q β γ δ : Type} {R : Q → Type} [Fintype β] [Nonempty β] (g : γ → δ) (f : β → Coin.Prog Q R γ) :
    g <$> (Coin.unif β >>= f) = Coin.unif β >>= fun b => g <$> f b := rfl
attribute [local irreducible] Coin.unif RareS many
theorem refute (sv : Server K48) (an : Answerer K48) (𝒜 : Adv K48) {qc a : ℕ} (hq : qc ≤ 2 ^ 64) (ha : a ≤ 2 ^ 64)
    (hB : Bounded 𝒜 qc a) (hu : unbound ≤ 1 / 4) (x : Place U)
    (hreal : ∀ u H τ υ ς π r, Arith.Leaf ((𝒜 u).serve
      (fun x σ => (pure (sv bare0 H τ υ ς (bare0.game u H τ υ π) x σ) : Coin.P _)) .init) r → r.1.msg = [])
    (hsim : ∀ τ, ∃ g : (Place U → U) → K48, (∀ τ' v, g (Function.update τ' x v) = g τ') ∧ ∀ u H τ' υ ς π r,
      Arith.Leaf ((𝒜 u).serve (an bare0 u H τ τ' υ ς π) blankRec) r → r.1.msg = [] → τ' x 0 = g τ') :
    ¬ SimulatesBy sv an := by
  intro h
  have : (Filter.atTop : Filter (Inputs K48)).NeBot := Filter.atTop_neBot_iff.2 ⟨⟨((∅, ∅, ∅), ∅)⟩,
    ⟨fun a b => ⟨((a.1.1 ∪ b.1.1, a.1.2.1 ∪ b.1.2.1, a.1.2.2 ∪ b.1.2.2), a.2 ∪ b.2),
      by simp [Prod.le_def], by simp [Prod.le_def]⟩⟩⟩
  obtain ⟨S, h, hS⟩ := ((h bare0 0 0 𝒜 qc a 0 (fun f => decide (f.msg = [])) bare0_ok hB).and
    (Filter.eventually_ge_atTop ((({x}, ∅, ∅), ∅) : Inputs K48))).exists
  have on rho A t ws : RareS (routed 0 (simBy an bare0 0 S 𝒜) 0 rho A t ws) := by
    unfold routed simBy
    refine RareS.unif fun B => RareS.unif fun h => RareS.unif fun ω => ?_
    dsimp only
    rw [serve_unif, map_unif]
    refine RareS.unif fun w => ?_
    rw [serve_unif, map_unif]
    obtain ⟨g, hg, hl⟩ := hsim (inField sidOf (table S.1.1 w))
    refine RareS.cell (hS.1.1 (Finset.mem_singleton_self x)) hg (f := fun τ' => Prod.fst <$> (do
      let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → U))); let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256)))
      let π := table S.2 (← Coin.unif (S.2 → U))
      Prod.fst <$> (𝒜 _).serve (an bare0 _ 0 (inField sidOf (table S.1.1 w)) τ' υ ς π) blankRec : Sim _).serve _ _) fun τ' y l e => ?_
    obtain ⟨z, l0, rfl⟩ := leaf_map.1 l
    obtain ⟨_, -, l⟩ := leaf_bind.1 (leaf_serve l0)
    obtain ⟨_, -, l⟩ := leaf_bind.1 l
    obtain ⟨_, -, l⟩ := leaf_bind.1 l
    obtain ⟨r, l, e'⟩ := leaf_map.1 l
    exact hl _ _ τ' _ _ _ r l ((congrArg Forgery.msg e').symm.trans e)
  have h1 := stock_rare on 0 0
  have h2 : Coin.Pr (realBy sv bare0 0 0 S 𝒜 fun _ _ f => pure (decide (f.msg = []))) = 1 := by
    rw [Pr_eq, prob_all (fun b l => ?_), ENNReal.toReal_one]
    iterate 6 obtain ⟨_, -, l⟩ := leaf_bind.1 l
    obtain ⟨r, l1, l⟩ := leaf_bind.1 l
    rw [leaf_pure.1 l]
    exact decide_eq_true (hreal _ _ _ _ _ _ r l1)
  have h3 := Wit.first_le bare0 Wit.kgSetup_eps hq ha
  have h4 : (1 : ℝ) / 2 ^ 150 ≤ 1 / 1000 := by norm_num
  have h6 : costBy an bare0 0 0 S 𝒜 (fun _ _ f => pure (decide (f.msg = []))) qc a ≤ 1 / 2 := by
    rw [costBy, show bare0.NC = 0 from rfl, Finset.sum_range_zero, Setup.luck]
    linarith
  rw [h2] at h
  linarith
end Gyre.Async.Game.Ctl
