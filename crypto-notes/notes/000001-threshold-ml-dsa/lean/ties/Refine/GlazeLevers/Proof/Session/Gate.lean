import Refine.GlazeLevers.Statement.Session
import Refine.GlazeLevers.Proof.Plan
import Refine.GlazeLasting.Proof.Session.Sample
import Refine.GlazeLasting.Proof.Session.Multiply
import Refine.GlazeLasting.Proof.Session.Projected
/-! # Tests that open a step, and facts that all steps use -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64 text)
open GlazeLasting hiding Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big wrap wrap_eq)

variable {α β γ δ : Type}
def ended (s : session.Session) : session.Session := { s with stage := session.ENDED }
/-- The turn of a step. -/
theorem turn_gate {s : session.Session} {σ : Sess} (hs : s.stage.val = σ.stage) (n : U8) {k : session.Session → _ → Result γ} {g : Unit → Go δ}
    {R : γ → Except error.Abort δ → Prop} (stop : ∀ e, k (ended s) (.Break (.Err e)) ⦃ r => R r (.error e) ⦄)
    (pass : σ.stage = n.val → Runs (k (ended s) (.Continue ())) (g ()).run R) :
    Runs (do let (r, s') ← session.Session.turn s n
             let cf ← core.result.Result.Insts.CoreOpsTry.branch r
             k s' cf) (liftM (σ.turn n.val) >>= g).run R := by
  unfold session.Session.turn
  simp only [LawfulMonad.bind_assoc, bind_tc_ok, Std.uncurry_apply_pair]
  exact gate (check_alike _ _ (by rw [← hs]; simp only [decide_eq_true_eq]; exact ⟨congrArg _, UScalar.eq_of_val_eq⟩)) (fun e _ => stop e)
    fun _ _ h _ => pass (need_ok h)
theorem stopped {σ : Sess} {p} (hq : planOf p = σ.plan) {k} {R : α → β → Prop} {s : session.Session} (h : s.stage = session.ENDED) (hp : s.plan = p) (e) :
    Goes σ k R (.Err e) s (.error e) := ⟨rfl, fun _ _ => ⟨by simp [h, session.ENDED, U8.rMax], hp ▸ hq⟩⟩
theorem went {σ k} {R : α → β → Prop} {s a b σ'} (h : R a b) (h' : SessionIs s σ') (t : σ.Then k σ') : Goes σ k R (.Ok a) s (.ok (b, σ')) :=
  ⟨⟨h, h', t⟩, nofun⟩
/-- The constants of the class. -/
def Consts (r : class.Constants) (k : Kind) : Prop := r.rows.val = k.rows ∧ r.cut.val = k.cut ∧ r.z_bits.val = k.zBits ∧ IsChain r.noise k.noise.1 k.noise.2 ∧
  IsChain r.projection k.projection.1 k.projection.2 ∧ IsChain r.product k.product.1 k.product.2 ∧ IsChain r.lane k.lane.1 k.lane.2 ∧ big r.beta_z = k.betaZ ∧
  big r.lane_bound = 2 ^ 111
theorem class_spec [C : Class.Laws] (c : class.Class) : c.constants ⦃ r => Consts r (kind c) ⦄ :=
  spec_mono (C.constants c) fun _ ⟨_, a, b, d, _, e⟩ => ⟨a, b, d, e⟩
theorem constants_spec [Class.Laws] {s : session.Session} {σ : Sess} (h : planOf s.plan = σ.plan) : s.constants ⦃ r => Consts r σ.kind ⦄ := by
  unfold Sess.kind; rw [← h]; exact class_spec _
/-- The sizes of chains, and of beta_z. -/
theorem kind_sizes (c : class.Class) : let top (x : ℕ × ℕ) : ℤ := 155 * (Moulin.Sampler.weights x.1 x.2).sum
    top (kind c).noise + 2 ^ ((kind c).cut - 1) < 2 ^ 60 - 2 ^ 20 ∧ top (kind c).projection < 2 ^ 80 ∧ top (kind c).product < 2 ^ 140 ∧ top (kind c).lane < 2 ^ 140 ∧
      (kind c).betaZ < 2 ^ 160 := by
  cases c <;> decide +kernel
theorem words (l : String) (h : l ∈ ["glaze-levers/early-first", "glaze-levers/early-second", "glaze-levers/toward", "glaze-levers/product", "cm", "er", "dt"]) :
    Spells (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem shl_of (x : I128) (n : ℕ) (hx : x.val = n) (hn : n ≤ 32) (b : U32) (hb : b.val ≤ 80) : (x <<< b : Result I128) ⦃ t => t.val = n * 2 ^ b.val ⦄ := by
  have : (2 : ℤ) ^ b.val ≤ 2 ^ 80 := pow_le_pow_right₀ (by norm_num) hb
  have : (n : ℤ) * 2 ^ b.val ≤ 32 * 2 ^ 80 := mul_le_mul (by omega) this (by positivity) (by norm_num)
  have : (0 : ℤ) ≤ n * 2 ^ b.val := by positivity
  step as ⟨t, ht⟩
  rw [ht, hx, Int.shiftLeft_eq, show I128.size = 2 ^ 128 by simp [I128.size, I128.numBits]]
  exact bmod_small (by rw [abs_lt]; omega)
theorem sess_rows (σ : Sess) : σ.kind.rows = σ.plan.rows := rfl
theorem sess_small (σ : Sess) : 47 ≤ σ.plan.rows ∧ σ.plan.rows ≤ 99 ∧ 59 ≤ σ.kind.cut ∧ σ.kind.cut ≤ 60 ∧ 74 ≤ σ.kind.zBits ∧ σ.kind.zBits ≤ 77 ∧
    σ.plan.sb + σ.kind.cut = 132 := by
  have := kind_small σ.plan.cls; unfold Sess.kind Plan.rows Plan.sb; omega

end Refine.GlazeLevers.Session
