import Common.OracleGames.Proof.CoinCountPure
import Common.OracleGames.Statement.HidePlain
import Common.Prog
import Common.Tools.Mean
import Common.Oracle
import Common.Dist
/-! # The rule Resists gives the rule on plain hosts -/
noncomputable section
namespace Common.Ahead
open Classical
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type} (o : Q → Bool) (h : Bool → (x : Q) → σ → R x × σ) (hit : σ → Q → Prop)
  (d : (x : Q) → R x) (ν : PMF σ)

theorem val_ask (g : (x : Q) → σ → R x × σ) (y : α → σ → ℝ≥0∞) (x : Q) (k : R x → Prog Q R α) (s : σ) :
    val g y (.ask x k) s = val g y (k (g x s).1) (g x s).2 := mean_pure _ _
/-- The answers of the host as plain functions. An ask at a message gets the fixed value d, so that it shows nothing. -/
def ans (b : Bool) : (c : Hide.Call Q Q) → σ → c.Reply R R × σ
  | .send x, s => h false x s
  | .ask p, s | .look p, s => (if o p then (h b p s).1 else d p, s)
/-- The host with no oracle below. -/
def host : Hide.Host R R (fun _ : Empty => Unit) where
  σ := σ
  ν := fun z => z.elim
  start := sample ν
  send x s := pure (h false x s)
  read b s p := pure (if o p then (h b p s).1 else d p)
  hit s p := pure (decide (o p ∧ hit s p))
theorem serve_host (b : Bool) (K : α × σ → Prog Empty (fun _ => Unit) Bool) (T) (D : Hide.Player R R α) : ∀ s,
    lazy (host o h hit d ν).ν ((D.serve ((host o h hit d ν).answer b) s).bind K) T true =
      val (ans o h d b) (fun r s => lazy (host o h hit d ν).ν (K (r, s)) T true) D s := by
  induction D with
  | ret a => exact fun _ => rfl
  | draw p k ih => exact fun s => (PMF.bind_apply ..).trans (mean_congr _ fun c _ => ih c s)
  | ask c k ih => intro s; refine Eq.trans ?_ (val_ask (ans o h d b) _ c k s).symm; cases c <;> exact ih _ _
theorem chance_host (b : Bool) (D : Hide.Player R R α) (out : α → σ → Prop) :
    Hide.chance (host o h hit d ν) b D (fun r s => pure (decide (out r s))) =
      (mean ν (val (ans o h d b) (fun r s => ind (out r s)) D)).toReal := by
  refine congrArg ENNReal.toReal ((PMF.bind_apply ..).trans (mean_congr _ fun s _ => (serve_host o h hit d ν b _ _ D s).trans ?_))
  congr 1
  funext r s
  show PMF.pure _ true = _
  by_cases e : out r s <;> simp [ind, e]
/-- A player as a program of the plain interface, which answers its own asks at messages. -/
def unplay : Hide.Player R R α → Prog Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun c => unplay (k c)
  | .ask (.send x) k => .ask x fun r => unplay (k r)
  | .ask (.ask p) k => if o p then .ask p fun r => unplay (k r) else unplay (k (d p))
  | .ask (.look p) k => if o p then .ask p fun r => unplay (k r) else unplay (k (d p))
variable {o h hit}
theorem val_unplay (hp : Pair o h hit) (g : α → σ → ℝ≥0∞) (D : Hide.Player R R α) :
    ∀ s, val (ans o h d false) g D s = val (h false) g (unplay o d D) s := by
  induction D with
  | ret a => exact fun _ => rfl
  | draw p k ih => exact fun s => mean_congr _ fun c _ => ih c s
  | ask c k ih =>
    intro s
    rw [val_ask, ih]
    cases c with
    | send x => rw [unplay, val_ask]; rfl
    | ask p | look p =>
      rw [unplay]
      by_cases e : o p
      · rw [if_pos e, val_ask, hp.keep _ _ _ e]; simp only [ans, if_pos e]
      · rw [if_neg e]; simp only [ans, if_neg e]
theorem val_player (hp : Pair o h hit) (b : Bool) (g : α → σ → ℝ≥0∞) (a : Prog Q R α) :
    ∀ s, val (ans o h d b) g (Hide.playerLaw o a) s = val (h b) g a s := by
  induction a with
  | ret a => exact fun _ => rfl
  | draw p k ih => exact fun s => mean_congr _ fun c _ => ih c s
  | ask x k ih =>
    intro s
    rw [Hide.playerLaw]
    by_cases e : o x
    · rw [if_pos e, val_ask, val_ask, ih, hp.keep _ _ _ e]; simp only [ans, if_pos e]
    · have : h false x s = h b x s := by
        cases b
        exacts [rfl, (hp.same x s fun k => e k.1).symm]
      rw [if_neg e, val_ask, val_ask, ih, ← this]; rfl

theorem bridgedOn {β : Q → Q} (hβ : ∀ y, o (β y) = o y) {a : Prog Q R α} {μ x e : ℝ} (hμ : 0 ≤ μ)
    (hR : Hide.ResistsOn β (Hide.playerLaw o a) μ x e) : RuleOn β o a μ x e := fun σ ν h hit out hp inv hid => by
  let d : (x : Q) → R x := fun x => (h false x ν.support_nonempty.some).1
  have key := hR _ _ (host o h hit d ν) (fun r s => pure (decide (out r s)))
    ⟨fun _ _ _ => trivial, fun _ _ => trivial, fun g s p e => ?_⟩ (fun s p => congrArg pure (decide_eq_decide.2 (and_congr (by rw [hβ]) (inv s p)))) fun P => ?_
  · rw [chance_host, chance_host] at key
    simpa only [funext (val_player d hp _ _ a)] using key
  · have e : ¬ (o p ∧ hit s p) := fun k => by
      have : PMF.pure (decide (o p ∧ hit s p)) true = PMF.pure false true := congrArg (· true) e
      simp [k] at this
    show PMF.pure _ = PMF.pure _
    rw [hp.same p s e]
  · have e : (fun (r : Option Q) s => r.elim (pure false) ((host o h hit d ν).hit s)) =
        fun r s => pure (@decide (∃ y ∈ r, o y ∧ hit s y) (propDecidable _)) := by
      funext r s
      cases r <;> simp [host]
    refine ((congrArg (Hide.chance _ false P) e).trans (chance_host o h hit d ν false P fun r s =>
      ∃ y ∈ r, o y ∧ hit s y)).trans_le (ENNReal.toReal_le_of_le_ofReal hμ ?_)
    rw [funext (val_unplay d hp _ P)]
    simpa only [mean_map] using Join.le_const_of_pure (h := fun x s => PMF.pure (h false x s))
      (g := fun r s => ind (∃ y ∈ r, o y ∧ hit s y)) (fun _ _ => ind_le_one _) (ν.map fun s => ((), s))
      (fun _ => unplay o d P) _ fun p' hp' => by simpa only [mean_map] using hid _ (hp' ()).plain
theorem resistsOn_of {X : Type} {Y : X → Type} {D : Hide.Player R Y α} {μ x e : ℝ} (β : X → X)
    (h : Hide.Resists D μ x e) : Hide.ResistsOn β D μ x e := fun Z V C out ok _ => h Z V C out ok
theorem bridged : Bridged := fun _ _ _ _ _ _ _ _ hμ hR σ ν h hit out hp =>
  bridgedOn (β := id) (fun _ => rfl) hμ (resistsOn_of id hR) σ ν h hit out hp fun _ _ => Iff.rfl
theorem bridged_stems : BridgedOn := fun _ _ _ _ _ _ _ _ _ h => bridgedOn h
end Common.Ahead
