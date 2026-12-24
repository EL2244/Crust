import HelpedWhiteout.Proof.Lasting
import Common.Tools.Law
/-! # Under strict tags, a run with new nonces and distinct digests follows the machine -/
noncomputable section
namespace HelpedWhiteout.Plan
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {G : Setting} {w : ℕ} {I Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

/-- The chance of the verdict true under a host. -/
def verdict (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R Bool) (s : σ) : ℝ≥0∞ := mean (lawWith h p s) fun r => indB r.1
theorem verdict_seq (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R Bool) (s : σ) :
    verdict h (p >>= f) s = mean (lawWith h p s) fun r => verdict h (f r.1) r.2 := mean_lawWith_seq ..
theorem verdict_map (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (E : α → Prop) (s : σ) :
    verdict h ((fun a => decide (E a)) <$> p) s = mean (lawWith h p s) fun r => ind (E r.1) :=
  (mean_lawWith_map ..).trans (congrArg _ (funext fun r => by by_cases c : E r.1 <;> simp [indB, c]))
section Passed
variable (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (k : (x : Q) → σ → Prog Z V (R x × σ))
/-- A game that passes on the caller's verdict is a mean of such chances. -/
theorem chance_verdict : ∃ (τ : Type) (h : (x : Q) → τ → PMF (R x × τ)) (q : PMF (I × τ)), ∀ B : I → Prog Q R Bool,
    ENNReal.ofReal ((Game.on ν f k fun b _ => pure b).chance B) = mean q fun y => verdict h (B y.1) y.2 := by
  let Γ := Game.on ν f k fun b _ => pure b
  refine ⟨_, Γ.law, (lazyT Γ.ν (raise (Γ.first ())) fun _ => none).map fun y => (y.1.1, y.1.2, y.2), fun B => ?_⟩
  rw [mean_map]
  refine (valued _ _ _ _ Γ B).trans (congrArg _ (funext fun y => congrArg (mean _) (funext fun r => ?_)))
  show PMF.pure r.1 true = _
  cases r.1 <;> simp [indB]
/-- A bound between two callers under every host holds in such a game. -/
theorem chance_le_add {B B' : I → Prog Q R Bool} {e : ℝ≥0∞} (he : e ≠ ⊤)
    (l : ∀ i (τ : Type) (h : (x : Q) → τ → PMF (R x × τ)) t, verdict h (B i) t ≤ verdict h (B' i) t + e) :
    (Game.on ν f k fun b _ => pure b).chance B ≤ (Game.on ν f k fun b _ => pure b).chance B' + e.toReal := by
  obtain ⟨τ, h, q, v⟩ := chance_verdict ν f k
  have := toReal_le_add ENNReal.ofReal_ne_top he ((v B).trans_le ((mean_mono _ fun y _ => l ..).trans_eq
    ((mean_add_const ..).trans (congrArg (· + e) (v B').symm))))
  rwa [ENNReal.toReal_ofReal (chance_nonneg ..), ENNReal.toReal_ofReal (chance_nonneg ..)] at this
end Passed

/-- `Inv` holds after any run of moves. -/
theorem run_inv (tr : Bytes) (p : Prog (Move G) Move.Reply α) : ∀ s given, Inv s given →
    Leaves (fun r => Inv r.1.2 r.2) ((p.serve (fun x s => step tr s x) s).serve strictly given) := by
  induction p using Prog.induction_do with
  | hp a => exact fun _ _ h => h
  | hs β l k ih => exact fun s given h b => ih b s given h
  | hc x k ih =>
    intro s given h
    rw [serve_seq, serve_call, serve_seq]
    exact leaves_bind (lasting G tr s given x h) fun r c => ih _ _ _ c.1
theorem strict_judged (E : Event G w) (𝒜 : Adversary G w) (i : Input G) : strict (judged E 𝒜) i =
    hashH (PK.of i.a i.t).encode >>= fun o => ((𝒜 i).serve (fun x s => step (take 64 o) s x) .start).serve strictly [] >>= fun r =>
      (fun v => decide (E r.1.1 v.1.1 v.1.2 r.1.2)) <$> (verified hashH (.of i.a i.t) r.1.1).serve strictly r.2 := by
  simp only [strict, judged, desk_run, serve_seq, judge, serve_map, _root_.map_bind, Functor.map_map]
  rfl
theorem reaches : Reaches := fun G w 𝒜 E E' h => by
  refine (chance_le_add _ _ _ (e := 0) ENNReal.zero_ne_top fun i τ k t => ?_).trans_eq (add_zero _)
  simp only [strict_judged, verdict_seq, verdict_map, add_zero]
  refine mean_mono _ fun o _ => mean_mono _ fun r hr => mean_mono _ fun v _ => ind_mono fun e => ?_
  obtain ⟨a, b, c⟩ := h _ _ _ _ e
  exact c ((lawWith_leaves (run_inv _ _ _ _ Inv.start) _ r hr).reach a b)
theorem sharp_false (G : Setting) (w : ℕ) (𝒜 : Adversary G w) : sharp (fun _ _ _ _ => False) 𝒜 ≤ 0 := by
  obtain ⟨τ, h, q, v⟩ := chance_verdict (laws Side.law Sessions.Point.law) (sample (unif _ >>= dealer (G := G))) hiddenHost
  refine ENNReal.ofReal_eq_zero.1 ((v _).trans ?_)
  simp only [strict_judged, verdict_seq, verdict_map, ind_false, mean_const]
end HelpedWhiteout.Plan
