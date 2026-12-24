import Sylvanite.Proof.Math.Uc.JkxFail
import Sylvanite.Proof.Math.Uc.JkxAmend
import Sylvanite.Proof.Math.Live.EndFinal
/-! Fig. 3 from the simulation theorem and liveness. -/
open ENNReal
namespace Sylvanite.Final.Uc.Jkx
open _root_.Sylvanite.Comp hiding pure
open Model Privacy
variable {Leak α : Type} {free : Bytes → Prop} {len : ℕ} {pre tag shown n}

theorem Bounded.under {E : Env Final.Rom free len Leak α} (h : Bounded E n) :
    Within (under pre tag shown E) Uc.Call.srvCalls Uc.Call.cliCalls n.count ∧
      Calls (under pre tag shown E) Uc.Call.wHash n.free := by
  have key : ∀ {w : Call free len → ℕ} {w' : Uc.Call free → ℕ} {m}, Calls E w m →
      (∀ q h, w' (.hash q h) ≤ w (.hash q h)) → w' (.key none) ≤ w (.party .init) →
      (∀ x, w' (.value 0 tag x.1) ≤ w (.party (.offline x))) → w' (.corrupt 0) = 0 →
      (∀ a pk c x, w' (.cli (.load (.full pk none))) + w' (.cli (.start c tag [x])) ≤ w (.adv (.key a pk))) →
      (∀ a r, w' (.eval 0 tag r) ≤ w (.adv (.req a r))) →
      (∀ a j r, w' (.cli (.finish j r)) ≤ w (.adv (.resp a r))) →
      Calls (Jkx.under pre tag shown E) w' m := by
    intro w w' m hw h₁ h₂ h₃ h₄ h₅ h₆ h₇
    refine (Calls.wrap (fun q s => ?_) hw _).map _
    rcases q with _ | (_ | _ | _ | _) | (_ | _ | _ | _) <;> simp only [protocol] <;> (try split) <;>
      first
      | exact .pure ..
      | exact ((Calls.call ..).map _).mono (by first | apply h₁ | apply h₂ | apply h₃ | apply h₆ | apply h₇ | simp [h₄])
      | exact ((Calls.call ..).bind fun _ => (Calls.call ..).bind fun _ => .pure _ _ 0).mono (h₅ ..)
  have z := Calls.zero E
  have hh : Model.Hashes (Jkx.under pre tag shown E) (n.hash + 0) := by
    refine (Hashes.wrap (fun q s => ?_) h.hash z _).map _
    rcases q with _ | (_ | _ | _ | _) | (_ | _ | _ | _) <;> simp only [protocol] <;> (try split) <;>
      first
      | exact .pure ..
      | exact (Hashes.call ..).map _
      | exact (Hashes.call ..).bind fun _ => (Hashes.call ..).bind fun _ => .pure _ 0
  refine ⟨⟨hh, key h.init ?_ ?_ ?_ ?_ ?_ ?_ ?_, key z ?_ ?_ ?_ ?_ ?_ ?_ ?_, key h.req ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    key h.offline ?_ ?_ ?_ ?_ ?_ ?_ ?_, key z ?_ ?_ ?_ ?_ ?_ ?_ ?_, key z ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    key z ?_ ?_ ?_ ?_ ?_ ?_ ?_, key h.key ?_ ?_ ?_ ?_ ?_ ?_ ?_, key h.key ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    key h.resp ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩, key h.free ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intros <;> rfl

theorem within_map {G RG β} {A : Final.Rom.Adv G RG α} {s c n} (h : Within A s c n) (f : α → β) :
    Within (f <$> A) s c n :=
  ⟨h.hash.map f, h.key.map f, h.upkeep.map f, h.eval.map f, h.value.map f, h.check.map f,
    h.session.map f, h.close.map f, h.load.map f, h.start.map f, h.finish.map f⟩

theorem gap_le_of_lift {r i : PMF (Bool × Bool)} {j : PMF Bool} {ε : ℝ≥0∞}
    (h : Lift (fun o y => o.2 = true ∨ o.1 = y) 0 i j)
    (hε : ∀ b, gap (r.map (side b) true) (i.map (side b) true) ≤ ε) :
    gap (r.map Prod.fst true) (j true) ≤ ε + Pr r (·.2 = true) := by
  have one : ∀ b, Pr (r.map Prod.fst) (· = b) ≤ Pr j (· = b) + (ε + Pr r (·.2 = true)) := fun b => by
    have a : Pr r (side b · = true) ≤ Pr i (side b · = true) + ε := by
      simpa only [← pr_true_eq, Pr_map] using
        (le_add_adv (r.map (side b)) (i.map (side b))).trans (add_le_add le_rfl (hε b))
    have c : Pr i (side b · = true) ≤ Pr j (· = b) := by
      simpa using h.pr_le (E := (side b · = true)) (E' := (· = b)) fun o y e m => by
        simp only [side, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at m
        exact (e.resolve_left (by simp [m.2])) ▸ m.1
    rw [Pr_map, ← add_assoc]
    refine le_trans (Pr_mono _ fun o _ m => ?_) ((Pr_or r (side b · = true) _).trans
      (add_le_add (a.trans (add_le_add c le_rfl)) le_rfl))
    cases e : o.2 <;> simp [side, e, m]
  refine adv_le_of_close (Close.of_le fun E => ?_)
  by_cases ht : E true <;> by_cases hf : E false
  · rw [show E = fun _ => True from funext fun b => by cases b <;> simp [*], Pr_true, Pr_true]
    exact le_self_add
  · rw [show E = (· = true) from funext fun b => by cases b <;> simp [*]]; exact one _
  · rw [show E = (· = false) from funext fun b => by cases b <;> simp [*]]; exact one _
  · rw [show E = fun _ => False from funext fun b => by cases b <;> simp [*], Pr_false]
    exact zero_le

variable {Z : Suite} [Nonempty (Fin Z.P.m)] {real : ℕ∞ → Uc.Env Final.Rom free Leak Bool → ℝ≥0∞}
  {S S' : Scheme Bytes (Bridge.RB Bytes Block) Leak} {X : Uc.Simulator Final.Rom World.strings Leak}
  {C : Z.Setup} {red} {k : Numbers}

/-- What the proof needs of the real parties: they act like `S'`, which is deterministic where the
server is, makes few queries and rarely fails. -/
structure Runs (real : ℕ∞ → Uc.Env Final.Rom free Leak Bool → ℝ≥0∞)
    (S' : Scheme Bytes (Bridge.RB Bytes Block) Leak) (ok : Bytes → List Bytes → Prop)
    (live : ℕ → ℝ≥0∞) : Prop where
  real : ∀ lim E, real lim E = Uc.real S' lim E true
  keyGen : ∀ H, ∀ σ ∈ S'.seed.support, ∃ k, Gives H (S'.keyGen σ) k
  evaluate : ∀ H sk t x, ∃ y, Gives H (S'.evaluate sk t x) y
  costs : ∃ Y, ∃ c ≤ 2 ^ 9, S'.Costs Y (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 c
  live : ∀ tag x₀ A q T, (∀ s, (A s).QBound q) → q + 2 ^ 42 ≤ T →
    Pr (out (unif _) (S'.honest ok fun _ _ => pure (tag, [x₀])) []) (· = false) +
      Pr (out (unif _) (misses S' tag x₀ A) []) (· = true) ≤ live T

theorem fig3 {ok live} (h : Simulates real S X C red k) (hr : Runs real S' ok live)
    (hp : S'.reqId = S.reqId) (hn : S.nOut = 1) (hX : Inert X) : Fig3 real S X C red k ok live := by
  intro shown tag len E n T hok hE hT F
  obtain ⟨hw, hg⟩ := hE.under (pre := S.reqId) (tag := tag) (shown := shown)
  have sim := fun b => h ⊤ _ n.count n.free T (within_map hw (side b)) (hg.map _) Nat.one_pos hT
  refine ⟨?_, fun b => (sim b).2⟩
  have lift : Lift (fun o y => o.2 = true ∨ o.1 = y) 0 (Uc.ideal S X false ⊤ (under S.reqId tag shown E))
      (ideal ⟨true, shown⟩ (srv tag) (simulator S X false ⊤ tag len) E) := by
    cases shown
    · rw [ideal_muted (@Pointwise.rom _ _ _ (_) (_)) hX.quiet, ← under_muted]; exact ideal_lift hn _
    · exact ideal_lift hn E
  rw [hr.real, real_map]
  refine (gap_le_of_lift lift fun b => ?_).trans (add_le_add le_rfl ?_)
  · rw [← real_map, ← ideal_map, ← hr.real]
    exact (sim b).1.trans (le_iSup (fun b => bound C k (F b) n.count T) b)
  · obtain ⟨Y, c, hc', hc⟩ := hr.costs
    rw [← hp]
    have := Nat.mul_le_mul_right n.offline hc'
    exact (failed_le ⟨List.replicate len 0, by simp⟩ (hok _) hr.keyGen hr.evaluate E).trans
      (hr.live _ _ _ _ _ (cost_pick hc hE) (by unfold Tally.calls; linarith))

/-- The same when the leakage is shown through `f`, as for the code. -/
theorem Runs.mapLeak {Leak'} (f : Leak → Leak') {ok live}
    (h : Runs (free := free) (fun lim E => Uc.real S' lim E true) S' ok live) {real'}
    (e : ∀ lim E, real' lim E = Uc.real (S'.mapLeak f) lim E true) :
    Runs (free := free) real' (S'.mapLeak f) ok live where
  real := e
  keyGen H σ hσ := let ⟨k, hk⟩ := h.keyGen H σ hσ
    ⟨Prod.map f id k, (eval_map ..).trans (by rw [hk, PMF.pure_map])⟩
  evaluate H sk t x := let ⟨k, hk⟩ := h.evaluate H sk t x
    ⟨Prod.map f id k, (eval_map ..).trans (by rw [hk, PMF.pure_map])⟩
  costs := let ⟨Y, c, hc, k⟩ := h.costs
    ⟨Y.mapLeak f, c, hc, k.derive, fun _ => (k.keyGen _).map _, fun _ => (k.upkeep _).map _,
      fun _ _ => (k.validate ..).map _, k.shorten, fun _ _ => (k.stored ..).map _,
      fun _ _ _ => (k.blind ..).map _, fun _ _ _ => (k.start ..).map _,
      fun _ _ _ => (k.blindEval ..).map _, fun _ _ => (k.finalize ..).map _,
      fun _ _ => (k.finish ..).map _, fun _ _ _ => (k.evaluate ..).map _,
      fun _ _ _ _ => (k.verify ..).map _, k.xfn, k.fn⟩
  live t x A q T hq hT := by
    rw [Scheme.mapLeak_honest, mapLeak_misses]; exact h.live t x A q T hq hT

theorem Inert.mapLeak {Leak'} (f : Leak → Leak') (h : Inert X) : Inert (X.mapLeak f) := fun i t n s => by
  obtain ⟨c, hc⟩ := h i t n s
  refine ⟨Prod.map (List.map f) id <$> c, ?_⟩
  simp only [Simulator.mapLeak]
  erw [hc]; simp only [subst_map, alone_map, Functor.map_map]; rfl

end Sylvanite.Final.Uc.Jkx
