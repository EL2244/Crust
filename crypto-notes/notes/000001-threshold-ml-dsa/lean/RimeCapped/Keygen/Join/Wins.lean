import Common.Hops.Proof.On
import RimeCapped.Statement.Keygen.Game
/-! # The chance grows with the win, and a union of wins has at most the sum of the chances -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common Common.Hop
open scoped ENNReal
variable {G : Setting} {T : Signer G}

/-- What a win reads at the end of a run: the records under the group's identifier, the formatted message and the challenge input. -/
def outcome (f : Forgery G) (s : State T) : X T (Option ((Party G → T.Record) × Bytes × Bytes)) :=
  s.description.elim (pure none) fun p => do
    (← (check p f.recoveryData).run).elim (pure none) fun g =>
      (fun a => if f.ctx.length < 256 then a.map fun x => (under s.records g.gid, format f.ctx f.msg, x) else none) <$>
        pointOf (fun y => call (Ora.f y)) g.pk (format f.ctx f.msg) f.sig
def Holds (c : Win T) (o : Option ((Party G → T.Record) × Bytes × Bytes)) : Prop := ∃ y ∈ o, c y.1 y.2.1 y.2.2

theorem last_outcome (c : Win T) (f : Forgery G) (s : State T) :
    raise ((game T c).last f s) = (fun o => decide (Holds c o)) <$> outcome f s := by
  refine (raise_lower _).trans ?_
  unfold outcome
  cases s.description with
  | none => exact congrArg pure (by simp [Holds])
  | some p =>
    simp only [Option.elim_some, _root_.map_bind]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => exact congrArg pure (by simp [Holds])
    | some g =>
      simp only [Option.elim_some, verdict, Functor.map_map, bind_pure_comp]
      refine congrArg (· <$> _) (funext fun a => ?_)
      by_cases h : f.ctx.length < 256 <;> cases a <;> simp [Holds, h]

theorem chance_law (A : Attacker T) : ∃ q : PMF (Option ((Party G → T.Record) × Bytes × Bytes)),
    ∀ c : Win T, (game T c).chance A = (avg q fun o => indB (decide (Holds c o))).toReal := by
  refine ⟨lazy Ora.law (play (raise ((game T fun _ _ _ => True).first ())) (fun x s => raise ((game T fun _ _ _ => True).host x s))
    outcome A) fun _ => none, fun c => ?_⟩
  rw [chance_eq, ← map_true, ← lazy_map]
  refine congrArg (fun p => (lazy Ora.law p (fun _ => none) true).toReal) (Eq.trans ?_ (play_map ..))
  exact congrArg (play _ _ · A) (funext₂ (last_outcome c))

theorem avg_finite {β : Type} (q : PMF β) (E : β → Bool) : (avg q fun b => indB (E b)) ≠ ⊤ := map_true q E ▸ PMF.apply_ne_top _ _

theorem chance_mono {c c' : Win T} (h : ∀ l m x, c l m x → c' l m x) (A : Attacker T) : (game T c).chance A ≤ (game T c').chance A := by
  obtain ⟨q, e⟩ := chance_law A
  rw [e, e]
  refine ENNReal.toReal_mono (avg_finite _ _) (avg_le_avg fun o _ => ?_)
  by_cases k : Holds c o
  · have k' : Holds c' o := k.imp fun y a => ⟨a.1, h _ _ _ a.2⟩
    simp [k, k']
  · simp [k, indB]

theorem chance_union {ι : Type} (s : Finset ι) (c : ι → Win T) (A : Attacker T) :
    (game T fun l m x => ∃ i ∈ s, c i l m x).chance A ≤ ∑ i ∈ s, (game T (c i)).chance A := by
  obtain ⟨q, e⟩ := chance_law A
  simp only [e]
  rw [← ENNReal.toReal_sum fun i _ => avg_finite _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => avg_finite _ _) ?_
  unfold avg
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun o => ?_
  rw [← mul_sum]
  refine mul_le_mul_right ?_ _
  by_cases k : Holds (fun l m x => ∃ i ∈ s, c i l m x) o
  · obtain ⟨y, a, i, hi, b⟩ := id k
    have k' : Holds (c i) o := ⟨y, a, b⟩
    refine le_trans ?_ (single_le_sum (f := fun i => indB (decide (Holds (c i) o))) (fun _ _ => zero_le) hi)
    simp [k, k']
  · simp [k, indB]
end RimeCapped.Keygen
