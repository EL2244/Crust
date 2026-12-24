import SeedEngine.Setup.Proof.HedgedTop
import SeedEngine.Setup.Witness.Designs
/-! # Salts and coins from fresh bytes: the premises can be met, and the term is needed -/
noncomputable section
namespace SeedEngine.Setup.Witness.Fresh
open Finset Classical Common Setting Proof Proof.Hedge
open Function hiding eval
open GyreHelped.Links (Key)
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd

/-- **The toy scheme runs on explicit seeds and coins,** with fresh bytes of any finite type. -/
def toyHedging (G : Setting) (F : G.K → G.Known) (X : Type) [Fintype X] [Nonempty X] : Hedging (toy G F) where
  Seed := Key
  Coins := Key
  Fresh := X
  gen k := (k, k)
  enc (e : Key) (s : Key) := ((s + e : Key), s)
  keygen := rfl
  encaps _ := rfl

variable {G : Setting} {W : G.Wiring} (D : Hedging W) (s : D.Fresh) (m : G.Id) {i : G.H} {τ : G.Terms}

variable (i τ) in
/-- The environment hashes a guess at the fresh bytes, starts a run, and wins if the salt is this hash. -/
def foretell : Caller D Prop := .ask (.inr (.inl s)) fun a => .ask (.inl (.inl (.start m i τ))) fun b => .ret (b = some a)

/-- It makes one call of the hash. -/
theorem foretell_calls : (foretell D s m i τ).Calls Sum.isRight 1 := ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩

/-- **With derived salts it wins whenever the guess is right.** -/
theorem foretell_hedged (a : i ∉ G.corrupt) (b : i ∈ G.holders τ) : 1 / (Fintype.card D.Fresh : ℝ) ≤ hedged D (foretell D s m i τ) := by
  have e : hedged D (foretell D s m i τ) = (Env.random (both D)).Pr (do
      let d ← sample (unif (G.H → D.Seed))
      Prod.fst <$> (foretell D s m i τ).serve (hedging D d) (fun _ => none, fun _ => none, fun _ => .unused)) :=
    congrArg (fun ν => (Env.random ν).Pr _) (funext fun z => by cases z <;> rfl)
  rw [e, Env.pr_eq_mean, one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one ..) (le_of_le_of_eq ?_ (mean_pure ..).symm)
  refine le_of_le_of_eq (le_mean _ fun d _ => ?_) (mean_lawWith_sample_seq (ro (both D)) _ _ _ _).symm
  refine le_of_le_of_eq ?_ ((mean_lawWith_map (ro (both D)) _ _ _ _).trans (mean_lawWith_serve _ _ _ _ _ _)).symm
  have act : Acts (L := G.K) (fun _ => .unused) (.inl (.start m i τ)) := ⟨rfl, a, b⟩
  simp only [foretell, lawWith, mean_bind, mean_pure, under, mean_map, hedging_start, if_pos act]
  refine le_mean _ fun r hr => ?_
  obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  cases mem_lawWith_pure.1 hr
  rw [if_pos act, mean_lawWith_sample_seq, ← unif_apply s, ← mean_ind_eq]
  refine mean_mono _ fun v _ => ?_
  by_cases c : v = s
  · subst c
    have t : x.2 (.inr (.inl v)) = some x.1 := by rw [(mem_ro _ hx).1, update_self]
    simp [begin, lawWith, ro_some _ t]
  · rw [ind_neg c]; exact zero_le

/-- **With uniform salts it wins with a chance of one over the number of salts.** -/
theorem foretell_wired (a : i ∉ G.corrupt) (b : i ∈ G.holders τ) : wired (unhedged D (foretell D s m i τ)) = 1 / Fintype.card G.Dg := by
  have act : Acts (blank G G.K) (.inl (.start m i τ)) := ⟨rfl, a, b⟩
  rw [wired_eq, one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  refine congrArg _ ((mean_congr _ fun k _ => (mean_congr _ fun e _ => ?_).trans (mean_const ..)).trans (mean_const ..))
  rw [unhedged, aside, mean_lawWith_map, mean_lawWith_serve]
  simp only [foretell, lawWith, mean_bind, mean_pure, under_keeps_inr, under_keeps_inl, mean_map, upper_start _ act]
  refine (mean_congr _ fun r _ => ?_).trans (mean_const ..)
  simp only [Option.some.injEq]
  exact (mean_ind_eq ..).trans (unif_apply _)

/-- **Control: the term for fresh bytes is needed.** If they take one value only, derived salts are foretold for sure, so the claim
fails without its term on a setting with 1024 salts. -/
theorem needs_term : ¬ ∀ (G : Setting) (W : G.Wiring) (D : Hedging W) (A : Caller D Prop), hedged D A ≤ wired (unhedged D A) := fun h => by
  let D := toyHedging (small ∅ (ZMod 16)) (fun _ => (link 0).2) Unit
  have a := foretell_hedged D () (0 : Fin 4) (i := (0 : Fin 3)) (τ := ()) (notMem_empty _) (mem_univ _)
  have b := foretell_wired D () (0 : Fin 4) (i := (0 : Fin 3)) (τ := ()) (notMem_empty _) (mem_univ _)
  have c := (a.trans (h _ _ D _)).trans_eq b
  rw [show Fintype.card D.Fresh = 1 from rfl, show Fintype.card (small ∅ (ZMod 16)).Dg = 1024 by simp] at c
  norm_num at c

end SeedEngine.Setup.Witness.Fresh
