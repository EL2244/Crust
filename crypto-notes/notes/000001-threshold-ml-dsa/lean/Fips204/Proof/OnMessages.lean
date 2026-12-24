import Fips204.Statement.OnMessages
import Fips204.Proof.External
import Fips204.Proof.Derived.Lazy
/-! # From messages to digests -/
noncomputable section
namespace Fips204
open Common MeasureTheory Classical Common.Threshold.Witness
variable {Q : Type} {V : Q → Type} {PH : Fin 256 → Bytes → Bytes}

theorem digest_eq {x x' : Outer} (e : x.digest PH = x'.digest PH) : x = x' ∨ Collide PH x x' := by
  obtain ⟨c, m | ⟨n, m⟩⟩ := x <;> obtain ⟨c', m' | ⟨n', m'⟩⟩ := x' <;>
    simp only [Outer.digest, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false] at e
  · obtain ⟨rfl, rfl⟩ := e; exact .inl rfl
  · obtain ⟨rfl, rfl, e⟩ := e
    by_cases h : m = m'
    · exact .inl (h ▸ rfl)
    · exact .inr ⟨c, n, m, m', rfl, rfl, h, e⟩
/-- The log on digests. -/
def digestLog (PH : Fin 256 → Bytes → Bytes) (log : List (Outer × Option Bytes)) : List (Outer × Option Bytes) :=
  log.map fun e => (e.1.digest PH, e.2)
theorem served_hashing (X b k) (B : OuterForger V) (pk) : (hashing PH B pk).serve (outerHost X b k) (digestLog PH []) =
    (fun r => ((r.1.1.digest PH, r.1.2), digestLog PH r.2)) <$> (B pk).serve (messageHost PH X b k) [] := by
  rw [hashing, serve_map, serve_via, ← serve_abs (digestLog PH) (h := messageHost PH X b k), Functor.map_map]
  rintro (y | x) log
  · rfl
  · dsimp only [messageHost]; erw [serve_call]; dsimp only [outerHost]
    split_ifs <;> rfl
/-- The win on digests, read in the run on messages. -/
def OnDigests (PH : Fin 256 → Bytes → Bytes) (strong : Bool) (X : Xof) (b : Bound) : Ending → Prop
  | (pk, (x, s), log) => (x.digest PH).Verifies X b pk s ∧
    if strong then (x.digest PH, some s) ∉ digestLog PH log else x.digest PH ∉ (digestLog PH log).map Prod.fst
theorem outer_hashing (strong : Bool) (X b keygen) (B : OuterForger V) :
    outerGame strong X b keygen (hashing PH B) = OnDigests PH strong X b <$> messageRun PH X b keygen B := by
  rw [messageRun, map_bind]
  refine bind_congr fun k => ?_
  erw [served_hashing]
  rw [bind_map_left, map_bind]
  rfl
theorem forged_of_digests {strong X b r} (h : OnDigests PH strong X b r) : Forged PH strong X b r := by
  obtain ⟨pk, ⟨x, s⟩, log⟩ := r
  refine ⟨h.1, ?_⟩
  have n := h.2
  cases strong
  · exact fun m => n (by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 m
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩)
  · exact fun m => n (List.mem_map.2 ⟨_, m, rfl⟩)
theorem digests_or_collided {strong X b r} (h : Forged PH strong X b r) : OnDigests PH strong X b r ∨ Collided PH r := by
  obtain ⟨pk, ⟨x, s⟩, log⟩ := r
  by_cases c : Collided PH (pk, (x, s), log)
  · exact .inr c
  refine .inl ⟨h.1, ?_⟩
  have n := h.2
  have same (e) (he : e ∈ log) (d : e.1.digest PH = x.digest PH) : e.1 = x :=
    (digest_eq d.symm).elim Eq.symm fun k => absurd ⟨e, he, k⟩ c
  cases strong
  · intro m
    obtain ⟨_, m, d⟩ := List.mem_map.1 m
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 m
    exact n (List.mem_map.2 ⟨e, he, same e he d⟩)
  · intro m
    obtain ⟨e, he, d⟩ := List.mem_map.1 m
    exact n ((Prod.ext (same e he (congrArg Prod.fst d)) (Prod.ext_iff.1 d).2 : e = (x, some s)) ▸ he)
theorem between (E : Env Q V) (strong : Bool) (X b keygen) (B : OuterForger V) :
    E.Pr (outerGame strong X b keygen (hashing PH B)) ≤ E.Pr (Forged PH strong X b <$> messageRun PH X b keygen B) ∧
    E.Pr (Forged PH strong X b <$> messageRun PH X b keygen B) ≤
      E.Pr (outerGame strong X b keygen (hashing PH B)) + E.Pr (Collided PH <$> messageRun PH X b keygen B) := by
  rw [outer_hashing]
  exact ⟨E.pr_mono_map _ fun _ _ => forged_of_digests, E.pr_le_add_of_imp _ fun _ _ => digests_or_collided⟩
theorem measurable_outer (strong full G b) (B : OuterForger fun _ : Bytes => Long) : Measurable fun T : Bytes → Long =>
    ENNReal.ofReal ((Env.fixed T).Pr (outerGame strong (xofOf T G) b (standard full G b T).keygen B)) := by
  have one (q : PMF Prop) : avg q (fun a => if a then 1 else 0) = q True := by
    rw [avg, tsum_eq_single True fun a ha => by rw [if_neg fun h => ha (eq_true h), mul_zero]]; simp
  have e (T : Bytes → Long) : ENNReal.ofReal ((Env.fixed T).Pr (outerGame strong (xofOf T G) b (standard full G b T).keygen B)) =
      avg (fixed T (Derived.forgeProg strong (Derived.scheme0 full G b) (inward B))) fun a => if a then 1 else 0 := by
    rw [one, ← Derived.fixed_standard, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ True), ← Env.Pr_fixed]
    have e (k) : innerHost (xofOf T G) b k = (standard full G b T).oracle k := by funext c log; cases c <;> rfl
    refine congrArg _ ((congrArg _ (game_eq ..)).trans ?_); simp only [funext e]; cases strong <;> rfl
  rw [funext e]
  exact measurable_fixed _ _
theorem onMessages : OnMessages := by
  intro PH strong full b
  refine ⟨fun G B => ?_, fun X B => ?_, fun Q V o n B h => (external.2.2.2.2.2 Q V o n).1 _ fun k =>
    Prog.Calls.map (one_mul n ▸ Prog.Calls.via (k := 1) ?_ (h k))⟩
  · intro m i
    have : IsProbabilityMeasure tables := by unfold tables; infer_instance
    have fin (p : (Bytes → Long) → Prog Bytes (fun _ => Long) Prop) : ∫⁻ T, ENNReal.ofReal ((Env.fixed T).Pr (p T)) ∂tables ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun T => ENNReal.ofReal_le_one.2 (Env.pr_le_one _ _)).trans (by simp))
    simp only [m, i, ← external.2.1, outerChance, messageChance]
    refine ⟨ENNReal.toReal_mono (fin _) (lintegral_mono fun T => ENNReal.ofReal_le_ofReal (between _ _ _ _ _ _).1), ?_⟩
    rw [← ENNReal.toReal_add (fin _) (fin _), ← lintegral_add_left (measurable_outer ..)]
    refine ENNReal.toReal_mono ?_ (lintegral_mono fun T =>
      (ENNReal.ofReal_le_ofReal (between _ _ _ _ _ _).2).trans ENNReal.ofReal_add_le)
    rw [lintegral_add_left (measurable_outer ..)]
    exact ENNReal.add_ne_top.2 ⟨fin _, fin _⟩
  · intro m i
    simp only [m, i, ← external.2.2.1]
    exact between ..
  · rintro (y | x) <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩
end Fips204
