import Selection.Proof.Single.Ask
import Selection.Proof.Single.Program
import Selection.Proof.Single.Guess
/-! The bound on the game with public presignatures. -/
namespace Selection.Single
open Faest Scheme
open Faest.Prog hiding pure bind
variable {S : Scheme} (f : S.Others) (sim : S.Simulator) (pk : S.PK)

theorem ideal_bad {p : Rat} (hp : S.Unpredictable f sim p) (A : Prog S.PreSig (Bits × S.Signature)) {q qp : Nat}
    (hq : A.AtMost PreQ.isHash q) (hqp : A.AtMost PreQ.isPre qp) :
    (whole f fun _ => simSrc f sim pk).value A [] ({}, {}) (fun _ r => ind (r.1.bad = true)) ≤ S.guessTerm q qp p := by
  obtain ⟨D, hD, hb⟩ := exists_cond (simSrc f sim pk) (·.2.1)
  have hb' : ∀ u a, (D u).expect (fun t => ind (t.2.2.1 = a)) ≤ p := fun u a => by
    refine hb _ p (fun u => ?_) u
    simp only [simSrc_eq, session, expect_bind, expect_pure, ← expect_mul_left (uniformRow S),
      ← expect_mul_left (ev f (S.sel _))]
    refine expect_mono _ fun R => expect_mono _ fun ch => ?_
    have := hp pk ch u a
    simpa only [probOthers_eq, bind_eq, pure_eq, ev_bind, expect_bind, ev, lift_bind, lift_pure, expect_pure,
      decide_eq_true_eq] using this
  let late : S.Pub → P0 S.Session := fun u => (D u).bind fun t => .pure (t.1, u, t.2.2)
  rw [value_late f (fun _ => (simSrc f sim pk).bind fun t => .pure t.2.1) id late _
    (fun u => all_bind.2 (all_of_forall (fun _ => rfl) _)) fun _ F => ?_]
  · obtain ⟨u⟩ : Nonempty S.Pub := by
      refine Classical.byContradiction fun h => ?_
      have := expect_le (simSrc f sim pk) (f := fun _ => 1) (c := 0) fun t => absurd ⟨t.2.1⟩ h
      rw [expect_const] at this; exact absurd this (by decide)
    refine bad_le f _ _ late p (fun u a => ?_)
      (Rat.le_trans (expect_nonneg _ fun _ => ind_nonneg _) (hb' u (.replicate _ 0))) A q qp hq hqp
    simp only [late, expect_bind, expect_pure]; exact hb' u a
  · simp only [late, expect_bind, expect_pure]
    exact hD fun u t => F (t.1, u, t.2.2)

theorem ideal_le {p : Rat} (hp : S.Unpredictable f sim p) (A : Prog S.PreSig (Bits × S.Signature)) {q qp : Nat}
    (hq : A.AtMost PreQ.isHash q) (hqp : A.AtMost PreQ.isPre qp) :
    (whole f fun _ => simSrc f sim pk).value A [] ({}, {}) (winOrBad f pk) ≤
      (whole f fun _ => simSrc f sim pk).value A [] ({}, {}) (accepted f pk) + S.guessTerm q qp p := by
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (ideal_bad f sim pk hp A hq hqp))
  simp only [Signer.value, ← expect_add]
  refine expect_mono _ fun x => ?_
  rw [accepted, ← expect_const (run f (S.check pk x.1.1 x.1.2) x.2.2.2.2) (ind _), ← expect_add]
  exact expect_mono _ fun y => Rat.le_trans (ind_mono fun h => h.imp And.left id) (ind_or_le _ _)

theorem preFromKeyOnlyKinds : PreFromKeyOnlyKinds := by
  intro S f sim p hp A q qp hA
  have h1 : S.probROM f (S.preGame A) ≤
      S.probOthers f (S.askGame (fun k => (S.withPre (S.preBy k)).realTriple) qp (S.asker sim A)) := by
    rw [prob_pre, prob_ask f sim A _ qp fun pk => (hA pk).2]
    refine expect_mono _ fun k => ?_
    rw [value_late f _ _ (lateRow f) _ (fun t => ?_) fun o G => ?_]
    · exact pre_le_game1 ..
    · exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => rfl) _)) _)
    · simp only [session, realTriple, lateRow, bind_eq, pure_eq, ev_bind, expect_bind, expect_pure]
      rw [← expect_comm]
      exact congrArg _ (funext fun R => expect_comm ..)
  have h2 : S.probOthers f (S.askGame (fun _ pk _ => sim pk) qp (S.asker sim A)) ≤
      S.probROM f (S.nmaGame (S.nmaForger sim A)) + S.guessTerm q qp p := by
    rw [prob_ask f sim A _ qp fun pk => (hA pk).2, prob_nma, ← expect_const (ev f S.gen) (S.guessTerm q qp p), ← expect_add]
    refine expect_mono _ fun k => ?_
    rw [← simSrc_eq]
    exact ideal_le f sim k.1 hp _ (hA _).1 (hA _).2
  unfold advAsk
  grind

theorem oracleForEach : OracleForEach := fun _ _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩

theorem askerOnList : AskerOnList := by
  refine fun S sim A => ⟨inAdvance_asker sim A, fun f qp h hA => ?_⟩
  have e (triple) : S.probOthers f (S.askGame (fun _ => triple) qp (S.asker sim A)) =
      S.probOthers f (S.zkGame triple qp (S.distinguisher sim A)) := by
    rw [prob_ask f sim A _ qp hA, prob_zk]
    exact congrArg _ (funext fun k => (value_waiting (whole f fun _ => simSrc f sim k.1) _ _ qp (.inr (hA _)) _ _).symm)
  have : (fun k => (S.withPre (S.preBy k)).realTriple) = fun _ => S.realTriple := funext fun k => by
    cases k
    · rfl
    · rw [preBy, h]
  rw [advAsk, advZk, this, e, e]

theorem preFromKeyOnly : PreFromKeyOnly := fun S f sim p h hp A q qp hA =>
  (askerOnList S sim A).2 f qp h (fun pk => (hA pk).2) ▸ preFromKeyOnlyKinds S f sim p hp A q qp hA

theorem preFromKeyOnlyAveraged :
  ∀ (S : Scheme) (I : Type) (draw : Prog Sig.empty I) (f : I → S.Others) (sim : S.Simulator) (p : Rat),
    S.preOwner = S.pre → (∀ i, S.Unpredictable (f i) sim p) →
  ∀ (A : S.PreForger) (q qp : Nat), S.Bounded A q qp →
    draw.expect (fun i => S.probROM (f i) (S.preGame A)) ≤
      draw.expect (fun i => S.probROM (f i) (S.nmaGame (S.nmaForger sim A)))
      + draw.expect (fun i => S.advZk (f i) sim qp (S.distinguisher sim A)) + S.guessTerm q qp p := by
  intro S I draw f sim p h hp A q qp hA
  rw [← expect_const draw (S.guessTerm q qp p), ← expect_add, ← expect_add]
  exact expect_mono _ fun i => preFromKeyOnly S (f i) sim p h (hp i) A q qp hA

end Selection.Single
