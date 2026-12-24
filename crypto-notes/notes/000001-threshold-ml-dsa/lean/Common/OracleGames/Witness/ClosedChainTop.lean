import Common.OracleGames.Witness.ClosedChainNames
import Common.OracleGames.Proof.ClosedChainTop
import Common.OracleGames.Witness.HashChainRelay
import Common.Oracle
import Common.Prog
/-! # The witness and the controls of Common.OracleGames.Witness.ClosedChain hold -/
noncomputable section
namespace Common.HashChain.Closed.Wit
open Classical Function Finset
open HashChain.Wit (Val pair pair_ok follow follow_gt chance_ge)
open scoped ENNReal

theorem witness_of (counted : Counted) : Witness := by
  have ha : ∀ x : Option Val, x.isSome → off (pair {0} {0}) (.ask x) := by
    rintro (_ | x) h
    · cases h
    · simp [off, pair, Probe.point]
  have un : Unnamed (pair {0} {0}) := by rintro _ (_ | x) h <;> simp [pair] at h ⊢
  have fit : Fit (pair {0} {0}) (relay Option.isSome 0) seen (off (pair {0} {0})) 2 1 :=
    (fit_iff ha).2 ⟨by simp [seen, relay, Relay.Mine, down, Law.Spends, o],
      by simp [seen, relay, Relay.Mine, down, Law.Spends, o, pair, Probe.point]⟩
  have gt : 1 / 32 < won (pair {0} {0}) (relay Option.isSome 0) seen := by
    refine follow_gt.trans_le (le_trans (le_of_eq ?_) (chance_ge (p := HashChain.Wit.whole follow) fun g => le_of_eq ?_))
    · exact congrArg (fun p : PMF Bool => (p true).toReal) (PMF.pure_bind () fun _ => lazy _ (HashChain.Wit.whole follow) fun _ => none)
    · rw [Relay.run_eq]; rfl
  have ok := pair_ok (S := {0}) (N := {0}) (ν := 1) subset_rfl (by simp)
  refine ⟨ok, un, fit, fun h => by simpa [seen, relay, Relay.Mine, down, Law.Spends, o] using ((fit_iff ha).1 h).1,
    fun h => by simpa [seen, relay, Relay.Mine, down, Law.Spends, o, pair, Probe.point] using ((fit_iff ha).1 h).2,
    by simp [seen, Law.Calls, o, k], gt, ?_, fun h => gt.not_ge (h _ _ _ _ _ (fun _ => relay Option.isSome 0) ok un fun _ => fit)⟩
  have := ruled counted (p := seen) (q := 1) (by simp [seen, Law.Calls, o, k]) 1 2 1 (γ := 1 / 32) (ε := 1 / 32)
    (by norm_num) (by norm_num)
  rwa [show value 1 1 2 1 (1 / 32) (1 / 32) = 17 / 64 by norm_num [value]] at this

/-- Both points lie in the part, and an entry whose bit is true is a witness. -/
def bit : Game Unit Bool (Fin 32 × Bool) (Fin 32) :=
  ⟨.pure (), Prod.fst, fun _ _ => some 0, fun _ _ => ∅, fun _ D x => ∃ y, y.2 = true ∧ ∀ e, e ∈ D ↔ e = (x, y)⟩
theorem bit_ok : bit.Ok ⟨1, 0, 0, 1 / 32, fun _ => 1 / 2⟩ where
  spread t := share_le ({t} ×ˢ univ) (fun y hy => mem_product.2 ⟨mem_singleton.2 hy, mem_univ _⟩) 2 32 (by norm_num)
    (by simp) (by simp) (by norm_num)
  few _ _ := le_rfl
  parts _ _ _ h := by cases h; exact one_pos
  last _ _ _ := fun ⟨y, _, e⟩ => ⟨⟨y, (e _).2 rfl⟩, rfl⟩
  one _ _ _ := fun ⟨_, _, e⟩ a ha b hb _ _ => ((e a).1 ha).trans ((e b).1 hb).symm
  rest _ _ _ _ := by simp [bit]
  linked _ _ _ := fun ⟨_, _, e⟩ a ha ne => absurd (congrArg Prod.fst ((e a).1 ha)) ne
  rare _ D x r _ _ new _ := by
    refine share_le (univ ×ˢ {true}) ?_ 32 2 (by norm_num) (by simp) (by simp) (by norm_num)
    rintro y ⟨D', hD, y', hy, e⟩
    obtain rfl : y' = y := (mem_add.1 (hD ((e _).2 rfl))).elim (fun e => (Prod.mk.inj e).2) fun e => absurd e (new _)
    exact mem_product.2 ⟨mem_univ _, mem_singleton.2 hy⟩
/-- A call at the first point, and a message at that point if its bit is true, and else at the other point. -/
def peek : Prog (Ask Bool) (fun _ => Fin 32 × Bool) Unit := .ask (.marked false) fun y => .ask (.send !y.2) fun _ => .ret ()
theorem needsClosed_of (counted : Counted) : NeedsClosed := by
  have calls : Law.Calls (fun x => o x && k x) peek 1 := by simp [peek, Law.Calls, o, k]
  have wins {x y D} (hy : y.2 = true) : bit.Wins () (add x y D) :=
    .inr ⟨{(x, y)}, singleton_subset_iff.2 (mem_add.2 (.inl rfl)), x, y, hy, fun _ => mem_singleton⟩
  let μ := (unif (Fin 32 × Bool)).toOuterMeasure
  have val : (μ {y | y.2 = true} + μ {y | ¬ y.2 = true} * μ {y | y.2 = true}).toReal = 3 / 4 := by
    simp only [μ]
    rw [share (univ ×ˢ {true}) fun y => by rw [mem_product, mem_singleton, and_iff_right (mem_univ _)],
      share (univ ×ˢ {false}) fun y => by rw [mem_product, mem_singleton, and_iff_right (mem_univ _), Bool.not_eq_true],
      ENNReal.toReal_add (by simp [ENNReal.div_eq_top]) (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top])]
    simp
    norm_num
  refine ⟨bit, peek, fun _ _ _ => rfl, calls, ruled counted calls _ _ _ (by norm_num) (by norm_num), by norm_num [value],
    bit_ok, (fit_iff fun _ _ => rfl).2 ⟨by simp [peek, relay, Relay.Mine, down, Law.Spends, o],
      by simp [peek, relay, Relay.Mine, down, Law.Spends, o, bit]⟩, won_gt rfl (by rw [val]; norm_num [value]) ?_⟩
  rw [peek, prog_marked rfl, lazy_none _ rfl, PMF.bind_apply]
  refine mean_split _ _ (fun y hy => ?_) fun y hy => last_ge (upd_ne (by simpa using hy) _) _ fun _ => wins
  rw [prog_send, lazy_some _ (v := y) (by rw [hy]; exact upd_self ..)]
  exact ret_wins (wins hy)
theorem all_hold : Witness ∧ NeedsClosed ∧ NeedsNames :=
  ⟨witness_of counted, needsClosed_of counted, Names.needsNames counted⟩

end Common.HashChain.Closed.Wit
