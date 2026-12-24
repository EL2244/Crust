import Sylvanite.Witness.ServerTerms
/-! The games of the code with traces and over a permutation can be won. -/
open ENNReal Function
set_option maxRecDepth 8000
namespace Sylvanite.Witness.Terms
open Final Final.Model Final.Scheme Suite Seeding Bridge Timed Impl Impl.Code Claim
open Sylvanite.Comp hiding pure

theorem defined_eval {Q R L} (S : Scheme Q R L) (t x H) : (Omu.defined S t x).eval H = S.seed.bind fun s =>
    (((S.keyGen s).eval H).map Prod.snd).bind fun o => o.elim (PMF.pure false) fun k =>
      ((S.fn k.2 (S.ref k.1) t x).eval H).bind fun y => y.elim (PMF.pure false) fun y => ((S.verify k.1 t x y).eval H).map Prod.snd := by
  simp only [Omu.defined, eval_bind, eval_coin, PMF.bind_map]
  congr 1; funext s; congr 1; funext ⟨_, o⟩; rcases o with _ | k; · rfl
  simp only [eval_bind, Function.comp, Option.elim]
  congr 1; funext y; cases y; · rfl
  simp [Omu.agree, every]

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {L : Type} {Y : Parties C N L} (hY : T.Plain Y)
include hY

theorem plain_keyGen (O s) : (((scheme T.W Y T.Good T.β).keyGen s).eval O).map Prod.snd =
    (((scheme T.W (attempts T.W) T.Good T.β).keyGen s).eval O).map Prod.snd := by
  have k : ∀ {L} {Y : Parties C N L}, T.Plain Y → (((scheme T.W Y T.Good T.β).keyGen s).eval O).map Prod.snd =
      (partialInv encD s).elim (PMF.pure none) fun s => (((C.seeding N).keyGen s).eval fun q => T.ext O (.inr q)).bind fun o =>
        PMF.pure (o.map fun k => ((k.2, C.encSk s k.1 (T.ext O (.inr (.inr (.kid2 k.2.π)))) k.2.kid), T.W.pk (k.2.pk, k.2.π))) := fun h => by
    erw [T.eval_subst_lower]
    simp only [Final.typed]
    split
    · rename_i e; erw [e]; exact PMF.pure_map ..
    · rename_i d e
      erw [e, Option.elim, liftR, eval_subst_ask, eval_bind, ← h.keyGen, PMF.map_bind, PMF.bind_map]
      congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨a, k⟩
      · exact PMF.pure_map ..
      · erw [eval_bind, PMF.pure_bind]; exact PMF.pure_map ..
  rw [k hY, k T.plain_attempts]

theorem plain_evaluate (O k t x) : (((scheme T.W Y T.Good T.β).evaluate k t x).eval O).map Prod.snd =
    (((scheme T.W (attempts T.W) T.Good T.β).evaluate k t x).eval O).map Prod.snd := by
  have k : ∀ {L} {Y : Parties C N L}, T.Plain Y → (((scheme T.W Y T.Good T.β).evaluate k t x).eval O).map Prod.snd =
      (((C.seeding N).wPrf T.W k.1.kid k.1.coins.k t x).eval fun q => T.ext O (.inr q)).map (Option.map encD) := fun h => by
    erw [T.eval_subst_lower, eval_map, liftR, eval_subst_ask, ← h.evaluate, PMF.map_comp, PMF.map_comp]; rfl
  rw [k hY, k T.plain_attempts]

theorem plain_defined (H t x) (vL : (scheme T.W Y T.Good T.β).Verifies H) :
    (Omu.defined (scheme T.W (attempts T.W) T.Good T.β) t x).eval H = (Omu.defined (scheme T.W Y T.Good T.β) t x).eval H := by
  rw [defined_eval, defined_eval]
  refine congrArg _ (funext fun z => ?_)
  rw [plain_keyGen T hY]
  refine congrArg _ (funext fun o => ?_)
  rcases o with _ | k; · rfl
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  rcases y with _ | y; · rfl
  refine (Setting.scheme_verifies (T := T) H ..).trans (Eq.trans ?_ (vL ..).symm)
  have := congrArg (PMF.map fun o => decide (o = some y)) (plain_evaluate T hY H k.1 t x)
  rw [PMF.map_comp, PMF.map_comp] at this
  exact this.symm

omit hY

theorem addLeak_defined {Q R L L'} (S : Scheme Q R L) {E : View → Comp Q R (L → L')} {H} {f : View → L → L'} (hf : ∀ v, Final.Gives H (E v) (f v)) (t x) :
    (Omu.defined S t x).eval H = (Omu.defined (S.addLeak E) t x).eval H := by
  rw [defined_eval, defined_eval]
  refine congrArg _ (funext fun z => ?_)
  have k : (((S.addLeak E).keyGen z).eval H).map Prod.snd = (((S.keyGen z).eval H).map Prod.snd).map (Option.map fun k => (k, k.2)) := by
    rw [← snd_completed hf .keyGen, eval_map, PMF.map_comp, PMF.map_comp]; rfl
  rw [k]
  refine Eq.trans (congrArg _ (funext fun o => ?_)) (PMF.bind_map ..).symm
  rcases o with _ | k; · rfl
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  rcases y with _ | y; · rfl
  exact (snd_completed hf _ _).symm

theorem traced_won (s : SuiteId) [Leak.Dict] {cx} (e : s.row.Loads cx) (m) :
    let S := s.D.specL.addLeak (completeIn cx s.P s.row.lo s.row.hi (2 ^ 20) m)
    1 - 1 / 2 ^ 70 ≤ (tracedPlay s.D cx m).servers (S.omu (Omu.solver S Rom [] [])) := by
  intro S
  rw [tracedPlay, playMean_eq ((s.apiTraced e).1 m)]
  refine (s.solver_won (t := []) (x := []) ⟨by simp, fun _ => rfl, rfl, by simp⟩).trans ?_
  refine (Omu.solver_wins [] []).symm.trans_le (le_trans ?_ (Omu.solver_wins (S := S) [] []).le)
  rw [rom_hon, rom_hon, ← pr_true_eq, ← pr_true_eq]
  refine ro_le_of_eval _ fun H _ => le_of_eq (congrArg (Pr · _) ?_)
  obtain ⟨f, hf⟩ := (completesIn cx s.P s.row.lo s.row.hi (2 ^ 20) m).det H
  exact (plain_defined s.setting (s.setting.plain_leak (shows_ok s.C.hashes s.cl s.key)) H [] [] (s.leakSpec.laws H).2.1).trans
    (addLeak_defined s.D.specL hf [] [])

theorem solver_cost {Q R L} {M : Model Q R} (S : Scheme Q R L) {w : M.E ⊕ Q → ℕ} {p : Srv → ℕ} {m}
    (h : ∀ pk r, (S.fn pk r [] []).Cost (fun q => w (.inr q)) m) : (Omu.solver S M [] []).Cost (Sum.elim w p) (p (.key none) + m) := by
  refine (Comp.Cost.ask _).bind fun ⟨_, o⟩ => ?_
  rcases o with _ | ⟨pk, r⟩; · exact .pure _ _
  refine Comp.Cost.bind' (c := alone (M := M) (Model.hon (S.fn pk r [] []))) (n := m) (m := 0) ?_ (fun _ => .pure _ _) le_rfl
  exact Comp.Cost.subst (w := w) (fun q => Comp.Cost.ask (Sum.inl q))
    (Comp.Cost.subst (w := fun q => w (.inr q)) (fun q => Comp.Cost.ask (Sum.inr q)) (h pk r))

theorem slack_small : slack (2 ^ 57 + 2 ^ 31 * 2 ^ 15 + 2 ^ 22) + 1 / 2 ^ 70 ≤ 1 / 2 ^ 69 := by
  rw [slack, ← toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [toReal_add, toReal_div, toReal_pow, toReal_ofNat, toReal_natCast, toReal_one]
  set_option exponentiation.threshold 600 in norm_num

/-- The game of the code over a random permutation can be won. -/
theorem perm_won (s : SuiteId) (twice) : let S' := s.D.lazySpec.mapLeak noAttempt
    1 - 1 / 2 ^ 69 ≤ (permPlay s.D s.rust.id twice).servers (s.row.spec.omu (Omu.solver S' Rpm [] [])) := by
  intro S'
  obtain ⟨l, hl⟩ : ∃ l, 2 ^ 15 ≤ l := ⟨_, le_rfl⟩
  have c := carries s.fits s.proofFits s.small s.lazyFits s.lazySizes (by cases s <;> decide) s.D.Good noAttempt hl
    fun π => @SuiteId.code _ (Hashing.perm π) s _ twice
  have cost := solver_cost (M := Rpm) S' (m := 2 ^ 31 * 2 ^ 15) (w := Shake.sponge.limited l) (p := fun q => exactPrice l q + s.row.spec.nOut * 2 ^ 22 * q.wEval)
    fun pk r => by
      exact cost_blocks (n := 2 ^ 31) (b := 2 ^ 15) (l := l) (((s.lazy_costs _).fn pk r [] []).mono (by decide))
        (ShortCalls.fn (lazy_shortCalls ..) ..) (by rw [if_neg (by omega)]; omega)
  have k := (exactPrice_le (l := l) (n := s.P.nMain) (by cases s <;> decide) (.key none)).trans
    (show _ ≤ 2 ^ 57 by simp [Srv.limited, Srv.keccaks, Srv.long])
  replace cost := cost.mono (Nat.add_le_add_right k _)
  have n := (c.servers _ _ (cost_omu s.row.spec (c := 2 ^ 22) (fun _ _ _ _ => le_rfl) cost)).2
  have e : (Shake.sponge.emul l).adv (Omu.solver S' Rpm [] []) = Omu.solver S' Rom [] [] := by
    have : (Shake.sponge.emul l).Pass (Omu.solver S' Rpm [] []) (Omu.solver S' Rom [] []) := by
      refine (Emul.Pass.call _).bind fun ⟨_, o⟩ => ?_
      rcases o with _ | ⟨pk, r⟩
      exacts [.pure _, (Emul.Pass.hon _).bind fun _ => .pure _]
    rw [Emul.adv, this, Functor.map_map, id_map']
  rw [Emul.omu, e] at n
  have w : 1 - 1 / 2 ^ 70 ≤ s.row.spec.omuAdv (Omu.solver S' Rom [] []) := by
    have := code_won s false Hashing.oracle
    rw [show s.row.game false _ = _ from apiPlay_eq (D := s.D) (fun O h => @SuiteId.code O h s _) false _] at this
    refine this.trans (le_of_eq_of_le (Omu.solver_wins [] []).symm (le_of_le_of_eq ?_ (Timed.solver_wins S')))
    rw [rom_hon, rom_hon, ← pr_true_eq, ← pr_true_eq]
    refine ro_le_of_eval _ fun H _ => le_of_eq (congrArg (Pr · _) ?_)
    rw [defined_eval, defined_eval]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun o => ?_))
    rcases o with _ | k; · rfl
    exact congrArg₂ PMF.bind ((lazy_refines s.fits s.proofFits s.small s.lazyFits H _).fn ..).symm rfl
  refine tsub_le_iff_right.2 ((tsub_le_iff_right.1 (w.trans n)).trans ((add_assoc ..).trans_le (add_le_add le_rfl ?_)))
  exact slack_small

end Sylvanite.Witness.Terms
