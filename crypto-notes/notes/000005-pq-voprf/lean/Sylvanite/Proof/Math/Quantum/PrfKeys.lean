import Sylvanite.Spec.Math.Quantum.PrfKeys
import Sylvanite.Proof.Math.Quantum.PrfFamily
import Sylvanite.Proof.Math.Quantum.KeyGenAfter
/-! Search experiments on one of the keys of the keys phase, bounded by MLWE and the PRF. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Seeding Privacy
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (d : (C.suite N).ServerKey) {M : Reg (Q₂ C N)}

noncomputable def symsK (k : Made C N) : Option ((C.suite N).SymQ → P.F) := k.2.map fun k => symK k.1.1.coins.k

/-- The sum of the success probabilities over the keys that were made. -/
noncomputable def Family.total (F : Family C N u M) (o : List (Made C N) × Log (Q₂ C N) (R₂ C N)) :
    ℝ≥0∞ := ∑ n : Fin u, (o.1[n.1]?.bind symsK).elim 0 fun g => (F o.1 n).pr g o.2

variable {T d} {F : Family C N (u + 1) M}

theorem after_with (k g) : (F.after T d).withSym g k =
    ((into C N).exp (among (mk₂ T) F (blank T d k))).with g := by
  simp only [TAfter.withSym, Exp.with, Family.after]
  congr 2; funext x; cases x <;> rfl

theorem total_eq (hb : ∀ n ks ks', Like n ks ks' → F ks n = F ks' n) :
    Ex (phase T (u + 1)) F.total = (u + 1 : ℕ) *
      Pr (qrun (coin (PMF.uniformOfFintype (C.seeding N).Sd) >>= fun seed =>
        (liftR (liftR ((C.seeding N).keyGen seed)) : (C.seeding N).TProg Block _ _) >>= fun o =>
          o.elim (pure false) fun k => (F.after T d).withSym (symK k.2.coins.k) k.2.pub))
        (· = true) := by
  let bl : Made C N → Made C N := fun k => k.2.elim k fun k => blank T d k.1.1.pub
  have sup : ∀ H, ∀ k ∈ ((mk₂ T).eval H).support, ∃ O s o, k = made T O s o := fun H k hk => by
    let O : ∀ q, TR C N q
      | .inr (.inl (.inl q)) => H (.inl q)
      | .inr (.inl (.inr (.inr q))) => H (.inr (.inl q))
      | .inr (.inr q) => H (.inr (.inr q))
      | _ => Classical.arbitrary _
    rw [show H = (into C N).pull O from funext (by rintro (_ | _ | _) <;> rfl), eval_mk₂] at hk
    obtain ⟨s, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hk
    exact ⟨O, s, o, rfl⟩
  rw [phase, keysQ_eq]
  refine (sum_eq_among (mk₂ T) F symsK bl fun ks n k H _ hk hs => ?_).trans ?_
  · obtain ⟨O, s, _ | x, rfl⟩ := sup H k hk
    · cases hs
    · exact hb n _ _ (like_blank T d _ _)
  congr 2
  rw [← (into C N).out_up, qrun]
  erw [qrom_run]
  refine out_congr_eval fun O => ?_
  have e : ∀ (p : PMF (C.seeding N).Sd) f, den (R := TR C N) (M := (into C N).reg M) (α := Bool) ask
    (coin p >>= f) = coin p >>= fun s => den ask (f s) := fun _ _ => rfl
  erw [e]
  simp only [Log.overlay_nil, Into.eval_up, eval_bind, eval_mk₂, eval_coin, PMF.bind_bind]
  refine congrArg _ (funext fun s => ?_)
  erw [den_liftR_bind]
  refine (PMF.bind_map _ _ _).trans (Eq.trans ?_ (eval_bind _ _ _).symm)
  refine Eq.trans ?_ (congrArg (PMF.bind · _)
    (eval_subst_of (H := fun q => O (.inr q)) O _ (fun _ => rfl) _).symm)
  refine congrArg _ (funext fun o => ?_)
  rcases o with _ | x
  · rfl
  · simp only [Function.comp, Option.elim, after_with]
    erw [eval_den, eval_den, Into.evalAt_exp]
    rfl

theorem after_ideal {b : ℝ≥0∞}
    (h : ∀ ks n H, Pr ((PMF.uniformOfFintype ((C.suite N).SymQ → P.Mu)).bind fun G =>
      evalAt ((F ks n).with fun q => (G q : P.F)) H) (· = true) ≤ b) :
    (F.after T d).restrict.IdealLe b := fun k L _ => by
  simp only [TAfter.restrict_eval _ _ _ _ _ (joined_joinTab L.one k.pk k.π k.kid)]
  rw [PMF.bind_comm, pr_bind_ex]
  refine ex_le_of_le _ fun x _ => ?_
  rw [← out_sample, pr_eq_ex]
  refine (mean_out _ (fun _ => by split_ifs <;> simp) _).le_const fun O => ?_
  rw [← pr_eq_ex, eval_sample]
  have e := fun g => (Into.evalAt_exp (into C N) (among (mk₂ T) F (blank T d k)) g
    (Log.overlay (joinTab L.one (kidTab k.pk k.π k.kid x)) O)).trans (evalAt_among ..)
  simp only [eval_den, after_with]
  erw [funext fun G : (C.suite N).SymQ → P.Mu => e fun q => (G q : P.F)]
  erw [PMF.bind_comm, pr_bind_ex]
  refine ex_le_of_le _ fun n _ => ?_
  erw [PMF.bind_comm, pr_bind_ex]
  exact ex_le_of_le _ fun ks _ => h _ _ _

/-- The hash queries of the reduction. -/
def afterT (T : Setting C N) (u q : ℕ) : ℕ := u * (P.keyTries * (3 * T.cpk + 8) + 1) + q

variable {q n : ℕ}

theorem after_hash (h : ∀ ks i, (F ks i).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) q) (k) :
    (F.after T d k).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) (afterT T u q) :=
  Into.exp_cost _ (among_cost (mk₂_cost T) h _)

theorem after_bounded (h : ∀ ks i, (F ks i).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) q)
    (hs : ∀ ks i, (F ks i).Cost (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) n) :
    (F.after T d).restrict.Bounded (afterT T u q) n := fun k => by
  refine ⟨(TAfter.restrict_cost (w₁ := fun _ => 1) (fun _ => le_rfl)
    (after_hash h k)).mono_weight ?_, TAfter.restrict_cost (w := fun _ => 0) (fun _ => le_rfl) ?_⟩
  · rintro ((_ | _) | (_ | _ | _) | _) <;> simp [weight]
  · exact (Into.exp_cost (into C N) (among_cost (c := 0) (Cost.zero _) hs (blank T d k))).mono
      (by simp)

/-- From the keys phase to true coins for one key. -/
theorem total_le (hb : ∀ n ks ks', Like n ks ks' → F ks n = F ks' n)
    (h : ∀ ks i, (F ks i).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) q) (X Y r DL) {v}
    (hv : Ex ((C.suite N).keyGen.run (C.suite N).rom (C.suite N).noLogs)
      (pwon ((F.after T d).restrict.toPlay X Y r DL)) ≤ v) :
    rt (Ex (phase T (u + 1)) F.total) ≤ rt (u + 1 : ℕ) *
      (rt (v + P.keyTries * T.ε) + (C.seeding N).qKeyErr 0 (afterT T u q)) := by
  rw [total_eq (d := d) hb, rt_mul]
  gcongr
  refine (after_amp T.faithful (fun k => (after_hash h k).mono_weight ?_) X Y r DL).trans ?_
  · rintro ((_ | _) | x | _) <;> simp [weight, wIn]
    split_ifs <;> simp
  · gcongr
    exact rt_mono (add_le_add hv le_rfl)

end Sylvanite.Final.QPrf
