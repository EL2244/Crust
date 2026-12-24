import Sylvanite.Spec.Math.Quantum.KeyGenOmu
import Sylvanite.Proof.Math.Quantum.KeyGen
import Sylvanite.Proof.Math.Quantum.Omu
import Sylvanite.Proof.Math.Quantum.ViaZero
import Sylvanite.Proof.Math.Final.OmuByte
/-! The one-key game on strings in the quantum model, from the typed game. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Privacy Suite Quantum Final Seeds Seeding

theorem Comp.sim_congr_of_cost {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ}
    {k k' : ∀ q, σ → Comp Q' R' (R q × σ)} (e : ∀ q s, w q = 0 → k q s = k' q s)
    {c : Comp Q R α} (hc : c.Cost w 0) (s) : c.sim k s = c.sim k' s := by
  induction c generalizing s with
  | pure a => rfl
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun b => ih b (hc.of_sample b) s)
  | query q f ih =>
    obtain ⟨h1, h2⟩ := hc.of_query
    rw [sim_query, sim_query, e q s (by omega)]
    exact congrArg _ (funext fun o => ih o.1 ((h2 _).mono (by omega)) _)

theorem Quantum.den_bind_liftR {Q Y α β : Type} {R : Q → Type} {RY : Y → Type} [DecidableEq Q]
    [∀ q, Nonempty (R q)] {M : Reg Q} (hash : ∀ q, Comp Y RY (R q)) (c : Prog R M Y RY α)
    (f : α → Comp Y RY β) : den hash (c >>= fun a => liftR (f a)) = den hash c >>= f := by
  simp only [den, sim_bind, sim_step_liftR, _root_.map_bind, Functor.map_map, bind_map_left]
  exact congrArg _ (funext fun o => id_map _)

namespace Suite
variable {S : Suite}

theorem finalServer_quiet (sk : S.ServerKey) (g n) : (finalServer sk g n).Cost wKid 0 := by
  rcases g with (q | _ | _) | fg
  · exact .pure _ _
  · exact (quiet_omuOracle sk (q := .eval ..) (by simp) _).mono_weight wKid_le
  · exact (quiet_omuOracle sk (q := .check ..) (by simp) _).mono_weight wKid_le
  · refine Cost.map ?_ _
    unfold omuJudge; split_ifs
    exacts [(quiet_check ..).mono_weight wKid_le, .pure _ _]

theorem keyGen_kid : ∀ o ∈ (S.keyGen.run S.rom S.noLogs).support, ∀ sk, o.1 = some sk →
    o.2.1.get (.kid sk.pk sk.π) = some sk.kid := by
  have a : ∀ L, ∀ o ∈ (S.keyAttempt.run S.rom L).support, ∀ sk, o.1 = some sk →
      o.2.1.get (.kid sk.pk sk.π) = some sk.kid := by
    intro L o ho sk e
    simp only [keyAttempt, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨s, -, r, -, ho⟩ := ho
    split at ho
    · simp only [run_bind, PMF.mem_support_bind_iff] at ho
      obtain ⟨c, -, ho⟩ := ho
      split_ifs at ho
      · simp only [run_bind, PMF.mem_support_bind_iff] at ho
        obtain ⟨m, -, π, -, ho⟩ := ho
        split at ho
        · simp only [run_bind, PMF.mem_support_bind_iff] at ho
          obtain ⟨k, hk, ho⟩ := ho
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
          cases e
          erw [run_hash_rom] at hk
          obtain ⟨k', hk', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hk
          exact ro_get _ hk'
        · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; cases e
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; cases e
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; cases e
  unfold keyGen
  generalize S.noLogs = L
  induction S.P.keyTries generalizing L with
  | zero => rintro o ho sk e; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; cases e
  | succ n ih =>
    intro o ho sk e
    rw [Suite.retry, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨⟨_ | k, L'⟩, h1, h2⟩ := ho
    · exact ih _ o h2 sk e
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 h2
      exact a L _ h1 sk e
end Suite

namespace Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Reg (TQ C N)}

theorem TypedForger.kadv_cost {B : TypedForger (qrom (TR C N) M)} {a n pk π} {v : (C.suite N).OQ → ℕ}
    {v' : (C.suite N).FQ → ℕ} {w : TQ C N → ℕ} (hw : ∀ q, w q ≤ a) (hv : ∀ q, v (.hash q) = a)
    (hv' : ∀ q, v' (.inl q) ≤ v q)
    (h : Cost (Sum.elim (fun x => a * Sum.elim (qrom (TR C N) M).cost (fun _ => 1) x) v) (B pk π) n)
    (kid A) : (B.kadv ⟨pk, π, kid, A⟩).Cost (Sum.elim (weight a w) v') n := by
  refine Cost.subst ?_ h
  rintro (((_ | _) | q) | (q | _ | _))
  · exact (Cost.ask _).mono (Nat.zero_le _)
  · exact (Cost.ask _).mono (Nat.mul_one a).ge
  · exact (Cost.ask _).mono ((hw _).trans (Nat.mul_one a).ge)
  · exact (Cost.ask _).mono ((hw _).trans (hv q).ge)
  · exact (Cost.ask _).mono (hv' _)
  · exact (Cost.ask _).mono (hv' _)

theorem TypedForger.typed_bounded {B : TypedForger (qrom (TR C N) M)} {qH qE qV}
    (h : B.Bounded qH qE qV) : B.typed.Bounded (qH + 1) qE qV := fun pk π => by
  have k : ∀ {a n} {v : (C.suite N).OQ → ℕ}, (∀ q, v (.hash q) = a) →
      Cost (Sum.elim (fun x => a * Sum.elim (qrom (TR C N) M).cost (fun _ => 1) x) v) (B pk π) n →
      (B.typed pk π).Cost (weight a v) (a + n) := fun {a n v} hv hc =>
    Cost.bind (w := weight a v) ((Cost.ask (w := weight a v) (.inr (.hash _))).mono (hv _).le) fun kid =>
      Cost.subst (w := Sum.elim (weight a fun _ => a) (Sum.elim v fun _ => 0)) (w' := weight a v)
      (by
        rintro (((_ | _) | q) | (q | _ | _) | _)
        exacts [Cost.ask _, Cost.ask _, (Cost.ask (w := weight a v) (.inr (.hash q))).mono (hv _).le,
          .pure _ _, Cost.ask _, Cost.ask _, .pure _ _])
      (KAdv.typed_cost (w := fun _ => a) (fun _ => le_rfl)
        (TypedForger.kadv_cost (v' := Sum.elim v fun _ => 0) (fun _ => le_rfl) hv (fun _ => le_rfl) hc _ _))
  exact ⟨(k (fun _ => rfl) (by simpa only [one_mul] using (h pk π).1)).mono (by omega),
    (k (fun _ => rfl) (by simp only [zero_mul]; exact (h pk π).2.1)).mono (by omega),
    (k (fun _ => rfl) (by simp only [zero_mul]; exact (h pk π).2.2)).mono (by omega)⟩

/-- The forger followed by the final test. -/
def TypedForger.judged (B : TypedForger (qrom (TR C N) M)) :
    (C.seeding N).KAdv Block (C.suite N).FR M Bool := fun k => B.kadv k >>= fun fg =>
  ask (Q := (Op (TR C N) M ⊕ TQ C N) ⊕ (C.suite N).FQ)
    (R := SumR (SumR OpR (TR C N)) (C.suite N).FR) (.inr (.inr fg))

theorem typedWin_eq (B : TypedForger (qrom (TR C N) M)) :
    Ex ((C.suite N).keyGen.run (C.suite N).rom (C.suite N).noLogs)
      (typedWin finalServer (fun _ => 0) B.judged fun r => r.1 = true) =
    (C.suite N).omuAdv B.typed.den := by
  rw [Suite.omuAdv, run_bind, pr_bind_ex]
  refine ex_congr _ fun ⟨o, L⟩ ho => ?_
  cases o with
  | none => exact (pr_eq_zero (by simp)).symm
  | some sk =>
    have hk := keyGen_kid _ ho sk rfl
    have fin : (B.kadv.typed sk.pub).Cost (Sum.elim (weight 0 fun _ => 0)
        (Sum.elim (fun _ => 0) fun _ => 1)) 0 :=
      KAdv.typed_cost (w := fun _ => 0) (fun _ => le_rfl) (TypedForger.kadv_cost (v := fun _ => 0)
        (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) ((Cost.zero _).mono_weight (by
          rintro (x | x) <;> simp)) _ _)
    have e1 : (B.judged.typed sk.pub).sim (serveStep (finalServer sk)) (fun _ => 0) =
        (B.kadv.typed sk.pub).sim (serveStep (finalServer sk)) (fun _ => 0) >>= fun o =>
          liftR ((·, o.2) <$> omuJudge sk o.2 o.1) := by
      simp only [KAdv.typed, TypedForger.judged, Local.adv, sim_bind, bind_assoc', _root_.map_bind,
        sim_map, bind_map_left]
      refine congrArg _ (funext fun o => congrArg _ (funext fun o => ?_))
      erw [sim_ask, sim_map, sim_ask, Functor.map_map]
      exact id_map _
    have e2 : (((B.kadv.typed sk.pub).subst toOQ).sim (onCalls ((C.suite N).omuOracle sk)) fun _ => 0) =
        (B.kadv.typed sk.pub).sim (serveStep (finalServer sk)) fun _ => 0 := by
      rw [sim_subst]
      refine Comp.sim_congr_of_cost ?_ fin _
      rintro ((o | q) | (q | _ | _) | fg) n h
      · rfl
      · rfl
      · rfl
      · exact sim_ask _ _ _
      · exact sim_ask _ _ _
      · cases h
    simp only [typedWin, Option.elim, e1, den_bind_liftR, omuPlay, QOmuAdv.den]
    rw [den_sim (hash' := ask) (fun _ _ => rfl), TypedForger.typed, sim_bind]
    erw [show (liftR (askO (.inl (.kid sk.pk sk.π))) : Prog _ ((C.seeding N).keyReg Block M) _ _ _).sim
      (onCalls ((C.suite N).omuOracle sk)) (fun _ => 0) = liftR ((·, fun _ => 0) <$>
        hash (S := C.suite N) (.kid sk.pk sk.π)) from rfl, den_liftR_bind]
    rw [bind_assoc', bind_map_left, run_bind (c := hash _)]
    erw [run_hash_rom, ro_of_some _ hk, PMF.pure_map, PMF.pure_bind, e2]
    simp only [run_bind, run_map, pr_bind_ex, Pr_map]
    rfl

theorem typedOmu_eq (B : TypedForger (qrom (TR C N) M)) :
    (qrom (TR C N) M).run (typedOmu B) true =
      Pr (qrun (coin (PMF.uniformOfFintype (C.seeding N).Sd) >>= fun seed =>
        (liftR (liftR ((C.seeding N).keyGen seed)) : (C.seeding N).TProg Block M _) >>= fun o =>
          afterKey finalServer (fun _ => 0) B.judged (o.map Prod.snd)))
        fun o => ∃ r, o = some r ∧ r.1 = true := by
  have m : ∀ c : (C.seeding N).TProg Block M (Option (Bool × ((C.suite N).H.Tag → ℕ))),
      Pr (qrun c) (fun o => ∃ r, o = some r ∧ r.1 = true)
        = qrun ((fun o => o.elim false Prod.fst) <$> c) true := fun c => by
    rw [← pr_true_eq, qrun, qrun]; erw [Model.run_map']; rw [Pr_map]
    congr 1; funext o; cases o <;> simp
  rw [m]
  refine congrArg (fun c => (qrom (TR C N) M).run c true) ?_
  refine congrArg (Comp.sample _) (funext fun seed => ?_)
  change Comp.bind (Model.hon (M := qrom (TR C N) M) (liftR ((C.seeding N).keyGen seed))) _ = Comp.bind _ _
  refine Eq.trans (congrArg _ (funext ?_)) (_root_.map_bind (m := (C.seeding N).TProg Block M) _ _ _).symm
  rintro (_ | ⟨a, sk⟩)
  · rfl
  simp only [Option.map, afterKey, Functor.map_map, TypedForger.judged, TypedForger.kadv, sim_bind,
    _root_.map_bind]
  refine congr (congrArg _ ((Local.serve_eq _ _ _).trans (Eq.trans
    (congrArg (fun h => Comp.sim h (B sk.pk sk.π) fun _ => 0) ?_) (sim_subst _ _ _ _).symm))) ?_
  · funext x n
    rcases x with x | q | _ | _
    · rfl
    · rfl
    · exact (sim_ask _ _ _).symm
    · exact (sim_ask _ _ _).symm
  · funext ⟨fg, n⟩
    erw [sim_ask]
    simp only [serveStep, finalServer, omuJudge, lift, liftR, subst_map, Functor.map_map]
    split_ifs
    exacts [(id_map (f := (C.seeding N).TProg Block M) _).symm, rfl]

/-- **From the seeded game with the two-level key id to the typed game**, in amplitude. -/
theorem typedOmu_amp {Dcl Dpk ε} (hZ : (C.seeding N).Faithful Dcl Dpk ε)
    {B : TypedForger (qrom (TR C N) M)} {qH qE qV} (h : B.Bounded qH qE qV) :
    rt ((qrom (TR C N) M).run (typedOmu B) true) ≤
      rt ((C.suite N).omuAdv B.typed.den + P.keyTries * ε) + (C.seeding N).qKeyErr 0 qH := by
  rw [typedOmu_eq, ← typedWin_eq]
  refine keyGen_amp _ hZ finalServer_quiet (fun k => Cost.bind' (m := 0) ?_ (fun _ => Cost.ask _) le_rfl) _
  exact TypedForger.kadv_cost (fun q => by unfold wIn; split <;> simp) (fun _ => rfl)
    (fun _ => Nat.zero_le _) (by simpa only [one_mul] using (h k.pk k.π).1) _ _

variable (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {M₀ : Reg Bytes}

theorem TypedForger.apart_bounded {B : TypedForger (qromT β M₀)} {qH qE qV}
    (h : B.Bounded qH qE qV) : (B.apart β).Bounded qH qE qV := fun pk π => by
  refine ⟨(Cost.sim ?_ (h pk π).1 _).map _, viaAdv_calls _ _ (h pk π).2.1, viaAdv_calls _ _ (h pk π).2.2⟩
  rintro ((o | q | q) | g) L
  · refine Cost.liftL (((Final.apart β).step_cost (.inl o) L).mono_weight ?_ |>.mono ?_)
    · rintro ((_ | _) | _) <;> exact le_rfl
    · cases o <;> exact le_rfl
  · refine Cost.liftL (((Final.apart β).step_cost (M := M₀) (.inr q) L).mono_weight ?_)
    rintro ((_ | _) | _) <;> exact le_rfl
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).map _

theorem typedOmu_apart (B : TypedForger (qromT β M₀)) :
    (qromT β M₀).run (typedOmu B) = (qromI β M₀).run (typedOmu (B.apart β)) := by
  rw [via_prog (raises_bridge β)]
  refine congrArg _ (congrArg (Comp.sample _) (funext fun seed => ?_))
  change Prod.fst <$> Comp.sim (viaProg (Final.apart β)) (Comp.bind (Model.hon (M := qromT β M₀)
    (liftR ((C.seeding N).keyGen seed))) _) [] =
    Comp.bind (Model.hon (M := qromI β M₀) (liftR ((C.seeding N).keyGen seed))) _
  erw [sim_bind, viaProg_hon _ β.lower (free_liftR _), bind_map_left, _root_.map_bind]
  refine congrArg _ (funext ?_)
  rintro (_ | ⟨a, sk⟩)
  · rfl
  dsimp only [TypedForger.apart, viaAdv]
  erw [sim_bind, viaProg_serve _ β.lower (fun _ _ => free_liftR _), bind_map_left, _root_.map_bind,
    Model.serve_map, bind_map_left]
  refine congrArg _ (funext fun o => ?_)
  dsimp only
  split_ifs
  · erw [viaProg_hon _ β.lower (free_liftR _), Functor.map_map]; exact id_map _
  · rfl

namespace Setting
variable (T : Setting C N) {M : Reg Bytes}

/-- **The link to the typed game**, in amplitude. -/
theorem q_one_le (t₀) {A : Scheme.OneAdv (T.qmodel M) ℕ} {qH qE qV} (h : A.Bounded qH qE qV) :
    rt ((typed T.W (attempts T.W) T.Good).fresh.omuAdv (Scheme.one A)) ≤
      rt ((C.suite N).omuAdv (T.qforger t₀ A).den + P.keyTries * T.ε) +
        (C.seeding N).qKeyErr 0 (qH + (T.cv + 1) * qE + 4) ∧
    (T.qforger t₀ A).Bounded (qH + (T.cv + 1) * qE + 5) qE qV :=
  have b := TypedForger.apart_bounded T.β (cache_bounded (W := T.W) T.costCl t₀ h)
  ⟨(rt_mono ((one_le_typed T.W_ok T.ctFirst (T.qpointwise M) t₀ A).trans_eq
    (congrArg (· true) (typedOmu_apart ..)))).trans (typedOmu_amp T.faithful b),
    TypedForger.typed_bounded b⟩

end Setting

theorem qKeyErr_le (h : P.keyTries = 256) {qH n : ℕ} (hn : qH + 256 ≤ n) :
    (C.seeding N).qKeyErr 0 qH ≤ n / 2 ^ num(digestBits / 2 - 11) := by
  have h' : (C.suite N).P.keyTries = 256 := h
  rw [qKeyErr, h']
  grw [seedErr_le (n := n) (by omega) (by omega)]
  rw [show ((256 + 1 : ℕ) : ℝ≥0∞) * (4 * n / 2 ^ num(digestBits / 2)) = n * (1028 * (2 ^ num(digestBits / 2))⁻¹) by
    rw [div_eq_mul_inv]; push_cast; ring, div_eq_mul_inv]
  gcongr
  rw [show (2 : ℝ≥0∞) ^ num(digestBits / 2) = 2 ^ 11 * 2 ^ num(digestBits / 2 - 11) by rw [← pow_add],
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
  refine mul_le_of_le_one_left' (ENNReal.div_le_of_le_mul (by norm_num))

/-- The link in closed form: `x` bounds the amplitude of the typed forger. -/
theorem Setting.q_one_closed (T : Setting C N) {M : Reg Bytes} (t₀) {A : Scheme.OneAdv (T.qmodel M) ℕ}
    {qH qE qV n : ℕ} (h : A.Bounded qH qE qV) (hk : P.keyTries = 256)
    (hε : T.ε = (2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) (hc : T.cv + 1 ≤ 2 ^ 9) (hn : qH + 2 ^ 9 * qE + 260 ≤ n) :
    (T.qforger t₀ A).Bounded (qH + 2 ^ 9 * qE + 5) qE qV ∧ ∀ x,
      (C.suite N).omuAdv (T.qforger t₀ A).den ≤ x ^ 2 →
      (typed T.W (attempts T.W) T.Good).fresh.omuAdv (Scheme.one A) ≤
        (x + n / 2 ^ num(digestBits / 2 - 11) + 1 / 2 ^ 116) ^ 2 := by
  obtain ⟨a, b⟩ := T.q_one_le t₀ h
  have := Nat.mul_le_mul_right qE hc
  refine ⟨fun pk π => ⟨(b pk π).1.mono (by omega), (b pk π).2⟩, fun x hx => le_sq_of_rt_le (a.trans ?_)⟩
  have e : (P.keyTries : ℝ≥0∞) * T.ε = (1 / 2 ^ 116) ^ 2 := by
    rw [hk, hε, one_div, ← ENNReal.inv_pow, ← pow_mul,
      show (2 : ℝ≥0∞) ^ 256 = 2 ^ 24 * 2 ^ (116 * 2) by rw [← pow_add],
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ← mul_assoc,
      show ((256 : ℕ) : ℝ≥0∞) * (2 ^ 16 : ℕ) = 2 ^ 24 by norm_num,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  grw [rt_add_le, rt_mono hx, qKeyErr_le hk (n := n) (by omega), e, rt_of_sq, rt_of_sq]
  exact le_of_eq (by ring)

end Final
end Sylvanite
