import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.Dev
import Sylvanite.Proof.Math.Quantum.ClientDefs
import Sylvanite.Proof.Math.Protocol.Client.Exact
import Sylvanite.Proof.Math.Oracle.Hidden
import Sylvanite.Proof.Math.Protocol.Theorems
/-! The deviation core of Sylvanite in the quantum random-oracle model, over typed queries. -/
open ENNReal
namespace Sylvanite

namespace Suite
open Privacy
open _root_.Sylvanite.Comp hiding pure bind
variable {S : Suite}

/-- The check values that a client expects under the selection `sel`. -/
noncomputable def checkVals (z : S.P.Slot → S.P.F) (resp : S.Response)
    (sel : Fin S.P.nChk → Option (Fin S.P.nMain)) : Fin S.P.nGrp → S.P.F :=
  S.P.fold fun j => S.P.chi (z (S.P.chk j)) * ((sel j).map (S.delta z resp)).getD 1

theorem checkVals_le {ε} (hS : S.SelSound ε) {z resp} (hz : ∀ j, z j ≠ 0)
    (hy : ∀ i, resp.y i ^ S.P.l = 1) (hδ : S.delta z resp ≠ 1) (v) :
    Pr S.Dsel (fun sel => checkVals z resp sel = v) ≤ ε := by
  by_cases hex : ∃ s₀, checkVals z resp s₀ = v
  · obtain ⟨s₀, rfl⟩ := hex
    refine (Pr_mono _ fun s _ e => ?_).trans (hS (S.delta z resp) (fun i => ?_) hδ
      (S.P.fold fun j => ((s₀ j).map (S.delta z resp)).getD 1))
    · funext γ
      have := congrFun e γ
      simp only [checkVals, Params.fold_mul] at this
      refine mul_left_cancel₀ ?_ this
      rw [← Params.chi_fold, Ne, Params.chi_eq_zero_iff]
      exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hz _)
    · rw [delta, div_pow, hy, S.P.chi_pow_l (hz _), div_one]
  · exact (pr_eq_zero fun s _ hs => hex ⟨s, hs⟩).le.trans zero_le

theorem sure_retryN {Q R α} {c : Comp Q R (Option α)} {P : α → Prop}
    (h : c.Sure fun o => ∀ a ∈ o, P a) (n) : (retryN c n).Sure fun o => ∀ a ∈ o.2, P a := by
  induction n with
  | zero => exact fun _ h => by cases h
  | succ n ih =>
    refine h.bind fun o ho => ?_
    cases o with
    | none => exact Sure.map ih
    | some a => exact ho

theorem sure_dummyBlind (ck tag) :
    (S.dummyBlind ck tag).Sure fun o => ∀ r ∈ o.2, ∀ j, r.2 j ≠ 0 := by
  refine (Sure.triv _).bind fun r _ => ?_
  split
  · refine Sure.subst (sure_retryN (fun o ho => ?_) _) _
    rcases o with _ | c
    · exact fun _ h => by cases h
    refine (Sure.triv (S.cl.prove ..)).bind fun π _ => ?_
    rcases π with _ | π
    · exact fun _ h => by cases h
    dsimp only
    split_ifs
    · exact fun _ h => by cases h; exact (mem_encCoins ho).2.1
    · exact fun _ h => by cases h
  · exact fun _ h => by cases h

theorem simAccept_false (hn : S.P.nChk ≠ 0) {kid tag ct z} {resp : S.Response}
    (h : (∃ i, resp.y i ^ S.P.l ≠ 1) ∨ resp.hc = none) :
    (S.simAccept kid tag ct z resp).Sure (· = false) := by
  unfold simAccept
  split_ifs with hy
  · rfl
  · rw [h.resolve_left hy]; exact fun _ _ _ => rfl

theorem simAccept_test (hn : S.P.nChk ≠ 0) {kid tag ct z d} {resp : S.Response}
    (hy : ¬ ∃ i, resp.y i ^ S.P.l ≠ 1) (hd : resp.hc = some d) :
    S.simAccept kid tag ct z resp = Comp.coin S.Dsel >>= fun sel =>
      (fun r => @decide (some r = some d) (Classical.propDecidable _)) <$>
        hash (.hc kid tag ct resp.y (checkVals z resp sel)) := by
  rw [simAccept, if_neg hy, if_neg hn, hd]
  congr 1; funext sel
  rw [map_def]
  congr 1; funext r
  simp [eq_comm]

theorem dummyBlind_wHc (ck tag) : (S.dummyBlind ck tag).Cost wHc 0 := by
  refine (cost_hash_wHc _).bind (m := 0) fun r => ?_
  split
  · exact Cost.subst (w := fun _ => 0) (fun q => Cost.ask (w := wHc) (.inr (.inl q))) (Cost.zero _)
  · exact Cost.pure _ _

theorem checkKey_wHc (pk π) : (S.checkKey pk π).Cost wHc 0 := by
  refine (cost_hash_wHc _).bind (m := 0) fun r => ?_
  split
  · next A _ => exact cost_checkKeyG (fun _ => some A) pk π
  · exact Cost.pure _ _

end Suite

namespace Final
open Function (partialInv)
open Suite Suites Seeding Quantum Privacy Scheme
open _root_.Sylvanite.Comp hiding pure bind
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop)

/-- The answers of the CHECK hash are its digests. -/
def checkDig : ∀ q : TQ C N, TR C N q → Option Digest
  | .inr (.inl (.inl (.hc ..))), r => some r
  | _, _ => none

/-- One for CHECK. -/
noncomputable def wChk : (C.seeding N).Q → ℕ := Sum.elim wHc fun _ => 0

theorem wDig_le (q : (C.seeding N).Q) : wDig checkDig (.inr q : TQ C N) ≤ wChk q := by
  unfold wDig
  split_ifs with h
  · obtain ⟨r, h⟩ := h
    rcases q with ((_ | _ | _ | _ | _ | _) | q) | q <;> first | exact le_rfl | exact (h rfl).elim
  · exact Nat.zero_le _

theorem cost_up {α} {c : (C.seeding N).M α} {n} (h : c.Cost wChk n) :
    Cost (R := TR C N) (wDig checkDig) (liftR c) n :=
  Cost.subst (fun q => (Cost.ask _).mono (wDig_le q)) h

theorem cost_lift {α} {c : (C.suite N).M α} {n} (h : c.Cost wHc n) :
    ((C.seeding N).lift c).Cost wChk n := by
  refine Cost.subst (fun q => ?_) h
  rcases q with (_ | _ | _ | _ | _ | _) | q
  any_goals exact Cost.ask _
  exact (Cost.ask _).bind (m := 0) fun _ => (Cost.ask _).bind (m := 0) fun _ => Cost.ask _

theorem checkDig_le (q : TQ C N) (d) :
    Pr (unif (TR C N) q) (fun r => checkDig q r = some d) ≤ (2 ^ num(digestBits) : ℝ≥0∞)⁻¹ := by
  rcases q with q | ((_ | _ | _ | _ | _ | _) | q) | q
  case inr.inl.inl.hc =>
    refine (Hidden.pr_unif_unique fun a b ha hb => Option.some.inj (ha.trans hb.symm)).trans (le_of_eq ?_)
    show ((Fintype.card Digest : ℕ) : ℝ≥0∞)⁻¹ = _
    rw [Nizk.KeyCfg.card_digest]
  all_goals exact (pr_eq_zero fun _ _ h => by simp [checkDig] at h).le.trans zero_le

/-- The simulator of Spec/Final/Sylvanite for any parties with the same leakage type. -/
noncomputable def clientSimOn (Y : Parties C N ℕ) : (typed W Y Good).ClientSim :=
  { clientSim W Good with }

theorem checks {ε} (hS : (C.suite N).SelSound ε) (hn : P.nChk ≠ 0) (Y : Parties C N ℕ)
    (hv : ∀ b, (Y.validate b).Cost wChk 0) (hl : ∀ b, (Y.load b).Cost wChk 0) :
    Checks checkDig (clientSimOn W Good Y) (Fin P.nChk → Option (Fin P.nMain))
      (fun st => ∀ d ∈ (show Option (Dummy P) from st), ∀ j, d.2.2.2 j ≠ 0) ε where
  start k t l := by
    simp only [clientSimOn, clientSim]
    split
    · split_ifs
      · exact fun _ h => by cases h
      · refine Sure.map ((((sure_dummyBlind k _).subst _).subst _).mono fun o ho r hr => ?_)
        obtain ⟨n, _ | a⟩ := o
        · cases hr
        · cases hr; rintro _ ⟨⟩; exact ho a rfl
    · exact fun _ h => by cases h
  finish st r hI := by
    have no : ∀ l : ℕ, ¬ Deviates (clientSimOn W Good Y) ((l, none), none) := fun _ ⟨_, h, _⟩ => by
      cases h
    have nil : ∀ d ∈ (none : Option (Dummy P)), ∀ j, d.2.2.2 j ≠ 0 := fun _ h => by cases h
    obtain _ | ⟨kid, t, ct, z⟩ := st
    · exact .inr ⟨no _, nil⟩
    simp only [clientSimOn, clientSim]
    split
    · exact .inr ⟨no _, nil⟩
    rename_i resp _
    by_cases hδ : (C.suite N).delta z resp = 1
    · refine .inr (Sure.map ((Sure.triv _).mono fun ok _ => ⟨?_, nil⟩))
      rintro ⟨d, h, a, ha, h1⟩
      cases ok <;> cases h
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
      exact h1 (congrFun hδ i)
    by_cases hy : (∃ i, resp.y i ^ P.l ≠ 1) ∨ resp.hc = none
    · refine .inr (Sure.map ((((simAccept_false hn hy).subst _).subst _).mono ?_))
      rintro _ rfl; exact ⟨no _, nil⟩
    obtain ⟨hy, hd⟩ := not_or.1 hy
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hd
    refine .inl ⟨⟨((C.suite N).Dsel, fun sel =>
      .inr (.inl (.inl (.hc kid t ct resp.y (checkVals z resp sel)))), d), fun q => ?_⟩,
      fun ok => ((0, if ok then some (List.ofFn ((C.suite N).delta z resp)) else none), none),
      ?_, rfl, fun _ => nil⟩
    · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      by_cases e : ∃ s, (.inr (.inl (.inl (.hc kid t ct resp.y (checkVals z resp s)))) : TQ C N) = q
      · obtain ⟨s, rfl⟩ := e
        refine le_trans (Pr_mono _ fun s' _ h => ?_) (checkVals_le hS (hI _ rfl)
          (fun i => not_not.1 fun h => hy ⟨i, h⟩) hδ (checkVals z resp s))
        injection h with h; injection h with h; injection h with h; injection h
      · exact (pr_eq_zero fun s _ h => e ⟨s, h⟩).le.trans zero_le
    · simp only [*]
      erw [simAccept_test (S := C.suite N) hn hy hd]
      exact congrArg _ (congrArg (Comp.sample _) (funext fun sel => congrArg (Comp.query _)
        (funext fun r => congrArg Comp.pure (decide_eq_decide.2 Iff.rfl))))
  validate pk r := (cost_up (hv pk)).map _
  stored sh r := (cost_up (hl sh)).map _
  cstart k t l := by
    simp only [clientSimOn, clientSim]
    split
    · split_ifs
      · exact Cost.pure _ _
      · exact (cost_up (cost_lift (dummyBlind_wHc ..))).map _
    · exact Cost.pure _ _
  cfinish st r := by
    obtain _ | ⟨kid, t, ct, z⟩ := st
    · exact Cost.pure _ _
    simp only [clientSimOn, clientSim]
    split
    · exact Cost.pure _ _
    · exact (cost_up (cost_lift (cost_simAccept ..))).map _
  fn k δ t x := by
    refine cost_up ?_
    unfold keyFn
    split
    · refine cost_lift ((cost_hash_wHc _).bind (m := 0) fun _ => ?_)
      split
      · refine (cost_hash_wHc _).bind (m := 0) fun _ => ?_
        dsimp only
        split_ifs
        · exact Cost.pure _ _
        · exact (cost_hash_wHc _).map _
      · exact Cost.pure _ _
    · exact Cost.pure _ _

/-- **The deviation core of Sylvanite in the QROM**, for any parties that ask no CHECK to validate or
load a key. -/
theorem devCore_typed {ε} (hS : (C.suite N).SelSound ε) (hn : P.nChk ≠ 0) (Y : Parties C N ℕ)
    (hv : ∀ b, (Y.validate b).Cost wChk 0) (hl : ∀ b, (Y.load b).Cost wChk 0) (M : Reg (TQ C N)) :
    (typed W Y Good).DevCore (clientSimOn W Good Y) (qrom (TR C N) M)
      fun lim qH _ _ qF => devErr ε (2 ^ num(digestBits))⁻¹ lim (qH + qF) :=
  devCore_qrom checkDig checkDig_le (checks W Good hS hn Y hv hl)

theorem wValidate_cost (b) : ((C.seeding N).wValidate W b).Cost wChk 0 := by
  unfold wValidate
  split
  · exact cost_lift (checkKey_wHc ..)
  · exact Cost.pure _ _

theorem loadShort_cost (b) : (loadShort C N b).Cost wChk 0 := by
  unfold loadShort
  split
  · exact Cost.pure _ _
  refine (cost_lift (cost_hash_wHc _)).bind (m := 0) fun _ => ?_
  split
  · exact Cost.bind (n := 0) (m := 0) ((Cost.ask (w := wChk) _).bind (m := 0) fun _ =>
      Cost.ask (w := wChk) _) fun _ => Cost.pure _ _
  · exact Cost.pure _ _

theorem devCore_attempts {ε} (hS : (C.suite N).SelSound ε) (hn : P.nChk ≠ 0) (M : Reg (TQ C N)) :
    (typed W (attempts W) Good).DevCore (clientSim W Good) (qrom (TR C N) M)
      fun lim qH _ _ qF => devErr ε (2 ^ num(digestBits))⁻¹ lim (qH + qF) :=
  devCore_typed W Good hS hn _ (fun b => (wValidate_cost W (cut b)).map _)
    (fun b => (loadShort_cost b).map _) M

/-! ### Numbers, and the deviation core with a numeric bound -/

theorem add_sq_le' (k : ℕ) (hk : k ≠ 0) (a b : ℝ≥0∞) :
    (a + b) ^ 2 ≤ (1 + (k : ℝ≥0∞)⁻¹) * a ^ 2 + (1 + k) * b ^ 2 := by
  by_cases ha : a = ∞
  · simp [ha]
  by_cases hb : b = ∞
  · simp [hb]
  lift a to NNReal using ha
  lift b to NNReal using hb
  have hk' : (k : NNReal) ≠ 0 := by exact_mod_cast hk
  rw [show (k : ℝ≥0∞)⁻¹ = ((k : NNReal)⁻¹ : NNReal) by rw [ENNReal.coe_inv hk']; rfl]
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  have h0 : (0 : ℝ) < k := by positivity
  have : (a + b : ℝ) ^ 2 + (k : ℝ)⁻¹ * (a - k * b) ^ 2 = (1 + (k : ℝ)⁻¹) * a ^ 2 + (1 + k) * b ^ 2 := by
    field_simp; ring
  rw [← this]; exact le_add_of_nonneg_right (by positivity)

/-- One guess of the selection per rejection allowed, 0.2% more, and the collision term. -/
theorem devErr_le {p : ℝ≥0∞} (hp : (2 ^ 64)⁻¹ ≤ p) (lim T : ℕ) :
    devErr p (2 ^ num(digestBits))⁻¹ lim T ≤ 513 / 512 * lim * p + T ^ 3 / 2 ^ num(digestBits - 14) := by
  refine (add_sq_le' 1024 (by norm_num) _ _).trans (add_le_add ?_ ?_)
  · rw [mul_pow, rt_sq]
    grw [add_sq_le' (2 ^ 20) (by norm_num), rt_sq, rt_sq]
    have h : (2 ^ num(digestBits) : ℝ≥0∞)⁻¹ ≤ (2 ^ num(digestBits - 64))⁻¹ * p := by
      grw [← hp]
      rw [← ENNReal.mul_inv (by simp) (by simp), ← pow_add]
    grw [h]
    rw [← mul_assoc 2, ← mul_assoc (1 + _) (2 * _), ← add_mul,
      mul_left_comm, mul_comm (513 / 512), ← mul_assoc _ _ p, mul_assoc (lim : ℝ≥0∞)]
    gcongr
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_inv,
      ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      ENNReal.toReal_one]
    set_option exponentiation.threshold 800 in norm_num
  · rw [mul_pow, rt_sq, show (1 + ((1024 : ℕ) : ℝ≥0∞)) * (T ^ 2 * (8 * (T * (2 ^ num(digestBits))⁻¹)))
      = T ^ 3 * (8200 * (2 ^ num(digestBits))⁻¹) by push_cast; ring, div_eq_mul_inv]
    gcongr
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    set_option exponentiation.threshold 800 in norm_num

theorem _root_.Sylvanite.Final.Scheme.DevCore.weaken {Q R Leak} {S : Scheme Q R Leak} {X M ε ε'}
    (h : S.DevCore X M ε) (e : ∀ a b c d f, ε a b c d f ≤ ε' a b c d f) : S.DevCore X M ε' :=
  fun A lim qH qL qS qF hA => (h A lim qH qL qS qF hA).trans (e ..)

protected theorem _root_.Sylvanite.SuiteId.q_devCore (s : SuiteId) (hv : s.verifiable) (W : s.suite.Codec) (Good) (M : Reg _) :
    (typed W (attempts W) Good).DevCore (clientSim W Good) (qrom _ M)
      fun lim qH _ _ qF => 513 / 512 * lim * (2 ^ s.e)⁻¹ + (qH + qF : ℕ) ^ 3 / 2 ^ num(digestBits - 14) :=
  DevCore.weaken (devCore_attempts W Good (s.sel hv) (by cases s <;> first | exact absurd hv (by decide) | decide) M) fun _ _ _ _ _ =>
    devErr_le (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by cases s <;> first | exact absurd hv (by decide) | norm_num))) _ _

end Final
end Sylvanite
