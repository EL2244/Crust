import Sylvanite.Spec.Lemmas.Math.Protocol.Client.Session
import Sylvanite.Spec.Games
import Sylvanite.Proof.Math.Oracle.Basic
import Sylvanite.Proof.Math.Protocol.Honest
import Sylvanite.Proof.Math.Protocol.Client.Tries
/-!
One client session under a key that has a witness: Blind can be replaced by the simulator, and
the client's state is a function of the decrypted slots, the key and the points.
-/
open Matrix ENNReal
namespace Sylvanite.Suite
open Params Privacy
open _root_.Sylvanite.Comp hiding pure bind
open PMF (mem_support_bind_iff mem_support_map_iff support_pure)
variable {S : Suite}

/-- The client state whose request decrypts to `z` under key `k`. -/
def rebuild (S : Suite) (ck : S.ClientKey) (tag : S.H.Tag) (inputs : S.Inputs) (k : S.P.F)
    (x : Fin S.P.nMain → S.P.F) (ct : S.P.Ct) (z : S.P.Slot → S.P.F)
    (sel : Fin S.P.nChk → Option (Fin S.P.nMain)) : S.ClientState :=
  ⟨ck.kid, tag, inputs, ct, sel, S.blindFrom k (S.slotX x sel) z⟩

/-- `simAccept` with a given selector. -/
noncomputable def simAcceptWith (S : Suite) (kid : S.H.Kid) (tag : S.H.Tag) (ct : S.P.Ct)
    (z : S.P.Slot → S.P.F) (resp : S.Response) (sel : Fin S.P.nChk → Option (Fin S.P.nMain)) :
    S.M Bool :=
  if ∃ i, resp.y i ^ S.P.l ≠ 1 then pure false else
  if S.P.nChk = 0 then pure (resp.hc = none) else do
  let hc ← hash (.hc kid tag ct resp.y
    (S.P.fold fun j => S.P.chi (z (S.P.chk j)) * ((sel j).map (S.delta z resp)).getD 1))
  pure (resp.hc = some hc)

section rebuild
variable {ck : S.ClientKey} {tag inputs} {k : S.P.F} {x : Fin S.P.nMain → S.P.F}
  (hx : ∀ i, k + x i ≠ 0) {ct z sel}

theorem unblind_rebuild (resp : S.Response) (i) :
    S.unblind (S.rebuild ck tag inputs k x ct z sel) resp.y i
      = S.delta z resp i * S.P.chi (k + x i) := by
  simp only [unblind, rebuild, blindFrom, slotX, Fin.addCases_left, delta, chi_div]
  rw [div_div_eq_mul_div, mul_div_right_comm]

include hx in
theorem accept_rebuild (resp : S.Response) :
    S.accept (S.rebuild ck tag inputs k x ct z sel) resp
      = S.simAcceptWith ck.kid tag ct z resp sel := by
  have : S.expected (S.rebuild ck tag inputs k x ct z sel) resp.y
      = S.P.fold fun j => S.P.chi (z (S.P.chk j)) * ((sel j).map (S.delta z resp)).getD 1 := by
    unfold expected
    congr 1; funext j
    have hu := unblind_rebuild (ck := ck) (tag := tag) (inputs := inputs) (ct := ct) (z := z)
      (sel := sel) (k := k) (x := x) resp
    have hs : (S.rebuild ck tag inputs k x ct z sel).sel = sel := rfl
    have hb : (S.rebuild ck tag inputs k x ct z sel).blind = S.blindFrom k (S.slotX x sel) z := rfl
    rw [hs, hb]
    cases hj : sel j with
    | none => simp [blindFrom, slotX, hj]
    | some i =>
      have : S.P.chi (k + x i) ≠ 0 := by simpa using hx i
      simp only [blindFrom, slotX, Fin.addCases_right, hj, Option.map_some, Option.getD_some, hu,
        chi_div]
      field_simp
  unfold accept simAcceptWith
  rw [this]; rfl

end rebuild

theorem slotX_ne {k : S.P.F} {x : Fin S.P.nMain → S.P.F} (hx : ∀ i, x i ≠ 0 ∧ k + x i ≠ 0) (sel) :
    ∀ j a, S.slotX x sel j = some a → a ≠ 0 ∧ k + a ≠ 0 := by
  intro j a
  induction j using Fin.addCases with
  | left i => simp only [slotX, Fin.addCases_left, Option.some.injEq]; rintro rfl; exact hx i
  | right j =>
    simp only [slotX, Fin.addCases_right, Option.map_eq_some_iff]
    rintro ⟨i, -, rfl⟩; exact hx i

theorem blindAttempt_qbound {cp cv} (hC : S.cl.Costs cp cv) (ck tag inputs h x) :
    (S.blindAttempt ck tag inputs h x).QBound cp := by
  unfold blindAttempt
  simp only [coin_bind]
  refine Cost.sample _ _ _ fun sel => Cost.sample _ _ _ fun oc => ?_
  cases oc with
  | none => exact Cost.pure _ _
  | some c =>
    refine Cost.bind' (m := 0) (hC.prove _ _ _ _) (fun oπ => ?_) le_rfl
    cases oπ with
    | none => exact Cost.pure _ _
    | some π => dsimp only; split_ifs <;> exact Cost.pure _ _

theorem retryN_qbound {Q R α} {c : Comp Q R (Option α)} {n : ℕ} (hc : c.QBound n) (m : ℕ) :
    (retryN c m).QBound (m * n) := by
  induction m with
  | zero => exact Cost.pure _ _
  | succ m ih =>
    refine Cost.bind' (m := m * n) hc (fun
      | none => ih.map _
      | some _ => Cost.pure _ _) (by rw [add_mul]; omega)

variable {X : S.cl.Sim} {cp cv : ℕ} {δ : ℕ → ℝ≥0∞}

theorem simAttempt_length (hZ : X.ZK (fun _ _ _ => True) cp δ) (ck tag h L) :
    ∀ o ∈ (S.simAttempt X ck tag h L).support, o.2.length ≤ L.length + cp := by
  intro o ho
  simp only [simAttempt, mem_support_bind_iff] at ho
  obtain ⟨v, -, ho⟩ := ho
  cases v with
  | none => simp only [support_pure, Set.mem_singleton_iff] at ho; simp [ho]
  | some v =>
    simp only [mem_support_map_iff] at ho
    obtain ⟨a, ha, rfl⟩ := ho
    exact hZ.len _ _ _ _ _ a ha

theorem retryP_inv {σ α} {c : σ → PMF (Option α × σ)} (μ : σ → ℕ) {n : ℕ}
    (hc : ∀ s, ∀ o ∈ (c s).support, μ o.2 ≤ μ s + n) (m : ℕ) (s : σ) :
    ∀ o ∈ (retryP c m s).support, μ o.2 ≤ μ s + m * n := by
  induction m generalizing s with
  | zero => simp [retryP]
  | succ m ih =>
    intro o ho
    simp only [retryP, mem_support_bind_iff] at ho
    obtain ⟨⟨a, s'⟩, ha, ho⟩ := ho
    have := hc s _ ha
    cases a with
    | none =>
      simp only [mem_support_map_iff] at ho
      obtain ⟨b, hb, rfl⟩ := ho
      have := ih s' b hb
      simp only [add_mul] at *; omega
    | some a =>
      simp only [support_pure, Set.mem_singleton_iff] at ho
      subst ho; simp only [add_mul] at *; omega

theorem retryP_simAttempt_length (hZ : X.ZK (fun _ _ _ => True) cp δ) (ck tag h n L) :
    ∀ o ∈ (retryP (S.simAttempt X ck tag h) n L).support, o.2.length ≤ L.length + n * cp :=
  retryP_inv List.length (simAttempt_length hZ ck tag h) n L

variable {Good : S.P.PkWit → Prop} {ε₁ ε₂ : ℝ≥0∞}
  (hZ : X.ZK (fun _ _ _ => True) cp δ) (hV : S.ViewHides X Good ε₁) (hS : S.ShortWhp ε₂)
  {ck : S.ClientKey} {w : S.P.PkWit} (hw : w.Encrypts ck.K) (hg : Good w)
  {h : Fin S.P.e → S.P.F} (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2)
  {x : Fin S.P.nMain → S.P.F} (hx : ∀ i, x i ≠ 0 ∧ S.P.tagKey w.key h + x i ≠ 0)
  (tag : S.H.Tag) (inputs : S.Inputs)
include hZ hV hS hw hg hh hx

theorem attempt_close {T : ℕ} (L : S.cl.L) (hL : L.length ≤ T)
    (D : Option (S.Request × S.ClientState) → Comp S.cl.Q S.cl.R Bool) (hD : ∀ o, (D o).QBound T) :
    Close (δ T + ε₁ + ε₂)
      (((S.blindAttempt ck tag inputs h x >>= D).run S.cl.ro L).map Prod.fst)
      ((S.simAttempt X ck tag h L).bind fun o => S.Dsel.bind fun sel =>
        ((D (o.1.map fun r => (r.1, S.rebuild ck tag inputs (S.P.tagKey w.key h) x r.1.ct r.2 sel))).run
          S.cl.ro o.2).map Prod.fst) := by
  classical
  rw [PMF.bind_comm]
  unfold blindAttempt
  simp only [coin_bind, sample_bind, run_sample, PMF.map_bind]
  refine Close.bind_left fun sel _ => ?_
  -- what follows a view
  let g : Option (S.View X) → PMF Bool := fun
    | none => ((D none).run S.cl.ro L).map Prod.fst
    | some v => (X.sim ⟨ck.kid, tag, h, v.1⟩ ck.K v.2.1 v.2.2.1 L).bind fun o =>
      ((D (o.1.map fun π => (⟨v.1, π⟩,
        S.rebuild ck tag inputs (S.P.tagKey w.key h) x v.1 v.2.2.2 sel))).run S.cl.ro o.2).map Prod.fst
  have hxs := slotX_ne hx sel
  have h1 := (hV ck tag h w _ hw hg hh hxs).bind_same g
  rw [add_right_comm]
  refine Close.trans ?_ (h1.trans (Close.of_eq (ε := 0) ?_) |>.mono (by simp))
  · unfold view
    rw [PMF.bind_bind]
    let f : Option S.Enc → PMF Bool := fun
      | none => ((D none).run S.cl.ro L).map Prod.fst
      | some c => X.Dchal.bind fun ρ => (X.sim ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K ρ
          (X.proj ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask ρ) L).bind fun o =>
          ((D (o.1.map fun π => (⟨c.ct ck.K, π⟩, ⟨ck.kid, tag, inputs, c.ct ck.K, sel,
            S.blindOf (S.slotX x sel) (S.P.slots c.w)⟩))).run S.cl.ro o.2).map Prod.fst
    refine (Close.bind_of_bad (ε := δ T) (g := f) _ (hS ck.K h (S.slotX x sel) hh) fun oc hoc => ?_).trans
      (Close.of_eq (ε := 0) (bind_congr_support _ fun oc hoc => ?_)) |>.mono (by simp)
    · cases oc with
      | none => exact Close.refl _ _
      | some c =>
        have hs : c.wit.Short ck.K h (c.ct ck.K) := by
          by_contra hn; exact hoc ⟨c, rfl, hn⟩
        have := hZ.close ⟨ck.kid, tag, h, c.ct ck.K⟩ ck.K c.wit c.mask trivial T L hL
          (fun oπ => D (oπ.map fun π => (⟨c.ct ck.K, π⟩, ⟨ck.kid, tag, inputs, c.ct ck.K, sel,
            S.blindOf (S.slotX x sel) (S.P.slots c.w)⟩))) fun _ => hD _
        convert this using 3
        simp only [bind_assoc]
        congr 1; funext oπ
        cases oπ <;> simp [hs]
    · cases oc with
      | none => simp [f, g]
      | some c =>
        have : S.blindOf (S.slotX x sel) (S.P.slots c.w) = S.blindFrom (S.P.tagKey w.key h)
            (S.slotX x sel) (S.P.slots fun γ => c.w γ + w.K *ᵥ c.β γ) := by
          rw [blindOf_eq hxs]; congr 1; funext j; exact (slots_view hoc w j).symm
        simp only [f, g, PMF.bind_map, Function.comp_def, rebuild, this]
  · unfold simAttempt
    rw [PMF.bind_bind]
    congr 1; funext v
    cases v with
    | none => simp [g]
    | some v => simp [g, PMF.bind_map, Function.comp_def, Option.map_map]

theorem retry_close' (hC : S.cl.Costs cp cv) {T T₁ : ℕ} (n : ℕ) (L : S.cl.L)
    (hT : L.length + n * cp + T₁ ≤ T)
    (D : ℕ × Option (S.Request × S.ClientState) → Comp S.cl.Q S.cl.R Bool)
    (hD : ∀ o, (D o).QBound T₁) :
    Close (geo (S.failMax T + (δ T + ε₂)) n * (δ T + ε₁ + ε₂))
      (((retryN (S.blindAttempt ck tag inputs h x) n >>= D).run S.cl.ro L).map Prod.fst)
      ((retryP (S.simAttempt X ck tag h) n L).bind fun o => S.Dsel.bind fun sel =>
        ((D (o.1.1, o.1.2.map fun r =>
          (r.1, S.rebuild ck tag inputs (S.P.tagKey w.key h) x r.1.ct r.2 sel))).run
          S.cl.ro o.2).map Prod.fst) := by
  induction n generalizing L D with
  | zero => simp [retryN, retryP, Close.refl, geo]
  | succ n ih =>
    rw [add_mul, one_mul] at hT
    let D' : Option (S.Request × S.ClientState) → Comp S.cl.Q S.cl.R Bool := fun
      | some a => D (1, some a)
      | none => retryN (S.blindAttempt ck tag inputs h x) n >>= fun r => D (r.1 + 1, r.2)
    have hD' : ∀ o, (D' o).QBound T := fun
      | some a => (hD _).mono (by omega)
      | none => Cost.bind' (retryN_qbound (blindAttempt_qbound hC ..) n) (fun _ => hD _) (by omega)
    have e : retryN (S.blindAttempt ck tag inputs h x) (n + 1) >>= D
        = S.blindAttempt ck tag inputs h x >>= D' := by
      simp only [retryN, bind_assoc]
      congr 1; funext o
      cases o <;> simp [D']
    rw [e, geo_succ, add_mul, one_mul, mul_assoc, retryP, PMF.bind_bind]
    refine (attempt_close hZ hV hS hw hg hh hx tag inputs L (by omega) D' hD').trans
      (Close.retry_step (simAttempt_fails hZ hS hh tag L (by omega)) (fun o ho hn => ?_) fun o hn => ?_)
    · have hl := simAttempt_length hZ ck tag h L o ho
      obtain ⟨_, L'⟩ := o
      obtain rfl := hn
      simp only [Option.map_none, PMF.bind_const, PMF.bind_map, Function.comp_def]
      exact ih L' (by simp only at hl; omega) (fun r => D (r.1 + 1, r.2)) fun _ => hD _
    · obtain ⟨_ | a, L'⟩ := o
      · exact absurd rfl hn
      · simp [D']

/-- **One session.** Under a key with a witness and for points off the key, Blind followed by any
bounded continuation is close to the simulator followed by the same continuation. -/
theorem session_close (hC : S.cl.Costs cp cv) {T T₁ : ℕ} (L : S.cl.L)
    (hT : L.length + S.P.blindTries * cp + T₁ ≤ T)
    (D : ℕ × Option (S.Request × S.ClientState) → Comp S.cl.Q S.cl.R Bool)
    (hD : ∀ o, (D o).QBound T₁) :
    Close (S.tries δ ε₂ T * (δ T + ε₁ + ε₂))
      (((retryN (S.blindAttempt ck tag inputs h x) S.P.blindTries >>= D).run S.cl.ro L).map Prod.fst)
      ((retryP (S.simAttempt X ck tag h) S.P.blindTries L).bind fun o => S.Dsel.bind fun sel =>
        ((D (o.1.1, o.1.2.map fun r =>
          (r.1, S.rebuild ck tag inputs (S.P.tagKey w.key h) x r.1.ct r.2 sel))).run
          S.cl.ro o.2).map Prod.fst) :=
  retry_close' hZ hV hS hw hg hh hx tag inputs hC _ L hT D hD

end Sylvanite.Suite
