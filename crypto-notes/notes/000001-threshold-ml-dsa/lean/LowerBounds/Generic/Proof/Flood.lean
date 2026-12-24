import LowerBounds.Generic.Proof.Hybrids
import LowerBounds.Generic.Proof.Lagrange
import LowerBounds.Generic.Proof.Smudge
/-! # The step of the flooding: real partial signatures against simulated ones

A real partial signature is a simulated one whose noise is shifted by the integer `z e'`, where `e'` is the decryption's
noise and `z = N! λ₀`, so smudging bounds the gap of one request by `m N^N B' / (2 Bsm + 1)`, and a hybrid over requests
gives the flooding term. -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact
open scoped BigOperators ENNReal

variable {S : Signer} {K : Type} [Fintype K] [Nonempty K] (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)

theorem pr_unif_true {β : Type} [Fintype β] [Nonempty β] (F : β → Plain Bool) :
    Pr' (sample (unif β) >>= F) = 𝔼 b, Pr' (F b) := by
  show pr _ true = _
  rw [pr_unif_bind, expect_eq_sum_div_card, card_univ, sum_div]
  rfl

/-- The dealt shares, from their coefficients. -/
def dealt (dk : Fin E.n → ZMod E.P) (c : Fin (ρ.T - 1) → Fin E.n → ZMod E.P) : Fin ρ.N → Fin E.n → ZMod E.P :=
  fun i l => dk l + ∑ j : Fin (ρ.T - 1), c j l * ((i.val + 1 : ℕ) : ZMod E.P) ^ (j.val + 1)

omit [Fintype K] [Nonempty K] in
theorem mem_deal {dk : Fin E.n → ZMod E.P} {sh : Fin ρ.N → Fin E.n → ZMod E.P} (h : sh ∈ (deal ρ E.n E.P dk).support) :
    ∃ c, sh = dealt ρ E dk c := by
  have h' : sh ∈ ((unif (Fin (ρ.T - 1) → Fin E.n → ZMod E.P)).bind fun c => PMF.pure (dealt ρ E dk c)).support := h
  rw [PMF.mem_support_bind_iff] at h'
  obtain ⟨c, _, hc⟩ := h'
  exact ⟨c, (PMF.mem_support_pure_iff _ _).1 hc⟩

omit [Fintype K] [Nonempty K] in
/-- One honest share's inner product splits into the key's and the corrupt shares'. -/
theorem dot_split [Fact E.P.Prime] (C : Finset (Fin ρ.N)) (hN : ρ.N < E.P) (hT : C.card + 1 = ρ.T)
    (dk : Fin E.n → ZMod E.P) (c : Fin (ρ.T - 1) → Fin E.n → ZMod E.P) (v : Fin E.n → ZMod E.P) (i : Fin ρ.N) :
    E.dot v (dealt ρ E dk c i) = lagZ (nodes C) 0 (ptZ ρ.N E.P i) * E.dot v dk +
      ∑ j ∈ C, lagZ (nodes C) (ptZ ρ.N E.P j) (ptZ ρ.N E.P i) * E.dot v (dealt ρ E dk c j) := by
  have hs : ∀ l, dealt ρ E dk c i l = lagZ (nodes C) 0 (ptZ ρ.N E.P i) * dk l +
      ∑ j ∈ C, lagZ (nodes C) (ptZ ρ.N E.P j) (ptZ ρ.N E.P i) * dealt ρ E dk c j l :=
    fun l => share_split (P := E.P) C hN hT (dk l) (fun d => c d l) i
  simp only [FHE.dot, hs, mul_add, sum_add_distrib, mul_sum]
  congr 1
  · exact sum_congr rfl fun l _ => by ring
  · rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

omit [Fintype K] [Nonempty K] in
/-- **One request.** A real partial signature is within `m N^N B' / (2 Bsm + 1)` of a simulated one, for every test. -/
theorem partial_le [Fact E.P.Prime] (B' : ℕ) (C : Finset (Fin ρ.N))
    (hN : ρ.N < E.P) (hT : C.card + 1 = ρ.T) {pub : E.Pub} {dk : Fin E.n → ZMod E.P}
    {x : S.Γ.SK × K} {ct : E.Ct} {pk : S.Γ.PK} (mu : Bytes)
    (hcor : ∀ j : Fin ρ.m, ∃ e : ℤ, |e| ≤ B' ∧ E.dot (E.eval pk mu pub ct j) dk =
      (if circuit ρ mu x j then (((E.P + 1) / 2 : ℕ) : ZMod E.P) else 0) + (((ρ.N.factorial ^ 2 : ℕ) * e : ℤ) : ZMod E.P))
    (c : Fin (ρ.T - 1) → Fin E.n → ZMod E.P) (i : Fin ρ.N) (D : (Fin ρ.m → ZMod E.P) → Plain Bool) :
    Pr' (partialSig ρ E pk pub ct (dealt ρ E dk c i) mu >>= D) ≤
      Pr' (simPartial ρ E C (dealt ρ E dk c) pk pub ct mu (circuit ρ mu x) i >>= D) +
        ρ.m * ((ρ.N : ℝ) ^ ρ.N * B' / (2 * ρ.Bsm + 1)) := by
  choose e' he' heq using hcor
  obtain ⟨z, hz, hzeq⟩ := zero_coeff (P := E.P) C hN i
  let A' : Fin ρ.m → ZMod E.P := fun ν => lagZ (nodes C) 0 (ptZ ρ.N E.P i) *
      (if circuit ρ mu x ν then (((E.P + 1) / 2 : ℕ) : ZMod E.P) else 0) +
    ∑ j ∈ C, lagZ (nodes C) (ptZ ρ.N E.P j) (ptZ ρ.N E.P i) * E.dot (E.eval pk mu pub ct ν) (dealt ρ E dk c j)
  let G : (Fin ρ.m → ℤ) → ℝ := fun u => Pr' (D fun ν => A' ν + (((ρ.N.factorial : ℤ) * u ν : ℤ) : ZMod E.P))
  have hG : ∀ u, 0 ≤ G u ∧ G u ≤ 1 := fun u => Pr'_range _
  have real : partialSig ρ E pk pub ct (dealt ρ E dk c i) mu >>= D = sample (unif (Fin ρ.m → Fin (2 * ρ.Bsm + 1))) >>=
      fun e => D fun ν => A' ν + (((ρ.N.factorial : ℤ) * (((e ν).val : ℤ) - ρ.Bsm + z * e' ν) : ℤ) : ZMod E.P) := by
    simp only [partialSig, prog_bind_assoc, prog_pure_bind]
    refine congrArg _ (funext fun e => congrArg D (funext fun ν => ?_))
    rw [dot_split ρ E C hN hT, heq ν]
    simp only [A']
    push_cast
    rw [← hzeq]
    ring
  have sim : simPartial ρ E C (dealt ρ E dk c) pk pub ct mu (circuit ρ mu x) i >>= D =
      sample (unif (Fin ρ.m → Fin (2 * ρ.Bsm + 1))) >>= fun e =>
        D fun ν => A' ν + (((ρ.N.factorial : ℤ) * (((e ν).val : ℤ) - ρ.Bsm) : ℤ) : ZMod E.P) := by
    simp only [simPartial, prog_bind_assoc, prog_pure_bind]
    rfl
  rw [real, sim, pr_unif_true, pr_unif_true]
  refine (smudge ρ.Bsm (fun ν => z * e' ν) G hG).trans (add_le_add le_rfl ?_)
  calc ∑ ν, ((z * e' ν).natAbs : ℝ) / (2 * ρ.Bsm + 1) ≤ ∑ _ν : Fin ρ.m, ((ρ.N : ℝ) ^ ρ.N * B' / (2 * ρ.Bsm + 1)) := by
        refine sum_le_sum fun ν _ => div_le_div_of_nonneg_right ?_ (by positivity)
        have h1 : ((z * e' ν).natAbs : ℝ) = |(z : ℝ)| * |(e' ν : ℝ)| := by
          rw [Int.natAbs_mul, Nat.cast_mul, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
        rw [h1]
        exact mul_le_mul (by exact_mod_cast hz) (by exact_mod_cast he' ν) (abs_nonneg _) (by positivity)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

section Hosts
variable (C : Finset (Fin ρ.N)) (k : S.Γ.PK × S.Γ.SK) (key : K) (pub : E.Pub) (ct : E.Ct)
  (dk : Fin E.n → ZMod E.P) (c : Fin (ρ.T - 1) → Fin E.n → ZMod E.P)

/-- The signature that the signer with PRF coins gives for the representative `μ`. -/
def sgOf (mu : Bytes) : Option S.Γ.Sig := S.signMu k.2 (ρ.prf key mu) mu
/-- The simulated host, with signatures from the PRF. -/
def hostS : (x : Fin ρ.N × Bytes) → Kept S →
    Plain ((Fin ρ.m → ZMod E.P) × Kept S) :=
  fun x st => (simAnswer ρ E C k.1 pub ct (dealt ρ E dk c) x st).via fun msg =>
    pure (S.signMu k.2 (ρ.prf key (S.rep k.1 msg)) (S.rep k.1 msg))
/-- The logs agree, and the cache holds the signer's answers. -/
def RelS (l1 : List Bytes) (st : Kept S) : Prop :=
  l1 = st.1 ∧ ∀ μ sg, st.2 μ = some sg → sg = sgOf ρ k key μ

omit [Fintype K] [Nonempty K] in
theorem via_via_plain {α : Type} (p : Plain α) {Q' : Type} {R' : Q' → Type}
    (g1 : (x : Empty) → Prog Q' R' ((fun _ : Empty => Unit) x)) (g2 : (y : Q') → Plain (R' y)) :
    (p.via g1).via g2 = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k _ => exact x.elim

omit [Fintype K] [Nonempty K] in
theorem hostS_eq {i : Fin ρ.N} (hi : i ∉ C) (msg : Bytes)
    (st : Kept S)
    (hst : ∀ μ sg, st.2 μ = some sg → sg = sgOf ρ k key μ) :
    hostS ρ E C k key pub ct dk c (i, msg) st =
      (fun p => (p, msg :: st.1, Function.update st.2 (S.rep k.1 msg)
        (some (sgOf ρ k key (S.rep k.1 msg))))) <$>
        simPartial ρ E C (dealt ρ E dk c) k.1 pub ct (S.rep k.1 msg)
          (ρ.encode (sgOf ρ k key (S.rep k.1 msg))) i := by
  have hsg : ∀ sg, st.2 (S.rep k.1 msg) = some sg → sg = sgOf ρ k key (S.rep k.1 msg) :=
    fun sg h => hst _ sg h
  simp only [hostS, simAnswer, if_neg hi]
  rcases h : st.2 (S.rep k.1 msg) with _ | sg
  · simp only [Common.via_bind, Common.via_call, prog_pure_bind, via_via_plain, prog_map_eq, Common.via_pure]
    rfl
  · rw [hsg sg h]
    simp only [Common.via_bind, prog_pure_bind, via_via_plain, prog_map_eq, Common.via_pure]

omit [Fintype K] [Nonempty K] in
theorem rel_cons (msg : Bytes) {l1 : List Bytes} {st : Kept S}
    (hs : RelS ρ k key l1 st) :
    RelS ρ k key (msg :: l1) (msg :: st.1, Function.update st.2 (S.rep k.1 msg)
      (some (sgOf ρ k key (S.rep k.1 msg)))) := by
  refine ⟨by rw [hs.1], fun μ sg h => ?_⟩
  by_cases hμ : μ = S.rep k.1 msg
  · subst hμ; simp only [Function.update_self] at h; exact (Option.some.inj h).symm
  · simp only [Function.update_of_ne hμ] at h; exact hs.2 μ sg h

omit [Fintype K] [Nonempty K] in
/-- One step of the hybrid over requests. -/
theorem host_step [Fact E.P.Prime] (B' : ℕ) (hcor : Good ρ E B' k.1 pub dk (k.2, key) ct) (hN : ρ.N < E.P)
    (hT : C.card + 1 = ρ.T)
    (x : Fin ρ.N × Bytes) (s1 : List Bytes) (s2 : Kept S)
    (hs : RelS ρ k key s1 s2) (D1 : (Fin ρ.m → ZMod E.P) × List Bytes → Plain Bool)
    (D2 : (Fin ρ.m → ZMod E.P) × Kept S → Plain Bool) (c' : ℝ≥0∞)
    (hD : ∀ r t1 t2, RelS ρ k key t1 t2 → prob (D1 (r, t1)) ≤ prob (D2 (r, t2)) + c') :
    prob (answer ρ E C k.1 pub ct (dealt ρ E dk c) x s1 >>= D1) ≤
      prob (hostS ρ E C k key pub ct dk c x s2 >>= D2) + c' +
        ENNReal.ofReal (ρ.m * ((ρ.N : ℝ) ^ ρ.N * B' / (2 * ρ.Bsm + 1))) := by
  obtain ⟨i, msg⟩ := x
  by_cases hi : i ∈ C
  · have e1 : answer ρ E C k.1 pub ct (dealt ρ E dk c) (i, msg) s1 = pure (0, s1) := by
      simp [answer, hi]
    have e2 : hostS ρ E C k key pub ct dk c (i, msg) s2 = pure (0, s2) := by
      simp [hostS, simAnswer, hi, Common.via_pure]
    rw [e1, e2, prog_pure_bind, prog_pure_bind]
    exact (hD 0 s1 s2 hs).trans le_self_add
  · have e1 : answer ρ E C k.1 pub ct (dealt ρ E dk c) (i, msg) s1 =
        (·, msg :: s1) <$> partialSig ρ E k.1 pub ct (dealt ρ E dk c i) (S.rep k.1 msg) := by
      simp [answer, hi]
    rw [e1, hostS_eq ρ E C k key pub ct dk c hi msg s2 hs.2, prog_bind_map, prog_bind_map]
    set mu := S.rep k.1 msg
    set st' := (msg :: s2.1, Function.update s2.2 mu (some (sgOf ρ k key mu)))
    have hrel : RelS ρ k key (msg :: s1) st' := rel_cons ρ k key msg hs
    have h1 := prob_bind_le_add (p := partialSig ρ E k.1 pub ct (dealt ρ E dk c i) mu) (c := c')
      (F1 := fun p => D1 (p, msg :: s1)) (F2 := fun p => D2 (p, st')) fun p => hD p _ _ hrel
    have h2 := partial_le ρ E B' C hN hT mu (hcor msg) c i (fun p => D2 (p, st'))
    have h3 := le_add_ofReal (prob_ne_top _) (prob_ne_top _) h2
    calc _ ≤ _ := h1
      _ ≤ _ := add_le_add h3 le_rfl
      _ = _ := by rw [add_right_comm]; rfl

end Hosts

end LowerBounds.Generic
