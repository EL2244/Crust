import Unlinkability.CompilationRestarts
import Unlinkability.PerfectWIAdaptive
import CosetLeafHiding.ToeplitzKeys
/-! The compilation theorem end to end: multi-round IOP, several sealed oracles, arbitrary leaf hashes and
challenge function, adaptive openings, R attempts, loss sqrt(R N ε / 2). -/
set_option linter.unusedSectionVars false
namespace HashProofs.CompileCore
open Finset HashProofs.AdaptiveIndist

theorem causal_fix {J Z : Type*} [Fintype J] (lvl : J → ℕ) (Φ : (J → Z) → (J → Z)) (d0 : J → Z)
    (hΦ : ∀ d d' j, (∀ j', lvl j' < lvl j → d j' = d' j') → Φ d j = Φ d' j) :
    ∃! d, Φ d = d := by
  have ex : ∀ n, ∀ j, lvl j < n → Φ (Φ^[n] d0) j = Φ^[n] d0 j := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      rw [Function.iterate_succ_apply']
      exact hΦ _ _ j fun j' hj' => ih j' (by omega)
  have un : ∀ d d', Φ d = d → Φ d' = d' → ∀ n j, lvl j < n → d j = d' j := by
    intro d d' h1 h2 n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      rw [← h1, ← h2]
      exact hΦ _ _ j fun j' hj' => ih j' (by omega)
  have e : Φ (Φ^[univ.sup lvl + 1] d0) = Φ^[univ.sup lvl + 1] d0 :=
    funext fun j => ex _ j (Nat.lt_succ_of_le (le_sup (f := lvl) (mem_univ j)))
  exact ⟨_, e, fun d hd => funext fun j => un _ _ hd e _ j (Nat.lt_succ_self _)⟩

variable {Msg C : Type*}

/-- the first n challenges (lists are newest first) -/
def pre (c : List C) (n : ℕ) : List C := c.drop (c.length - n)

theorem run_len (P : List C → Msg) (S : List Msg → C) (n : ℕ) :
    (run P S n).1.length = n ∧ (run P S n).2.length = n := by
  induction n with
  | zero => simp [run]
  | succ n ih => simp [run, ih.1, ih.2]

theorem run_pre (P : List C → Msg) (S : List Msg → C) (n L : ℕ) (h : n ≤ L) :
    pre (run P S L).2 n = (run P S n).2 := by
  induction L, h using Nat.le_induction with
  | base => simp [pre, (run_len P S n).2]
  | succ L h ih =>
    rw [← ih]
    have : L + 1 - n = (L - n) + 1 := by omega
    simp [pre, run, (run_len P S L).2, this]

variable {ι J M V K K0 Z Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype K0] [Fintype J]
  [DecidableEq J] [AddCommGroup M] [Fintype M]
  [Fintype V] [Fintype K] [Fintype Z] [DecidableEq Z] [DecidableEq V] [Nonempty V] [Nonempty K]
  [Fintype Ω] [Nonempty Ω]

/-- everything the prover has produced before round L on challenges c: clear messages and
whole earlier sealed oracles -/
def past (lvl : J → ℕ) (msg : Ω → List C → Msg) (leaf : Ω → List C → J → M) (L : ℕ) (c : List C)
    (r : Ω) : (ℕ → Option Msg) × (J → Option M) :=
  (fun n => if n < L then some (msg r (pre c n)) else none,
   fun j => if lvl j < L then some (leaf r (pre c (lvl j)) j) else none)

/-- An n-round IOP prover for fixed (x, w), uniform coins Ω.  Leaf j is sealed in round lvl j.
Openings are rounds (challenge = positions, message = answers). -/
structure IOP (n : ℕ) (lvl : J → ℕ) (opened : View Msg C → J → Bool) (ans : View Msg C → J → M)
    (Ω : Type*) [Fintype Ω] where
  msg : Ω → List C → Msg
  leaf : Ω → List C → J → M
  /-- a leaf is uniform and independent of the past -/
  leafUnif : ∀ j (c : List C), c.length = lvl j → ∀ (e : (ℕ → Option Msg) × (J → Option M) → ℝ)
    (g : M → ℝ), ∑ r, e (past lvl msg leaf (lvl j) c r) * g (leaf r c j)
      = (∑ r, e (past lvl msg leaf (lvl j) c r)) * ((∑ m, g m) / Fintype.card M)
  /-- an opened leaf is read off the view -/
  hans : ∀ r (c : List C) j, c.length = n → opened (fed (msg r) c, c) j →
    ans (fed (msg r) c, c) j = leaf r (pre c (lvl j)) j

/-- The challenge function: any function of public coins k, digests d and messages (so node hashes,
roots, H, grinding are arbitrary) that reads only digests of oracles already sent. -/
def Causal (lvl : J → ℕ) (S : K → (J → Z) → List Msg → C) : Prop :=
  ∀ k d d' ms, (∀ j, lvl j < ms.length → d j = d' j) → S k d ms = S k d' ms

variable {n : ℕ} {lvl : J → ℕ} {opened : View Msg C → J → Bool} {ans : View Msg C → J → M}
  (T : K0 → V → M) (key : J → K → K0) (h : J → M × V → Z) {S : K → (J → Z) → List Msg → C}

theorem run_congr (hS : Causal lvl S) (P : List C → Msg) (k d d') (L : ℕ)
    (hd : ∀ j, lvl j < L → d j = d' j) : run P (S k d) L = run P (S k d') L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have e := ih fun j hj => hd j (by omega)
    simp only [run, e]
    rw [hS k d d' _ (by simpa [(run_len P (S k d') L).1] using hd)]

/-- commitment equations of the real run -/
def IOP.Phi (I : IOP n lvl opened ans Ω) (S : K → (J → Z) → List Msg → C) (k : K) (r : Ω)
    (s : J → V) (d : J → Z) : J → Z :=
  fun j => h j (I.leaf r (run (I.msg r) (S k d) (lvl j)).2 j + T (key j k) (s j), s j)

theorem IOP.fix (I : IOP n lvl opened ans Ω) (hS : Causal lvl S) (k r s) :
    ∃! d, I.Phi T key h S k r s d = d :=
  causal_fix lvl _ (fun j => h j (0, s j)) fun d d' j hd => by
    unfold IOP.Phi; rw [run_congr hS _ k d d' _ hd]

theorem IOP.agree (I : IOP n lvl opened ans Ω) (hS : Causal lvl S) (k r r' s s' d d')
    (hd : I.Phi T key h S k r s d = d) (hd' : I.Phi T key h S k r' s' d' = d') (L : ℕ)
    (hs : ∀ j, lvl j < L → s j = s' j)
    (hp : past lvl I.msg I.leaf L (run (I.msg r') (S k d') L).2 r
      = past lvl I.msg I.leaf L (run (I.msg r') (S k d') L).2 r') (m : ℕ) (hm : m ≤ L) :
    run (I.msg r) (S k d) m = run (I.msg r') (S k d') m ∧ ∀ j, lvl j < m → d j = d' j := by
  induction m with
  | zero => exact ⟨rfl, fun j hj => by omega⟩
  | succ m ih =>
    obtain ⟨e, ed⟩ := ih (by omega)
    have hmL : m < L := by omega
    have ed' : ∀ j, lvl j < m + 1 → d j = d' j := by
      intro j hj
      by_cases hj' : lvl j < m
      · exact ed j hj'
      have hjm : lvl j = m := by omega
      have := congrFun (congrArg Prod.snd hp) j
      simp only [past, hjm, hmL, ite_true, Option.some.injEq, run_pre _ _ _ _ hmL.le] at this
      rw [← congrFun hd j, ← congrFun hd' j]
      simp only [IOP.Phi, hjm, e, this, hs j (by omega)]
    refine ⟨?_, ed'⟩
    have := congrFun (congrArg Prod.fst hp) m
    simp only [past, hmL, ite_true, Option.some.injEq, run_pre _ _ _ _ hmL.le] at this
    simp only [run, e, this]
    rw [hS k d d' _ (by simpa [(run_len _ (S k d') m).1] using ed')]

theorem sum_indep (j : J) {A : Type*} (X : (J → V) → A)
    (hX : ∀ s s', (∀ b, b ≠ j → s b = s' b) → X s = X s') (g : A → V → ℝ) :
    ∑ s, g (X s) (s j) = ∑ s, (∑ v, g (X s) v) / Fintype.card V := by
  have c1 := cardV_pos (V := V)
  obtain ⟨v0⟩ : Nonempty V := inferInstance
  rw [← Equiv.sum_comp (Equiv.funSplitAt j V).symm, ← Equiv.sum_comp (Equiv.funSplitAt j V).symm,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have : ∀ v t, X ((Equiv.funSplitAt j V).symm (v, t)) = X ((Equiv.funSplitAt j V).symm (v0, t)) :=
    fun v t => hX _ _ fun b hb => by simp [hb]
  simp only [this]
  simp only [Equiv.funSplitAt_symm_apply, dite_true, sum_const, card_univ, nsmul_eq_mul, ← sum_div]
  rw [sum_comm]; field_simp

/-- BCS compilation with coset leaves; a view that is not Good is replaced by bot -/
noncomputable def IOP.compile (I : IOP n lvl opened ans Ω) (hS : Causal lvl S)
    (hl : ∀ j, lvl j ≤ n) (Good : View Msg C → Prop) [DecidablePred Good]
    (hkey : ∀ j (g : K0 → ℝ), (∑ k, g (key j k)) / Fintype.card K = (∑ t, g t) / Fintype.card K0) :
    Prover T key h (fun (v : Option (View Msg C)) j => v.elim false (opened · j))
      (fun v j => v.elim 0 (ans · j)) Ω where
  f k r d j := I.leaf r (run (I.msg r) (S k d) (lvl j)).2 j
  D k r s := (I.fix T key h hS k r s).exists.choose
  view k r d := if Good (run (I.msg r) (S k d) n) then some (run (I.msg r) (S k d) n) else none
  hD k r s d := by
    have sp := (I.fix T key h hS k r s).exists.choose_spec
    constructor
    · rintro rfl j; exact congrFun sp j
    · intro H; exact (I.fix T key h hS k r s).unique sp (funext H)
  hU j g := by
    classical
    set D : K → Ω → (J → V) → J → Z := fun k r s => (I.fix T key h hS k r s).exists.choose with hDdef
    have sp : ∀ k r s, I.Phi T key h S k r s (D k r s) = D k r s :=
      fun k r s => (I.fix T key h hS k r s).exists.choose_spec
    set cs : K → Ω → (J → V) → List C :=
      fun k r s => (run (I.msg r) (S k (D k r s)) (lvl j)).2 with hcs
    have s1 : ∀ k r, ∑ s, g (key j k) (I.leaf r (cs k r s) j) (s j)
        = ∑ s, (∑ v, g (key j k) (I.leaf r (cs k r s) j) v) / Fintype.card V := fun k r =>
      sum_indep j (cs k r) (fun s s' hs => congrArg Prod.snd
        (I.agree T key h hS k r r s s' _ _ (sp k r s) (sp k r s') (lvl j)
          (fun b hb => hs b (fun e => by rw [e] at hb; omega)) rfl _ le_rfl).1)
        (fun c v => g (key j k) (I.leaf r c j) v)
    have s2 : ∀ k s (G : M → ℝ), ∑ r, G (I.leaf r (cs k r s) j)
        = Fintype.card Ω * ((∑ m, G m) / Fintype.card M) := by
      intro k s G
      have a : ∀ (F : Ω → List C → ℝ), ∑ r, F r (cs k r s)
          = ∑ c ∈ univ.image (fun r => cs k r s), ∑ r, (if cs k r s = c then 1 else 0) * F r c := by
        intro F
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        simp
      have b := a (fun _ _ => (∑ m, G m) / Fintype.card M)
      rw [sum_const, card_univ, nsmul_eq_mul] at b
      rw [a (fun r c => G (I.leaf r c j)), b]
      refine sum_congr rfl fun c hc => ?_
      obtain ⟨r0, -, hr0⟩ := mem_image.mp hc
      have u := I.leafUnif j c (by rw [← hr0]; exact (run_len _ _ _).2)
        (fun p => if ∃ r', past lvl I.msg I.leaf (lvl j) c r' = p ∧ cs k r' s = c then 1 else 0) G
      have iff : ∀ r, (∃ r', past lvl I.msg I.leaf (lvl j) c r' = past lvl I.msg I.leaf (lvl j) c r
          ∧ cs k r' s = c) ↔ cs k r s = c := by
        intro r
        constructor
        · rintro ⟨r', h1, h2⟩
          rw [← h2] at h1 ⊢
          exact congrArg Prod.snd (I.agree T key h hS k r r' s s _ _ (sp k r s) (sp k r' s) (lvl j)
            (fun _ _ => rfl) h1.symm _ le_rfl).1
        · intro e; exact ⟨r, rfl, e⟩
      simp only [iff] at u
      rw [u, sum_mul]
    have s3 : ∀ k, ∑ r, ∑ s, g (key j k) (I.leaf r (cs k r s) j) (s j)
        = Fintype.card (J → V) * (Fintype.card Ω *
          ((∑ m, (∑ v, g (key j k) m v) / Fintype.card V) / Fintype.card M)) := by
      intro k
      simp only [s1]
      rw [sum_comm]
      simp only [fun s => s2 k s (fun m => (∑ v, g (key j k) m v) / Fintype.card V)]
      rw [sum_const, card_univ, nsmul_eq_mul]
    have hk := hkey j (fun t => ∑ m, ∑ v, g t m v)
    show (∑ k, ∑ r, ∑ s, g (key j k) (I.leaf r (cs k r s) j) (s j)) / _ = _
    simp only [s3, ← mul_sum, ← sum_div]
    have c1 := cardV_pos (V := Ω)
    have c2 := cardV_pos (V := J → V)
    calc _ = ((∑ k, ∑ m, ∑ v, g (key j k) m v) / Fintype.card K)
              / (Fintype.card M * Fintype.card V) := by field_simp
      _ = _ := by rw [hk]; ring
  hans k r d j hj := by
    by_cases hg : Good (run (I.msg r) (S k d) n)
    · simp only [hg, ite_true, Option.elim] at hj ⊢
      obtain ⟨⟨h1, -⟩, h3⟩ := (run_eq_iff (I.msg r) (S k d) n _).mp rfl
      have := I.hans r _ j h1 (by rw [h3]; exact hj)
      rw [h3, run_pre _ _ _ _ (hl j)] at this
      exact this
    · simp [hg] at hj

variable [DecidableEq Msg] [DecidableEq C] {Ω' : Type*} [Fintype Ω'] [Nonempty Ω']

theorem IOP.compile_law (I : IOP n lvl opened ans Ω) (I' : IOP n lvl opened ans Ω')
    (hS : Causal lvl S) (hl) (Good : View Msg C → Prop) [DecidablePred Good] (hkey)
    (pwi : PWI Good n (fun _ => 1 / (Fintype.card Ω : ℝ)) I.msg
      (fun _ => 1 / (Fintype.card Ω' : ℝ)) I'.msg) (k d) (g : Option (View Msg C) → ℝ) :
    (∑ r, g ((I.compile T key h hS hl Good hkey).view k r d)) / Fintype.card Ω
      = (∑ r, g ((I'.compile T key h hS hl Good hkey).view k r d)) / Fintype.card Ω' := by
  have c1 := cardV_pos (V := Ω)
  have c2 := cardV_pos (V := Ω')
  have := adaptive_wi_abort pwi (by simp [c1.ne', c2.ne']) (S k d) (fun v => g (some v)) (g none)
  simp only [← mul_sum] at this
  simp only [IOP.compile, apply_ite g]
  rw [div_eq_inv_mul, div_eq_inv_mul, ← one_div, ← one_div]
  exact this

/-- all attempts i : ι of the compiled prover -/
noncomputable def IOP.attempts (h : ι → J → M × V → Z) {S : ι → K → (J → Z) → List Msg → C}
    (I : IOP n lvl opened ans Ω) (hS : ∀ i, Causal lvl (S i))
    (hl : ∀ j, lvl j ≤ n) (Good : View Msg C → Prop) [DecidablePred Good]
    (hkey : ∀ j (g : K0 → ℝ), (∑ k, g (key j k)) / Fintype.card K = (∑ t, g t) / Fintype.card K0) :=
  Prover.pi (fun i => I.compile T key (h i) (hS i) hl Good hkey)

/-- **Compilation theorem.**  D(x) := ideal run of any reference witness I0.  For every other witness I
(PWI with I0), every test φ in [0,1] of (keys, all digests, Good views, opened salts) of all
R = |ι| attempts accepts with probabilities within sqrt(R N ε / 2). -/
theorem compilation_theorem (h : ι → J → M × V → Z) {S : ι → K → (J → Z) → List Msg → C}
    (I : IOP n lvl opened ans Ω) (I0 : IOP n lvl opened ans Ω') (hS : ∀ i, Causal lvl (S i))
    (hl) (Good : View Msg C → Prop) [DecidablePred Good] (hkey)
    (pwi : PWI Good n (fun _ => 1 / (Fintype.card Ω : ℝ)) I.msg
      (fun _ => 1 / (Fintype.card Ω' : ℝ)) I0.msg)
    (ε : ℝ) (hε : ∀ i j, avgChi2 T (h i j) ≤ ε)
    (φ : (ι → K) → (ι × J → Z) → (ι → Option (View Msg C)) → (ι × J → Option V) → ℝ)
    (h0 : ∀ k d v t, 0 ≤ φ k d v t) (h1 : ∀ k d v t, φ k d v t ≤ 1) :
    |(I.attempts T key h hS hl Good hkey).real φ - (I0.attempts T key h hS hl Good hkey).ideal φ|
        ≤ Real.sqrt (Fintype.card ι * Fintype.card J * ε / 2) ∧
    |(I.attempts T key h hS hl Good hkey).real φ - (I0.attempts T key h hS hl Good hkey).real φ|
        ≤ 2 * Real.sqrt (Fintype.card ι * Fintype.card J * ε / 2) := by
  have law := Prover.pi_law (fun i => I.compile T key (h i) (hS i) hl Good hkey)
    (fun i => I0.compile T key (h i) (hS i) hl Good hkey)
    (fun i => I.compile_law T key (h i) I0 (hS i) hl Good hkey pwi)
  have a := (I.attempts T key h hS hl Good hkey).compile_core ε (fun j => hε j.1 j.2) φ h0 h1
  have b := (I.attempts T key h hS hl Good hkey).compile_two_provers (I0.attempts T key h hS hl Good hkey)
    law ε (fun j => hε j.1 j.2) φ h0 h1
  rw [Prover.ideal_eq (I.attempts T key h hS hl Good hkey) (I0.attempts T key h hS hl Good hkey) law] at a
  rw [Fintype.card_prod, Nat.cast_mul] at a b
  exact ⟨a, b⟩
end HashProofs.CompileCore

namespace HashProofs.CompileCore
open HashProofs.AdaptiveIndist
variable {Msg C J Ω Ω' F : Type*} [DecidableEq Msg] [DecidableEq C] [Fintype J] [DecidableEq J]
  [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] [Field F] [Fintype F] [DecidableEq F]
  {n w e R σ l : ℕ} {lvl : J → ℕ} {opened : View Msg C → J → Bool}
  {ans : View Msg C → J → (Fin w → F)}

/-- the compilation theorem with one Toeplitz key per attempt, eps_A = sqrt(R N 2^(σ-l) / 2) -/
theorem compilation_toeplitz (U : AddSubgroup (Fin e → F)) [Fintype U] (hU : Fintype.card U = 2 ^ l)
    (h : Fin R → J → (Fin w → F) × U → (Fin σ → Bool))
    {S : Fin R → (Fin (w + e - 1) → F) → (J → Fin σ → Bool) → List Msg → C}
    (I : IOP n lvl opened ans Ω) (I0 : IOP n lvl opened ans Ω') (hS : ∀ i, Causal lvl (S i))
    (hl) (Good : View Msg C → Prop) [DecidablePred Good]
    (pwi : PWI Good n (fun _ => 1 / (Fintype.card Ω : ℝ)) I.msg
      (fun _ => 1 / (Fintype.card Ω' : ℝ)) I0.msg) (φ)
    (h0 : ∀ k d v t, 0 ≤ φ k d v t) (h1 : ∀ k d v t, φ k d v t ≤ 1) :
    |(I.attempts (fun k (s : U) => toep k s) (fun _ k => k) h hS hl Good (fun _ _ => rfl)).real φ
      - (I0.attempts (fun k (s : U) => toep k s) (fun _ k => k) h hS hl Good
          (fun _ _ => rfl)).ideal φ|
      ≤ Real.sqrt (R * Fintype.card J * (2 : ℝ) ^ ((σ : ℤ) - l) / 2) := by
  simpa using (compilation_theorem _ _ h I I0 hS hl Good (fun _ _ => rfl) pwi _
    (fun i j => subgroup_digests U σ l hU (h i j)) φ h0 h1).1
end HashProofs.CompileCore
#print axioms HashProofs.CompileCore.compilation_theorem
#print axioms HashProofs.CompileCore.compilation_toeplitz
