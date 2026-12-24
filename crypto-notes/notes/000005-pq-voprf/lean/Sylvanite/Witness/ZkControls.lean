import Sylvanite.Witness.NizkClient
import Sylvanite.Proof.Math.SuiteFacts
/-!
What `ProofSys.Sim.ZK` asks. It does not bound the simulator's work, so a prover may append whatever
the statement determines: the key proof with the PRF key appended meets it on the keys of KeyGen.
The content of `KeyCfg.sim_zk` is therefore its simulator. For the client proof the notion alone
refuses a prover that appends one bit of the witness, whatever the simulator.
-/
open ENNReal Matrix
namespace Sylvanite.Witness.Zk
open Nizk Privacy Params Client Cheat

section Generic
variable {St Ctx Wit α : Type} [DecidableEq α] (P : ProofSys St Ctx Wit) (f : St → Ctx → Wit → α)

/-- The prover appends `f` of its witness to each proof; the verifier ignores it. -/
noncomputable def tell : ProofSys St Ctx Wit :=
  { P with
    Proof := P.Proof × α
    decP := inferInstance
    prove := fun st ctx w m => Option.map (·, f st ctx w) <$> P.prove st ctx w m
    verify := fun st ctx π => P.verify st ctx π.1 }

theorem tell_bind {β} (st ctx w m) (D : Option (P.Proof × α) → Comp P.Q P.R β) :
    ((tell P f).prove st ctx w m : Comp P.Q P.R _) >>= D =
      P.prove st ctx w m >>= fun o => D (o.map (·, f st ctx w)) := bind_map_left (m := Comp P.Q P.R) ..

variable {P} (X : P.Sim)

/-- A simulator for that system with the challenge and projection of `X`. -/
def withSim (sim : St → Ctx → X.Chal → X.Z → P.L → PMF (Option (P.Proof × α) × P.L)) : (tell P f).Sim :=
  ⟨X.Chal, X.Z, X.Dchal, X.proj, sim⟩

variable {X f} {Hon : St → Ctx → Wit → Prop} {cp : ℕ} {δ : ℕ → ℝ≥0∞}

/-- What the statement determines may be told. -/
theorem tell_zk (h : X.ZK Hon cp δ) (g : St → Ctx → α) (hg : ∀ st ctx w, Hon st ctx w → f st ctx w = g st ctx) :
    (withSim f X fun st ctx ρ z L => (X.sim st ctx ρ z L).map fun o => (o.1.map (·, g st ctx), o.2)).ZK Hon cp δ where
  len st ctx ρ z L o ho := by
    obtain ⟨o', h', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact h.len st ctx ρ z L o' h'
  close st ctx w m hw T L hL D hD := by
    have := h.close st ctx w m hw T L hL (fun o => D (o.map (·, g st ctx))) fun _ => hD _
    erw [tell_bind, hg st ctx w hw]
    exact this.trans (δ := 0) (.of_eq (congrArg _ (funext fun _ => (PMF.bind_map _ (fun o : Option P.Proof × P.L =>
      (o.1.map (·, g st ctx), o.2)) fun o : Option (P.Proof × α) × P.L =>
      ((D o.1).run P.ro o.2).map Prod.fst).symm))) |>.mono (add_zero _).le

/-- A bit that the projection hides may not: the distance is near 1/2 for every simulator. -/
theorem tell_not_zk {f : St → Ctx → Wit → Bool} {sim} (h : (withSim f X sim).ZK Hon cp δ) {st ctx w₀ w₁}
    (h₀ : Hon st ctx w₀) (h₁ : Hon st ctx w₁) (f₀ : f st ctx w₀ = false) (f₁ : f st ctx w₁ = true)
    (μ : PMF P.Mask) {ε r : ℝ≥0∞}
    (hz : ∀ ρ, Close ε (μ.map fun m => X.proj st ctx w₁ m ρ) (μ.map fun m => X.proj st ctx w₀ m ρ))
    (hr : ∀ m ∈ μ.support, Pr ((P.prove st ctx w₁ m).run P.ro []) (fun o => o.1 = none) ≤ r) :
    1 ≤ δ 0 + ε + δ 0 + r := by
  let D : Option (P.Proof × Bool) → Comp P.Q P.R Bool := fun o => pure (o.any (·.2))
  have c := fun w hw => Close.bind_left (p := μ) fun m _ => h.close st ctx w m hw 0 [] le_rfl D fun _ => .pure _ _
  have mid := Close.bind_left (p := X.Dchal) fun ρ _ => (hz ρ).bind_same fun z =>
    (sim st ctx ρ z []).bind fun o => ((D o.1).run P.ro o.2).map Prod.fst
  simp only [PMF.bind_map, Function.comp_def] at mid
  rw [PMF.bind_comm X.Dchal, PMF.bind_comm X.Dchal] at mid
  have all := (((c w₁ h₁).trans mid).trans (c w₀ h₀).symm (· = false)).2
  have run : ∀ w m, ((((tell P f).prove st ctx w m >>= D).run P.ro []).map Prod.fst) =
      ((P.prove st ctx w m).run P.ro []).map fun o => o.1.isSome && f st ctx w := fun w m => by
    erw [tell_bind, Comp.run_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun ⟨o, L⟩ => by cases o <;> exact PMF.pure_map ..)
  replace all := (congrArg (fun x => Pr (μ.bind x) _) (funext (run w₀))).ge.trans
    (all.trans_eq (congrArg (fun x => Pr (μ.bind x) _ + _) (funext (run w₁))))
  refine le_trans (le_of_eq ?_) (all.trans ?_)
  · rw [← Pr_true (μ.bind fun m => ((P.prove st ctx w₀ m).run P.ro []).map fun o => o.1.isSome && f st ctx w₀)]
    simp only [Pr_bind, Pr_map, f₀, Bool.and_false]
  · rw [add_comm]
    gcongr
    exact Pr_bind_le _ _ _ fun m hm => by
      rw [Pr_map]; exact (Pr_mono' _ fun o ho => by simpa [f₁] using ho).trans (hr m hm)

end Generic

/-- Shifting a uniform point of a box by at most one in each coordinate. -/
theorem box_close {J M : ℕ} [Fact (1 < M)] (a : Fin J → ℤ) (ha : ∀ i, a i = 0 ∨ a i = 1 ∨ a i = -1) :
    Close (J * (2 / M)) ((U (Fin J → ZMod M)).map fun y i => a i + (y i).val)
      ((U (Fin J → ZMod M)).map fun y i => ((y i).val : ℤ)) := by
  refine .of_le fun E => ?_
  have e : (U (Fin J → ZMod M)).map (Equiv.addLeft fun i => (a i : ZMod M)) = U _ := by
    ext y; rw [map_equiv_apply]; simp
  conv_rhs => rw [← e, PMF.map_comp]
  rw [Pr_map, Pr_map]
  refine (Pr_mono' _ (F := fun y => _ ∨ ∃ i, y i = 0 ∨ y i = -1) fun y h => ?_).trans
    ((Pr_or ..).trans (add_le_add le_rfl ((Pr_exists_le ..).trans (le_of_le_of_eq
      (Finset.sum_le_card_nsmul _ _ (2 / (M : ℝ≥0∞)) fun i _ => ?_) (by simp)))))
  · refine or_iff_not_imp_right.2 fun n => ?_
    push Not at n
    convert h using 1
    funext i
    obtain ⟨n0, n1⟩ := n i
    have := (y i).val_lt
    have := ha i
    have v0 : (y i).val ≠ 0 := mt (ZMod.val_eq_zero _).1 n0
    have v1 : (y i).val + 1 ≠ M := fun h => n1 (eq_neg_of_add_eq_zero_left (by
      rw [← ZMod.natCast_zmod_val (y i), ← Nat.cast_add_one, h, ZMod.natCast_self]))
    have : ((a i : ZMod M) + y i) = ((a i + (y i).val : ℤ) : ZMod M) := by simp
    simp only [Function.comp, Equiv.coe_addLeft, Pi.add_apply, this, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [Pr_U_coord i fun y : ZMod M => y = 0 ∨ y = -1]
    refine (Pr_or ..).trans_eq ?_
    rw [Pr_U_eq, Pr_U_eq, ZMod.card, div_eq_mul_inv, two_mul]

section Client
variable {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] [Fintype K] {c : ClientCfg P K}
  {H : Hashes P}
open Classical

/-- The witness whose only non-zero coefficient is a 1 in `r`. -/
noncomputable def unit (i : Fin P.G × Fin P.n) : P.ClWit := ⟨fun γ a => if (γ, a) = i then Neg.ofCoeff (Pi.single 0 1) else 0, 0⟩

theorem decompress_zero (D) : P.decompressR D (fun _ => 0) = 0 := by
  have : P.decompress D 0 = 0 := by
    simp [Params.decompress, Nat.div_eq_of_lt (Nat.pow_lt_pow_right one_lt_two D.lt_succ_self)]
  simp only [decompressR, this]; exact map_zero _

omit [Fintype K] in
/-- Under the zero key and ciphertext its projection is one column of `R₀` plus the mask. -/
theorem proj_unit (i kid tag h x) : ∃ a : Fin c.J₀ → ℤ, (∀ r, a r = 0 ∨ a r = 1 ∨ a r = -1) ∧ ∀ y,
    (c.tail H).front.proj (⟨kid, tag, h, flatCt P 0⟩, ⟨⟨0, 0, 0⟩, 0⟩) x (c.tab (unit i) (y, 0)) =
      Fin.addCases (fun r => ((a r + y r : ℤ) : ZMod P.q)) 0 := by
  let j := finProdFinEquiv (ix₀ P (.inl i), (0 : Fin P.N))
  refine ⟨fun r => Sampler.bin1Entry (x.stream 0) (n₀ P * P.N) r j, fun r => ?_, fun y => ?_⟩
  · simp only [Sampler.bin1Entry, Sampler.bin1]
    generalize BitVec.getLsbD _ _ = a, BitVec.getLsbD _ (_ + 1) = b
    cases a <;> cases b <;> simp
  have e₀ : flat (ix₀ P) (vec₀ (unit i) ⟨⟨0, 0, 0⟩, 0⟩ h (flatCt P 0)) = Pi.single j 1 := by
    funext k
    obtain ⟨⟨k, t⟩, rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨k, rfl⟩ := (ix₀ P).surjective k
    rw [flat_apply]
    simp only [j, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rcases k with k | k | k | k | k <;> simp [vec₀, unit, ClWit.e, ClWit.e', Ct.u, flatCt, decompress_zero]
    split_ifs <;> simp_all [Pi.single_apply]
  have e₁ : vec₁ (unit i) ⟨⟨0, 0, 0⟩, 0⟩ (flatCt P 0) = 0 := by
    funext k; simp [vec₁, ClWit.wh, Ct.v, flatCt, decompress_zero, unit]
  funext r
  simp only [ClientCfg.proj_tab, e₀, e₁]
  induction r using Fin.addCases <;> simp [Pi.single_apply, Raw.bin]

omit [Fintype K] in
theorem proj_mask (kid tag h x y) :
    (c.tail H).front.proj (⟨kid, tag, h, flatCt P 0⟩, ⟨⟨0, 0, 0⟩, 0⟩) x (c.tab ⟨0, 0⟩ (y, 0)) =
      Fin.addCases (fun r => (y r : ZMod P.q)) 0 := by
  have z := proj_zero (c := c) ⟨⟨0, 0, 0⟩, 0⟩ kid tag h x
  funext r
  replace z := (congrFun (c.proj_tab (_, _) x _ 0) r).symm.trans (congrFun z r)
  rw [c.proj_tab]
  induction r using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right] at z ⊢ <;> simpa using z

/-- Whether `r` is non-zero. -/
noncomputable def bit (_ : ClSt H) (_ : P.FullKey) (w : P.ClWit) : Bool := decide (w.r ≠ 0)

/-- No simulator that is given the client's projection comes within 0.49 of the prover that tells `bit`. -/
theorem client_tells (ok : c.Ok) (s : Small c) (i : Fin P.G × Fin P.n) (tag : H.Tag) (hJ : c.J₀ ≤ 512)
    (hq : 2 ^ 18 ≤ P.q) (hT : c.J₀ * 2 ^ 32 ≤ c.T₀) (hz : 18 ≤ c.zb₀) {sim cp δ}
    (h : (withSim (bit (H := H)) ok.sim sim).ZK (fun _ _ _ => True) cp δ) : 1 ≤ δ 0 + 1 / 64 + δ 0 + (2 ^ 190)⁻¹ := by
  have : Fact (1 < 2 ^ 16) := ⟨by norm_num⟩
  let st : ClSt H := ⟨Classical.arbitrary _, tag, 0, flatCt P 0⟩
  let μ : PMF c.Mask := (U (Fin c.J₀ → ZMod (2 ^ 16))).map fun y => (fun r => ((y r).val : ℤ), 0)
  refine tell_not_zk h (st := st) (ctx := ⟨⟨0, 0, 0⟩, 0⟩) (w₀ := ⟨0, 0⟩) (w₁ := unit i) trivial trivial
    (by simp [bit]) ?_ μ (fun x => ?_) fun m hm => ?_
  · refine decide_eq_true fun e => ?_
    have := congrArg (Neg.coeff · 0) (congrFun (congrFun e i.1) i.2)
    simp [unit] at this
  · obtain ⟨a, ha, e⟩ := proj_unit (c := c) i st.kid tag 0 x
    have := (box_close (M := 2 ^ 16) a ha).map fun z =>
      (Fin.addCases (fun r => ((z r : ℤ) : ZMod P.q)) 0 : Fin (c.J₀ + c.J₁) → ZMod P.q)
    simp only [PMF.map_comp, Function.comp_def] at this
    have e₁ := funext fun y : Fin c.J₀ → ZMod (2 ^ 16) => e fun r => (y r).val
    have e₀ := funext fun y : Fin c.J₀ → ZMod (2 ^ 16) => proj_mask (c := c) st.kid tag 0 x fun r => (y r).val
    refine ((Close.of_eq (ε := 0) ((PMF.map_comp ..).trans (congrArg (PMF.map · _) e₁))).trans
      (this.trans (.of_eq (ε := 0) ((PMF.map_comp ..).trans (congrArg (PMF.map · _) e₀)).symm))).mono ?_
    · have : (c.J₀ : ℝ≥0∞) ≤ 512 := by exact_mod_cast hJ
      rw [zero_add, add_zero]
      refine (mul_le_mul' this le_rfl).trans ?_
      have := div_le_inv_of_nat (x := 512 * 2) (y := 2 ^ 16) (z := 64) (by norm_num)
      rwa [Nat.cast_mul, mul_div_assoc, ← one_div] at this
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hm
    let _ : DecidableEq (Q (ClSt H) (TailA.Msg (ZMod P.q) K (c.k + c.l) c.η (c.J₀ + c.J₁))
      (Leaf (ZMod P.q) (TailA.Row c.nr c.e) c.η) Digest) := (c.sys H).decQ
    refine le_trans (restartA (D := Digest) (st := st) (W := c.tab (unit i) (fun r => ((y r).val : ℤ), 0))
      (under_wf ok ⟨⟨0, 0, 0⟩, 0⟩) (under_fail ok _) fun x => ?_) (slack_le ok s _)
    obtain ⟨a, ha, e⟩ := proj_unit (c := c) i st.kid tag 0 x
    erw [e]
    have v : ∀ r, (((a r + (y r).val : ℤ) : ZMod P.q)).valMinAbs = a r + (y r).val ∧ |a r + (y r).val| ≤ 2 ^ 16 := fun r => by
      have := (y r).val_lt
      have := ha r
      exact ⟨(ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩, abs_le.2 (by omega)⟩
    have p : (2 : ℤ) ^ 17 ≤ 2 ^ (c.zb₀ - 1) := pow_le_pow_right₀ one_le_two (by omega)
    simp only [under, ClientCfg.tail, TailA.ofStreams, Front.ofProj, Proj.zok, Fin.addCases_left, Fin.addCases_right,
      Bool.and_eq_true, decide_eq_true_eq, (v _).1, ClientCfg.proj₀]
    refine ⟨⟨fun r => by have := abs_le.1 (v r).2; omega, ?_⟩, by simp⟩
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ 32) fun r _ => ?_).trans (by simpa using (Int.ofNat_le.2 hT))
    have := pow_le_pow_left₀ (abs_nonneg _) (v r).2 2
    rwa [sq_abs] at this

end Client

/-- Each suite: the client's prover is simulated within `2^-zk` (`SuiteId.clZk`); with one more bit it is not. -/
theorem tells (s : SuiteId) (H : Hashes s.P) (tag : H.Tag) {sim cp δ}
    (h : (withSim (bit (H := H)) s.clOk.sim sim).ZK (fun _ _ _ => True) cp δ) : 1 ≤ δ 0 + 1 / 64 + δ 0 + (2 ^ 190)⁻¹ :=
  client_tells s.clOk ⟨by cases s <;> decide +kernel, by cases s <;> decide +kernel, by cases s <;> decide +kernel,
    _, _, _, by cases s <;> norm_num, s.numA⟩ (⟨0, by cases s <;> decide⟩, ⟨0, by cases s <;> decide⟩) tag
    (by cases s <;> decide +kernel) (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)
    (by cases s <;> decide +kernel) h

/-- The statements and witnesses of KeyGen. -/
def Made (s : SuiteId) (H : Hashes s.P) (pk : PubKey H) (A : s.P.MatA) (w : s.P.PkWit) : Prop :=
  s.key.Hon H pk A w ∧ ∃ c : s.P.KeyCoins, c.K2 ∧ pk.mat = c.pub A

open Classical in
/-- The key proof with the PRF key appended meets the notion, with the projection and the bound of
`KeyCfg.sim_zk`; its simulator searches for the key. -/
theorem key_told (s : SuiteId) (H : Hashes s.P) : ∃ sim cp,
    (withSim (fun _ _ w => w.key) (KeyCfg.sim s.keyOk H) sim).ZK (Made s H) cp
      fun T => (4 * T + 3) / 2 ^ num(digestBits) := by
  have z := KeyCfg.sim_zk s.keyOk H
  refine ⟨_, _, tell_zk ⟨z.len, fun pk A w m h => z.close pk A w m h.1⟩
    (fun pk A => if h : ∃ c : s.P.KeyCoins, c.K2 ∧ pk.mat = c.pub A then h.choose.k else 0) fun pk A w h => ?_⟩
  rw [dif_pos h.2]
  have g := h.1.2.good s.keyOk.fits
  rw [s.good] at g
  exact s.keyDetermined.unique _ _ _ h.2.choose_spec.1 (h.2.choose_spec.2 ▸ h.1.1) g

end Sylvanite.Witness.Zk
