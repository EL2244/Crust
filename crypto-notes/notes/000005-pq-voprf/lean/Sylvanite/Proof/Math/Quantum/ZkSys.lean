import Sylvanite.Proof.Math.Quantum.Zk
import Sylvanite.Proof.Math.Quantum.OmuDefs
/-! Quantum zero knowledge for `Iop.toSys`. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Quantum Privacy

theorem Quantum.den_ofProg {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] {M : Reg Q} {α : Type} (c : Prog R M Q R α) :
    den askP (ofProg c) = reads (den Comp.ask c) := by
  simp only [den, ofProg, reads, Comp.sim_subst, Comp.subst_map, Comp.subst_sim]
  congr 2
  funext x s
  rcases x with (I | q) | q
  · rfl
  · simp only [Comp.sim_ask, step, readAll_reads, reads, Comp.subst_map]
  · rfl

theorem Quantum.cost_ofProg {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] {M : Reg Q} {α : Type} {c : Prog R M Q R α} {T : ℕ}
    (h : c.Cost (weight 1 fun _ => 1) T) : (ofProg c).Cost (wq all) T := by
  refine h.subst fun x => ?_
  rcases x with (I | q) | q
  · exact Comp.Cost.ask _
  · exact Comp.Cost.ask _
  · exact (Comp.Cost.ask _).mono (by simp [wq, weight])

namespace Nizk
section
variable {St Wit Coins Msg Part Leaf X D : Type} [Inhabited D] [Inhabited X] [Inhabited Msg]
  [Inhabited Leaf] [Fintype D] [Fintype X] [Fintype Coins] [Nonempty Coins]
  [DecidableEq (Q St Msg Leaf D)]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {Z β : Type}
  {leak : St → Wit → X → Z} {l : ℕ} {δ p p₀ : ℝ≥0∞} {M : Reg (Q St Msg Leaf D)}

local notation "𝓛" => Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)
local notation "𝓗" => ro (unif (Ans St Msg Leaf D X))

/-- The proof is made from a classical table, before the quantum adversary starts. -/
theorem Hvzk.zk_first (hv : Hvzk P Rel leak l δ p p₀) (hn : 2 ≤ P.n)
    (hpos : ∀ x S, P.pos x = some S → P.Opens l S) {st w} (hw : Rel st w) {T₀ T : ℕ} (L₀ : 𝓛)
    (hL : L₀.length ≤ T₀) (Dg : Option (Proof Msg Part D) → Prog (Ans St Msg Leaf D X) M _ (Ans St Msg Leaf D X) β)
    (hD : ∀ π, (Dg π).Cost (weight 1 fun _ => 1) T) :
    Close (δ + (T₀ + 1 : ℕ) * (p₀ + (Fintype.card D : ℝ≥0∞)⁻¹) + 4 * T * rt p)
      ((((Comp.coin (U Coins) >>= P.prove romOracle st w) >>= fun π => den Comp.ask (Dg π)).run
        𝓗 L₀).map Prod.fst)
      ((U X).bind fun x₁ => (hv.simulate st x₁ (leak st w x₁) L₀).bind fun o =>
        ((den Comp.ask (Dg o.1)).run 𝓗 o.2).map Prod.fst) := by
  classical
  let K (o : Option (Proof Msg Part D) × 𝓛) := ((den Comp.ask (Dg o.1)).run 𝓗 o.2).map Prod.fst
  have hK : ∀ o E, Pr (K o) E = cval (ofProg (Dg o.1)) (fun a => if E a then 1 else 0) o.2
      (start (Ans St Msg Leaf D X) M) := fun o E => by
    rw [← law_eq_cval, law, den_ofProg, run_reads, pr_eq_ex]
  have e1 : (((Comp.coin (U Coins) >>= P.prove romOracle st w) >>= fun π =>
      den Comp.ask (Dg π)).run 𝓗 L₀).map Prod.fst =
      (𝓗 (.inl (.init st)) L₀).bind fun o => (U Coins).bind fun c =>
        ((P.body st w c o.1).run 𝓗 o.2).bind K := by
    rw [PMF.bind_comm, Comp.run_bind, PMF.map_bind, Comp.coin_bind, Comp.run_sample, PMF.bind_bind]
    congr 1; funext c
    exact PMF.bind_bind _ _ _
  have e2 : ((U X).bind fun x₁ => (hv.simulate st x₁ (leak st w x₁) L₀).bind K) =
      (𝓗 (.inl (.init st)) L₀).bind fun o => (U X).bind fun x =>
        (hv.program st x (leak st w x) o.1).bind fun r => K (r.1, r.2 ++ o.2) := by
    simp only [Hvzk.simulate, PMF.bind_bind, PMF.bind_map]
    rw [PMF.bind_comm]; rfl
  rw [e1, e2]
  refine Close.bind_left fun o ho => ?_
  have hl : o.2.length ≤ T₀ + 1 := by
    rcases ro_log ho with h | h <;> rw [h]
    · omega
    · exact Nat.succ_le_succ hL
  refine ((hv.close_tape st w o.1 o.2 K).trans (δ := δ + 4 * T * rt p) fun E => ?_).mono ?_
  · have := hv.tape_near hn hpos hw o.1 o.2 (fun π => ofProg (Dg π)) (fun π => cost_ofProg (hD π))
      (g := fun a => if E a then 1 else 0) (fun a => by split_ifs <;> simp) (start (Ans St Msg Leaf D X) M)
    simpa only [pr_bind_ex, hK, nsq_start, mul_one] using this
  · calc _ ≤ (T₀ + 1 : ℕ) * (p₀ + (Fintype.card D : ℝ≥0∞)⁻¹) + (δ + 4 * T * rt p) := by gcongr
      _ = _ := by ring
end

variable {St Ctx Tab Coins Msg Part Leaf X Wit Mask : Type} [Fintype X] [Nonempty X]
  {P : Iop (St × Ctx) Tab Coins Msg Part Leaf X} {D : Type} [Fintype D] [Inhabited D]
  [DecidableEq D] [Fintype Coins] [Nonempty Coins] {tab : St → Ctx → Wit → Mask → Tab}
  {Rel : St × Ctx → Tab → Prop} {l g : ℕ} [Inhabited X] [Inhabited Msg] [Inhabited Leaf] {Z : Type}
  {leak : St × Ctx → Tab → X → Z} {δ p p₀ : ℝ≥0∞}

/-- The simulator of the proof system as a program. -/
noncomputable def Hvzk.sysCode (h : Hvzk P Rel leak l δ p p₀) (D : Type) [Fintype D] [Inhabited D]
    [DecidableEq D] (tab : St → Ctx → Wit → Mask → Tab) : (h.sysSim D tab).Code :=
  fun st ctx x z => (h.comap (·, ctx)).code st x z

theorem PosOk.opens' (hp : PosOk P.grind P.pos P.logN l g) (ctx : Ctx) :
    ∀ x S, (P.comap fun s : St => (s, ctx)).pos x = some S →
      (P.comap fun s : St => (s, ctx)).Opens l S := fun x S e =>
  ⟨(hp.shape x S e).2.1.imp ne_of_lt, (hp.shape x S e).1.le, (hp.shape x S e).2.2⟩

theorem Hvzk.sysSim_qzk (h : Hvzk P Rel leak l δ p p₀) (hn : 2 ≤ P.n)
    (hp : PosOk P.grind P.pos P.logN l g) (hl : l ≤ 2 ^ P.logN) {Hon : St → Ctx → Wit → Prop}
    (hon : ∀ st ctx w y, Hon st ctx w → Rel (st, ctx) (tab st ctx w y)) {pr : ℝ≥0∞}
    (h₁ : p₀ ≤ pr) (h₂ : (Fintype.card D : ℝ≥0∞)⁻¹ ≤ pr) :
    (h.sysSim D tab).QZK (h.sysCode D tab) Hon (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce + 1) fun T =>
      δ + 4 * T * rt p +
        4 * rt ((2 * 2 ^ P.logN + 2 * P.n + P.maxNonce : ℕ) * pr * (T + 1 : ℕ)) := by
  let _ : DecidableEq (Q St Msg Leaf D) := (P.toSys D tab).decQ
  exact ⟨fun st ctx x z L => (h.comap (·, ctx)).run_code st x z L,
    fun st ctx x z => (h.comap (·, ctx)).cost_code (hp.opens' ctx) hl st x z,
    fun st ctx w y hw M T L ψ hψ α Dg hD =>
      (h.comap (·, ctx)).qzk hn (hp.opens' ctx) h₁ h₂ (hon st ctx w y hw) hψ Dg hD⟩

theorem Hvzk.sysSim_zkFirst (h : Hvzk P Rel leak l δ p p₀) (hn : 2 ≤ P.n)
    (hp : PosOk P.grind P.pos P.logN l g) {Hon : St → Ctx → Wit → Prop}
    (hon : ∀ st ctx w y, Hon st ctx w → Rel (st, ctx) (tab st ctx w y)) :
    (h.sysSim D tab).ZKFirst Hon fun T₀ T =>
      δ + (T₀ + 1 : ℕ) * (p₀ + (Fintype.card D : ℝ≥0∞)⁻¹) + 4 * T * rt p := by
  let _ : DecidableEq (Q St Msg Leaf D) := (P.toSys D tab).decQ
  exact ⟨fun st ctx w y hw T₀ T L hL M Dg hD =>
    (h.comap (·, ctx)).zk_first hn (hp.opens' ctx) (hon st ctx w y hw) L hL Dg hD⟩

end Nizk
end Sylvanite
