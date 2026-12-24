import Sylvanite.Proof.Math.Passwords.WebProbeDefs
import Sylvanite.Proof.Math.Passwords.ToolsBytes
import Sylvanite.Proof.Math.Passwords.Enc
import Sylvanite.Proof.Math.Quantum.Keyed
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Spec.Final.QClaims
/-! Hashes under the decoy secret are a private function. -/
open ENNReal
namespace Sylvanite.Pw.Probe
open Final Final.Model Quantum Privacy
open Sylvanite.Comp hiding pure
variable {α τ : Type} {M : Model Bytes H}

abbrev KR := KeyR H Unit fun _ : Bytes => Block

def keying : Keying H (fun _ : Bytes => Block) Block Bytes where
  ins := decoyAt
  e _ _ := .refl _
  π := first 32
  inj _ _ _ _ h := by simpa [decoyAt, and_comm] using h

variable (low : ∀ q : M.E ⊕ Bytes, τ → Comp Bytes H (SumR M.RE H q × τ)) (t₀ : τ)

/-- The program over the hash function and the table. -/
noncomputable def flat (c : Cells M α) : Comp (Bytes ⊕ Unit × Bytes) KR α :=
  Prod.fst <$> c.sim (fun
    | .inl q, t => (low q t).subst hashL
    | .inr a, t => (·, t) <$> Comp.ask (R := KR) (.inr ((), a))) t₀

variable {low t₀} (hr : ∀ {β} (c : M.Prog β), M.run c = out (unif H) (Prod.fst <$> c.sim low t₀) [])
include hr

theorem flat_ideal (c : Cells M α) : runP M c = out (unif KR) (flat low t₀ c) [] := by
  rw [runP, hr, flat, Model.serve]
  simp only [out, sim_map, sim_sim, run_map, run_sim, PMF.map_comp]
  suffices l : Lift Eq 0 _ _ by simpa [PMF.map_id] using Final.Lift.eq_of l (u := id) (v := id) fun _ _ e => e
  refine Lift.map_iff ((run_lift_zero (fun (x : (Log Bytes (fun _ => Block) × τ) × Log Bytes H) (y : τ × Log _ KR) =>
    x.1.2 = y.1 ∧ (∀ q, x.2.get q = y.2.get (.inl q)) ∧ ∀ a, x.1.1.get a = y.2.get (.inr ((), a))) ?_ c
    ⟨rfl, fun _ => rfl, fun _ => rfl⟩).mono (fun _ _ e => e.1) le_rfl)
  rintro (q | a) ⟨⟨P, t⟩, L⟩ ⟨_, L'⟩ ⟨rfl, e, e'⟩ <;> dsimp only at e e'
  · simp only [compose, sim_map, sim_ask, run_map, run_subst, PMF.map_comp]
    refine Lift.map_iff ((run_lift_zero (fun (x : Log Bytes H) (y : Log _ KR) =>
      (∀ q, x.get q = y.get (.inl q)) ∧ ∀ a, P.get a = y.get (.inr ((), a))) ?_ (low q t) ⟨e, e'⟩).mono
      (fun _ _ x => ⟨congrArg Prod.fst x.1, congrArg Prod.snd x.1, x.2⟩) le_rfl)
    rintro x L L' ⟨e, e'⟩
    rw [hashL, run_ask]
    cases g : L.get x with
    | some r => rw [ro_of_some _ g, ro_of_some _ ((e x).symm.trans g)]; exact .pure ⟨rfl, e, e'⟩
    | none =>
      rw [ro_of_none _ g, ro_of_none _ ((e x).symm.trans g)]
      refine .of_map _ _ _ fun r _ => ⟨rfl, fun y => ?_, fun a => (e' a).trans (Log.get_cons_ne (by simp) ..).symm⟩
      by_cases h : y = x
      · subst h; simp
      · rw [Log.get_cons_ne h, Log.get_cons_ne (Sum.inl_injective.ne h), e]
  · simp only [compose, run_map, run_ask, PMF.map_comp]
    erw [sim_coin, run_map, run_coin]
    rw [PMF.map_comp, PMF.map_comp]
    cases g : P.get a with
    | some r =>
      rw [ro_of_some _ g, ro_of_some _ ((e' a).symm.trans g), PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, rfl, e, e'⟩
    | none =>
      rw [ro_of_none _ g, ro_of_none _ ((e' a).symm.trans g), PMF.map_comp, PMF.map_comp]
      refine .of_map _ _ _ fun r _ => ⟨rfl, rfl, fun y => (e y).trans (Log.get_cons_ne (by simp) ..).symm, fun y => ?_⟩
      dsimp only [Function.comp]
      by_cases h : y = a
      · subst h; simp
      · rw [Log.get_cons_ne h, Log.get_cons_ne (by simpa using h), e']

theorem flat_real (hl : ∀ x t, low (.inr x) t = (·, t) <$> Comp.ask x) (c : Cells M α) :
    ((PMF.uniformOfFintype Block).bind fun k => M.run (keyedBy k c)) = (PMF.uniformOfFintype (Unit → Block)).bind fun a =>
      out (unif H) ((flat low t₀ c).subst (keying.read a)) [] := by
  rw [← unif_map_equiv (Equiv.funUnique Unit Block), PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  rw [Function.comp_apply, hr, keyedBy, flat, sim_subst, subst_map, subst_sim]
  congr 3; funext q t
  rcases q with q | b
  · rw [sim_ask, subst_subst]; exact (subst_ask_id _).symm
  · simp only [hon, subst_ask, sim_ask, hl, subst_map, Keying.read, Functor.map_map]; rfl

omit hr in
theorem lam (x) : Pr (PMF.uniformOfFintype Block) (keying.π · = x) ≤ 1 / 2 ^ 256 := pr_first (n := 32) (by decide) x

omit hr in
theorem keyLaw_qrom (R : Reg Bytes) : KeyLaw (Qrom R) fun T => T / 2 ^ 126 + 1 / 2 ^ 256 := fun {α} c T h => by
  let c' : Prog H R (Bytes ⊕ Unit × Bytes) KR α := c.subst fun
    | .inl (.inl o) => Comp.ask (Q := Quantum.Op H R ⊕ _) (R := SumR OpR KR) (.inl o)
    | .inl (.inr q) => Comp.ask (Q := Quantum.Op H R ⊕ _) (R := SumR OpR KR) (.inr (.inl q))
    | .inr a => Comp.ask (Q := Quantum.Op H R ⊕ _) (R := SumR OpR KR) (.inr (.inr ((), a)))
  have e : den hashL c' = flat (M := Qrom R) (step Comp.ask) R.init c := by
    unfold den flat
    rw [sim_subst]
    congr 2; funext q t
    rcases q with ((I | q) | q) | a
    · rfl
    · have r (l) : (readAll (R := H) Comp.ask l).subst (hashL (J := Unit) (Out := fun _ : Bytes => Block)) = readAll hashL l := by
        induction l with
        | nil => rfl
        | cons q l ih => simp only [readAll, subst_bind, subst_ask, ih]; rfl
      exact (sim_ask ..).trans (by simp only [Quantum.step]; erw [subst_map, r]; rfl)
    · exact sim_ask ..
    · exact sim_ask ..
  have k := keying.close (J := Unit) lam (c := c') (T := T) (Cost.subst (by
    rintro (((I | q) | q) | a) <;> exact Cost.ask (w := weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) _) h)
  rw [Keying.real, keyIdeal, e] at k
  rw [flat_real (qrom_run ·) (fun _ _ => rfl), flat_ideal (qrom_run ·)]
  refine k.mono ?_
  have a : rt (1 / 2 ^ 256) = 1 / 2 ^ 128 := by
    rw [← rt_of_sq (1 / 2 ^ 128), one_div, one_div, ← ENNReal.inv_pow, ← pow_mul]
  have b : rt 2 ≤ 2 := rt_le_of_le_sq (by norm_num)
  simp only [Fintype.card_unit, Nat.cast_one, one_mul, one_pow, a]
  gcongr
  calc _ ≤ 2 * (2 * T * (1 / 2 ^ 128) : ℝ≥0∞) := by gcongr
    _ = 2 ^ 2 * T / (2 ^ 2 * 2 ^ 126) := by rw [← pow_add, mul_one_div, ← mul_div_assoc, ← mul_assoc, ← sq]
    _ = _ := ENNReal.mul_div_mul_left _ _ (by simp) (by simp)

omit hr in
/-- If `G a`, for `a` drawn from `μ`, differs from `F` at each call `y` with probability at most `w y * l`, and `c`
costs at most `T` under `w`, then running `c` against `G a` raises the expectation of a `g` bounded by 1 by at most `T *
l`. -/
theorem eval_near {A Y : Type} {RY : Y → Type} (μ : PMF A) {G : A → ∀ y, RY y} {F : ∀ y, RY y} {w : Y → ℕ} {l : ℝ≥0∞}
    (h : ∀ y, Pr μ (fun a => G a y ≠ F y) ≤ w y * l) {c : Comp Y RY α} {T} (hc : c.Cost w T) {g : α → ℝ≥0∞}
    (hg : ∀ x, g x ≤ 1) : Ex μ (fun a => Ex (c.eval (G a)) g) ≤ Ex (c.eval F) g + T * l := by
  classical
  induction hc with
  | pure => simp [ex_pure, ex_const]
  | sample p k n _ ih =>
    simp only [eval_sample, ex_bind]
    rw [Hidden.ex_comm]
    exact ex_le_add _ fun b _ => ih b
  | query q k n _ ih =>
    calc _ ≤ Ex μ fun a => Ex ((k (F q)).eval (G a)) g + if G a q ≠ F q then 1 else 0 := ex_mono _ fun a _ => by
          by_cases e : G a q = F q
          · simp [e]
          · rw [if_pos e]; exact (ex_le_of_le _ fun x _ => hg x).trans le_add_self
      _ ≤ _ := by
        rw [ex_add]
        refine (add_le_add (ih _) (le_of_eq_of_le (by rw [pr_eq_ex]; congr!) (h q))).trans_eq ?_
        rw [show Ex (eval F (query q k)) g = Ex (eval F (k (F q))) g by simp]; push_cast; ring

omit hr in
theorem keyLaw_rom : KeyLaw Rom fun T => T / 2 ^ 256 := fun {α} c T h => by
  classical
  let low : ∀ q : Rom.E ⊕ Bytes, Unit → Comp Bytes H (SumR Rom.RE H q × Unit)
    | .inl e, _ => e.elim
    | .inr x, t => (·, t) <$> Comp.ask x
  have hr {β} (c : Rom.Prog β) : Rom.run c = out (unif H) (Prod.fst <$> c.sim low ()) [] := by
    rw [Model.run, out, run_map, run_sim, PMF.map_comp, PMF.map_comp]
    refine (PMF.pure_bind ..).trans (run_fst_eq (fun L x => L = x.2) ?_ c rfl)
    rintro (e | x) L ⟨_, _⟩ rfl
    · exact e.elim
    · simp only [compose, low]
      erw [run_map, run_ask, PMF.map_comp]
      have := Lift.of_map (Φ := fun (o : Block × Log Bytes H) (o' : Block × Unit × Log Bytes H) => o.1 = o'.1 ∧ o.2 = o'.2.2)
        (ro (unif H) x L) id (fun o => (o.1, (), o.2)) fun _ _ => ⟨rfl, rfl⟩
      rw [PMF.map_id] at this
      exact this
  have hc : (flat low () c).Cost (Sum.elim (fun _ => 1) fun _ => 0) T := by
    refine (Cost.sim ?_ h _).map _
    rintro ((e | x) | a) t
    · exact e.elim
    · exact Cost.query' (n := 0) (fun _ => .pure ..) le_rfl
    · exact Cost.query' (n := 0) (fun _ => .pure ..) le_rfl
  rw [flat_real hr (fun _ _ => rfl), flat_ideal hr]
  refine Close.of_le fun E => ?_
  let g : α → ℝ≥0∞ := fun x => if E x then 1 else 0
  have hg : ∀ x, g x ≤ 1 := fun x => by unfold g; split_ifs <;> simp
  have inj (a : Unit → Block) : Function.Injective (keying.π ∘ a) := fun _ _ _ => rfl
  have m := keying.mean_good (J := Unit) (flat low () c) hg
  simp only [inj, if_true] at m
  have m' := mean_out (flat low () c) hg []
  simp only [Log.overlay_nil] at m'
  rw [pr_eq_ex, pr_eq_ex, ex_bind]
  refine m.le_add m' fun F => (eval_near _ (l := 1 / 2 ^ 256) ?_ hc hg).trans_eq (by rw [mul_one_div])
  rintro (q | p)
  · refine (Pr_mono _ fun a _ e => by_contra fun n => e ?_).trans ((keying.pr_pts (J := Unit) lam q).trans_eq (by simp))
    simp only [Keying.patched]; rw [keying.ι_of_not n]; rfl
  · rw [pr_eq_zero fun a _ e => e rfl]; exact zero_le

end Sylvanite.Pw.Probe
