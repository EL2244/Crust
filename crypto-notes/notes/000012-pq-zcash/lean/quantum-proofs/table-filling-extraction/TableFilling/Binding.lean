import TableFilling.Reader
import QuantumRewinding.BindingProver
/-! A prover with one set of paths loses nothing to the tree hash, and one with one message for each point nothing to the digest. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

variable {F : Fmt} {A : Type} [Fintype A]
namespace Run
variable (hF : F.Hyp) (u : Run F A) {V : Iop F} (out : A → F.Prf) {P : Par} {e : Fin F.r → ℝ} (hV : V.Hyp e)
  (hP : P.Ok F) (q0 : 0 ≤ P.q)
/-- The accepted transcripts that the registers can hold. -/
def held (j : ℕ) (s : F.St) : Supply (Sp F A) (Sp F A) F.Tr F.Pos F.Path :=
  { u.narrow out hV j s with s := (u.narrow out hV j s).s.filter fun τ => ∃ a, out a = τ.1 }
theorem held_mem {j s τ} (m : τ ∈ (u.held out hV j s).s) : ∃ a, out a = τ.1 :=
  (mem_filter.1 (show τ ∈ (u.narrow out hV j s).s.filter fun τ => ∃ a, out a = τ.1 from m)).2
theorem held_wide (j : ℕ) (s : F.St) : (u.held out hV j s).Wide (u.narrow out hV j s) 1 where
  iso := by rw [adj_one]; rfl
  J := rfl
  pl := rfl
  opens := rfl
  val := rfl
  sub := filter_subset _ _
  V ω m y := by
    split_ifs with c
    · rfl
    · show pj _ y = 0
      rw [pj_false fun b x => c (mem_filter.2 ⟨m, b.1, congrArg Prod.fst x⟩)]; rfl
def fin1 (j : ℕ) (s : F.St) : FillIn (Sp F A) (Sp F A) F.Tr F.Pos F.Path F.Str F.Dg :=
  { u.fin0 out P hV j s with S := u.held out hV j s }
theorem fin1_ok {j : ℕ} {s : F.St} (o : (u.fin0 out P hV j s).GOk (fun _ => u.h) F.k) :
    (u.fin1 (P := P) out hV j s).GOk (fun _ => u.h) F.k :=
  { o with
    opens := fun ω m => o.opens ω (filter_subset _ _ m)
    chains := ⟨o.chains.len, fun ω m => o.chains.link ω (filter_subset _ _ m),
      fun ω m ω' m' => o.chains.inj ω (filter_subset _ _ m) ω' (filter_subset _ _ m')⟩ }
variable (same : ∀ a a', (out a).2.2.2.2 = (out a').2.2.2.2)
include same in
theorem op_same {τ τ' : F.Tr} (a : ∃ a, out a = τ.1) (b : ∃ a, out a = τ'.1) (j p) : op τ j p = op τ' j p := by
  obtain ⟨a, x⟩ := a; obtain ⟨b, y⟩ := b
  rw [op, op, ← x, ← y, same a b]
include hF hP q0 same
theorem tree_zero {j : ℕ} (hj : j < F.r) {i : ℕ} (hi : i < P.J j) (l : ℕ) (φ : Sp F A) :
    Game.diff (u.treeGame out P hV j i l) φ = 0 := by
  have k : ∀ s x, Game.diff ((u.fin out P hV j s).ggame i l) x = 0 := fun s x => by
    have o := u.fin_ok hF out hV hP q0 hj ((hP.fill j hj).resolve_left fun a => by omega) s
    have o1 := u.fin1_ok out hV o
    rw [(u.ggame_eq out P hV o i l).2]
    refine Eq.trans (((u.held_wide out hV j s).ggameX o.pos o.par.ν0 o.le o1.chains o.par.small.1
      (dp := dpStd (P.n j) (P.C j)) (fun μ tb y hμ => ((u.held out hV j s).gdeph o.pos o.par.ν0 o.le (dpStd_ok o.par.two _)
        (by positivity) o.par.res hμ tb).wt_le y) l i _ (fun _ => none) o.par.small.2).2 x) ?_
    exact Supply.ggame_one (fun ω a ω' b p _ _ => op_same out same (u.held_mem out hV a) (u.held_mem out hV b) j p) l i _ _ x
  simp only [treeGame, Game.diff_after, k, Prog.ex_zero]
theorem pre_held (φ : Sp F A) : ∀ j ≤ F.r, ∀ a, (u.pre out P hV j).K a φ ≠ 0 → ∀ i p v,
    ((u.pre out P hV j).out a).1 i p = some v → ∀ τ : F.Tr, (∃ a, out a = τ.1) → v = op τ i p
  | 0, _, _, _, _, _, _, h => by cases h
  | j + 1, hj, ⟨a, b, w⟩, ne, i, p, v, h => by
    let s := (u.pre out P hV j).out a
    have y0 : (u.fin out P hV j s).gfill.K b ((u.pre out P hV j).K a φ) ≠ 0 := fun z =>
      ne ((congrArg (on out fun τ => view (j + 1) (it τ) = w) z).trans (map_zero _))
    change Function.update s.1 j ((u.fin out P hV j s).gfill.out b) i p = some v at h
    by_cases d : i = j
    · subst d
      rw [Function.update_self] at h
      have k : ∀ (b : (u.fin out P hV i s).gfill.H) x, (u.fin out P hV i s).gfill.K b x ≠ 0 →
          (u.fin out P hV i s).gfill.out b p = some v → ∀ τ : F.Tr, (∃ a, out a = τ.1) → v = op τ i p := by
        rcases hP.fill i hj with ⟨-, c, -⟩ | g
        · rw [show (u.fin out P hV i s).gfill = Prog.one (fun _ => none) 1 by
            rw [FillIn.gfill, show (u.fin out P hV i s).J = 0 from c]; rfl]
          intro _ _ _ h; cases h
        · rw [u.gfill_eq, show (u.fin0 out P hV i s).gfill = (u.fin1 (P := P) out hV i s).gfill from
            (u.held_wide out hV i s).gfillX _ _ _ _]
          intro b x ne h τ t
          obtain ⟨ω, m, -, rfl⟩ := (u.fin1_ok out hV (u.fin_ok hF out hV hP q0 hj g s)).ent b x ne p v h
          exact op_same out same (mem_filter.1 m).2 t i p
      exact k b _ y0 h
    · rw [Function.update_of_ne d] at h
      exact pre_held φ j (by omega) a (fun z => y0 (by rw [z, map_zero])) i p v h
theorem coll_zero (φ : Sp F A) : (u.extractor out P hV).pr (u.coll V) φ = 0 := by
  simp only [Prog.pr, extractor, Prog.ex_bind, Prog.ex_meas]
  refine sum_eq_zero fun a _ => sum_eq_zero fun τ _ => ?_
  split_ifs with c
  swap; · rfl
  obtain ⟨j, p, v, l, h, -, -, ne, -⟩ := c
  by_contra z
  have z : on out (· = τ) ((u.pre out P hV F.r).K a φ) ≠ 0 := fun k => z (by rw [k]; simp)
  obtain ⟨b, -, hb⟩ := pj_support z
  exact ne (by rw [u.pre_held hF out hV hP q0 same φ F.r le_rfl a (fun k => z (by rw [k, map_zero])) j p v h τ
    ⟨b.1, congrArg Prod.fst hb⟩])
omit hF hP q0 same
theorem digest_zero (j : Fin F.r) (one : ∀ b b', u.acc V (tr out b) → u.acc V (tr out b') →
    u.hd (mu j (tr out b)) = u.hd (mu j (tr out b')) → mu j (tr out b) = mu j (tr out b')) (φ : Sp F A) :
    Game.diff (u.digestGame out P V j) φ = 0 := by
  simp only [Game.diff, digestGame, Prog.ex_meas]
  refine sum_eq_zero fun x _ => ?_
  generalize u.won V out j x.1 - (u.rej V out P j x.1)† ∘ₗ u.rej V out P j x.1 = T
  have s : ∀ b, (on out (fun τ => name j τ.1 = x.1 ∧ τ.1.2.2.2.1 j = x.2) ∘ₗ u.begin out P V) φ b ≠ 0 →
      u.acc V (tr out b) ∧ u.hd (mu j (tr out b)) = x.2 := fun b ne => by
    simp only [begin, on, comp_apply, pj_ap] at ne
    split_ifs at ne with c d
    exacts [⟨d, (d.2.1 j).symm.trans c.2⟩, absurd rfl ne, absurd rfl ne]
  generalize (on out (fun τ => name j τ.1 = x.1 ∧ τ.1.2.2.2.1 j = x.2) ∘ₗ u.begin out P V) φ = y at s
  by_cases z : ∃ b, y b ≠ 0
  swap; · rw [show y = 0 by ext b; exact not_not.1 (not_exists.1 z b)]; simp
  obtain ⟨b, hb⟩ := z
  have k : ∀ c, y c ≠ 0 → mu j (tr out c) = mu j (tr out b) := fun c hc =>
    one c b (s c hc).1 (s b hb).1 ((s c hc).2.trans (s b hb).2.symm)
  rw [sum_eq_single (mu j (tr out b)) (fun μ _ ne => ?_) (by simp), on, pj_fix_iff.2 k, sub_self]
  rw [show on out (mu j · = μ) y = 0 from by_contra fun n => by
    obtain ⟨c, c1, c2⟩ := pj_support n; exact ne (c2.symm.trans (k c c1)), ev_zero']
end Run

namespace Exp
variable {K : Type} [Fintype K] {e : Fin F.r → ℝ} (X : Exp F A K e) {P : Par}
theorem binding (hF : F.Hyp) (hP : P.Ok F) (hq : X.queries P ≤ P.q) (same : ∀ a a', (X.out a).2.2.2.2 = (X.out a').2.2.2.2) :
    (∀ j < F.r, ∀ i < P.J j, ∀ l, X.tree P j i l = 0) ∧ X.collision P = 0 :=
  ⟨fun j hj i hi l => sum_eq_zero fun κ _ => by
    rw [(X.u κ).tree_zero hF X.out (X.hV κ) hP ((X.q0 P).trans hq) same hj hi, mul_zero],
  sum_eq_zero fun κ _ => by rw [(X.u κ).coll_zero hF X.out (X.hV κ) hP ((X.q0 P).trans hq) same, mul_zero]⟩
theorem one_message (j : Fin F.r) (one : ∀ κ a a', (X.u κ).hd (cut (j + 1) (X.out a).2.1) = (X.u κ).hd (cut (j + 1) (X.out a').2.1)
    → cut (j + 1) (X.out a).2.1 = cut (j + 1) (X.out a').2.1) : X.digest P j = 0 :=
  sum_eq_zero fun κ _ => by rw [(X.u κ).digest_zero X.out j fun b b' _ _ => one κ b.1 b'.1, mul_zero]
end Exp
/-- The term in e at a small size. -/
theorem small_size {P : Par} (r1 : F.r = 1) (hT : P.T = 4000) (q0 : 0 ≤ P.q) (q1 : P.q ≤ 4000) {b : ℝ} (hb : 1 / 2 ≤ b)
    {d : ℕ} (hd : 40 ≤ d) : 17 * P.κ F * P.Φ F b * (1 / 2 ^ d) ≤ 0.1 := by
  have e : (1 / 2 ^ d : ℝ) ≤ 1 / 2 ^ 40 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hd)
  have v0 : 0 < F.ϖ := by unfold Fmt.ϖ; positivity
  have v1 : F.ϖ ≤ 1 := by unfold Fmt.ϖ; rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
  have a := RealClock.pg_le (T := 4000) q0 (by simpa using q1) le_rfl v0 v1
  have κ : P.κ F ≤ 0.002 := by
    rw [Par.κ, hT, r1, Nat.cast_one, show RealClock.k0 4000 P.q 1 F.ϖ = RealClock.pg 4000 P.q 1 F.ϖ / 0.998 by
      unfold RealClock.k0 RealClock.pg; ring, div_le_iff₀ (by norm_num)]
    exact a.2.trans (by norm_num)
  have Q : RealClock.QQ 4000 P.q 1 F.ϖ ≤ (64 + 1) ^ 2 := by
    unfold RealClock.QQ
    gcongr
    · refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      have h := RealClock.half (T := 4000) q0 (by simpa using q1)
      refine (mul_le_of_le_one_left (by linarith) (min_le_left _ _)).trans ?_
      have : 0 ≤ P.q ^ 2 / (2 * (((4000 : ℕ) : ℝ) + 1)) := by positivity
      linarith
    · exact Real.sqrt_le_one.2 (by linarith)
  have r : √(5.02 * RealClock.QQ 4000 P.q 1 F.ϖ / b) ≤ 206 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by rw [div_le_iff₀ (by linarith)]; linarith⟩
  have Φ : P.Φ F b ≤ (4000 + 1) ^ 2 * (206 + 1.16) ^ 2 + 1000 := by
    rw [Par.Φ, hT, r1, Nat.cast_one, RealClock.Phi0, Real.sqrt_one, mul_one, mul_one, Nat.cast_ofNat]; gcongr
  have Φ0 : 0 ≤ P.Φ F b := by unfold Par.Φ RealClock.Phi0; positivity
  have κ0 : 0 ≤ P.κ F := by unfold Par.κ RealClock.k0 RealClock.QQ; positivity
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right κ Φ0]

end TableFilling
