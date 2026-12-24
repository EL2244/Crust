import BlockProofStatements
import LoggedRunStatements
import Mathlib.FieldTheory.Finite.GaloisField
/-! An instance with two columns and two sessions: a prover that reads the coin and opens the column it names. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
namespace ColumnToy
section
variable {E F S D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype S]
theorem gap_le {h : S → D} {g : Game E F S D} (v : g.Valid h) (x : E) : |g.diff x| ≤ ‖x‖ ^ 2 := by
  refine le_trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)) (v.wt x)
  have o := v.ok k x
  generalize g.K k x = y at *
  generalize g.out k = t at *
  have a := o.pos.nonneg y
  have b : ev t.T y ≤ ‖y‖ ^ 2 := by simpa using o.le y
  have c : 0 ≤ ∑ m, ev t.T (t.B m y) := sum_nonneg fun m _ => o.pos.nonneg _
  have d : ∑ m, ev t.T (t.B m y) ≤ ‖y‖ ^ 2 :=
    (sum_le_sum fun m _ => by simpa using o.le (t.B m y)).trans (o.orth.sum_le univ y)
  exact abs_le.2 ⟨by linarith, by linarith⟩
/-- A game with one round is bounded by the weight of any event that holds on all its forms. -/
theorem round_le {B ι : Type} [Fintype B] [Fintype ι] {p : ℕ → ι → B → Prop} {dig : ℕ → ι → D} {v : ℕ → ι → S → B → Prop}
    {T : ℕ → ι → Reg B ℂ →ₗ[ℂ] Reg B ℂ} {h : S → D} {A : B → Prop} (s : ∀ i b, p 0 i b → A b)
    (o : (draw (range 1) (fun _ => 2) fun j => diagG (1 : ℕ) (p j) (dig j) (v j) (T j)).Valid h) (x : Reg B ℂ) :
    |(draw (range 1) (fun _ => 2) fun j => diagG (1 : ℕ) (p j) (dig j) (v j) (T j)).diff x| ≤ ‖pj A x‖ ^ 2 := by
  have c : (0 : ℝ) < (1 : ℕ) := by norm_num
  have e : ∀ i, pj (p 0 i) (pj A x) = pj (p 0 i) x := fun i => by rw [← Module.End.mul_apply, pj_mul_of (s i)]
  refine le_of_eq_of_le (congrArg _ (mul_left_cancel₀ (a := ∑ _j ∈ range 1, (2 : ℝ)) (by norm_num) ?_)) (gap_le o (pj A x))
  rw [← draw_diff fun _ => two_pos, ← draw_diff fun _ => two_pos, sum_range_one, sum_range_one]
  refine congrArg _ (mul_left_cancel₀ c.ne' ?_)
  simp only [diagG_diff c, e]
end
abbrev G := GaloisField 2 16
instance : Fintype G := Fintype.ofFinite _
theorem cardG : Fintype.card G = 2 ^ 16 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 16 (by norm_num)
/-- Coins with 16 bits that must be zero and one bit that names a column. -/
abbrev Cn := Vl G 1 Bool
abbrev Ms := Bool × Bool
theorem cardCn : Fintype.card Cn = 2 ^ 17 := by simp [cardG]
def zero : Finset Cn := {(0, false), (0, true)}
/-- The first cut drops the last bit, which is the tag.  The second keeps it if c = 1; if c = 0 it drops it, and the
columns (0, 0) and (0, 1) share the cut digest. -/
def sys (c : Bool) : AnyHashToy.Sys G Bool Ms Ms 1 where
  h := id
  cd d := (d.1, false)
  cw d := (d.1, c && d.2)
  y := (false, false)
  top _ p := (false, p)
  tag := Prod.snd
  ok := zero
  ne := ⟨_, mem_insert_self _ _⟩
  bit := Prod.snd
  half p := by cases p <;> simp [zero, filter_insert, filter_singleton]
/-- One coin query at the point (1, 0); the register takes the column bit. -/
def T : Two Bool Unit Unit Ms Cn where
  q := 1
  v _ := pm fun w => w
  asks _ _ := {(true, false)}
  o _ g := pm fun w => xor w (g (true, false)).2
  loc _ g z y w w' h := by rw [Function.update_of_ne fun e => h (by rw [← e]; exact mem_singleton_self _)]
  nad _ _ := ()
  n _ _ := pm fun w => w
  uv _ := pm_uni Function.injective_id
  uo _ g := pm_uni fun a b e => by simpa using e
  un _ D := qm_uni (fun _ => ()) (σ := fun _ w => w) (fun _ => Function.injective_id) (fun _ _ => rfl) D
  i w := if w = false then 1 else 0
  unit := by simp
def out (w : Bool) : Ms × Ms := ((true, true), (false, w))
theorem real (H : Unit → Unit) (g : Ms → Cn) : T.real H g = fun w => if w = (g (true, false)).2 then 1 else 0 := by
  have b := qm_pm (W := Bool) (fun _ => ()) (σ := fun (_ : Option Unit) w => w) (fun _ _ => rfl) fun x => some (H x)
  have s : ∀ (σ : Bool → Bool) w, (pm σ).mulVec (fun w' => if w' = w then 1 else 0)
      = fun w' => if w' = σ w then 1 else 0 := fun σ w => by convert pm_single σ w
  show (pm _).mulVec ((qm (fun _ => ()) _ _).mulVec ((pm _).mulVec ((pm _).mulVec fun w => if w = false then 1 else 0))) = _
  erw [b]
  simp only [s, Bool.false_xor]
theorem acc_pos (c : Bool) : 0 < T.Pr ((sys c).acc out) := by
  have z : ∀ (p : Prop) [Decidable p] (c : ℂ), (0 : ℝ) ≤ if p then ‖c‖ ^ 2 else 0 := fun p _ c => by split_ifs <;> positivity
  refine div_pos (sum_pos' (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => z _ _) ⟨default, mem_univ _,
    sum_pos' (fun _ _ => sum_nonneg fun _ _ => z _ _) ⟨fun _ => (0, false), mem_univ _,
      sum_pos' (fun _ _ => z _ _) ⟨false, mem_univ _, ?_⟩⟩⟩)
    (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos))
  rw [if_pos ⟨by simp [sys, zero], rfl, _, rfl, rfl, by simp [sys, out]⟩, real]; simp
def β : Bg := ⟨1, 1, 0, 1, 1, 1, 1, 1 / 2 ^ 16, by norm_num, one_pos, by norm_num, by norm_num⟩
theorem bud : T.plainFl.Bud univ 1 0 1 := T.plain_bud univ (k := 1) fun _ _ => le_rfl
theorem dense : (zero.card : ℝ) ≤ β.p * Fintype.card Cn := by
  rw [cardCn]; simp [zero, β]; norm_num
theorem acc_le (c : Bool) : ‖pj (fun b => (sys c).acc out b.1.1 b.2) T.comp.φ‖ ^ 2 ≤ 9 / 2 ^ 16 := by
  have k := search (β := β) T.plainFl bud (fun z _ => z = (true, false)) (fun _ => by
    show _ ≤ (1 : ℝ)
    exact_mod_cast card_le_one.2 fun x hx y hy => by simp only [mem_filter] at hx hy; rw [hx.2, hy.2])
    (fun _ _ => zero) (fun _ _ _ => rfl) β.p0 fun _ _ => dense
  rw [← T.comp_pr] at k
  refine ((pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b a => ⟨_, mem_univ _, rfl, a.1⟩) _).trans (k.trans_eq ?_)
  simp only [Bg.Lam, β]; norm_num
def U (c : Bool) := AnyHashToy.U (β := β) (sys c) out T.plainFl
theorem entryH {I : Inst (sig2 Bool Unit Unit Ms G Bool 1)} (i : Function.Injective I.M.h) :
    |∑ _κ : Unit, 1 * (I.P.entryH (fun _ => 2) 1 1).diff I.φ| ≤ 0 := by
  rw [Fintype.sum_unique, one_mul]
  exact ((draw_valid (fun _ => two_pos.le) fun x hx => by simp at hx; omega).adv_inj i _).le
/-- instance_any on this data with c = 1: acceptance has positive chance, the premises on the games hold, and the
bound is below 1/200. -/
theorem works : 0 < T.Pr ((sys true).acc out) ∧ ∃ (Φ : FPar) (P : EP), P.Hyp ∧ P.ν = Φ.ν ∧
    AdvIn (fun _ : Unit => 1) (fun _ => (U true).inst) (fun _ => 2) 1 1 (9 / 2 ^ 16) 0 ∧
    AdvRun (fun _ : Unit => 1) (fun _ => (U true).inst) Φ 1 (fun _ => (U true).inst.amp Φ P (1 : ℕ)) 0 0 ∧
    T.Pr ((sys true).acc out) ≤ 55 / 2 ^ 16 + 2 / 100 ^ 2 / 0.054375 / (99 / 100) ^ 2 := by
  obtain ⟨Φ, P, ⟨-, hP, pν, o⟩, h⟩ := EngineResults.instance_any (β := β) (π := fun _ : Unit => 1) out (fun _ => one_pos.le)
    (by simp) (fun _ => sys true) (𝒯 := fun _ => T) (fun _ => T.plainFl) (fun _ => bud) le_rfl (fun _ => le_rfl)
    (fun _ => dense) (δ := 1 / 100) (by norm_num) (by norm_num)
  have o := (o ()).inst
  have a : AdvIn (fun _ : Unit => 1) (fun _ => (U true).inst) (fun _ => 2) 1 1 (9 / 2 ^ 16) 0 :=
    ⟨by rw [Fintype.sum_unique, one_mul]
        exact (round_le (fun _ _ k => k.1.2.1.1.2) o.entry_valid.1 _).trans (acc_le true), entryH Function.injective_id⟩
  have r : AdvRun (fun _ : Unit => 1) (fun _ => (U true).inst) Φ 1 (fun _ => (U true).inst.amp Φ P (1 : ℕ)) 0 0 :=
    ⟨grid0 (o.after fun c => (o.starts one_pos one_pos hP pν c).1).1 Function.injective_id _, by
      rw [Fintype.sum_unique, one_mul]
      exact (sum_eq_zero fun a _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 c.2) fun c => c.1 c.2).le⟩
  refine ⟨acc_pos true, Φ, P, hP, pν, a, r, ?_⟩
  have := h _ _ _ _ a r
  simp only [Fintype.sum_unique, one_mul, Bg.Lam, β] at this
  norm_num at this ⊢
  linarith
/-- Two sessions under the leaf (0, 0), with c = 0: the opened column and the other one. -/
def sess : Sess (U false).M 2 where
  inp _ b j := (false, xor b.1.1 (decide (j = 1)))
  leaf _ _ := (false, false)
  valid _ := ∅
  Brk u _ f := ((f false).getD u.2.1, (f true).getD u.2.1)
/-- The hypotheses of sessions_games and sessions_entry, with B = 10 · 2^-16 and gaps at most 9 · 2^-16; a form is
selected with positive chance, and sessions_entry gives 46 · 2^-16. -/
theorem sessions : (U false).M.Hyp 1 1 1 1 ∧ (U false).std.Hyp (1 / 2 ^ 16) (fun _ => 2) ∧ (U false).std.ops.Ok (fun _ => 2) ∧
    sess.Pre ∧ (∀ z, (U false).M.fst ((U false).M.fst z) = (U false).M.fst z) ∧ (∀ u, sess.valid u = ∅) ∧
    (U false).std.ops.F1 T.comp.φ ≤ 10 / 2 ^ 16 ∧
    AdvIn (fun _ : Unit => 1) (sessInst (fun _ => sess) (fun _ => (U false).std) fun _ => T.comp.φ) (fun _ => 2) 1 1
      (9 / 2 ^ 16) 0 ∧
    |∑ _κ : Unit, 1 * (sess.many (U false).std.ops (fun _ => 2) 1 1).diff T.comp.φ| ≤ 9 / 2 ^ 16 ∧
    0 < ‖pj (fun b => ∃ z, sess.data.Sel z (sess.data.lab z b) b) T.comp.φ‖ ^ 2 ∧
    (sess.ops (U false).std).Gam T.comp.φ ≤ 46 / 2 ^ 16 := by
  obtain ⟨Φ, -, ⟨-, -, -, o⟩, -⟩ := EngineResults.instance_any (β := β) (π := fun _ : Unit => 1) out (fun _ => one_pos.le)
    (by simp) (fun _ => sys false) (𝒯 := fun _ => T) (fun _ => T.plainFl) (fun _ => bud) le_rfl (fun _ => le_rfl)
    (fun _ => dense) (δ := 1 / 100) (by norm_num) (by norm_num)
  replace o : (U false).Ok (1 / 2 ^ 16) 2 0 (fun _ => 2) Φ 1 1 1 1 := o ()
  have p : sess.Pre := fun _ _ _ _ _ _ => rfl
  have f : (U false).std.ops.F1 T.comp.φ ≤ 10 / 2 ^ 16 := o.F1.trans (by simp only [Bg.Lam, Bg.res, β]; norm_num)
  have a : AdvIn (fun _ : Unit => 1) (sessInst (fun _ => sess) (fun _ => (U false).std) fun _ => T.comp.φ) (fun _ => 2) 1 1
      (9 / 2 ^ 16) 0 := by
    refine ⟨?_, entryH Function.injective_id⟩
    rw [Fintype.sum_unique, one_mul]
    exact (round_le (fun _ _ k => k.1.2.1.1.1.2) (draw_valid (fun _ => two_pos.le) fun i _ =>
      (sess.ok o.hyp o.std (fun _ => rfl) fun _ _ => rfl).entry_valid (sess.hyp o.hyp fun _ => rfl) i.zero_le) _).trans
      (acc_le false)
  have g : |∑ _κ : Unit, 1 * (sess.many (U false).std.ops (fun _ => 2) 1 1).diff T.comp.φ| ≤ 9 / 2 ^ 16 := by
    rw [Fintype.sum_unique, one_mul]
    exact (round_le (fun _ _ k => k.2.1.1.2) (EngineResults.sessions_games sess o.hyp o.inst.ops p one_pos one_pos).1.1 _).trans
      (acc_le false)
  have k := EngineResults.sessions_entry (fun _ => one_pos.le) (by simp) (fun _ : Unit => sess) (fun _ => (U false).std)
    (fun _ => T.comp.φ) (fun _ => o.hyp) (fun _ => o.std) (fun _ _ => rfl) (fun _ _ _ => rfl) one_pos (fun _ => f) a g
  rw [Fintype.sum_unique, one_mul] at k
  refine ⟨o.hyp, o.std, o.inst.ops, p, fun _ => rfl, fun _ => rfl, f, a, g, (acc_pos false).trans_le ?_, k.trans (by norm_num)⟩
  rw [← T.comp_pr]
  exact (pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b c => ⟨_, ⟨rfl, c⟩, rfl⟩) _
end ColumnToy

end QueryEngine
