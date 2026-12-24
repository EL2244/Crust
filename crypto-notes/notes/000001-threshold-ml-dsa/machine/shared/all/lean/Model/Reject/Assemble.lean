import Model.Reject.Assemble4
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub EA blockR
set_option exponentiation.threshold 400
namespace Asm
open Classical

variable {N : Nat} {ν : Nat → Int} {p : Nat → ℝ} {A : Nat → Nat → (Nat → Int) → ℝ} {ok : Nat → (Nat → Int) → Prop}
  {Cw : Nat → ℝ}

theorem pr_of (hT : TestSide ν p A ok Cw) : PR p := fun v hv => by
  have := hT.p_range v hv
  unfold pmax at this
  constructor <;> grind

noncomputable def okAll (ok : Nat → (Nat → Int) → Prop) (x : Nat → Int) : ℝ := iv (∀ j, j < 4 → ok j x)
noncomputable def Lr (N : Nat) (ν : Nat → Int) (p : Nat → ℝ) (A : Nat → Nat → (Nat → Int) → ℝ) (w : (Nat → Int) → ℝ) :=
  Lw (gr.h N) (gr.K N) ν p w A (fun j v x => 1 - A j v x)

theorem fac_nonneg (hp : PR p) {a r : Nat → Nat → (Nat → Int) → ℝ} {v : Nat → Nat} (hv : Noise.InRange 𝐏ₙ 4 v)
    (b : Nat → Bool) (y : Nat → ℝ) (x : Nat → Int) {j : Nat} (hj : j < 4) (h : 0 ≤ a j (v j) x ∧ 0 ≤ r j (v j) x) :
    0 ≤ (if b j then a j (v j) x / p (v j) * Kb (gr.h N) (gr.K N) j y (ctr ν x) else r j (v j) x / (1 - p (v j))) := by
  have pr := hp (v j) (hv j hj)
  split
  · rw [Field.div_eq_mul_inv]
    exact mul_nonneg' (mul_nonneg' h.1 (Noise.inv_nonneg' (Std.le_of_lt pr.1))) (Std.le_of_lt (Kb_pos (gr.pos N) _ _ _ _))
  · rw [Field.div_eq_mul_inv]
    exact mul_nonneg' h.2 (Noise.inv_nonneg' (by grind))

theorem Lw_nonneg (hp : PR p) {w : (Nat → Int) → ℝ} {a r : Nat → Nat → (Nat → Int) → ℝ} (hw : ∀ x, 0 ≤ w x)
    (ha : ∀ j v x, j < 4 → v < 𝐏ₙ → 0 ≤ a j v x ∧ 0 ≤ r j v x) {v : Nat → Nat} (hv : Noise.InRange 𝐏ₙ 4 v)
    (b : Nat → Bool) (y : Nat → ℝ) : 0 ≤ Lw (gr.h N) (gr.K N) ν p w a r v b y :=
  (Pos.of_mean mean_block).nonneg (fun x => mul_nonneg' (hw x)
    (prodTo_nonneg (fun j hj => fac_nonneg hp hv b y x hj (ha j _ x hj (hv j hj)))))

theorem A_nn (hT : TestSide ν p A ok Cw) : ∀ j v x, j < 4 → v < 𝐏ₙ → 0 ≤ A j v x ∧ 0 ≤ 1 - A j v x := fun j v x _ _ => by
  have := hT.A_range j v x
  constructor <;> grind

theorem Aok_range (hT : TestSide ν p A ok Cw) (j v : Nat) (x : Nat → Int) : 0 ≤ Aok A ok j v x ∧ Aok A ok j v x ≤ 1 := by
  have := hT.A_range j v x
  unfold Aok
  rcases iv_cases (ok j x) with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> constructor <;> grind

theorem Aok_le_Aup (j v : Nat) (x : Nat → Int) : Aok A ok j v x ≤ Aup ν p A ok j v x := by
  unfold Aup; split
  · assumption
  · exact Std.le_refl _

theorem Aup_nn (hT : TestSide ν p A ok Cw) : ∀ j v x, j < 4 → v < 𝐏ₙ →
    0 ≤ Aup ν p A ok j v x ∧ 0 ≤ 1 - Aok A ok j v x := fun j v x _ _ => by
  have a := Aok_range hT j v x
  have := Aok_le_Aup (ν := ν) (p := p) (A := A) (ok := ok) j v x
  constructor <;> grind

theorem Lre_split (v : Nat → Nat) (b : Nat → Bool) (y : Nat → ℝ) :
    Lre (gr.h N) (gr.K N) ν p A v b y = Lr N ν p A (fun _ => 1) v b y ∧
    Lr N ν p A (fun _ => 1) v b y = Lr N ν p A (okAll ok) v b y + Lr N ν p A (fun x => 1 - okAll ok x) v b y := by
  unfold Lre Lr Lw
  constructor
  · simp only [Semiring.one_mul]
  · rw [← mean_block.add]; congr 1; funext x; grind

theorem Lok_le_Lup (hT : TestSide ν p A ok Cw) {v : Nat → Nat} (hv : Noise.InRange 𝐏ₙ 4 v) (b : Nat → Bool) (y : Nat → ℝ) :
    Lr N ν p A (okAll ok) v b y ≤ Lup N ν p A ok v b y := by
  have hp := pr_of hT
  unfold Lr Lup Lw
  apply mean_block.mono; intro x
  unfold okAll
  rcases iv_cases (∀ j, j < 4 → ok j x) with ⟨_, e⟩ | ⟨h, e⟩ <;> rw [e]
  · rw [Semiring.zero_mul, Semiring.one_mul]
    exact prodTo_nonneg (fun j hj => fac_nonneg (r := fun j v x => 1 - Aok A ok j v x) hp hv b y x hj
      (Aup_nn hT j _ x hj (hv j hj)))
  · rw [Semiring.one_mul, Semiring.one_mul]
    apply prodTo_le
    · exact fun j hj => fac_nonneg (r := fun j v x => 1 - A j v x) hp hv b y x hj (A_nn hT j _ x hj (hv j hj))
    · intro j hj
      have e : Aok A ok j (v j) x = A j (v j) x := by unfold Aok; rw [iv_true (h j hj), Semiring.one_mul]
      have pr := hp (v j) (hv j hj)
      have le := Aok_le_Aup (ν := ν) (p := p) (A := A) (ok := ok) j (v j) x
      dsimp only
      rw [e] at le ⊢
      split
      · rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
        exact mul_le_right (Std.le_of_lt (Kb_pos (gr.pos N) _ _ _ _))
          (mul_le_right (Noise.inv_nonneg' (Std.le_of_lt pr.1)) le)
      · exact Std.le_refl _

variable {κ τ f r s : ℝ} {PS : PolySide κ τ f r s}

theorem ctr_eq (ν x : Nat → Int) : (fun i => xh x i + 1 * (r2 * dh ν i)) = ctr ν x := by
  funext i; unfold ctr; grind

theorem blur_le (H : At PS N) (hν : Adm ν) (b : Nat → Bool) (x : Nat → Int) (hx : Bdd 𝐧 381207552 x) :
    EA (gr.h N) (gr.K N) 𝐧 (fun k => 1 * prodTo 4 (fun j =>
      if b j then Kb (gr.h N) (gr.K N) j (pt (gr.h N) k) (ctr ν x) else 1)) ≤ 1 := by
  have := (H.mass ν b x 1 hν hx (Or.inr rfl)).2
  rw [ctr_eq, E_def] at this
  simpa only [Semiring.one_mul] using this

theorem mass_Lup (H : At PS N) (hν : Adm ν) (hT : TestSide ν p A ok Cw) :
    Epat p (fun v b => EA (gr.h N) (gr.K N) 𝐧 (fun k => 1 * Lup N ν p A ok v b (pt (gr.h N) k))) ≤ 1 + epsW := by
  have a := mass_gen (gr.h N) (gr.K N) ν (pr_of hT) (w := fun _ => 1) (a := Aup ν p A ok)
    (r := fun j v x => 1 - Aok A ok j v x)
    (B := fun j x => 1 + Cwb * exp (173 * tht ν j x) + Cl * exp (-152 * tht ν j x)) (G := fun _ _ => 1) (c := 1)
    (fun _ => by grind) (Aup_nn hT) (by grind) (fun j x hj => by
      have e1 := Std.le_of_lt (exp_pos (173 * tht ν j x))
      have e2 := Std.le_of_lt (exp_pos (-152 * tht ν j x))
      have cl : 0 ≤ Cl := by unfold Cl; grind
      have l := Noise.avg_le (N := 𝐏ₙ) (f := fun v => Aup ν p A ok j v x + (1 - Aok A ok j v x))
        (g := fun v => (1 + Cl * exp (-152 * tht ν j x)) + Cw v * exp (173 * tht ν j x)) (fun v hv => by
          have w := hT.lowW j v x hj hv
          have n1 := mul_nonneg' (hT.Cw_nonneg v) e1
          have n2 := mul_nonneg' cl e2
          unfold Aup; unfold Aok
          split <;> grind)
      rw [Noise.avg_add 𝐏ₙ (fun _ => 1 + Cl * exp (-152 * tht ν j x)), Noise.avg_const (by decide), Noise.avg_mul_right] at l
      have := mul_le_right e1 hT.Cw_avg
      grind) (blur_le H hν)
  have m := hT.mass
  simp only [Semiring.one_mul] at a ⊢
  exact Std.le_trans a m

theorem avg_one (A : Nat → ℝ) : Noise.avg 𝐏ₙ (fun v => A v + (1 - A v)) ≤ 1 := by
  rw [Noise.avg_congr (g := fun _ => 1) (fun v _ => by grind), Noise.avg_const (by decide)]; exact Std.le_refl _

theorem mass_notok (H : At PS N) (hν : Adm ν) (hT : TestSide ν p A ok Cw) :
    Epat p (fun v b => EA (gr.h N) (gr.K N) 𝐧 (fun k => 1 * Lr N ν p A (fun x => 1 - okAll ok x) v b (pt (gr.h N) k))) ≤ e0 := by
  have a := mass_gen (gr.h N) (gr.K N) ν (pr_of hT) (w := fun x => 1 - okAll ok x) (a := A) (r := fun j v x => 1 - A j v x)
    (B := fun _ _ => 1) (G := fun _ _ => 1) (c := 1)
    (fun x => by have := (iv_01 (∀ j, j < 4 → ok j x)).2; unfold okAll; grind) (A_nn hT) (by grind)
    (fun j x _ => avg_one (fun v => A j v x)) (blur_le H hν)
  have c := mean_block.mono (fun x => (1 - okAll ok x) * prodTo 4 (fun _ => (1 : ℝ)))
    (fun x => sumTo 4 (fun j => 1 - iv (ok j x))) (fun x => by
      rw [prodTo_one, Semiring.mul_one]
      have h0 : ∀ j, j < 4 → (0 : ℝ) ≤ 1 - iv (ok j x) := fun j _ => by have := (iv_01 (ok j x)).2; grind
      unfold okAll
      rcases iv_cases (∀ j, j < 4 → ok j x) with ⟨h, e⟩ | ⟨_, e⟩ <;> rw [e]
      · obtain ⟨j, hj⟩ := Classical.not_forall.1 h
        obtain ⟨hj, hn⟩ := Classical.not_imp.1 hj
        have := term_le hj h0
        rw [iv_false hn] at this
        grind
      · have := sumTo_nonneg h0; grind)
  rw [lin_sumTo mean_block.toLinExp] at c
  have d := sumTo_le (n := 4) (g := fun _ => (1 : ℝ) / 2 ^ 300) hT.okmass
  rw [sumTo_const, Noise.cast_lit] at d
  have e : (4 : ℝ) * (1 / 2 ^ 300) ≤ e0 := by unfold e0; grind
  rw [Semiring.one_mul] at a
  exact Std.le_trans a (Std.le_trans c (Std.le_trans d e))

theorem mass_out (H : At PS N) (hν : Adm ν) (hT : TestSide ν p A ok Cw) :
    Epat p (fun v b => EA (gr.h N) (gr.K N) 𝐧 (fun k => (1 - inI N ν b k) * Lr N ν p A (fun _ => 1) v b (pt (gr.h N) k))) ≤ e0 := by
  have M := mean_EA (gr.h N) (gr.K N) 𝐧
  have a := mass_gen (gr.h N) (gr.K N) ν (pr_of hT) (w := fun _ => 1) (a := A) (r := fun j v x => 1 - A j v x)
    (B := fun _ _ => 1) (G := fun b k => 1 - inI N ν b k) (c := e0)
    (fun _ => by grind) (A_nn hT) (Std.le_of_lt e0_pos) (fun j x _ => avg_one (fun v => A j v x)) (fun b x hx => by
      have u := blur_le H hν b x hx
      have l := (H.mass ν b x 1 hν hx (Or.inr rfl)).1
      rw [ctr_eq] at l
      have e := lin_sub M.toLinExp (fun k => 1 * prodTo 4 (fun j =>
        if b j then Kb (gr.h N) (gr.K N) j (pt (gr.h N) k) (ctr ν x) else 1)) (fun k => inI N ν b k * prodTo 4 (fun j =>
        if b j then Kb (gr.h N) (gr.K N) j (pt (gr.h N) k) (ctr ν x) else 1))
      have e' : (fun k => (1 - inI N ν b k) * prodTo 4 (fun j =>
          if b j then Kb (gr.h N) (gr.K N) j (pt (gr.h N) k) (ctr ν x) else 1))
          = fun k => 1 * prodTo 4 (fun j => if b j then Kb (gr.h N) (gr.K N) j (pt (gr.h N) k) (ctr ν x) else 1)
            - inI N ν b k * prodTo 4 (fun j => if b j then Kb (gr.h N) (gr.K N) j (pt (gr.h N) k) (ctr ν x) else 1) := by
        funext k; grind
      rw [e', e]; grind)
  simp only [prodTo_one, Semiring.one_mul] at a
  rw [mean_block.const, Semiring.mul_one] at a
  exact a

theorem fin_step {a w y z1 z2 q : ℝ} (c : y ≤ z2) (d : a * q ≤ a * z1) : w + (y + -a * z1) ≤ w + (z2 - a * q) := by
  have e : -a * z1 = -(a * z1) := by grind
  rw [e]
  generalize a * q = u at *
  generalize a * z1 = u' at *
  grind

theorem at_bound (H : At PS N) (hκ0 : 1 / 2 ^ 20 ≤ κ) (hκ : κ ≤ 1 / 256) (hf : 0 ≤ f) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    GridBound (delG τ) (RG κ τ f r s) N := by
  intro ν p A ok Cw hν hT
  have M := mean_EA (gr.h N) (gr.K N) 𝐧
  have hp := pr_of hT
  have gd : ∀ b k, (inI N ν b k * gg PS N ν b k = 0) ∨ (inI N ν b k = 1 ∧ gg PS N ν b k = 1 ∧
      g0 PS N b (sub ν b (pt (gr.h N) k)) ∧ g0 PS N b (pt (gr.h N) k)) := fun b k => by
    unfold gg
    rcases inI_01 N ν b k with e | e <;> rcases iv_cases (g0 PS N b (sub ν b (pt (gr.h N) k))) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
      rcases iv_cases (g0 PS N b (pt (gr.h N) k)) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e, e1, e2]
    any_goals (left; grind)
    exact Or.inr ⟨rfl, by grind, h1, h2⟩
  have gg01 : ∀ b k, 0 ≤ gg PS N ν b k ∧ gg PS N ν b k ≤ 1 := fun b k => by
    unfold gg
    rcases iv_cases (g0 PS N b (sub ν b (pt (gr.h N) k))) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rcases iv_cases (g0 PS N b (pt (gr.h N) k)) with ⟨_, e2⟩ | ⟨_, e2⟩ <;> rw [e1, e2] <;> constructor <;> grind
  have ok0 : ∀ x, 0 ≤ okAll ok x ∧ 0 ≤ 1 - okAll ok x := fun x => by
    have := iv_01 (∀ j, j < 4 → ok j x); unfold okAll; constructor <;> grind
  have lok : ∀ v b y, Noise.InRange 𝐏ₙ 4 v → 0 ≤ Lr N ν p A (okAll ok) v b y := fun v b y hv =>
    Lw_nonneg hp (fun x => (ok0 x).1) (A_nn hT) hv b y
  have lno : ∀ v b y, Noise.InRange 𝐏ₙ 4 v → 0 ≤ Lr N ν p A (fun x => 1 - okAll ok x) v b y := fun v b y hv =>
    Lw_nonneg hp (fun x => (ok0 x).2) (A_nn hT) hv b y
  refine ⟨fun v b k => iv (Noise.InRange 𝐏ₙ 4 v) * (inI N ν b k * gg PS N ν b k * Lr N ν p A (okAll ok) v b (pt (gr.h N) k)),
    fun v b k => ?_, fun v b k hv => ?_, ?_, fun e => ?_⟩
  · dsimp only
    rcases iv_cases (Noise.InRange 𝐏ₙ 4 v) with ⟨_, e⟩ | ⟨hv, e⟩ <;> rw [e]
    · rw [Semiring.zero_mul]; exact Std.le_refl _
    · have := lok v b (pt (gr.h N) k) hv
      rcases gd b k with e | ⟨e1, e2, _⟩
      · rw [e]; grind
      · rw [e1, e2]; grind
  · have a := lok v b (pt (gr.h N) k) hv
    have c := lno v b (pt (gr.h N) k) hv
    have d := Lre_split (N := N) (ν := ν) (p := p) (A := A) (ok := ok) v b (pt (gr.h N) k)
    dsimp only
    rw [iv_true hv]
    rcases gd b k with e | ⟨e1, e2, _⟩
    · rw [e]; grind
    · rw [e1, e2]; grind
  · have a := Epat_mono hp (F := fun v b => EA (gr.h N) (gr.K N) 𝐧 (fun k => Lre (gr.h N) (gr.K N) ν p A v b (pt (gr.h N) k)
        - iv (Noise.InRange 𝐏ₙ 4 v) * (inI N ν b k * gg PS N ν b k * Lr N ν p A (okAll ok) v b (pt (gr.h N) k))))
      (G := fun v b => EA (gr.h N) (gr.K N) 𝐧 (fun k => 1 * Lr N ν p A (fun x => 1 - okAll ok x) v b (pt (gr.h N) k))
        + (EA (gr.h N) (gr.K N) 𝐧 (fun k => (1 - inI N ν b k) * Lr N ν p A (fun _ => 1) v b (pt (gr.h N) k))
          + (10 * τ + 4 * e0))) (fun v b hv => by
        have c := H.P_bad hν b hκ hT hv
        have d := M.mono (fun k => Lre (gr.h N) (gr.K N) ν p A v b (pt (gr.h N) k)
            - iv (Noise.InRange 𝐏ₙ 4 v) * (inI N ν b k * gg PS N ν b k * Lr N ν p A (okAll ok) v b (pt (gr.h N) k)))
          (fun k => 1 * Lr N ν p A (fun x => 1 - okAll ok x) v b (pt (gr.h N) k)
            + ((1 - inI N ν b k) * Lr N ν p A (fun _ => 1) v b (pt (gr.h N) k)
              + inI N ν b k * (1 - gg PS N ν b k) * Lup N ν p A ok v b (pt (gr.h N) k))) (fun k => by
            have a1 := lok v b (pt (gr.h N) k) hv
            have a2 := lno v b (pt (gr.h N) k) hv
            have a3 := Lre_split (N := N) (ν := ν) (p := p) (A := A) (ok := ok) v b (pt (gr.h N) k)
            have a4 := mul_le_left (c := 1 - gg PS N ν b k) (by have := (gg01 b k).2; grind)
              (Lok_le_Lup (N := N) hT hv b (pt (gr.h N) k))
            rw [iv_true hv]
            rcases inI_01 N ν b k with e | e <;> rw [e] <;> grind)
        rw [M.add, M.add] at d
        grind)
    rw [Epat_add, Epat_add, Epat_const] at a
    have c := mass_notok H hν hT
    have d := mass_out H hν hT
    have e1 : (1 : ℝ) / 2 ^ 270 = 1024 * e0 := by unfold e0; grind
    have := e0_pos
    unfold delG; rw [e1]
    generalize e0 = ε at *
    grind
  · have e0' := Noise.cast_nonneg (K := ℝ) e
    have κ0 : 0 ≤ κ := by grind
    have C0 : 0 ≤ ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 * (1 + 202 / 100 * κ + 3 / 10 ^ 12) ^ e * (1 + 2 * κ) := by
      have a := mul_nonneg' (a := (e : ℝ) + 2) (b := (e : ℝ) + 1) (by grind) (by grind)
      exact mul_nonneg' (mul_nonneg' (by grind) (pow_nonneg' (by grind) e)) (by grind)
    have pt0 := @renyi_pt
    generalize hC : ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 * (1 + 202 / 100 * κ + 3 / 10 ^ 12) ^ e * (1 + 2 * κ) = C at C0
    have a := Epat_mono hp (F := fun v b => EA (gr.h N) (gr.K N) 𝐧 (fun k => (iv (Noise.InRange 𝐏ₙ 4 v) *
        (inI N ν b k * gg PS N ν b k * Lr N ν p A (okAll ok) v b (pt (gr.h N) k))) ^ (e + 2)
          / L0 (gr.h N) (gr.K N) b (pt (gr.h N) k) ^ (e + 1)))
      (G := fun v b => ((e : ℝ) + 2) * EA (gr.h N) (gr.K N) 𝐧 (fun k => 1 * Lup N ν p A ok v b (pt (gr.h N) k))
        + (C * (UG f r s * UG f r s) - ((e : ℝ) + 1) * (1 - (10 * τ + 1 / 2 ^ 269)))) (fun v b hv => by
        have c := mul_le_left C0 (H.u_sq hν b hT hv hκ hf hr hs)
        have d := mul_le_left (c := (e : ℝ) + 1) (by grind) (H.Q_good hν b hκ)
        have m := M.mono (fun k => (iv (Noise.InRange 𝐏ₙ 4 v) *
            (inI N ν b k * gg PS N ν b k * Lr N ν p A (okAll ok) v b (pt (gr.h N) k))) ^ (e + 2)
              / L0 (gr.h N) (gr.K N) b (pt (gr.h N) k) ^ (e + 1))
          (fun k => ((e : ℝ) + 2) * (1 * Lup N ν p A ok v b (pt (gr.h N) k))
            + (C * (inI N ν b k * gg PS N ν b k *
              ((Lup N ν p A ok v b (pt (gr.h N) k) - L0 (gr.h N) (gr.K N) b (pt (gr.h N) k))
                * (Lup N ν p A ok v b (pt (gr.h N) k) - L0 (gr.h N) (gr.K N) b (pt (gr.h N) k))))
              + -((e : ℝ) + 1) * (inI N ν b k * gg PS N ν b k * L0 (gr.h N) (gr.K N) b (pt (gr.h N) k)))) (fun k => by
            have a1 := lok v b (pt (gr.h N) k) hv
            have a4 := Lok_le_Lup (N := N) hT hv b (pt (gr.h N) k)
            rw [iv_true hv]
            rcases gd b k with e1 | ⟨e1, e2, g1, g2⟩
            · have := mul_nonneg' (a := (e : ℝ) + 2) (by grind) (Std.le_trans a1 a4)
              rw [e1, Semiring.zero_mul, Semiring.mul_zero, Semiring.pow_succ, Semiring.mul_zero, Field.div_eq_mul_inv,
                Semiring.zero_mul]
              grind
            · have u := H.u_sup hν b hT hv g1 g2
              have w := pt0 e a1 a4 hκ0 hκ u.1 u.2
              rw [hC] at w
              rw [e1, e2]
              simp only [Semiring.one_mul]
              generalize Lr N ν p A (okAll ok) v b (pt (gr.h N) k) ^ (e + 2)
                / L0 (gr.h N) (gr.K N) b (pt (gr.h N) k) ^ (e + 1) = z at *
              grind)
        rw [M.add, M.add, M.smul ((e : ℝ) + 2), M.smul C, M.smul (-((e : ℝ) + 1))] at m
        exact Std.le_trans m (fin_step c d))
    rw [Epat_add, Epat_smul, Epat_const] at a
    have c := mul_le_left (c := (e : ℝ) + 2) (by grind) (mass_Lup H hν hT)
    have t0 := (H.pcs (fun _ => false)).tau_nonneg
    have z0 : (0 : ℝ) ≤ 1 / 2 ^ 269 := by grind
    refine Std.le_trans a ?_
    unfold RG
    have e3 : ((e : ℝ) + 2) * ((e : ℝ) + 1) / 2 * (1 + 202 / 100 * κ + 3 / 10 ^ 12) ^ e * (UG f r s * UG f r s) * (1 + 2 * κ)
        = C * (UG f r s * UG f r s) := by rw [← hC]; grind
    rw [e3]
    generalize (1 : ℝ) / 2 ^ 269 = z at *
    generalize C * (UG f r s * UG f r s) = w at *
    grind

end Asm

theorem grid_bound {κ τ f r s : ℝ} (PS : PolySide κ τ f r s) (hκ0 : 1 / 2 ^ 20 ≤ κ) (hκ : κ ≤ 1 / 256) (_hτ : τ ≤ 1 / 2 ^ 100)
    (hf : 0 ≤ f) (hr : 0 ≤ r) (hs : 0 ≤ s) : Ev (GridBound (delG τ) (RG κ τ f r s)) :=
  (Asm.ev_at PS).mono (fun _ H => Asm.at_bound H hκ0 hκ hf hr hs)

end Rej
