import QuantumJoin.KeyLedgerSystem
import QuantumEngine.LateReadSingleInstances
/-! Theorems A2 and K3(a) on the built ledger: by Theorem D, and by Theorem K1 on the flat energy. -/
open Finset hiding dens
open Classical
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace LedgerJoin.KeyRoute
open QuantumRewinding QueryEngine FlatLedger.Par FlatLedger.Par.Key FlatLedger.Gate.OneCallLayout
section seek
variable [CmWidth] {σ : Sig} {M : Data σ} {Z : Side} {S0 : KeyCall (par Z)} (L : Led M Z S0) {j m' : ℕ} (hj : tq (Bv 256) j ^ 2 ≤ 1)
  (hm : (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2)
include hm in
theorem pos_of_card : 0 < m' := Nat.pos_of_ne_zero fun z => by
  have : (0 : ℝ) < Fintype.card (Bv 256) := Nat.cast_pos.2 Fintype.card_pos
  rw [z, Nat.cast_zero] at hm; linarith
/-- Seek raises the flag; a witness gives a collision by its own calls, or by a second key that Seek′ finds. -/
def Led.seek : Decider ℂ M (Bv 256 × Bool) := L.keys.seek hj (pos_of_card hm)
  (fun u w => (TapeTheorems.search M.hw (((L.wit u.2.2 u.2.1 w).calls (L.lbl u.2.2 u.2.1).x.f ++ (L.lbl u.2.2 u.2.1).calls).map
    fun c => L.put (enc Z.pid c))).getD (u.2.1, u.2.1)) fun u y => L.put (stIn y (L.lbl u.2.2 u.2.1).q.ν)
theorem Led.seek_W (P : Ops M) (φ : σ.Hs) : Inst.WD ⟨M, P, φ⟩ (L.seek hj hm) := by
  refine (L.keys.seek_spec hj _ _ _ P φ).2.2 hm (fun u y y' a b ne => ?_) fun u w o s r nv => ?_
  · have l : ∀ y ν, L.str (L.put (stIn y ν)) = stIn y ν := fun y ν => L.put_str _ (by rw [stIn, str_len]; norm_num)
    obtain ⟨c, d⟩ := L.twin a b ne
    exact ⟨fun e => c (by rw [← l y, ← l y']; exact congrArg L.str e), by simp only [L.h, l, d]⟩
  · obtain ⟨b, -, hb⟩ := pj_support o
    have := Led.WK (I := ⟨M, P, φ⟩) L u o s b w hb.1 r nv
    rw [L.brk] at this
    rw [← L.hw]; exact this
/-- What the decider's program can output. -/
theorem Led.seek_out (u w k) : (∃ y, ((L.seek hj hm).brk u w).out k = (L.put (stIn y (L.lbl u.2.2 u.2.1).q.ν),
    L.put (stIn (L.ky w) (L.lbl u.2.2 u.2.1).q.ν))) ∨ ((L.seek hj hm).brk u w).out k = (TapeTheorems.search M.hw
      (((L.wit u.2.2 u.2.1 w).calls (L.lbl u.2.2 u.2.1).x.f ++ (L.lbl u.2.2 u.2.1).calls).map fun c => L.put (enc Z.pid c))).getD (u.2.1, u.2.1) := by
  generalize e : (L.seek hj hm).brk u w = p at k
  simp only [Led.seek, KeyD.seek] at e
  split_ifs at e <;> subst e
  exacts [.inl ⟨_, rfl⟩, .inr rfl]
end seek
/-- γ_i. -/
def gam (x l ε : ℝ) : ℝ := 1 + √(x * ε / (1 + l))
/-- The free parameters of the flat energy, as in Section S13: errors ε_i, densities den_i = 2^(−b_i), stiffness x,
round error e, cb ≥ γ_i, the parameters P of Fill and Q of Cut and Amp, and Amp's target y. -/
structure Energy (ε den : ℕ → ℝ) (r ℓ t : ℕ) (y x e cb : ℝ) (P : UP) (Q : EU) : Prop where
  x0 : 0 < x
  ε0 : ∀ i ≤ r, 0 < ε i
  err : ∀ i ≤ r, den i * (√(ε i) + √((1 + Q.lam) / x)) ^ 2 ≤ e
  low : ∀ i ≤ r, e / (den i * gam x Q.lam (ε i)) ≤ 1 / 2 ^ 20
  max : ∀ i ≤ r, gam x Q.lam (ε i) ≤ cb
  top : ∀ i ≤ r, x + 4 + √(x * ε i * (1 + Q.lam)) ≤ P.ν
  floor : 0 ≤ P.e0 ∧ P.e0 ≤ 1
  fill : P.Hyp
  places : (ℓ : ℝ) ≤ P.ℓ
  cut : Q.Hyp P
  δ1 : Q.δ < 1
  margin : 0 < Q.c0 P t
  tries : 1 ≤ Q.C
  amp : (4 * Q.m ^ 2 - 1) / (3 * y) ≤ (1 / 4 : ℝ)
theorem Energy.weights {ε den : ℕ → ℝ} {r ℓ t y x e cb P Q} (E : Energy ε den r ℓ t y x e cb P Q) : ∀ i ≤ r, 1 < gam x Q.lam (ε i) ∧
    1 + x * ε i / (gam x Q.lam (ε i) - 1) = 1 + √(x * ε i * (1 + Q.lam)) ∧
    gam x Q.lam (ε i) * (1 + √(x * ε i * (1 + Q.lam)) + Q.lam) / x = (√(ε i) + √((1 + Q.lam) / x)) ^ 2 := fun i hi => by
  have l0 := E.cut.lam
  have p := mul_pos E.x0 (E.ε0 i hi)
  have q : x * ε i / (gam x Q.lam (ε i) - 1) = √(x * ε i * (1 + Q.lam)) := by
    rw [gam, add_sub_cancel_left, div_eq_iff (Real.sqrt_pos.2 (by positivity)).ne', ← Real.sqrt_mul (by positivity),
      show x * ε i * (1 + Q.lam) * (x * ε i / (1 + Q.lam)) = (x * ε i) ^ 2 by field_simp, Real.sqrt_sq p.le]
  obtain ⟨a, b⟩ := weightsU (x := 0) E.x0 (E.ε0 i hi) l0 (rfl : gam x Q.lam (ε i) = _) rfl
  rw [zero_div, zero_div, add_zero, add_zero, q] at b
  exact ⟨a, by rw [q], b⟩
/-- What a read in round io adds, for symbols in a field of size c and N labels. -/
structure Extra (ε den : ℕ → ℝ) (io c N : ℕ) (y x e : ℝ) (P : UP) (Q : EU) : Prop where
  err : den io * ((√(ε io) + √((1 + Q.lam) / x)) ^ 2 + 1 / x) ≤ e
  top : x + 5 + √(x * ε io * (1 + Q.lam)) ≤ P.ν
  field : 4 / (c : ℝ) ≤ P.e0
  target : N * (1 + Q.e / Q.lam) ≤ y
/-- Bounds on the gaps of the entry games and of Fill, and on the success of Find. -/
structure Games {σ : Sig} {Key An : Type} [Fintype Key] [Fintype An] (π : Key → ℝ) (ν : NumU) (I : Key → One σ)
    (D : ∀ κ, Decider ℂ (I κ).M An) : Prop where
  entry : AdvIn π (fun κ => (I κ).inst) ν.cm ν.r ν.n ν.Cd ν.Ch
  fill : |∑ κ, π κ * (grid ν.P.J ν.lb (((I κ).engK ν.r).gameV ν.P
    (((I κ).engK ν.r).priorF ((I κ).inst.dc (D κ)) ν.P ν.Q ν.n))).diff 1| ≤ ν.Cf
  find : ∑ κ, π κ * (((I κ).engK ν.r).findF ((I κ).inst.dc (D κ)) ν.P ν.Q ν.n).pr ((I κ).M.Coll (I κ).M.h) 1 ≤ ν.Xc
/-- Turns and bounds on the success of the four finders of Lev. -/
structure LevPar where
  k0 : Bv 256
  (m1 m2 m3 m4 m5 a c : ℕ)
  (x1 x2 x3 x4 : ℝ)
/-- Lev. -/
def LevPar.value (v : LevPar) (N N' : ℕ) : ℝ :=
  Lv (16 * N) v.m1 v.x1 + Lv (2 * N') v.m2 v.x2 + min (Lv (N ^ 2 / 2) v.m3 v.x3) (Lv (4 * (v.a + 1 : ℕ)) v.m4 v.x4)
variable {W X Y Pl Ty Bl Fo Lk Oth K Rs Key : Type} {k m r ℓ t N N' lb : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [LinearOrder X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs]
  [Nonempty Rs] [Fintype Key] {pl : X → Pl} [CmWidth] {Zs : Key → Side} {Sκ : ∀ κ, KeyCall (par (Zs κ))} [NeZero N] [NeZero N'] [Nonempty (Pair N)]
structure Run.Finders {Pt : Type} [Fintype Pt] [DecidableEq Pt] (π : Key → ℝ) {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {Γ β}
    {S : ∀ κ, Seal (𝒯 κ) pl Γ β} (R : Run S Sκ N N') (j m' : ℕ) (v : LevPar) : Prop where
  twin : R.Twin π v.k0 m' v.m1 v.x1
  x2 : R.X2 π v.k0 j v.m2 v.x2
  x1 : R.X1 π v.k0 j v.m3 v.x3
  ac : N ≤ (v.a + 1) * v.c
  m5 : (N : ℝ) ≤ 2 * v.m5 ^ 2
  x1' : R.X1' π v.k0 j v.m5 (v.a + 1) v.c v.m4 v.x4
namespace Ledger
variable [Fintype Bl] [Fintype Fo] [Fintype Lk] [Fintype Oth] [DecidableEq (Point N r Y Fo Lk Oth)] {π : Key → ℝ}
  (T : ∀ κ, Ledger (Zs κ) (Sκ κ) Ty Bl Fo Lk K Rs k m r ℓ t) (C : ZidChain pl Y Bl N) (out : ∀ κ, W → Output (Zs κ) N r Bl Lk Y)
  (bd : Key → Point N r Y Fo Lk Oth → B2 W X Y (Point N r Y Fo Lk Oth) (Vl K k Rs) → Body (Str m) (Fin ℓ) (lb + 1))
  {𝒯 : Key → Two W X Y (Point N r Y Fo Lk Oth) (Vl K k Rs)} {Γ : ℕ} {β β' : Bg} (f : ∀ κ, (𝒯 κ).Fl β.d)
  (ε den : ℕ → ℝ) (x e : ℝ) (P : UP) (Q : EU)
/-- The decider's program outputs no collision if keys are bound and the witness's calls do not collide. -/
theorem seek_quiet (κ : Key) (c : (T κ).Correct) {j m'} (hj hm) (u) (w : (par (Zs κ)).Wit × Bv 256) (k)
    (a : ∀ y y' ν, (Zs κ).H (put (m := m) (stIn y ν)).1 = (Zs κ).H (put (m := m) (stIn y' ν)).1 → y = y')
    (b : TapeTheorems.search (fun s : Str m => (Zs κ).H s.1) ((w.1.calls ((T κ).lbl u.2.2 u.2.1).x.f ++ ((T κ).lbl u.2.2 u.2.1).calls).map
      fun c => put (enc (Zs κ).pid c)) = none) : ¬ ((T κ).sys C (out κ) (bd κ)).data.Coll ((T κ).sys C (out κ) (bd κ)).data.h
      (((((T κ).led C (out κ) (bd κ) c).seek (j := j) (m' := m') hj hm).brk u w).out k) := by
  rcases Led.seek_out _ hj hm u w k with ⟨y', o⟩ | o <;> rw [o]
  · exact fun ⟨n, e⟩ => n (congrArg (fun y => put (stIn y _)) (a _ _ _ e))
  · exact fun ⟨n, _⟩ => n ((congrArg (fun y : Option (_ × _) => (y.getD (u.2.1, u.2.1)).1 = (y.getD (u.2.1, u.2.1)).2) b).mpr rfl)
/-- The flat energy on the system. -/
def energy (κ : Key) := (((T κ).sys C (out κ) (bd κ)).use (f κ) 1 (fun i => e / (den i * gam x Q.lam (ε i))) False).one x P.e0 Q.lam
  (fun _ i => gam x Q.lam (ε (min i r))) fun _ i => 1 + √(x * ε (min i r) * (1 + Q.lam))
/-- The use for Theorem D. -/
abbrev nested (τ : ℕ → ℝ) (κ : Key) := ((T κ).sys C (out κ) (bd κ)).use (f κ) 1 τ False
variable (r t N lb) in
def num (Cd Ch Cf Xc : ℝ) : NumU := ⟨r + 1, N, t, lb + 1, fun i => gam x Q.lam (ε (min i r)), P, Q, Cd, Ch, Cf, Xc, 0, 0⟩
variable {T C out bd f ε den x e P Q} (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1) (c : ∀ κ, (T κ).Correct)
  (hε : ∀ κ ty, ∀ i ≤ r, ((T κ).A.iop ty).ε i ≤ ε i) (B : ∀ κ, Compiled.Bud N (f κ)) {Pf : ∀ κ, Seal (𝒯 κ) pl Γ β'} {ϵ : ℝ}
  (blk : ∀ κ, ((T κ).block C (out κ) (bd κ) N' (Pf κ)).Ok ϵ) {j m' : ℕ} (hj : tq (Bv 256) j ^ 2 ≤ 1)
  (hm : (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2) {v : LevPar} (F : (run T C out bd N' Pf).Finders π j m' v)
include hε in
theorem energy_ok (hd : ∀ κ, ∀ i ≤ r, dens (T κ).A.ok i = den i) {y cb : ℝ} (E : Energy ε den r ℓ t y x e cb P Q) (κ : Key) :
    (energy T C out bd f ε den x e P Q κ).Ok (r + 1) N t (lb + 1) (fun i => gam x Q.lam (ε (min i r))) P :=
  have l0 := E.cut.lam
  have w := E.weights
  have d0 : ∀ i ≤ r, 0 < den i := fun i hi => hd κ i hi ▸ div_pos (Nat.cast_pos.2 ((T κ).A.ok_ne i).card_pos) (Nat.cast_pos.2 Fintype.card_pos)
  ((T κ).sys C (out κ) (bd κ)).one_ok (f := f κ) (hε κ) (ψ := 1) (τ := fun i => e / (den i * gam x Q.lam (ε i)))
    (G := fun i => 1 + √(x * ε i * (1 + Q.lam))) E.x0 l0.le E.floor.1 (fun i hi => (w i hi).1) (fun i hi => (w i hi).2.1.le)
    (fun i hi => ⟨by
      have a := E.err i hi
      have g := one_pos.trans (w i hi).1
      have := d0 i hi
      have := E.x0
      rw [← (w i hi).2.2, ← mul_div_assoc, div_le_iff₀ E.x0] at a
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith, E.low i hi⟩) (fun _ => rfl) E.fill
    (fun i hi => by linarith [E.top i hi, E.floor.2]) E.places
include hε in
theorem flat_programs (hd : ∀ κ, ∀ i ≤ r, dens (T κ).A.ok i = den i) {y cb : ℝ} (E : Energy ε den r ℓ t y x e cb P Q) (κ : Key) :
    let I := energy T C out bd f ε den x e P Q κ
    let D := I.inst.dc (((T κ).led C (out κ) (bd κ) (c κ)).seek hj hm)
    (I.inst.P.entryD (fun i => gam x Q.lam (ε (min i r))) (r + 1) N).Valid I.M.hd ∧
    (I.inst.P.entryH (fun i => gam x Q.lam (ε (min i r))) (r + 1) N).Valid I.M.h ∧
    (grid P.J (lb + 1) ((I.engK (r + 1)).gameV P ((I.engK (r + 1)).priorF D P Q N))).Valid I.M.h ∧
    ∀ z, ((I.engK (r + 1)).findF D P Q N).wt z ≤ ‖z‖ ^ 2 := by
  intro I D
  have o := energy_ok (N := N) (C := C) (out := out) (bd := bd) (f := f) hε hd E κ
  have a := Eng.priorF_le (M := I.engK (r + 1)) D (Nat.cast_pos.2 (NeZero.pos N)) o.wt o.engK E.cut
  have b := (o.programs E.cut (NeZero.pos N)).1
  exact ⟨b.1, b.2, grid_valid (o.engK.valid fun z => (a z).1), fun z => (a z).2⟩
include π0 π1 hε B blk F
theorem flat_bound (hd : ∀ κ, ∀ i ≤ r, dens (T κ).A.ok i = den i) {cb : ℝ} (E : Energy ε den r ℓ t N x e cb P Q) {Cd Ch Cf Xc : ℝ}
    (G : Games π (num r t N lb ε x P Q Cd Ch Cf Xc) (energy T C out bd f ε den x e P Q)
      fun κ => ((T κ).led C (out κ) (bd κ) (c κ)).seek hj hm) :
    ∑ κ, π κ * (𝒯 κ).Pr (fun w g => ((T κ).Native C N' ((Pf κ).log w) (out κ w) g ∧ (Pf κ).acc w g) ∧ (T κ).Wins (out κ w)) ≤
      LedgerJoin.Run.pr π 𝒯 (fun κ b => Col (fm (Zs κ)) (par (Zs κ)).bits ((T κ).kv (out κ) (bd κ) b).V.short) + kap β' Γ (Fintype.card Y) ϵ +
      ((num r t N lb ε x P Q Cd Ch Cf Xc).main (1.0274 * (β.Lam ^ 2 * e + cb * β.res 1 (Fintype.card Y))) +
        (num r t N lb ε x P Q Cd Ch Cf Xc).pk N + v.value N N') := by
  obtain ⟨κ0⟩ : Nonempty Key := by_contra fun c => by rw [not_nonempty_iff] at c; simp at π1
  have l0 := E.cut.lam
  have d0 : ∀ i ≤ r, 0 < den i := fun i hi => hd κ0 i hi ▸ div_pos (Nat.cast_pos.2 ((T κ0).A.ok_ne i).card_pos) (Nat.cast_pos.2 Fintype.card_pos)
  have w := E.weights
  have e0 : 0 ≤ e := le_trans (mul_nonneg (d0 0 r.zero_le).le (sq_nonneg _)) (E.err 0 r.zero_le)
  have o := energy_ok (N := N) (C := C) (out := out) (bd := bd) (f := f) hε hd E
  have p := fun κ => (((T κ).sys C (out κ) (bd κ)).pay (B κ) 1 (fun i => e / (den i * gam x Q.lam (ε i))) False
    (α := fun i => gam x Q.lam (ε i)) e0 ((one_pos.trans (w 0 r.zero_le).1).le.trans (E.max 0 r.zero_le)) (fun i hi => by
      have := (one_pos.trans (w i hi).1).ne'
      have := (d0 i hi).ne'
      rw [hd κ i hi]; exact le_of_eq (by field_simp)) E.max).f1_pay_bound (o κ)
  have h : FlatD π (num r t N lb ε x P Q Cd Ch Cf Xc) N (energy T C out bd f ε den x e P Q) _ :=
    ⟨o, fun _ => not_false, fun _ => rfl, fun κ => Led.seek_W _ hj hm _ _, NeZero.pos N, E.cut, E.δ1, E.margin, E.tries, le_rfl, E.amp,
      G.fill, G.find⟩
  obtain ⟨Φ, fit⟩ := One.fit (r := r + 1) (t := t) (o κ0).cm0 E.fill
  have g := gam_mean (fun κ => fit _ _ _ (o κ)) π0 π1 (NeZero.pos N) p G.entry
  have := Run.win_bound π0 π1 blk (all T C out bd N' Pf c) (p := _) (le_trans (LedgerJoin.Run.pr_mono π0 fun κ b ⟨u, a, b⟩ =>
    ⟨u, (KeyD.seek_spec _ hj _ _ _ (energy T C out bd f ε den x e P Q κ).ops (𝒯 κ).comp.φ).1 u a, b⟩) ((h.bound π0 π1).trans
      (add_le_add (div_le_div_of_nonneg_right (b := 1.002 * _ + 0) (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left g
        (by norm_num)) le_rfl)) E.cut.e0.le) le_rfl))) hj hm F.twin F.x2 F.x1 F.ac F.m5 F.x1'
  · exact this.trans_eq (by rw [LevPar.value]; simp only [add_assoc]; rfl)
  · rw [add_zero, mul_sum]
    refine sum_le_sum fun κ _ => ?_
    rw [mul_left_comm]
    have z : ∀ Θ, 0 ≤ (energy T C out bd f ε den x e P Q κ).part Θ := fun Θ => sum_nonneg fun u _ => by
      split_ifs; exacts [mul_nonneg (by norm_num) (((o κ).ops.Fs_pos u).nonneg _), le_rfl]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (z _)).trans (One.part_add _ _).le) (π0 κ)
include hj hm in
theorem nested_bound {τ γ : ℕ → ℝ} {cb : ℝ} {Φ : FPar} {a : ℕ} {Cd Ch Cf Xc : ℝ} (τ0 : ∀ i ≤ r, 0 < τ i)
    (hγ : ∀ i ≤ r, 1 + ε i / τ i ≤ γ i) (he : ∀ κ, ∀ i ≤ r, γ i * (τ i * dens (T κ).A.ok i) ≤ e) (hc : ∀ i ≤ r, γ i ≤ cb)
    (fp : FillPar Φ.ν Φ.ζ Φ.N Φ.N' Φ.J Φ.n Φ.C) (ν : ∑ i ∈ range (r + 1), γ (min i r) ≤ Φ.ν) (hℓ : (ℓ : ℝ) ≤ Φ.N) (ht : (t : ℝ) ≤ Φ.N')
    (ζ1 : Φ.ζ < 1) (a0 : 0 < a) (a1 : (4 * a ^ 2 - 1) / (3 * N) ≤ (1 / 4 : ℝ))
    (entry : AdvIn π (fun κ => (nested T C out bd f τ κ).inst) (fun i => γ (min i r)) (r + 1) N Cd Ch)
    (games : AdvK π (fun κ => (nested T C out bd f τ κ).inst) (fun κ => ((T κ).led C (out κ) (bd κ) (c κ)).keys) Φ N (lb + 1) j a m' Cf Xc) :
    ∑ κ, π κ * (𝒯 κ).Pr (fun w g => ((T κ).Native C N' ((Pf κ).log w) (out κ w) g ∧ (Pf κ).acc w g) ∧ (T κ).Wins (out κ w)) ≤
      LedgerJoin.Run.pr π 𝒯 (fun κ b => Col (fm (Zs κ)) (par (Zs κ)).bits ((T κ).kv (out κ) (bd κ) b).V.short) + kap β' Γ (Fintype.card Y) ϵ +
      (NumK.bound ⟨β, 1, r + 1, N, t, lb + 1, j, a, m', e, cb, Cd, Ch, Cf, Xc, fun i => γ (min i r), Φ⟩ (Fintype.card Y) + v.value N N') :=
  (Run.win_bound_form (ν := ⟨β, 1, r + 1, N, t, lb + 1, j, a, m', e, cb, Cd, Ch, Cf, Xc, fun i => γ (min i r), Φ⟩) π0 π1 blk
    ⟨fun κ => ((T κ).sys C (out κ) (bd κ)).use_ok (hε κ) (B κ) τ0 (by simpa using hγ) (he κ) hc False.elim (fun _ _ => rfl) le_rfl fp
      (by simpa using ν) hℓ ht, fun _ => not_false, NeZero.pos N, ζ1, hj, a0, hm, a1, entry, games⟩
    (all T C out bd N' Pf c) F.twin F.x2 F.x1 F.ac F.m5 F.x1').trans_eq (by rw [LevPar.value]; simp only [add_assoc]; rfl)
omit π0 π1 hε B blk F
variable (T C out bd f ε den x e P Q) (ψ : AddChar K ℂ) (io : ℕ)
/-- The flat energy with a read in round io. -/
def energyR (κ : Key) := (((T κ).sys C (out κ) (bd κ)).use (f κ) ψ (fun i => e / (den i * gam x Q.lam (ε i))) False).one x P.e0 Q.lam
  (fun _ i => gam x Q.lam (ε (min i r))) fun _ i => 1 + √(x * ε (min i r) * (1 + Q.lam)) + if min i r = io then 1 / gam x Q.lam (ε io) else 0
/-- A read of the key: (SY°), and a word is valid when the label is unsound or the word is a valid key. -/
structure Reads (κ : Key) (L : Late ((T κ).sys C (out κ) (bd κ)).data) : Prop where
  round : ∀ z, L.io z = io
  sy : L.SY
  valid : ∀ u Ω, Ω ∈ L.valid u ↔ ¬ ((T κ).lbl u.2.2 u.2.1).Sound (fm _) ∨
    ∃ y, (T κ).pack ((T κ).ty ((T κ).parts u.2.2).2.1) y = Ω ∧ ValidKey ((T κ).lbl u.2.2 u.2.1) y
variable {T C out bd f ε den x e P Q ψ io} {L : ∀ κ, Late ((T κ).sys C (out κ) (bd κ)).data} {y cb : ℝ}
  (hd : ∀ κ, ∀ i ≤ r, dens (T κ).A.ok i = den i) (E : Energy ε den r ℓ t y x e cb P Q) (R : Extra ε den io (Fintype.card K) N y x e P Q)
  (hio : io ≤ r) (hψ : ψ ≠ 1) (l : ∀ κ, Reads T C out bd io κ (L κ))
include hε hd E R hio hψ l
theorem read_ok (κ) : Late.OkU (I := energyR T C out bd f ε den x e P Q ψ io κ) (L κ) (r + 1) N t (lb + 1) (fun i => gam x Q.lam (ε (min i r))) P := by
  have l0 := E.cut.lam
  have w := E.weights
  have g : ∀ i ≤ r, 0 < gam x Q.lam (ε i) := fun i hi => one_pos.trans (w i hi).1
  have d0 : ∀ i ≤ r, 0 < den i := fun i hi => hd κ i hi ▸ div_pos (Nat.cast_pos.2 ((T κ).A.ok_ne i).card_pos) (Nat.cast_pos.2 Fintype.card_pos)
  have z : ∀ i, 0 ≤ if i = io then 1 / gam x Q.lam (ε io) else 0 := fun i => by have := g io hio; split_ifs <;> positivity
  refine ⟨((T κ).sys C (out κ) (bd κ)).one_ok (f := f κ) (hε κ) (G := fun i => 1 + √(x * ε i * (1 + Q.lam)) + if i = io then 1 / gam x Q.lam (ε io) else 0)
    E.x0 l0.le E.floor.1 (fun i hi => (w i hi).1) (fun i hi => (w i hi).2.1.le.trans (le_add_of_nonneg_right (z i))) (fun i hi => ⟨?_, E.low i hi⟩)
    (fun _ => rfl) E.fill (fun i hi => ?_) E.places, fun Z i => ?_, (l κ).sy, hψ, R.field⟩
  · have a : den i * ((√(ε i) + √((1 + Q.lam) / x)) ^ 2 + if i = io then 1 / x else 0) ≤ e := by
      split_ifs with c
      exacts [c ▸ R.err, by rw [add_zero]; exact E.err i hi]
    have := g i hi; have := d0 i hi; have := E.x0
    rw [← (w i hi).2.2] at a
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a E.x0.le)
    split_ifs with c
    · subst c; field_simp; ring
    · field_simp; ring
  · split_ifs with c
    · have : 1 / gam x Q.lam (ε io) ≤ 1 := (div_le_one (g io hio)).2 (w io hio).1.le
      subst c; linarith [R.top, E.floor.2]
    · linarith [E.top i hi, E.floor.2]
  · refine add_le_add (le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hε κ _ _ (min_le_right i r)) E.x0.le)
      (sub_pos.2 (w _ (min_le_right i r)).1).le)) (w _ (min_le_right i r)).2.1.le) ?_
    show (if i = (L κ).io Z then 1 / gam x Q.lam (ε (min i r)) else 0) ≤ _
    by_cases c : i = io
    · subst c; rw [if_pos ((l κ).round Z).symm, min_eq_left hio, if_pos rfl]
    · rw [if_neg fun e => c (e.trans ((l κ).round Z))]; exact z _
theorem read_programs (κ) : let I := energyR T C out bd f ε den x e P Q ψ io κ
    let M := Late.eng (I := I) (L κ) (r + 1)
    (I.inst.P.entryD (fun i => gam x Q.lam (ε (min i r))) (r + 1) N).Valid I.M.hd ∧
    (I.inst.P.entryH (fun i => gam x Q.lam (ε (min i r))) (r + 1) N).Valid I.M.h ∧
    (grid P.J (lb + 1) (M.gameV P (M.priorV P Q N))).Valid I.M.h ∧ ∀ z, (M.findV P (M.priorV P Q N)).wt z ≤ ‖z‖ ^ 2 :=
  have o := read_ok (f := f) hε hd E R hio hψ l κ
  have b := (o.ok.programs E.cut (NeZero.pos N)).1
  ⟨b.1, b.2, o.programs E.cut (NeZero.pos N)⟩
include π0 π1 B blk F c hj hm in
theorem read_bound {Cd Ch Cf Xc : ℝ}
    (entry : AdvIn π (fun κ => (energyR T C out bd f ε den x e P Q ψ io κ).inst) (fun i => gam x Q.lam (ε (min i r))) (r + 1) N Cd Ch)
    (fill : |∑ κ, π κ * (grid P.J (lb + 1) ((Late.eng (I := energyR T C out bd f ε den x e P Q ψ io κ) (L κ) (r + 1)).gameV P
      ((Late.eng (I := energyR T C out bd f ε den x e P Q ψ io κ) (L κ) (r + 1)).priorV P Q N))).diff 1| ≤ Cf)
    (find : ∑ κ, π κ * ((Late.eng (I := energyR T C out bd f ε den x e P Q ψ io κ) (L κ) (r + 1)).findV P
      ((Late.eng (I := energyR T C out bd f ε den x e P Q ψ io κ) (L κ) (r + 1)).priorV P Q N)).pr (fun o =>
        ((T κ).sys C (out κ) (bd κ)).data.CoT o.1 o.2.1 o.2.2 ∨ ((T κ).sys C (out κ) (bd κ)).data.CoB o.1 o.2.1 o.2.2) 1 ≤ Xc) :
    ∑ κ, π κ * (𝒯 κ).Pr (fun w g => ((T κ).Native C N' ((Pf κ).log w) (out κ w) g ∧ (Pf κ).acc w g) ∧ (T κ).Wins (out κ w)) ≤
      LedgerJoin.Run.pr π 𝒯 (fun κ b => Col (fm (Zs κ)) (par (Zs κ)).bits ((T κ).kv (out κ) (bd κ) b).V.short) + kap β' Γ (Fintype.card Y) ϵ +
      ((num r t N lb ε x P Q Cd Ch Cf Xc).main (1.0274 * (β.Lam ^ 2 * e + cb * β.res 1 (Fintype.card Y))) +
        (num r t N lb ε x P Q Cd Ch Cf Xc).ph y / (1 - Q.δ) + v.value N N') := by
  obtain ⟨κ0⟩ : Nonempty Key := by_contra fun c => by rw [not_nonempty_iff] at c; simp at π1
  have w := E.weights
  have d0 : ∀ i ≤ r, 0 < den i := fun i hi => hd κ0 i hi ▸ div_pos (Nat.cast_pos.2 ((T κ0).A.ok_ne i).card_pos) (Nat.cast_pos.2 Fintype.card_pos)
  have e0 : 0 ≤ e := le_trans (mul_nonneg (d0 0 r.zero_le).le (sq_nonneg _)) (E.err 0 r.zero_le)
  have o := read_ok (f := f) hε hd E R hio hψ l
  have p := fun κ => (((T κ).sys C (out κ) (bd κ)).pay (B κ) ψ (fun i => e / (den i * gam x Q.lam (ε i))) False
    (α := fun i => gam x Q.lam (ε i)) e0 ((one_pos.trans (w 0 r.zero_le).1).le.trans (E.max 0 r.zero_le)) (fun i hi => by
      have := (one_pos.trans (w i hi).1).ne'
      have := (d0 i hi).ne'
      rw [hd κ i hi]; exact le_of_eq (by field_simp)) E.max).f1_pay_bound (o κ).ok
  have h : SecondLt π (num r t N lb ε x P Q Cd Ch Cf Xc) (I := energyR T C out bd f ε den x e P Q ψ io) L fun _ _ => False :=
    ⟨o, fun _ => rfl, fun κ u ne _ b w a s nv => by
      replace nv := mt ((l κ).valid u _).2 nv
      rw [not_or, not_not] at nv
      exact Led.WK (I := (energyR T C out bd f ε den x e P Q ψ io κ).inst) ((T κ).led C (out κ) (bd κ) (c κ)) u ne nv.1 b w a s
        fun v => nv.2 ⟨_, rfl, v⟩, by simp [Inst.b, num], NeZero.pos N, E.cut, E.δ1, E.margin, fill, find⟩
  obtain ⟨Φ, fit⟩ := One.fit (r := r + 1) (t := t) (o κ0).ok.cm0 E.fill
  have g := gam_mean (fun κ => fit _ _ _ (o κ).ok) π0 π1 (NeZero.pos N) p entry
  have := Run.win_bound π0 π1 blk (all T C out bd N' Pf c) (h.bound π0 π1 (fun κ u a => eq_empty_of_forall_notMem fun Ω m =>
    (((l κ).valid u Ω).1 m).elim (fun n => n a.1) fun ⟨y, _, v⟩ => a.2 y v) g ⟨E.tries, R.target, E.amp, .inl rfl⟩).1
    hj hm F.twin F.x2 F.x1 F.ac F.m5 F.x1'
  exact this.trans_eq (by rw [LevPar.value, NumU.main]; simp only [add_assoc, num, add_zero]; rfl)
end Ledger
end LedgerJoin.KeyRoute
