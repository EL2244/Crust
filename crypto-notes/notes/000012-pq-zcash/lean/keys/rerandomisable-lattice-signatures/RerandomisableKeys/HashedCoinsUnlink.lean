import RerandomisableKeys.RareBadReads
import RerandomisableKeys.GaussianSigner
/-! view_bound with hashed coins (classical): a closed link's r and trial coins hang under a hidden draw through layers of F.
    The viewer asks F and may hold every seed (names may read the keys); H is any function. -/
namespace EitherOrderSigning.ManyMessageSet
open DecisionTreeGames Classical Function
open scoped ENNReal
/-- a scheme whose trials show their coins: the trial game becomes a plain game on coins -/
@[reducible] noncomputable def raw (C : Type) [Fintype C] [Nonempty C] : Sig where
  X := ℤ; Y := PUnit; C := Unit; VK := Unit; Hh := Unit; Wc := Unit; f := 0; cX _ := 0; cY _ := 0; comm _ _ := rfl
  lift _ := 0; up _ := 0; rep _ := 0; top _ := (); low _ := 0; split _ := rfl
  V _ := false; P _ := false; S _ := True; Gam x := x = 0; g3 _ _ _ _ _ _ := nofun
  Mu := Bool; Kl := Unit; Nn := C; Ct := Unit; Sk := Unit; Rj := C; Rz := Unit; Wp := Unit
  sk _ := 0; skS _ := trivial; wp := id; sib _ _ := some (); pt _ _ _ := (); trial _ _ _ y := .rej y; hide := id; sim _ _ c y := (.rej y, c)
  γ := 1; γ1 := le_rfl; g1 _ _ _ _ := (one_mul _).ge; g1pt := nofun; p := 1; p0 := zero_le_one; g2 _ _ _ := avg_le fun _ => ind_le _
variable {C Ky Vi Rq Z X : Type} [Fintype C] [Nonempty C] {Λ : Lay} {n : ℕ} [NeZero n]
/-- chal and sign name, for each world, the draw (slot) and the leaf that give the coins -/
inductive VwD (C : Type) [Fintype C] [Nonempty C] (Λ : Lay) (n : ℕ) (Ky Vi Rq Z : Type)
  | orc (x : Λ.Pnt) (k : Val (raw C) Λ → VwD C Λ n Ky Vi Rq Z)
  | chal (i0 i1 : Ky) (a : Bool → Fin n × Λ.U) (k : Vi → VwD C Λ n Ky Vi Rq Z)
  | sign (j : ℕ) (m : Rq) (a : Bool → Fin n × Λ.U) (k : Option Z → VwD C Λ n Ky Vi Rq Z) | ret (b : Bool)
/-- Q queries, q challenges, s trials; no leaf twice in world b -/
def VwD.Le (b : Bool) : VwD C Λ n Ky Vi Rq Z → ℕ → ℕ → ℕ → List (Fin n × Λ.U) → Prop
  | orc _ k, Q, q, s, D => 0 < Q ∧ ∀ v, (k v).Le b (Q - 1) q s D
  | chal _ _ a k, Q, q, s, D => 0 < q ∧ a b ∉ D ∧ ∀ u, (k u).Le b Q (q - 1) s (anc (a b).1 (a b).2 ++ D)
  | sign _ _ a k, Q, q, s, D => 0 < s ∧ a b ∉ D ∧ ∀ o, (k o).Le b Q q (s - 1) (anc (a b).1 (a b).2 ++ D)
  | ret _, _, _, _, _ => True
variable (r : Ky → C → X) (vw : X → Vi) (t : X → Rq → C → Option Z) (x0 : X) (b : Bool)
/-- the viewer's bit in world b -/
noncomputable def VwD.run (F : Λ.Pnt → Val (raw C) Λ) (sd : Fin n → Λ.Sd) : VwD C Λ n Ky Vi Rq Z → List X → Bool
  | orc x k, ws => (k (F x)).run F sd ws
  | chal i j a k, ws => let x := r (if b then j else i) (vl F (sd (a b).1) (a b).2).2.2.2; (k (vw x)).run F sd (x :: ws)
  | sign j m a k, ws => (k (t (ws.getD j x0) m (vl F (sd (a b).1) (a b).2).2.2.2)).run F sd ws
  | ret c, _ => c
noncomputable def hashed (A : VwD C Λ n Ky Vi Rq Z) : ℝ := avg fun sd => Pr fun F => A.run r vw t x0 b F sd [] = true

noncomputable def cn (o : (raw C).O) : C := match o.1 with | .rej y => y | .ok .. => Classical.arbitrary _
noncomputable def VwD.adv (s : Bool) : VwD C Λ n Ky Vi Rq Z → List X → AdvD (raw C) Λ n
  | orc x k, ws => .orc x fun v => (k v).adv s ws
  | chal i j a k, ws => .trial (a b).1 () false (a b).2 fun o => let x := r (if b then j else i) (cn o); (k (vw x)).adv s (x :: ws)
  | sign j m a k, ws => .trial (a b).1 () false (a b).2 fun o => (k (t (ws.getD j x0) m (cn o))).adv s ws
  | ret c, _ => .fin 0 true () (if c = s then 0 else 1)
noncomputable def VwD.tv (s : Bool) (F : Λ.Pnt → Val (raw C) Λ) : VwD C Λ n Ky Vi Rq Z → List X → ℝ
  | orc x k, ws => (k (F x)).tv s F ws
  | chal i j _ k, ws => avg fun y => let x := r (if b then j else i) y; (k (vw x)).tv s F (x :: ws)
  | sign j m _ k, ws => avg fun y => (k (t (ws.getD j x0) m y)).tv s F ws
  | ret c, _ => ind (c = s)
def VwD.fix (F : Λ.Pnt → Val (raw C) Λ) : VwD C Λ n Ky Vi Rq Z → Vw Ky Vi Rq Z
  | orc x k => (k (F x)).fix F | chal i j _ k => .chal i j fun u => (k u).fix F | sign j m _ k => .sign j m fun o => (k o).fix F | ret c => .ret c
theorem look_eq {P T U : Type} {_ : DecidableEq P} {_ : Fintype U} [Nonempty U] {τ : P → Option T} {x} {mk : U → T} {k} {c : ℝ} (h : ∀ v τ, k v τ = c) : look τ x mk k = c := by
  rw [funext₂ h]; exact look_const c
theorem facts (s F sd T s0) (A : VwD C Λ n Ky Vi Rq Z) : ∀ ws, (∀ (σ : St (raw C) n) D us, σ.opened = [] → (0, true) ∉ σ.called →
      realD F sd (A.adv r vw t x0 b s ws) σ = ind (A.run r vw t x0 b F sd ws = s) ∧
      real s0 (fun _ _ _ => 1) (unfold F sd (A.adv r vw t x0 b s ws) T D [] us) σ = A.tv r vw t x0 b s F ws) ∧
    (∀ Q q u R D, A.Le b Q q u D → q + u ≤ R → (A.adv r vw t x0 b s ws).Le Q R 0 D [] ∧ (A.fix F).Le q u) ∧
    0 ≤ A.tv r vw t x0 b s F ws ∧ A.tv r vw t x0 b false F ws = 1 - A.tv r vw t x0 b true F ws ∧ .ofReal (A.tv r vw t x0 b true F ws) =
      (A.fix F).val (fun i j => law fun y => some (r (if b then j else i) y)) vw (fun x m => law (t x m)) x0 ws := by
  induction A generalizing s with
  | orc x k ih =>
    refine fun ws => ⟨fun σ D us o c => ?_, fun Q q u R D l m => ⟨⟨l.1, fun v => ((ih v s ws).2.1 _ _ _ _ _ (l.2 v) m).1⟩,
      ((ih _ s ws).2.1 _ _ _ _ _ (l.2 _) m).2⟩, (ih _ s ws).2.2⟩
    have : ans F sd (uncurry T) D [] x = F x := by simp [ans, List.find?_eq_none.2]
    simp only [VwD.adv, unfold, this]; exact (ih _ s ws).1 σ D us o c
  | ret c =>
    refine fun ws => ⟨fun σ D us o m => ?_, fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩, ind_nonneg _, ?_, ?_⟩
    · simp only [VwD.adv, realD, unfold, real]
      constructor <;> exact look_eq fun _ _ => by simp [o, m, Sol, VwD.run, VwD.tv]
    all_goals cases c <;> simp [VwD.tv, VwD.fix, Vw.val, ind]
  | chal i j a k ih =>
    refine fun ws => ⟨fun σ D us o c => ⟨by
      simp only [VwD.adv, realD]; exact look_eq fun _ τ => ((ih _ s _).1 _ D us (by exact o) (by simpa using c)).1, congrArg avg (funext fun y =>
      look_eq fun _ τ => ((ih _ s _).1 _ _ _ (by exact o) (by simpa using c)).2)⟩, fun Q q u R D l m => have := l.1; ⟨⟨by omega, l.2.1, nofun,
      fun o => ((ih _ s _).2.1 _ _ _ _ _ (l.2.2 _) (by omega)).1⟩, l.1, fun v => ((ih v s ws).2.1 _ _ _ _ _ (l.2.2 v) le_rfl).2⟩,
      avg_nonneg fun _ => (ih _ s _).2.2.1, by simp only [VwD.tv, (ih _ s _).2.2.2.1, avg_sub, avg_const], ?_⟩
    simpa [ex, VwD.tv, VwD.fix, Vw.val, (ih _ s _).2.2.2.2] using (ex_law (fun y => some (r (if b then j else i) y))
      (fun o => o.elim 0 fun x => (k (vw x)).tv r vw t x0 b true F (x :: ws)) fun o => by cases o; exact le_rfl; exact (ih _ true _).2.2.1).symm
  | sign j m a k ih =>
    refine fun ws => ⟨fun σ D us o c => ⟨by
      simp only [VwD.adv, realD]; exact look_eq fun _ τ => ((ih _ s _).1 _ D us (by exact o) (by simpa using c)).1, congrArg avg (funext fun y =>
      look_eq fun _ τ => ((ih _ s _).1 _ _ _ (by exact o) (by simpa using c)).2)⟩, fun Q q u R D l m => have := l.1; ⟨⟨by omega, l.2.1, nofun,
      fun o => ((ih _ s _).2.1 _ _ _ _ _ (l.2.2 _) (by omega)).1⟩, l.1, fun v => ((ih v s ws).2.1 _ _ _ _ _ (l.2.2 v) le_rfl).2⟩,
      avg_nonneg fun _ => (ih _ s _).2.2.1, by simp only [VwD.tv, (ih _ s _).2.2.2.1, avg_sub, avg_const], ?_⟩
    simp only [VwD.tv, VwD.fix, Vw.val, ← (ih _ s _).2.2.2.2]
    exact (ex_law _ (fun o => (k o).tv r vw t x0 b true F ws) fun o => (ih _ true _).2.2.1).symm
/-- views within e of a key-free L, trials within d under equal views: Adv <= 2 q e + u d + 2 e_F -/
theorem view_bound_hashed (L : (Vi → ℝ) → ℝ) {e d : ℝ} (e0 : 0 ≤ e) (d0 : 0 ≤ d)
    (vi : ∀ i φ, (∀ o, 0 ≤ φ o ∧ φ o ≤ 1) → |avg (fun y => φ (vw (r i y))) - L φ| ≤ e)
    (tr : ∀ x x' m φ, vw x = vw x' → (∀ o, φ o ≤ 1) → ex (law (t x m)) φ ≤ ex (law (t x' m)) φ + .ofReal d)
    (A : VwD C Λ n Ky Vi Rq Z) {Q q u : ℕ} (l : ∀ b, A.Le b Q q u (EitherOrderSigning.D0 Λ n)) : let R := q + u
    hashed r vw t x0 false A ≤ hashed r vw t x0 true A + (q * (2 * e) + u * d) +
      2 * ((Q + n) * n * Λ.ms + 2 * (n + Λ.h * R) * (Q + n + Λ.h * R) * Λ.mz) := by
  intro R
  have f := fun b s F => facts r vw t x0 b s F (Classical.arbitrary _) (Classical.arbitrary _) (fun _ => ()) A []
  have k : ∀ b s, avg (fun sd => Pr fun F => A.run r vw t x0 b F sd [] = s) ≤ avg (fun F => A.tv r vw t x0 b s F []) + _ := fun b s => by
    have := (dbound _ Λ n Q R 0 (fun _ => A.adv r vw t x0 b s []) fun _ => ((f b s (Classical.arbitrary _)).2.1 _ _ _ _ _ (l b) le_rfl).1).2
    simp only [gameD, gameT, toT, fun F sd => ((facts r vw t x0 b s F sd (Classical.arbitrary _) (fun _ => ()) A []).1 .init [] (fun _ => []) rfl nofun).1,
      fun F sd T s0 D us => ((facts r vw t x0 b s F sd T s0 A []).1 .init D us rfl nofun).2, avg_prod, avg_const] at this
    exact this
  have v := views r vw L vi
  have m : avg (fun F => A.tv r vw t x0 false true F []) ≤ avg (fun F => A.tv r vw t x0 true true F []) + (q * (2 * e) + u * d) := avg_le_add fun F => by
    have := view_bound (x0 := x0) (fun x m => by simpa [ex, avg_const] using (le_self_add.trans_eq (ex_law (t x m) (fun _ => 1) fun _ => zero_le_one)))
      _ (fun i => (v i).1) _ (fun i => (v i).2) tr _ ((f true true F).2.1 _ _ _ _ _ (l true) le_rfl).2
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (f ..).2.2.1 (by positivity)), ENNReal.ofReal_add (f ..).2.2.1 (by positivity),
      (f false true F).2.2.2.2, (f true true F).2.2.2.2, ENNReal.ofReal_add (by positivity) (by positivity)]
    simpa [ENNReal.ofReal_mul] using this
  have a := k false true; have c := k true false
  have : ∀ x : Bool, ind (x = false) = 1 - ind (x = true) := fun x => by cases x <;> simp [ind]
  simp only [Pr, this, (f true true _).2.2.2.1, avg_sub, avg_const] at c
  simp only [hashed, Pr] at a ⊢; linarith
end EitherOrderSigning.ManyMessageSet
#print axioms EitherOrderSigning.ManyMessageSet.view_bound_hashed
