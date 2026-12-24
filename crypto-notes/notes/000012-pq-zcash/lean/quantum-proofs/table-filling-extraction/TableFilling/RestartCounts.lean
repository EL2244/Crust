import TableFilling.Restart
/-! The starts and passes of the fixed form. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

section subst
variable {E E' X Y P P' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  {𝒲 : Gates P E} {𝒲' : Gates P' E'} (π : P' → P) {c : ℕ} (hc : ∀ o, Runs 𝒲' c fun u => 𝒲.W o (π u))
include hc
theorem runs_subst {n} {B : P → X →ₗ[ℂ] Y} (h : Runs 𝒲 n B) : Runs 𝒲' (n * c) fun u => B (π u) := by
  induction h with
  | free A k => exact (Runs.free A k).more (Nat.zero_le _)
  | call o => exact (hc o).more (by omega)
  | adj _ ih => exact ih.adj
  | comp _ _ a b => exact (a.comp b).more (by rw [add_mul])
  | amp ι _ ih => exact ih.amp ι
  | ctl k _ ih => exact ih.ctl k
  | side Z _ ih => exact ih.side Z
  | more k _ ih => exact ih.more (Nat.mul_le_mul_right c k)
theorem pruns_subst {n α} {p : P → Prog X Y α} (h : PRuns 𝒲 n p) : PRuns 𝒲' (n * c) fun u => p (π u) := by
  induction h with
  | meas o k => exact PRuns.meas o (runs_subst π hc k)
  | bind _ _ a b => exact (a.bind b).more (by rw [add_mul])
  | same k _ s ih => exact ih.same (Nat.mul_le_mul_right c k) fun u => s _
theorem stages_subst {a b Str Dg} {g : P → Game X Y Str Dg} (h : Stages 𝒲 a b g) :
    Stages 𝒲' (a * c) (b * c) fun u => g (π u) := by
  obtain ⟨β, p, d, B, T, x, y, z⟩ := h
  refine ⟨β, _, d, B, fun u => T (π u), pruns_subst π hc x, fun k => ?_, fun u => z _⟩
  obtain ⟨H, i1, i2, i3, A, r, e⟩ := y k
  exact ⟨H, i1, i2, i3, _, runs_subst π hc r, fun u => e _⟩
omit hc in
theorem stages_same {a b Str Dg} {g g' : P → Game X Y Str Dg} (h : Stages 𝒲 a b g) (s : ∀ u, (g' u).Same (g u)) :
    Stages 𝒲 a b g' := by
  obtain ⟨β, p, d, B, T, x, y, z⟩ := h
  exact ⟨β, p, d, B, T, x, y, fun u f f0 ψ => (s u f f0 ψ).trans (z u f f0 ψ)⟩
end subst

variable {F : Fmt} {A K : Type} [Fintype A] [Fintype K] {G α : Type}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] {e : Fin F.r → ℝ}
/-- The extractor up to Fill j, after the start. -/
def Run.post (u : Run F A) {V : Iop F} (out : A → F.Prf) (P : Par) (hV : V.Hyp e) : ℕ → Prog (Sp F A) (Sp F A) F.St
  | 0 => Prog.meas (fun v => (fun _ _ => none, v)) fun v => on out fun τ => view 0 (it τ) = v
  | j + 1 => (post u out P hV j).bind fun s => (u.fin out P hV j s).gfill.bind fun tb =>
      Prog.meas (fun v => (Function.update s.1 j tb, v)) fun v => on out fun τ => view (j + 1) (it τ) = v
theorem Run.pre_post (u : Run F A) {V : Iop F} (out : A → F.Prf) (P : Par) (hV : V.Hyp e) (j : ℕ) :
    ∀ f x, (u.pre out P hV j).ex f x = (u.post out P hV j).ex f (u.begin out P V x) := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih => intro f x; simp only [Run.pre, Run.post, Prog.ex_bind, ih]
theorem Passes.post_runs {V : Iop F} {out : A → F.Prf} {P : Par} {Z : Type} [Fintype Z] (U : Passes V out P Z) (hV : V.Hyp e)
    (hP : P.Ok F) : ∀ j ≤ F.r, PRuns U.gates (∑ i ∈ range j, P.J i * (2 * P.n i + 2 * P.C i)) fun u => u.post out P hV j
  | 0, _ => U.read_runs _ _
  | j + 1, hj => by
    rw [sum_range_succ]
    exact (post_runs U hV hP j (by omega)).bind fun s => (U.fill_runs hV hP hj s).bind fun tb => U.read_runs _ _

/-- The digest game after the start. -/
def Run.digestRest (u : Run F A) (out : A → F.Prf) (P : Par) (V : Iop F) (j : Fin F.r) : Game (Sp F A) (Sp F A) F.Mu F.Dd :=
  Prog.meas (u.digestGame out P V j).out fun x : F.Pt × F.Dd => on out fun τ => name j τ.1 = x.1 ∧ τ.1.2.2.2.1 j = x.2
theorem Passes.digest_rest {V : Iop F} {out : A → F.Prf} {P : Par} {Z : Type} [Fintype Z] (U : Passes V out P Z) (j : Fin F.r) :
    Stages U.gates 0 1 fun u => u.digestRest out P V j := by
  refine ⟨F.Pt × F.Dd, fun u => Prog.meas (fun x => x) fun x => on out (fun τ => name j τ.1 = x.1 ∧ τ.1.2.2.2.1 j = x.2),
    fun x => x.2, fun _ μ => on out (mu j · = μ), fun u x => u.won V out j x.1 - (u.rej V out P j x.1)† ∘ₗ u.rej V out P j x.1,
    PRuns.free _ _ fun x => (pj_orth (p := fun (v : F.Pt × F.Dd) b => name j (tr out b).1 = v.1 ∧ (tr out b).1.2.2.2.1 j = v.2)
        fun _ _ _ x y => Prod.ext (x.1.symm.trans y.1) (x.2.symm.trans y.2)).sum_le _ _,
    fun x => ⟨_, _, _, _, _, ((Runs.call (𝒲 := U.gates) (.single j x.1)).pre (Arg.ket (true, false, U.a))
      fun x => (iso_norm (Arg.ket_iso _) x).le).post yes yes_proj.le, fun u => ?_⟩, fun u f _ ψ => ?_⟩
  · exact eq_of_ev ((pj_proj _).sym.sub (pos_gram' _).sym) (pos_gram' _).sym fun y => by
      rw [ev_gram', ← U.single]; exact (yes_norm _).symm
  · simp only [Run.digestRest, Prog.ex_bind, Prog.ex_meas, Prog.ex_one]; rfl

namespace Exp
variable (X : Exp F A K e) (P : Par)
/-- The same experiment with other hashes and another prover. -/
@[reducible] def set (u : K → Run F A) : Exp F A K e := { X with u := u }
variable {Z : Type} [Fintype Z] {P} (U : ∀ κ, Passes (X.V κ) X.out P Z)
/-- The passes for all setup values, restricted to the parts in S. -/
@[reducible] def gates (S : Part F → Prop) : Gates (K → Run F A) (Sp F A) :=
  { O := K × Subtype S, I := fun _ => Bool × Bool × Z, W := fun o u => (U o.1).W o.2 (u o.1) }
theorem again_cost {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    {𝒲 : Gates (K → Run F A) E'} {c : ℕ} (hS : ∀ κ, Runs 𝒲 c fun u => (U κ).W .start (u κ)) {m : ℕ}
    {p q : (K → Run F A) → K → Prog (Sp F A) G α} (hq : ∀ κ, PRuns 𝒲 m fun u => q u κ)
    (hp : ∀ u κ f x, (p u κ).ex f x = (q u κ).ex f ((u κ).begin X.out P (X.V κ) x)) (n : ℕ) :
    PRuns 𝒲 (n * c + m) fun u => (X.set u).again P n (p u) := by
  induction n with
  | zero => exact (PRuns.free (fun z : Empty => z.elim) (fun _ => 0) fun x => by simp).more (Nat.zero_le _)
  | succ n ih =>
    have fr : PRuns 𝒲 0 fun _ => X.fresh := PRuns.free _ _ fun x => by
      simp only [LinearMap.smul_apply, toSpanSingleton_apply, norm_smul, mul_pow, X.start_norm, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt (X.w0 _), ← sum_mul, X.w1, mul_one, one_mul, le_refl]
    have st : ∀ κ, Runs 𝒲 c fun u => col fun c : Bool =>
        on X.out (fun τ => c = true ↔ (u κ).acc (X.V κ) τ) ∘ₗ (u κ).upto P.T0 := fun κ =>
      (((hS κ).pre (Arg.ket (false, false, (U κ).a))
        fun x => (iso_norm (Arg.ket_iso _) x).le).comp (Runs.free (clean (E := Sp F A) (U κ).a)
          fun x => (iso_norm (clean_iso (U κ).a) x).le).adj).of fun u => by
          show _ = (clean (U κ).a)† ∘ₗ (U κ).W .start (u κ) ∘ₗ Arg.ket (false, false, (U κ).a)
          rw [(U κ).start]
          exact LinearMap.ext fun x => (LinearMap.congr_fun (clean_iso (U κ).a) _).symm
    refine PRuns.same (by rw [Nat.succ_mul]; omega) (fr.bind fun κ => (PRuns.meas (fun c => c) (st κ)).bind (n := n * c + m)
      (q := fun u c => if c = true then (q u κ).bind fun a => Prog.one (κ, a) 1 else
        (Prog.meas (fun _ => ()) fun b => QuantumRewinding.cmp b).bind fun _ => (X.set u).again P n (p u)) fun c => ?_) fun u f _ x => ?_
    · cases c
      · exact ((PRuns.free _ _ fun x => (reg_norm x).ge).bind fun _ => ih).more (by omega)
      · exact ((hq κ).bind fun a => PRuns.one _ (Runs.free 1 fun _ => le_rfl)).more (by omega)
    · simp only [again, retry, fail, Prog.ex_add, Prog.ex_bind, Prog.ex_meas, ← Prog.ex_plus, hp, Fintype.sum_bool, if_true,
        Bool.false_eq_true, if_false, true_iff, false_iff]
      rfl
theorem again_runs {S : Part F → Prop} (hS : S .start) {m : ℕ} {p q : (K → Run F A) → K → Prog (Sp F A) G α}
    (hq : ∀ κ, PRuns (X.gates U S) m fun u => q u κ)
    (hp : ∀ u κ f x, (p u κ).ex f x = (q u κ).ex f ((u κ).begin X.out P (X.V κ) x)) (n : ℕ) :
    PRuns (X.gates U S) (n + m) fun u => (X.set u).again P n (p u) :=
  (X.again_cost U (fun κ => Runs.call (𝒲 := X.gates U S) (κ, ⟨.start, hS⟩)) hq hp n).more (by omega)
theorem againG_same {Str Dg : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (n : ℕ)
    (p : K → Prog (Sp F A) G α) (g : K → α → Game G H Str Dg) :
    (X.againG P n fun κ => (p κ).bind (g κ)).Same ((X.again P n p).bind fun o => g o.1 o.2) := by
  intro f _
  induction n with
  | zero => intro x; simp [againG, again, retry]
  | succ n ih =>
    intro x
    simp only [againG, again, Prog.ex_bind] at ih
    simp only [againG, again, retry, Prog.ex_add, Prog.ex_bind, Prog.ex_one, ih, Module.End.one_apply]
theorem lift (κ : K) (o : Part F) : Runs (X.gates U fun _ => True) 1 fun u => (U κ).gates.W o (u κ) :=
  Runs.call (𝒲 := X.gates U fun _ => True) (κ, ⟨o, trivial⟩)
theorem start_runs (n : ℕ) : PRuns (X.gates U (· = .start)) n
    fun u => (X.set u).again P n fun κ => Prog.one () ((u κ).begin X.out P (X.V κ)) :=
  X.again_runs U (S := (· = .start)) rfl (m := 0) (p := fun u κ => Prog.one () ((u κ).begin X.out P (X.V κ)))
    (q := fun _ _ => Prog.one () 1) (fun _ => PRuns.one _ (Runs.free 1 fun _ => le_rfl))
    (fun _ _ _ _ => by simp) n
theorem liftP (κ : K) {n} {p : Run F A → Prog (Sp F A) G α} (h : PRuns (U κ).gates n p) :
    PRuns (X.gates U fun _ => True) n fun u => p (u κ) :=
  (pruns_subst (fun u : K → Run F A => u κ) (X.lift U κ) h).more (by omega)
theorem liftS (κ : K) {a b Str Dg} {g : Run F A → Game (Sp F A) G Str Dg} (h : Stages (U κ).gates a b g) :
    Stages (X.gates U fun _ => True) a b fun u => g (u κ) :=
  (stages_subst (fun u : K → Run F A => u κ) (X.lift U κ) h).more (by omega) (by omega)
variable (hP : P.Ok F) (n : ℕ)
include hP
theorem extractorF_runs : PRuns (X.gates U fun _ => True) (n + ∑ i ∈ range F.r, P.J i * (2 * P.n i + 2 * P.C i))
    fun u => (X.set u).again P n fun κ => (u κ).extractor X.out P (X.hV κ) :=
  X.again_runs U (S := fun _ => True) trivial (p := fun u κ => (u κ).extractor X.out P (X.hV κ)) (q := fun u κ => ((u κ).post X.out P (X.hV κ) F.r).bind fun s =>
      Prog.meas (fun τ => (s.1, τ)) fun τ => on X.out (· = τ))
    (fun κ => X.liftP U κ (((U κ).post_runs (X.hV κ) hP _ le_rfl).bind fun s =>
      (U κ).read_runs (fun τ => τ) fun τ => (s.1, τ)))
    (fun u κ f x => by simp only [Run.extractor, Prog.ex_bind, Run.pre_post]) n
theorem treeF_runs {j : ℕ} (hj : j < F.r) {i : ℕ} (hi : i < P.J j) (l : ℕ) : Stages (X.gates U fun _ => True)
    (n + 1 + ∑ a ∈ range j, P.J a * (2 * P.n a + 2 * P.C a) + (i + 1) * (2 * P.n j + 2 * P.C j))
    ⌊4 + 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j⌋₊ fun u => (X.set u).treeF P n j i l := by
  have a := X.again_runs U (S := fun _ => True) trivial (p := fun u κ => (u κ).pre X.out P (X.hV κ) j)
    (q := fun u κ => (u κ).post X.out P (X.hV κ) j) (fun κ => X.liftP U κ ((U κ).post_runs (X.hV κ) hP j hj.le))
    (fun u κ => (u κ).pre_post X.out P (X.hV κ) j) n
  have b := Stages.after a (g := fun u o => ((u o.1).fin X.out P (X.hV o.1) j o.2).ggame i l)
    fun o => X.liftS U o.1 ((U o.1).epoch_game (X.hV o.1) hP hj hi l o.2)
  exact stages_same (b.more (by omega) le_rfl) fun u => (X.set u).againG_same n _ _
omit hP U in
theorem digestF_same (j : Fin F.r) : (X.digestF P n j).Same
    ((X.again P n fun κ => Prog.one () ((X.u κ).begin X.out P (X.V κ))).bind fun o => (X.u o.1).digestRest X.out P (X.V o.1) j) := by
  refine fun f f0 x => Eq.trans ?_ (X.againG_same (P := P) n
    (fun κ => Prog.one () ((X.u κ).begin X.out P (X.V κ))) (fun κ _ => (X.u κ).digestRest X.out P (X.V κ) j) f f0 x)
  unfold digestF againG
  generalize X.fail P = q
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [retry, Prog.ex_add, Prog.ex_bind, Prog.ex_one, ih]; rfl
omit hP in
theorem digestF_runs (j : Fin F.r) : Stages (X.gates U fun _ => True) n 1 fun u => (X.set u).digestF P n j := by
  have a := X.again_runs U (S := fun _ => True) trivial (m := 0) (p := fun u κ => Prog.one () ((u κ).begin X.out P (X.V κ)))
    (q := fun _ _ => Prog.one () 1) (fun _ => PRuns.one _ (Runs.free 1 fun _ => le_rfl)) (fun _ _ _ _ => by simp) n
  have b := Stages.after a (g := fun u o => (u o.1).digestRest X.out P (X.V o.1) j) fun o => X.liftS U o.1 ((U o.1).digest_rest j)
  exact stages_same b fun u => (X.set u).digestF_same n j
end Exp

end TableFilling
