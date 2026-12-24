import Twins.AttemptGraphHandles
import Twins.JoinFurtherTables
/-! Full twins: no break term, and the handle terms are n Q p + n² p. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} [Fintype T.V] [Nonempty T.V] {Sl : Type} {N : ℕ}
/-- a handle is the digest of a ledger call that B answers, or two handles are equal -/
def Hit (S : Sys T) {n : ℕ} (H : Fin n → T.V) (B : T.C → Option T.V) : Prop :=
  (∃ c v i, S.isApp c ∧ B c = some v ∧ S.dg v = S.dg (H i)) ∨ ∃ i j, i ≠ j ∧ S.dg (H i) = S.dg (H j)
omit [Fintype T.V] [Nonempty T.V] in
theorem avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) : avg f = avg fun b => avg fun a => f (a, b) := by
  simp only [avg, Fintype.sum_prod_type_right, Fintype.card_prod, ← Finset.sum_div, Nat.cast_mul, div_div]
/-- **Over beside_sim**, full hashed twin less the gate of F; the draws hold n uniform handles. -/
theorem splice_full {J Sec Tau Mu Nu X : Type} [Fintype J] [Fintype Sec] [Fintype Tau] [Fintype Mu] [Fintype Nu]
    [Fintype Sl] [Nonempty Sec] [Nonempty Tau] [Nonempty Mu] [Nonempty Nu] [Nonempty Sl] {fam : T.PD → J}
    {p εf η δ : ℝ} {ε : J → ℝ} {t : J → ℕ} {a A q s0 n : ℕ} {D0 : L T} (F : Sec → Tau) (Sy : Tau → Sys T)
    (brn : Tau → T.Id → T.W → Prop) (Gm : Sec → (Fin n → T.V) × Mu → SG T Sl N) (Sm : Tau → Nu → PG T N) {ix : T.C → X} {τ : ℕ → X}
    (H : ∀ x, (Sy x).Sound ∧ (Sy x).RareRows fam p ε t εf a ∧ (Sy x).Keys D0 ∧ Free (Sy x).Ev D0 ∧
      (∀ y ∈ D0, (Sy x).parse y.1 = none) ∧ (Sy x).size D0 = s0) (η0 : 0 ≤ η)
    (hA : ∀ x, (Finset.univ.filter fun i : Fin N => τ i = x).card ≤ A)
    (w : ∀ s μ, (Sy (F s)).Salted η (Gm s μ) (D0.map (·.1)) q ∧ (Gm s μ).Tagged ix τ 0)
    (pre : ∀ x i W, brn x i W → ∃ s, F s = x)
    (zk : ∀ s, (avg fun μ => avg fun ω => (Sy (F s)).bBranch (brn (F s)) D0 ((Gm s μ).prog ω 0 [])) ≤
      (avg fun ν => (Sy (F s)).bBranch (brn (F s)) D0 (Sm (F s) ν)) + δ)
    (bd : Tau → Com T) (d : ∀ x c, (Sy x).isApp c → (Sy x).parse c = none) (blocks : Pb T → List (Node T))
    (spl : Tau → (Fin n → T.V) × Mu → Pb T → List (T.Id × T.Root) → (T.C → Option T.V) → Prop)
    (Ap : ∀ x μ b B rl l, (Sy x).Const B → (Sy x).GraphSim (brn x) rl B (blocks b) l → (Sy x).Clean B →
      spl x μ b rl B → (Sy x).Hit μ.1 B) :
    let g := fun x => avg fun ν => (Sy x).bBranch (brn x) D0 (Sm x ν)
    (avg fun s => avg fun μ => avg fun ω => pr ((Sy (F s)).play ω (Gm s μ) (st0 D0)) D0 fun E =>
      let y := (Sy (F s)).held ω (Gm s μ) D0 blocks E
      (Sy (F s)).Plain (bd (F s)) (· ∈ y.1.rq) ∧ (∀ u ∈ blocks y.1, (Sy (F s)).AccBoth (bd (F s)) y.1.Hs u) ∧
      spl (F s) μ y.1 y.2.2.1 (get y.2.1)) ≤ kapRows p ε t εf a (s0 + q) + A * (D0.length + q) * η + δ +
      ((avg fun s => g (F s)) - avg g) + Fintype.card Sec / Fintype.card Tau + (n * (s0 + q : ℕ) * p + n ^ 2 * p) := by
  intro g
  refine (assembled (light := False) F Sy brn Gm Sm H False.elim η0 hA w pre zk bd d blocks spl (fun _ : Unit => ()) ()
    (fun _ _ _ _ => []) (fun x μ _ _ B => (Sy x).Hit μ.1 B) fun x μ b B rl l i j k _ => Ap x μ b B rl l i j k).trans
    (add_le_add (by simp only [kapL, ite_false, sub_zero]; rfl) ((add_le_add (avg_le fun _ => avg_le fun _ => avg_le fun _ =>
      (pr_zero fun _ _ _ => by simp [Break]).le) (avg_le fun s => ?_)).trans_eq (zero_add _)))
  obtain ⟨-, R, -, f, -, e⟩ := H (F s)
  rw [avg_prod, ← e]
  exact avg_le fun μ => handles_game R.dg (fun H => Gm s (H, μ)) f fun H => (w s (H, μ)).1
/-- The handle term of splice_signed in a full twin: the secret holds n uniform handles, which set-up shows;
S gives digest and ledger cells, and Q bounds its classes in every run. -/
theorem handles_signed {Sec Pub St Rq An Γ : Type} [Fintype Sec] [Nonempty Sec] {n Q : ℕ} {p : ℝ} (S : Sys T)
    (dg : ∀ g, dens (fun v => S.dg v = g) ≤ p) (su : (Fin n → T.V) × Sec → P T (Pub × St)) (dv : St → Rq → P T (An × St))
    (A : Pub → Game T.C T.V Rq An Γ) (hn : Pub → Fin n → T.V) (hs : ∀ s o D, Ends (su s) [] (some o) D → hn o.1 = s.1)
    (b : ∀ s r E, Ends ((su s).bind fun o => (A o.1).play dv o.2 []) [] r E → S.size E ≤ Q) :
    game su dv A (fun b _ E => S.Hit (hn b) (get E)) ≤ n * Q * p + n ^ 2 * p := by
  refine (avg_prod _).trans_le (avg_le fun s => le_trans (avg_mono fun H => ?_) (handles (D0 := []) dg
    (fun H => (su (H, s)).bind fun o => (A o.1).play dv o.2 []) trivial (fun H => b (H, s)) (Nat.zero_le _)))
  rw [pr, ex_bind]
  refine ex_mono fun r D x => ?_
  cases r with
  | none => simp only [Option.elim]; split_ifs <;> norm_num
  | some o =>
    refine prr_le_pr.trans (pr_mono fun _ _ _ => ?_)
    rw [hs _ o D x]
    exact .imp_left fun ⟨c, v, i, x, y, z⟩ => ⟨(c, v), get_mem y, app_iff.2 x, i, z⟩
end LazyTwins.Sys
