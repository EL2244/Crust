import NilasRoot.Statement.Bounds
import NilasRoot.Proof.Families
import NilasRoot.Proof.Thresholds
import Common.Ladder.Main
/-! # Bounds under the rules for a stock root and for Nilas -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Ladder

/-- A layer that maps the input and the output. -/
abbrev inOut {I J Q α γ : Type} {R : Q → Type} (g : J → I) (f : α → γ) : Layer I R α J R γ where
  σ := Unit
  Z := Empty
  V _ := Unit
  ν _ := .pure ()
  first j := pure (g j, ())
  host x s := .ask (.inl x) fun r => .ret (r, s)
  last a _ := pure (f a)
theorem run_inOut {I J Q α γ : Type} {R : Q → Type} (g : J → I) (f : α → γ) (B : I → Prog Q R α) :
    (inOut g f).run B = fun j => f <$> B (g j) := by
  funext j
  show Prod.fst <$> ((B (g j)).serve (inOut (R := R) g f).host () >>= fun r => pure (f r.1)).serve _ _ = _
  induction B (g j) with
  | ret a => rfl
  | draw μ k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih _)
theorem bounds_inOut {I J Q α γ : Type} {R : Q → Type} (g : J → I) (f : α → γ) (o : Q → Bool) (B : I → Prog Q R α) (v : Gains)
    (hv : v.Bounds o B) : v.Bounds o fun j => f <$> B (g j) := by
  have p : (inOut (R := R) g f).Profile o o id := fun x s hx =>
    ⟨.ask (.inl x) .ret, rfl, fun k => ⟨hx, le_rfl, fun _ => trivial⟩⟩
  have u : (inOut g f).Own o (onBelow o) B 0 := fun j => by
    show (inOut g f).Mine o _ (B (g j)) () 0
    induction B (g j) with
    | ret a => trivial
    | draw μ k ih => exact fun b _ => ih b
    | ask x k ih =>
      unfold Layer.Mine; split_ifs with hx
      · exact ih
      · exact ⟨by simp [hx], fun r => by simpa [Law.Spends] using ih _⟩
  rw [← run_inOut]
  exact Hop.Pass.bounds_layer () p u hv
theorem law_map' {Q α β : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {a : ℕ} (f : α → β) (h : Law.Calls o p a) : Law.Calls o (f <$> p) a :=
  ((ends_of_calls h).map (P' := fun _ => True) fun _ h => h).calls

theorem stockBound_holds : StockBound := by
  intro Z₀ _ L qs B v hv
  dsimp only
  split_ifs with h
  · rw [(underStock Z₀ L).1 B]
    refine ((Ladder.Main.hiddenLow _ _ Z₀.ν Stock.key L 55 _).1.trans_le
      (Ladder.Main.stockFromLatticesRules _ _ Z₀.ν L qs _ v.toGains ?_ fun i => law_map' _ (h _)).1)
    exact bounds_inOut (fun k : (Rho × Mat) × Vec 6 Fq => (k.1, shown false k.2)) Prod.snd _ B _ hv.1
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)

theorem nilasBound : NilasBound := by
  intro P I _ W eS μ n qS U w qI fit hI x
  suffices h : (nilasLeaf P I n).Bound x from ⟨h, fun B v hv => (mixed_le P I n B).trans (h B v hv)⟩
  intro B v hv
  dsimp only [x]
  split_ifs with h
  · refine ((nilasLeaf_holds P I n).1 B).trans (Nilas.boundRules P I W eS μ n qS U w qI _ v fit hI h ?_)
    have oracle : (fun x => (moveOf P I (n := n) x).isOracle) = Sum.isLeft := funext fun
      | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr x => by simpa [moveOf] using x.2
    rw [asNilas_eq]
    exact (bounds_renamed (moveOf P I) (replyOf P I) _ (congrFun oracle) _).2 _ hv
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)

theorem quantumSum : QuantumSum := by
  intro Z₀ _ P I _ Wd eS μ n L qI holds nd fit hI Y A q d h N U w caps hA v
  have wt := (underStock Z₀ L).2
  have wf : (stockRoot Z₀ L).toChallenger.Works false Sum.isLeft (2 * L + 4) := by
    obtain ⟨J, f₀, h₀⟩ := wt
    simp only [within_iff] at f₀ h₀
    exact ⟨J, within_iff.2 f₀.weak, fun x s j => within_iff.2 (h₀ x s j).weak⟩
  obtain ⟨ok, costs, rest⟩ := underRoot P I n Z₀ (stockRoot Z₀ L) holds nd
  have hN : Sends Sum.isLeft A.shadow N := fun i => ((hA i).1.of_le (by rintro (_ | _) <;> simp)).law
  have key := lifts Y ok _ _ _ (costs false false _ qI hI (by simpa using wf)) _ _ (stockBound_holds Z₀ L N)
    (nilasBound P I Wd eS μ n N U w qI fit hI).1 A q d h N caps hN
  have m := ((rest A.shadow).2 N U w _ qI hI wt hA).1
  have s : Sends Sum.isLeft ((toRoot Y Prod.fst).run A.shadow) N := by
    intro i
    have c := (counts Y _ Prod.fst (fun o _ => o.2) A.shadow false).2.1 (fun _ => true) N
      (fun j => within_iff.2 (ends_of_all ((hA j).1.of_le (by rintro (_ | _ | _ | _) <;> simp [Move.toRoot])) (leaves_true _)).weak) i
    have e : (fun x : (Y.S.sum Y.Z₀).Z ⊕ Y.root.Q => !Sum.isLeft x) = Sum.elim (fun _ => false) fun _ => true := by
      funext x; cases x <;> rfl
    rw [e]
    exact (within_iff.1 c).calls
  dsimp only at key
  rw [if_pos s, if_pos m] at key
  exact key
theorem rowsMeet : RowsMeet := fun _ hr T L => ⟨fun _ _ _ _ _ _ _ => trivial, Nilas.Rows.fit hr T, Nilas.Rows.stock_bounded L⟩
end NilasRoot
