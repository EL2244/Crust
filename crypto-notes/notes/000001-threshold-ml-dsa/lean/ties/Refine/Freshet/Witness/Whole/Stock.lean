import Refine.Freshet.Statement.Prepare.Stock
import Refine.Freshet.Proof.Carry.Signer
import Refine.Freshet.Proof.Carry.Top
import Refine.Nilas.Witness.Stock
import Fips204.Proof.Claims
import Fips204.Proof.Fixed.Top
/-! # Forgers of identity keys as forgers of the standard -/
noncomputable section
namespace Refine.Freshet.Whole.Sound
open Common Fips204
open Refine.Mldsa (used)

abbrev Asks := Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option Bytes)
abbrev Passes := Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option Bytes)
def relayed : (x : Bytes ⊕ Bytes) → Passes (Two (fun _ => Out) (fun _ => Option Bytes) x)
  | .inl _ => pure 0
  | .inr m => (fun σ : Option Bytes => some (σ.getD [])) <$> call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Option Bytes) (.inr m)
theorem relayed_calls {α : Type} (p : Asks α) {n : ℕ} (h : p.Calls (·.isRight) n) : (p.via relayed).Calls (·.isRight) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with y | m
    · exact ih _ (h.2 _)
    · exact ⟨h.1, fun r => ih _ (h.2 _)⟩
/-- A program with no call of the table ends alike under both signers. -/
theorem same_end [Lock] (Y : Setting) (X : Xof) (sk : Bytes) {α τ : Type} (h : (x : Bytes) → τ → PMF (Out × τ)) (f : α → List Bytes → Prop) (p : Asks α)
    (hp : p.Calls (·.isLeft) 0) {l l' : List (Bytes × Option Bytes)} (e : l.map Prod.fst = l'.map Prod.fst) (T : τ) :
    (lawWith h ((p.serve ((Y.stock X).scheme.oracle sk) l).bind fun r => .ret (f r.1 (r.2.map Prod.fst))) T).map Prod.fst =
      (lawWith Env.closed.answer (((p.via relayed).serve ((Fixed.standardAt X used false).oracle sk) l').bind fun r =>
        .ret (f r.1 (r.2.map Prod.fst))) ()).map Prod.fst := by
  induction p generalizing l l' with
  | ret a => exact (PMF.pure_map ..).trans ((congrArg (fun v => PMF.pure (f a v)) e).trans (PMF.pure_map Prod.fst (_, ())).symm)
  | draw q k ih =>
    simp only [Prog.serve, Prog.via, Prog.bind, lawWith, PMF.map_bind]
    exact congrArg q.bind (funext fun b => ih b (hp b) e)
  | ask x k ih =>
    rcases x with y | m
    · exact absurd hp.1 (Nat.not_succ_le_zero 0)
    · show (PMF.bind (PMF.map _ _) _).map _ = (PMF.bind _ _).map _
      rw [PMF.bind_map, PMF.map_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun r => ih _ (hp.2 _) (congrArg (m :: ·) e))
theorem euf_stock [Lock] (Y : Setting) {X : Xof} (st : Refine.Nilas.IsStandard X Y.O.toRange.toOracles) (B : Bytes → Asks (Bytes × Bytes))
    (hB : ∀ pk, (B pk).Calls (·.isLeft) 0) : (Y.stock X).scheme.euf World.rom.env B ≤ Fixed.chance X used false false (toStandard B) := by
  have v (pk m σ) : (Y.O.verify 65 pk m σ = true) = (Refine.Mldsa.Filled ml65 pk ∧ verifyInternal ml65 X used pk m σ = some true) :=
    propext (st.verify .MlDsa65 pk m σ)
  have at_ {p p' q q' : PMF Prop} (e : p = p') (e' : q = q') (h : mean p' ind ≤ mean q' ind) : (p True).toReal ≤ (q True).toReal :=
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) (by rwa [e, e', ← mean_ind_true, ← mean_ind_true])
  refine at_ (PMF.pure_bind ..) (PMF.pure_bind ..) ?_
  show mean (PMF.map _ (PMF.bind (PMF.map _ _) _)) _ ≤ mean (PMF.map _ (PMF.bind _ _)) _
  erw [PMF.bind_map, PMF.map_bind, PMF.map_bind]
  refine (mean_bind ..).trans_le (le_of_le_of_eq (mean_mono _ fun ξ _ => ?_) (mean_bind ..).symm)
  have := same_end Y X ((keyGenInternal ml65 X used (.ofFn ξ)).getD ([], [])).2 World.rom.env.answer (fun (r : Bytes × Bytes) l =>
    verifyInternal ml65 X used ((keyGenInternal ml65 X used (.ofFn ξ)).getD ([], [])).1 r.1 r.2 = some true ∧ r.1 ∉ l) _
    (hB ((keyGenInternal ml65 X used (.ofFn ξ)).getD ([], [])).1) (l := []) (l' := []) rfl fun _ => none
  refine le_trans ?_ (le_of_eq (congrArg (mean · ind) this))
  erw [mean_map, mean_map, mean_lawWith_map, mean_lawWith_map]
  exact mean_mono _ fun r _ => ind_mono fun c => ⟨((v ..).mp c.1).2, c.2⟩

theorem stockKeys : StockKeys := by
  intro _ Y X ok st Z
  have zok : Z.Ok := ⟨ok.wide, ok.size, ok.corrupt, ok.keys, ok.row, ok.shapes, ok.coords, ok.onto, ok.lengths, ok.score, ok.runs⟩
  have any (n) (B : Z.scheme.Forger (Bytes × Bytes)) (c : ∀ pk, (B pk).Calls (·.isLeft) 0 ∧ (B pk).Calls (·.isRight) n) : AsStandard Z X n B :=
    have calls (pk) : (toStandard B pk).Calls (·.isRight) n := relayed_calls _ (c pk.1).2
    ⟨euf_stock Y st _ fun pk => (c pk).1, calls, (Fixed.back X used false false n _ le_rfl calls).1⟩
  refine ⟨zok, fun k hk ne => ?_, any, fun q n u i => ⟨fun E A h => any n _ ((carried Z E A q n u zok h).2.2.2.2 i),
    fun T O B h => any n _ ((notarizationCost Z B (fun _ => O) zok).2 q n u h T i)⟩⟩
  · obtain ⟨ξ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
    cases e : keyGenInternal ml65 X used (.ofFn ξ) with
    | none => exact absurd (by rw [e]; rfl) ne
    | some y =>
      obtain ⟨c1, c2⟩ := Fips204.correct ml65 (.inr (.inl rfl)) X used y.1 y.2
      obtain ⟨l, l', paired⟩ := c1 _ e
      refine ⟨l.trans (by decide +kernel), fun m σ hσ ne => ?_⟩
      obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hσ
      cases d : signInternal ml65 X used y.2 m (.ofFn r) with
      | none => exact absurd (by rw [Option.getD_some, d]; rfl) ne
      | some σ =>
        rw [Option.getD_some, d]
        exact ⟨(Refine.Nilas.Code.sign_length (.inr (.inl rfl)) d).trans (by decide +kernel),
          fun f => (st.verify .MlDsa65 ..).2 ⟨f, (c2 l' paired m _ [] [] σ).2.1 d⟩⟩
theorem stockMean : StockMean := by
  intro _ Y X ok st Z q n u O B hc terms bound
  have H (T) : ∑ i, Z.scheme.euf World.rom.env (toSigner T i (O T) B) ≤ bound T := by
    have each i := ((stockKeys Y X ok st).2.2.2 q n u i).2 T (O T) B hc
    refine (Finset.sum_le_sum (g := fun i => terms (toStandard (toSigner T i (O T) B)) + n ^ 2 / 2 ^ 256) fun i _ => ?_).trans_eq ?_
    · have := (each i).1.trans (each i).2.2
      simp only [terms]
      linarith
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  exact ⟨fun T => (Finset.sum_nonneg fun i _ => Env.pr_nonneg _ _).trans (H T),
    fun _ => MeasureTheory.lintegral_mono fun T => add_le_add (ENNReal.ofReal_le_ofReal (H T)) le_rfl⟩

end Refine.Freshet.Whole.Sound
