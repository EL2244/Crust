import LowerBounds.Trapdoor.Retrieval.Statement
import LowerBounds.Trapdoor.Proof.Parts
/-! # The proof of retrieval: padded blocks are uniform nonces -/
noncomputable section
namespace LowerBounds.Trapdoor.Retrieval
open Classical Function Common
open scoped ENNReal
variable {α β : Type}

theorem ex_each_map : ∀ (n : ℕ) (p : Fin n → PMF α) (f : Fin n → α → β) (F : (Fin n → β) → ℝ≥0∞),
    ex (each n fun i => (p i).map (f i)) F = ex (each n p) fun v => F fun i => f i (v i)
  | 0, p, f, F => by
    rw [show (each 0 fun i => (p i).map (f i) : PMF _) = PMF.pure Fin.elim0 from rfl,
      show (each 0 p : PMF _) = PMF.pure Fin.elim0 from rfl, ex_pure, ex_pure]
    exact congrArg F (Subsingleton.elim _ _)
  | n + 1, p, f, F => by
    rw [each_succ, each_succ]
    simp only [ex_bind, ex_pure, ex_map]
    congr 1; funext a
    rw [ex_each_map n (fun i => p i.succ) (fun i => f i.succ)]
    congr 1; funext v; congr 1; funext i
    exact Fin.cases rfl (fun _ => rfl) i
theorem ex_unif_add (x : Block) (F : Block → ℝ≥0∞) : (ex (unif Block) fun a => F (x + a)) = ex (unif Block) F := by
  simp only [ex, PMF.uniformOfFintype_apply]
  exact (Equiv.addLeft x).tsum_eq fun b => (Fintype.card Block : ℝ≥0∞)⁻¹ * F b
theorem block_nonce (b : Block) : block (nonce b) = b := by
  funext i
  have h := (b i).isLt
  have e : nonce b i + 524287 = (((b i).val : ℕ) : Fq) := by simp only [nonce, modq]; push_cast; ring
  apply Fin.ext
  rw [block, e, ZMod.val_natCast, Fin.val_ofNat, Nat.mod_eq_of_lt (show (b i).val < q by simp only [q]; omega),
    Nat.mod_eq_of_lt h]
theorem firstPass_some (f : Block → Option Sig) (x : Block) : ∀ (L : ℕ) (pad : Fin L → Block) (r : Sig × Fin L),
    firstPass f x L pad = some r → f (x + pad r.2) = some r.1
  | 0, _, r, _ => r.2.elim0
  | L + 1, pad, r, h => by
    rw [firstPass] at h
    rcases e : f (x + pad 0) with _ | s
    · rw [e, Option.elim_none, Option.map_eq_some_iff] at h
      obtain ⟨r', h', rfl⟩ := h
      exact firstPass_some f x L _ r' h'
    · rw [e, Option.elim_some] at h
      cases h; exact e
/-- On uniform pads, the server's loop is the signer's loop. -/
theorem firstPass_law (p : Prog Empty (fun _ => Unit) (Option Sig)) (f : Block → Option Sig)
    (hp : distr p = (unif Block).map f) (x : Block) : ∀ (L : ℕ) (F : Option Sig → ℝ≥0∞),
    ex (distr (firstSome p L)) F = ex (each L fun _ => unif Block) fun pad => F ((firstPass f x L pad).map Prod.fst)
  | 0, F => by
    rw [show distr (firstSome p 0) = PMF.pure none from distr_ret _, ex_pure]
    exact (ex_const _ _).symm
  | L + 1, F => by
    have : firstSome p (L + 1) = p.bind fun o => o.elim (firstSome p L) fun b => .ret (some b) := rfl
    rw [this, distr_bind, ex_bind, hp, ex_map, ← ex_unif_add x, each_succ, ex_bind]
    congr 1; funext a
    simp only [ex_bind, ex_pure, firstPass, Fin.cons_zero, Fin.tail_cons]
    rcases f (x + a) with _ | s
    · simp only [Option.elim_none, Option.map_map]
      exact firstPass_law p f hp x L F
    · simp only [Option.elim_some, distr_ret, ex_pure, Option.map_some, ex_const]
theorem ext_ex {p p' : PMF α} (h : ∀ F, ex p F = ex p' F) : p = p' := by
  ext a; rw [apply_eq_ex, apply_eq_ex, h]

theorem attemptOn_eq (H : Bytes → Out) (sk : (Rho × Mat) × Pair) (m : Bytes) (y : Vec 5 Fq) : attemptOn H sk m y =
    outcome H sk.1.2 sk.2 (take 64 (H (take 64 (H (PK.of sk.1 (image sk.1.2 sk.2)).encode) ++ m))) y := by
  unfold attemptOn outcome; rfl

variable {u L : ℕ} {H : Bytes → Out} {expandA : Rho → Mat} {full : Bool} {S : Merge (mldsa H expandA full L) u}
theorem signs_eq (w : S.View) (i : Fin u) (x : Block) : S.signs w i = (each L fun _ => unif Block).map fun pad =>
    (firstPass (fun b => attemptOn H (w.1 i).2 (S.msg i) (nonce b)) x L pad).map Prod.fst := ext_ex fun F => by
  refine Eq.trans ?_ (ex_map _ _ F).symm
  refine firstPass_law (Stock.attempt (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 (w.1 i).2.1.2
    (w.1 i).2.2 _) _ ?_ x L F
  rw [attempt_eq, distr_draw]
  simp only [distr_ret]
  exact PMF.bind_map ..
theorem allSome_map {A B : Type} (r : Fin u → Option (A × B)) :
    (allSome fun i => (r i).map Prod.fst) = (allSome r).map fun v i => (v i).1 := by
  unfold allSome
  by_cases h : ∀ i, (r i).isSome
  · rw [dif_pos h, dif_pos fun i => by simpa using h i]; simp
  · rw [dif_neg h, dif_neg fun a => h fun i => by simpa using a i]; rfl

theorem right_ge {j : Fin u} (E : Extractor S j) (db : Fin u → Block) : 1 - E.missWithState ≤ right E db := by
  rw [Extractor.missWithState, ← toReal_false, right]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [bind_apply_ex, bind_apply_ex]
  refine ex_mono _ fun p => ?_
  rw [Merge.missTest_false, S.ex_trial, funext fun i => signs_eq p.1 i (db i)]
  refine (ex_each_map u _ _ _).trans_le (ex_mono _ fun pad => ?_)
  refine le_trans ?_ (bind_apply_ex _ _ _).ge
  unfold Merge.step answer
  erw [allSome_map]
  rcases h : allSome fun i => firstPass (fun b => attemptOn H (p.1.1 i).2 (S.msg i) (nonce b)) (db i) L (pad i) with _ | r
  · erw [h]; exact (ex_pure none (S.right j (E.decode p.2 p.1))).trans_le zero_le
  · erw [h]
    refine (ex_map _ _ _).trans_le (le_trans (ex_mono _ fun y => ?_) (ex_map _ _ _).ge)
    have a₀ : attemptOn H (p.1.1 j).2 (S.msg j) (nonce (db j + pad j (r j).2)) = some (r j).1 :=
      firstPass_some (fun b => attemptOn H (p.1.1 j).2 (S.msg j) (nonce b)) (db j) L (pad j) (r j) (Merge.allSome_get h j)
    have a := outcome_fixes ((attemptOn_eq H (p.1.1 j).2 (S.msg j) (nonce (db j + pad j (r j).2))).symm.trans a₀)
    refine (apply_eq_ex (E.decode p.2 p.1 y) (r j).1).trans_le (le_trans (ex_mono _ fun g => ?_)
      ((apply_eq_ex _ _).trans (ex_map (E.decode p.2 p.1 y) _ _)).ge)
    split_ifs with e e'
    · exact le_rfl
    · refine absurd ?_ e'
      subst e
      exact congrArg some ((congrArg (fun v => block v - pad j (r j).2) a.symm).trans (by
        rw [block_nonce, add_sub_cancel_right]))
    all_goals exact zero_le

theorem claim (u : ℕ) : Claim u := by
  intro H expandA full L S C E δ δ' φ P
  refine ⟨fun db j => le_trans (by linarith [state_decodes P j]) (right_ge (E j) db), fun j j' T hT => ?_⟩
  have a := abs_le.1 (looks_real_claim S C E δ δ' φ P j _ hT)
  have b := abs_le.1 (looks_real_claim S C E δ δ' φ P j' _ hT)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end LowerBounds.Trapdoor.Retrieval
