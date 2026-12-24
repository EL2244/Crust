import Ogive.Proof.Pairs.RealBase
import Ogive.Proof.Shared.Eval
/-! # Two pairs: the game, in the box with books -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Finset Function Common Common.Hop
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s : Pair}
/-- The rest of a run, in the game and on names. -/
def rest₀ (a : Rho × Mat) (s : Pair) (p : Foe slots Γ) (σ : Pairs.State slots Γ) : Pairs.Code slots Γ Bool :=
  p.serve (reply₀ a (some s)) σ >>= fun r => verdict₀ a r.1 r.2
def rest₁ (a : Rho × Mat) (s : Pair) (p : Foe slots Γ) (σ : All slots Γ) : Below slots Γ Bool :=
  p.serve (reply false a s) σ >>= fun r => Prod.fst <$> verdict a s r.1 r.2.1 r.2.2
abbrev orc (G : (terms slots Γ a.2 s).Table) : Table slots Γ := G.pub
def Finishes (r : Bool × Books' slots Γ a.2 s) : Prop :=
  (r.1 ∧ Sound r.2.1 ∨ r.2.2.hit) ∧ r.2.2.charge ≤ owed (r.2.2.count + r.2.2.tried.length)
theorem rest₀_ask (x k σ) : rest₀ (slots := slots) (Γ := Γ) a s (.ask x k) σ = reply₀ a (some s) x σ >>= fun r => rest₀ a s (k r.1) r.2 := Law.bind_assoc ..
theorem rest₁_ask (x k σ) : rest₁ (slots := slots) (Γ := Γ) a s (.ask x k) σ = reply false a s x σ >>= fun r => rest₁ a s (k r.1) r.2 := Law.bind_assoc ..
theorem real_at (books : Books) (moves : Moves) (G : (terms slots Γ a.2 s).Table) (B : Foe slots Γ) :
    fixed (orc G) (rest₀ a s B .start) true ≤ mean (lawWith (kept G) (rest₁ a s B (.start, .start)) ([], .start)) fun r => ind (Finishes r) := by
  obtain ⟨Book, b₀, out, step⟩ := books slots Γ a.2 s G
  obtain ⟨Good, g₀, tossed, moved, last⟩ := moves slots Γ a s G.pub (early G) (solves_early G)
  have clean ℓ τ (b : Book ℓ τ) := (out ℓ τ b).2
  have won (p : Below slots Γ Bool) (k : Books' slots Γ a.2 s) (b : Book k.1 k.2) (h : k.2.hit) : 1 ≤ mean (lawWith (kept G) p k) fun r => ind (Finishes r) :=
    le_mean _ fun r m => let ⟨b', h'⟩ := won_run step p ⟨b, h⟩ r m; (ind_pos (show Finishes r from ⟨.inr h', (out _ _ b').1⟩)).ge
  suffices h : ∀ (p : Foe slots Γ) σ₀ σ (k : Books' slots Γ a.2 s), Book k.1 k.2 → k.2.hit ∨ Good σ₀ σ k.1 →
      fixed (orc G) (rest₀ a s p σ₀) true ≤ mean (lawWith (kept G) (rest₁ a s p σ) k) fun r => ind (Finishes r) from h B _ _ ([], .start) b₀ (.inr g₀)
  intro p
  have cases {σ₀ σ} {k : Books' slots Γ a.2 s} {p : Foe slots Γ} (b : Book k.1 k.2) (h : k.2.hit ∨ Good σ₀ σ k.1)
      (go : Good σ₀ σ k.1 → Clean k.1 G.pub (early G) → fixed (orc G) (rest₀ a s p σ₀) true ≤ mean (lawWith (kept G) (rest₁ a s p σ) k) fun r => ind (Finishes r)) :
      fixed (orc G) (rest₀ a s p σ₀) true ≤ mean (lawWith (kept G) (rest₁ a s p σ) k) fun r => ind (Finishes r) := by
    by_cases w : k.2.hit
    · exact (PMF.coe_le_one _ _).trans (won _ k b w)
    · exact go (h.resolve_left w) ((clean _ _ b).resolve_left w)
  induction p with
  | ret o =>
    refine fun σ₀ σ k b h => cases b h fun good c => ?_
    have n : NoDraw (verdict₀ a o σ₀) := noDraw_elim trivial fun _ => noDraw_wins _ _ _ _
    show fixed (orc G) (verdict₀ a o σ₀) true ≤ mean (lawWith (kept G) (Prod.fst <$> verdict a s o σ.1 σ.2) k) _
    rw [fixed_eval _ n, lawWith_map, mean_map, PMF.pure_apply]
    split_ifs with e
    · refine le_mean _ fun r m => (ind_pos ?_).ge
      obtain ⟨b', h'⟩ := safe_boxed step clean (last o σ₀ σ k.1 good c) b r m
      refine ⟨?_, (out _ _ b').1⟩
      rcases clean _ _ b' with w | c'
      · exact .inr w
      · exact h'.symm.imp_left fun e' => ⟨e'.trans e.symm, c'.sound⟩
    · exact zero_le
  | draw q f ih =>
    intro σ₀ σ k b h
    exact (bind_true _ _).trans_le ((avg_le_avg fun y _ => ih y σ₀ σ k b h).trans_eq (mean_bind ..).symm)
  | ask x f ih =>
    refine fun σ₀ σ k b h => cases b h fun good c => ?_
    rw [rest₀_ask, rest₁_ask]
    by_cases e : ∀ i S J, x ≠ .inr (.toss i S J)
    · obtain ⟨n, safe⟩ := moved x σ₀ σ k.1 e good c
      rw [fixed_bind, fixed_eval _ n, PMF.pure_bind, Prog.bind_eq, lawWith_bind, mean_bind]
      refine le_mean _ fun r m => ?_
      obtain ⟨b', h'⟩ := safe_boxed step clean safe b r m
      rcases h' with w | ⟨e', good'⟩
      · exact (PMF.coe_le_one _ _).trans (won _ r.2 b' w)
      · rw [e']; exact ih _ _ _ r.2 b' (.inr good')
    · push Not at e
      obtain ⟨i, S, J, rfl⟩ := e
      obtain ⟨key, more⟩ := tossed σ₀ σ k.1 good
      obtain ⟨σ, t⟩ := σ
      simp only [reply₀, Pairs.answer, Pairs.toss, reply, answer, key]
      split_ifs with d
      · refine (bind_true _ _).trans_le ((avg_le_avg fun y _ => ?_).trans_eq (mean_bind ..).symm)
        exact ih (some y) _ _ k b (.inr (more ⟨S, _, J, y⟩ d.1 d.2.2.1 (d.2.2.2.2.2.choose_spec.trans_ne d.2.1)))
      · exact ih none _ _ k b (.inr good)
theorem lazy_le' {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by rw [one_mul, add_zero]; exact (h g).trans le_self_add
theorem owed_mono {m n : ℕ} (h : m ≤ n) : owed m ≤ owed n := by unfold owed; gcongr
theorem real : Real := by
  intro books moves slots Γ a s B m calls
  rw [gameAt, chance_on, Terms.game, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (congrArg (· true) (Terms.lazy_pub (𝒯 := terms slots Γ a.2 s) (rest₀ a s B .start))).ge.trans ?_
  refine lazy_le' _ fun G => ?_
  have e (p : Pairs.Code slots Γ Bool) : fixed G (p.via (Terms.pub (𝒯 := terms slots Γ a.2 s))) = fixed (orc G) p := by
    induction p with
    | ret b => rfl
    | draw q k ih => exact congrArg _ (funext ih)
    | ask z k ih => exact ih _
  refine (congrArg (· true) (e _)).trans_le ?_
  refine (real_at books moves G B).trans ?_
  have counted := Terms.size_along (Terms.books_step false G) (fun τ => τ.count + τ.tried.length) (fun x => x.isCounted || x.isTest)
    (fun τ x y => by
      have := τ.count_next (Terms.val false G) x y; have := τ.tried_next (Terms.val false G) x y
      cases x <;> simp only [Terms.Call.isCounted, Terms.Call.isTest, Bool.toNat_true, Bool.toNat_false, Bool.or_false, Bool.or_true] at * <;> omega)
    (s := .start) calls
  rw [play, pure_bind, fixed_bind, bind_true, Terms.fixed_serve_steps]
  have law : lawWith (Terms.steps false G) (boxed a s (whole false a s B) ()) .start =
      (lawWith (kept G) (rest₁ a s B (.start, .start)) ([], .start)).map fun r => (decide (r.1 ∧ Sound r.2.1), r.2.2) := by
    rw [boxed, logged, Common.via_map, lawWith_map, lawWith_kept, PMF.map_comp]; rfl
  change ∀ r ∈ (lawWith (Terms.steps false G) _ _).support, _ at counted
  rw [law] at counted ⊢
  rw [avg_map]
  refine mean_mono _ fun r hr => ?_
  by_cases h : Finishes r
  · have c := counted _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
    have : (decide (r.1 ∧ Sound r.2.1) = true ∨ r.2.2.hit) ∧ r.2.2.charge ≤ owed m :=
      ⟨h.1.imp_left decide_eq_true, h.2.trans (owed_mono (by simpa [Terms.State.start, Terms.State.count] using c))⟩
    rw [ind_pos h]
    simp only [comp_apply, fixed_pure, this, and_self, decide_true, PMF.pure_apply_self, le_refl]
  · rw [ind_neg h]; exact zero_le
end Ogive.Pairs.Sym
