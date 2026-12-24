import Aggregate.Main
/-! Controls: the games can be won and lost, each term is needed, and the premises can be met. -/
noncomputable section
namespace Aggregate.Witness
open Classical Common Form

/-- The proof system whose proof is the witness. It calls no hash. -/
abbrev plain {Stmt Wit : Type} (rel : Stmt → Wit → Prop) : ProofSystem Stmt where
  In := Empty
  Out := Unit
  Wit := Wit
  Pf := Wit
  rel := rel
  verify x w := pure (rel x w)
  extract _ _ w := w
theorem plain_cheats {Stmt Wit : Type} (rel : Stmt → Wit → Prop) (P) :
    (plain rel).cheats (fun x w => ¬ rel x w) P ≤ 0 := by
  simp [ProofSystem.cheats, chance_eq, ind, wp_const]
theorem plain_extracts {Stmt Wit : Type} (rel : Stmt → Wit → Prop) : (plain rel).Extracts 0 :=
  fun _ P _ => plain_cheats rel P
/-- The same system with an extractor that searches for a witness. -/
abbrev searching {Stmt : Type} (S : ProofSystem Stmt) [Nonempty S.Wit] : ProofSystem Stmt :=
  { S with extract := fun _ x _ => Classical.epsilon (S.rel x) }
/-- It extracts at the soundness error. So the cost of the extractor is what gives extraction its content. -/
theorem searching_extracts {Stmt : Type} (S : ProofSystem Stmt) [Nonempty S.Wit] {ε} (h : S.Sound ε) :
    (searching S).Extracts ε := fun n P hP => by
  refine le_trans (le_of_eq ?_) (h n P hP)
  have : ∀ x, (¬ S.rel x (Classical.epsilon (S.rel x))) = ∀ w, ¬ S.rel x w := fun x =>
    propext ⟨fun h w hw => h (Classical.epsilon_spec ⟨w, hw⟩), fun h => h _⟩
  simp only [ProofSystem.cheats, this]
  rfl
/-- A list of signatures, each checked by the stock verifier, loses the count of keys and nothing else. -/
theorem plainList (X : Fips204.Xof) (b : Fips204.Bound) (U : ℕ)
    (A : (flatForm X b (plain fun x (w : Bytes × Bytes → Bytes) =>
      ∀ e ∈ x, Fips204.verifyInternal Fips204.ml65 X b e.1 e.2 (w e) = some true) fun w => w).Adversary U) :
    advantage A.machine ≤ ∑ u, (mldsa65 X b).euf .closed (forger A.machine (fun _ => ()) (· = u) u) := by
  have h0 : ∀ P, (plain fun (x : List (Bytes × Bytes)) (w : Bytes × Bytes → Bytes) =>
      ∀ e ∈ x, Fips204.verifyInternal Fips204.ml65 X b e.1 e.2 (w e) = some true).cheats _ P ≤ 0 :=
    fun P => plain_cheats _ P
  exact (flat (mldsa65 X b) U _ A.machine fun _ _ _ o w e _ h he =>
    ⟨by simp [flatForm], le_rfl, fun _ => w e, rfl, b, h e he⟩).trans
    (add_le_of_nonpos_left ((failure_le A _ _).trans (h0 _)))

/-- A scheme whose verifier gives the verdict `v` on all inputs. -/
abbrev toy (v : Prop) : Scheme := ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure v⟩
/-- A digest whose planted table holds `w`, where an honest table holds a uniform bit. -/
abbrev bit (w : PMF Bool) : DigestScheme Unit :=
  ⟨Bool, Unit, Unit, Unit, 1, fun _ _ _ _ => True, w.map fun b => ((), fun _ => b), fun _ => 1, fun _ _ _ _ => ()⟩
/-- A form whose statement is the table's bit, whose verifier accepts if `ok` holds of it, and which asserts the empty
message under the one key. -/
abbrev form (v : Prop) (w : PMF Bool) (rel ok : Bool → Prop) : Form (toy v) (bit w) :=
  ⟨Bool, Unit, Empty, Unit, ⟨Empty, Unit, Unit, Unit, fun x _ => rel x, fun x _ => pure (ok x), fun _ _ _ => ()⟩,
    fun _ => False, fun _ _ _ => True, fun T _ _ => T (), fun _ => [((), [])], fun _ _ => (), fun _ _ => {()},
    fun _ _ _ => (), fun _ _ _ => ()⟩
/-- The machine of an adversary that makes the calls `first` and then submits. -/
def machine {v w rel} (ok : Bool → Prop) (first : List ((form v w rel ok).Call 1)) : (form v w rel ok).Machine 1 :=
  Adversary.machine fun _ _ _ => first.foldr (fun c k => .ask (.inl c) fun _ => k) (.ret ((), ()))
/-- The four terms of the two-layer bound, for the one key. -/
def terms {v w rel ok} (M : (form v w rel ok).Machine 1) : ℝ × ℝ × ℝ × ℝ :=
  (unextracted M, (bit w).gap (tester M (fun _ => ()) (· = 0) (form v w rel ok).proof.rel),
    (toy v).euf .closed (forger M (fun _ => ()) (· = 0) 0), inner (player M (fun _ => ()) (· = 0)))

theorem mean_table (f : Bool → ENNReal) : ∑' T : Unit → Bool, unif (Unit → Bool) T * f (T ()) = 2⁻¹ * (f true + f false) := by
  rw [← (Equiv.funUnique Unit Bool).symm.tsum_eq]
  simp [mul_add]
theorem mean_bit (f : Bool → ENNReal) : ∑' b : Bool, unif Bool b * f b = 2⁻¹ * (f true + f false) := by
  simp [mul_add]

/-- In toy schemes, each of the first four adversaries wins with three terms zero. An adversary that had the message
signed, or that corrupted the key, does not win. -/
def Controls : Prop :=
  let u := unif Bool
  (let M := machine (v := False) (w := u) (rel := fun _ => False) (fun _ => True) []
   advantage M = 1 ∧ (terms M).2 = (0, 0, 0)) ∧
  (let M := machine (v := False) (w := pure false) (rel := (· = true)) (· = true) []
   advantage M = 1 / 2 ∧ (terms M).1 = 0 ∧ (terms M).2.2 = (0, 0)) ∧
  (let M := machine (v := True) (w := u) (rel := fun _ => True) (fun _ => True) []
   advantage M = 1 ∧ (terms M).1 = 0 ∧ (terms M).2.1 = 0 ∧ (terms M).2.2.2 = 0) ∧
  (let M := machine (v := False) (w := u) (rel := fun _ => True) (fun _ => True) []
   advantage M = 1 ∧ (terms M).1 = 0 ∧ (terms M).2.1 = 0 ∧ (terms M).2.2.1 = 0) ∧
  advantage (machine (v := True) (w := u) (rel := fun _ => True) (fun _ => True) [.sign 0 []]) = 0 ∧
  advantage (machine (v := True) (w := u) (rel := fun _ => True) (fun _ => True) [.corrupt 0]) = 0

section
variable {v : Prop} {w : PMF Bool} {rel : Bool → Prop} (ok : Bool → Prop)
theorem mean_world (f : Unit × (Unit → Bool) → ENNReal) :
    ∑' z, (w.map fun b => ((), fun _ : Unit => b)) z * f z = ∑' b, w b * f ((), fun _ => b) := by
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [tsum_eq_single ((), fun _ => b) fun T hT => by simp [hT]]
  simp
theorem adv_eq : advantage (machine (v := v) (w := w) (rel := rel) ok []) =
    (2⁻¹ * (ind (ok true) + ind (ok false))).toReal := by
  simp only [advantage_eq, onTables, play, machine, Adversary.machine, List.foldr, bind_eq, pure_eq, ret_bind, serve_ret, wp_ret, Run.Forges,
    ← mean_table fun b => ind (ok b)]
  simp [wp_const]
theorem terms_eq : terms (machine (v := v) (w := w) (rel := rel) ok []) =
    ((2⁻¹ * (ind (ok true ∧ ¬ rel true) + ind (ok false ∧ ¬ rel false))).toReal,
      |(∑' b, w b * ind (ok b ∧ rel b)).toReal - (2⁻¹ * (ind (ok true ∧ rel true) + ind (ok false ∧ rel false))).toReal|,
      (ind v).toReal, (∑' b, w b * ind (ok b ∧ rel b ∧ ¬ v)).toReal) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [terms, unextracted, failure_eq, onTables, play, machine, Adversary.machine, List.foldr, bind_eq, pure_eq, ret_bind, serve_ret, wp_ret,
      ← mean_table fun b => ind (ok b ∧ ¬ rel b)]
    simp [wp_const]
  · simp only [terms, DigestScheme.gap, chance_eq, tester, play, machine, Adversary.machine, List.foldr, bind_eq, pure_eq, ret_bind, serve_ret, wp_ret,
      sample_bind, wp_draw, wp_bind, mean_world, ← mean_table fun b => ind (ok b ∧ rel b)]
    simp [Run.target, Run.Forges, List.finRange, SProd.sprod, List.product, wp_const]
  · have : ∀ B, (toy v).euf .closed B = chance _ := fun _ => rfl
    simp only [terms, this, chance_eq, forger, play, machine, Adversary.machine, List.foldr, bind_eq, pure_eq, ret_bind, serve_ret, wp_ret,
      sample_bind, wp_draw, wp_bind, serve_bind, serve_inside, inside_closed, serve_draw]
    simp only [List.map_nil, List.not_mem_nil, not_false_eq_true, and_true, wp_const, ENNReal.tsum_mul_right,
      PMF.tsum_coe, one_mul]
  · simp only [terms, Form.inner, wins_eq, atEnd, player, play, machine, Adversary.machine, List.foldr, bind_eq, pure_eq, ret_bind, serve_ret, wp_ret,
      wp_bind, mean_world]
    simp [Run.target, Run.Forges, List.finRange, SProd.sprod, List.product, wp_const, Candidate.Passes, Valid, Leaves]
end
theorem controls : Controls := by
  have two : (2⁻¹ * (1 + 1) : ENNReal) = 1 := by rw [one_add_one_eq_two, ENNReal.inv_mul_cancel] <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 4 (simp only [adv_eq, terms_eq, mean_bit]; simp [ind, two, (show (pure false : PMF Bool) = .pure false from rfl)])
  all_goals
    simp only [advantage_eq, onTables, play, machine, Adversary.machine, List.foldr, bind_eq, pure_eq, ret_bind, serve_ret, wp_ret, Run.Forges,
      ask_bind, serve_ask, host, inside_closed, keeps, map_eq, call_bind]
    simp [ind, wp_const]

end Aggregate.Witness
