import Aggregate.Witness.Games
/-! Controls: the game counts wins after other signatures and corruptions, a check that accepts all proofs loses it at ML-DSA-65, and
the bound for one proof with a digest needs binding, faithfulness and a digest that ignores the witness. -/
noncomputable section
namespace Aggregate.Witness
open Classical Common Form

/-- A scheme with one valid signature, which serves all messages. -/
abbrev stamp : Scheme := ⟨Unit, Unit, Bool, pure ((), ()), fun _ _ => pure (some true), fun _ _ s => pure (s = true)⟩
/-- A form that asserts the empty message, for a proof system on one statement. -/
abbrev single (D : DigestScheme Unit) (S : ProofSystem Unit) (digest : S.Wit → D.Value) (unpack : D.Digits → Bool) : Form stamp D :=
  ⟨Unit, Unit, Empty, Unit, S, fun _ => False, fun _ _ _ => True, fun _ _ _ => (), fun _ => [((), [])], fun _ _ => (),
    fun _ _ => {()}, fun _ w _ => digest w, fun _ _ => unpack⟩
/-- The proof is the signature. -/
abbrev carried := single (noDigest Bool) (plain fun _ (w : Bool) => w = true) id id
/-- It asks key 0 to sign another message, corrupts key 1 and hands in what it got. -/
def moved : carried.Adversary 2 := fun _ _ _ =>
  .ask (.inl (.sign 0 [0])) fun s => .ask (.inl (.corrupt 1)) fun _ => .ret ((), Option.getD (α := Bool) s false)
/-- A check that accepts each proof. Its extractor gives `w`. -/
abbrev credulous {Stmt Wit : Type} (rel : Stmt → Wit → Prop) (w : Wit) : ProofSystem Stmt :=
  ⟨Empty, Unit, Wit, Unit, rel, fun _ _ => pure True, fun _ _ _ => w⟩
/-- A digest that each value opens, and whose decoder gives the invalid signature. -/
abbrev loose : DigestScheme Unit :=
  ⟨Unit, Unit, Bool, Unit, 1, fun _ _ _ _ => True, pure ((), fun _ => ()), fun _ => 1, fun _ _ _ _ => false⟩
/-- The machine of the adversary that makes no call. -/
def idle {D rel w digest unpack} : (single D (credulous (Wit := Bool) rel w) digest unpack).Machine 1 :=
  Adversary.machine fun _ _ _ => .ret ((), ())
/-- The adversary wins, while the terms on hiding, forgery and soundness are zero. -/
def Escapes {D rel w digest unpack} (M : (single D (credulous (Wit := Bool) rel w) digest unpack).Machine 1) : Prop :=
  advantage M = 1 ∧ D.gap (tester M (fun _ => ()) (· = 0) ⊤) = 0 ∧ stamp.euf .closed (forger M (fun _ => ()) (· = 0) 0) = 0 ∧
    unsound M (fun _ => ()) = 0

/-- A signature on another message reaches the adversary, and neither it nor the corruption of another key excuses a forgery. At
ML-DSA-65 a check that accepts all proofs loses with certainty. One proof with a digest loses, with these terms zero, if the digest
binds for no trapdoor, if a true statement holds no valid signature, and if the digest is the witness. In the last two cases the
digest binds for all trapdoors, where the term for wide ones is zero. -/
def Strength : Prop := advantage moved.machine = 1 ∧
  (∀ X b sigs, ∃ A : (flatForm X b (credulous (fun _ (_ : Unit) => False) ()) sigs).Adversary 1, advantage A.machine = 1) ∧
  (let F := single loose (credulous (fun _ _ => True) true) (fun _ => ()) id
   Escapes (idle : F.Machine 1) ∧ unextracted (idle : F.Machine 1) = 0 ∧ F.Faithful ∧ ¬ loose.Binds ⊤ ∧ loose.Binds ⊥ ∧ loose.wide ⊥ = 1) ∧
  (let F := single (noDigest Bool) (credulous (fun _ _ => True) true) (fun _ => false) id
   Escapes (idle : F.Machine 1) ∧ unextracted (idle : F.Machine 1) = 0 ∧ ¬ F.Faithful ∧ (noDigest Bool).Binds ⊤ ∧
     (noDigest Bool).wide ⊤ = 0) ∧
  (let F := single (noDigest Bool) (credulous (fun _ w => w = true) false) id id
   Escapes (idle : F.Machine 1) ∧ F.Faithful ∧ (noDigest Bool).Binds ⊤)

theorem escapes {D : DigestScheme Unit} {rel w digest unpack} (h1 : ∃ w, rel () w)
    (h2 : ∀ K T, unpack (D.decode K T {()} (digest w)) = false) :
    Escapes (idle : (single D (credulous (Wit := Bool) rel w) digest unpack).Machine 1) := by
  obtain ⟨w₀, h1⟩ := h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [advantage_eq, onTables, play, idle, Adversary.machine, Run.Forges, ind, wp_const]
  · simp only [DigestScheme.gap, chance_eq, tester, play, idle, Adversary.machine, bind_eq, pure_eq, ret_bind, serve_ret, wp_ret,
      sample_bind, wp_draw, wp_bind]
    simp [Run.target, Run.Forges, List.finRange, SProd.sprod, List.product, wp_const, ind]
  · have : ∀ B, stamp.euf .closed B = chance _ := fun _ => rfl
    simp only [this, chance_eq, forger, play, idle, Adversary.machine, bind_eq, pure_eq, ret_bind, serve_ret, wp_ret,
      sample_bind, wp_draw, wp_bind, serve_bind, serve_inside, inside_closed, serve_draw]
    simp [Run.target, Run.Forges, List.finRange, SProd.sprod, List.product, wp_const, ind, decoded, h2]
  · simp only [unsound, failure_eq, onTables, play, idle, Adversary.machine, bind_eq, pure_eq, ret_bind, serve_ret, wp_ret]
    rw [show ind (_ ∧ ∀ w, ¬ rel () w) = 0 from ind_false fun h => h.2 w₀ h1]
    simp [wp_const]
theorem binds : (noDigest Bool).Binds ⊤ := fun _ _ _ _ _ _ _ _ _ _ h => h.symm
theorem strength : Strength := by
  have ext : ∀ D digest unpack, unextracted (idle : (single D (credulous (fun _ _ => True) true) digest unpack).Machine 1) = 0 :=
    fun _ _ _ => by simp [unextracted, failure_eq, onTables, ind, wp_const]
  refine ⟨?_, fun X b sigs => ⟨fun pk _ _ => .ret ([(pk 0, [])], ()), ?_⟩,
    ⟨escapes ⟨true, trivial⟩ fun _ _ => rfl, ext _ _ _, fun _ _ _ _ _ _ _ _ _ => ⟨by simp, le_rfl, fun _ => true, trivial, rfl⟩,
      fun h => ?_, fun _ _ _ _ _ _ _ h => h.elim, by simp only [wide_eq, Pi.bot_apply, Prop.bot_eq_false, not_false_eq_true, ind_true, mul_one, PMF.tsum_coe, ENNReal.toReal_one]⟩,
    ⟨escapes ⟨true, trivial⟩ fun _ _ => rfl, ext _ _ _, fun h => ?_, binds, wide_top⟩,
    escapes ⟨true, rfl⟩ fun _ _ => rfl, fun _ _ _ _ w _ _ h _ => ⟨by simp, le_rfl, fun _ => w, rfl, h⟩, binds⟩
  · simp only [advantage_eq, onTables, play, moved, Adversary.machine, bind_eq, pure_eq, ret_bind, serve_ret, wp_ret, Run.Forges,
      ask_bind, serve_ask, host, inside_closed, keeps, map_eq, call_bind]
    simp [ind, wp_const]
  · have one : ∀ {α : Type} (μ : PMF α) (f : α → ENNReal), (∀ a, f a = 1) → ∑' a, μ a * f a = 1 := fun μ f h => by
      simp only [h, mul_one, PMF.tsum_coe]
    rw [advantage_eq, onTables, congrArg (wp _) (funext (g := fun _ => 1) fun keys => one _ _ fun T => one _ _ fun s => ?_),
      wp_const, ENNReal.toReal_one]
    exact ind_true ⟨0, (pub keys 0, []), ⟨trivial, trivial⟩, List.mem_singleton.2 rfl, rfl, List.not_mem_nil, List.not_mem_nil⟩
  · exact Bool.false_ne_true (h () (fun _ => ()) () {()} () (fun _ => true) (by simp [show (pure _ : PMF _) = .pure _ from rfl]) trivial (by simp) le_rfl trivial)
  · obtain ⟨-, -, X, h1, h2⟩ := h (fun _ => ()) () [] () true ((), []) trivial trivial (by simp)
    exact Bool.false_ne_true (h1.symm.trans h2)
end Aggregate.Witness
