import Refine.Yedoma.Statement.Coordinated
import Refine.Yedoma.Proof.Script
import Refine.Mldsa.Main
import Fips204.Proof.RoundTrip
import Refine.Yedoma.Proof.Coordinator.Needs
/-! # Running the coordinator's steps, and the key of a group -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64)

@[simp] theorem run_reply [Engine] {α : Type} {o : Option α} {c : Yedoma.Coordinator} {r : α × Yedoma.Coordinator} :
    Coordinator.reply o c = some r ↔ ∃ a, o = some a ∧ r = (a, c) := by
  cases o <;> simp [Coordinator.reply, eq_comm]
@[simp] theorem run_get {σ : Type} (s : σ) : (get : Does σ σ) s = some (s, s) := rfl
@[simp] theorem run_set {σ : Type} (t s : σ) : (set t : Does σ PUnit) s = some (⟨⟩, t) := rfl
@[simp] theorem run_modify {σ : Type} (f : σ → σ) (s : σ) : (modify f : Does σ PUnit) s = some (⟨⟩, f s) := rfl
theorem get_bind {σ α : Type} (f : σ → Does σ α) (s : σ) : (get >>= f) s = f s s := rfl
theorem set_bind {σ α : Type} (t : σ) (f : PUnit → Does σ α) (s : σ) : ((set t : Does σ PUnit) >>= f) s = f ⟨⟩ t := rfl
theorem modify_bind {σ α : Type} (g : σ → σ) (f : PUnit → Does σ α) (s : σ) : ((modify g : Does σ PUnit) >>= f) s = f ⟨⟩ (g s) := rfl
theorem need_bind {σ α : Type} {p : Prop} {f : Unit → Does σ α} {s : σ} {r} : (need p >>= f) s = some r ↔ p ∧ f () s = some r := by
  rw [run_bind]; exact ⟨fun ⟨_, _, h, e⟩ => by obtain ⟨hp, ⟨⟩⟩ := run_need.1 h; exact ⟨hp, e⟩, fun ⟨hp, e⟩ => ⟨_, _, run_need.2 ⟨hp, rfl⟩, e⟩⟩
theorem reply_bind [Engine] {α β : Type} {o : Option α} {f : α → Coordinator.Acts β} {c r} :
    (Coordinator.reply o >>= f) c = some r ↔ ∃ a, o = some a ∧ f a c = some r := by
  cases o <;> simp
theorem ite_spec {α : Type} {q : Prop} {i : Decidable q} {a b : Result α} {p : α → Prop} (ha : q → a ⦃ p ⦄) (hb : ¬ q → b ⦃ p ⦄) :
    (@ite _ q i a b) ⦃ p ⦄ := by by_cases h : q <;> simp [h, ha, hb]
theorem vec_clone {α : Type} {I : core.clone.Clone α} (h : ∀ a, I.clone a = ok a) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone I v ⦃ r => r = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  step with Slice.clone_spec (fun x _ => h x) as ⟨s, hs⟩
  subst hs; rfl
theorem arr_clone {α : Type} {N : Usize} {I : core.clone.Clone α} (h : ∀ a, I.clone a = ok a) (a : Array α N) :
    core.array.CloneArray.clone I a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec I a fun x _ => h x)
  exact e
theorem branch_ok {α ε : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α ε) = ok (.Continue a) := rfl
theorem branch_err {α ε : Type} (e : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) = ok (.Break (.Err e)) := rfl
theorem residual_err {α : Type} (e : seed_engine.Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame seed_engine.Abort) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
theorem matches_cases {α β : Type} {rel : α → β → Prop} {r x} (h : Matches rel r x) :
    (∃ a b, r = .Ok a ∧ x = .ok b ∧ rel a b) ∨ ∃ e, r = .Err e ∧ x = .error e := by
  cases r <;> cases x <;> simp_all [Matches]

theorem start_idle [Engine] {c : Yedoma.Coordinator} {closes} (h : c.books.message = none ∨ c.live ≠ none) :
    Coordinator.start closes c = some (.error .Order, c) := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, m, _, _, _, _, _⟩, _, l⟩ := c
  cases m <;> cases l <;> first | rfl | simp at h
theorem start_on [Engine] {c : Yedoma.Coordinator} {closes m} (h : c.books.message = some m) (hl : c.live = none) :
    Coordinator.start closes c = (if c.books.gated = 0 then pure (.ok (.empty (.replicate (closes.toNat * c.p.t) [2])))
      else Coordinator.launch m : Coordinator.Acts _) { c with books.ended := none } := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, m, _, _, _, _, _⟩, _, l⟩ := c
  cases h; cases hl; rfl

/-- The key of a sound group is the expansion of its public key. -/
theorem pk_facts {g G} (h : IsGroup g G) : G.pk.length = 1952 ∧ (Fips204.pkDecode Fips204.ml65 G.pk).1 = G.rho ∧
    G.A ∈ Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used G.rho := by
  obtain ⟨⟨⟨h1, -, h3⟩, -, -⟩, rfl⟩ := h
  have := Fips204.pk_trip (p := Fips204.ml65) (Group.of g).rho ((polys 6 (Group.of g).t).map (·.map fun x => (Fips204.power2Round x).1)) h1
    fun i j => by
      have := Fips204.power2Round_spec (polys 6 (Group.of g).t)[i][j]
      simp only [Fin.getElem_fin, Vector.getElem_map] at this ⊢
      omega
  refine ⟨this.1, congrArg Prod.fst this.2, ?_⟩
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 h3
  rw [Group.A, ← Mldsa.expandA_total hA]; exact hA

end Refine.Yedoma.Proof.Coordinator
