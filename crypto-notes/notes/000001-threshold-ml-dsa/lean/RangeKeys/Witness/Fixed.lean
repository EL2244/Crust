import RangeKeys.Witness.Basic
import RangeKeys.Proof.Inv
import Common.Tools.Verify
/-! # Runs under fixed functions, and the control with too many corrupt parties -/
noncomputable section
namespace RangeKeys.Witness
open Common ShortLived Classical Finset Function
variable {G : Setting} {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type}

theorem fixed_bind (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
/-- Each result under random oracles is a result under some fixed functions. -/
theorem exists_fixed (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) {x : α} (hx : x ∈ (lazy ν p T).support) :
    ∃ g : (z : Z) → V z, (∀ z v, T z = some v → g z = v) ∧ x ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret a => exact ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z v h => by simp [h], hx⟩
  | draw l k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
    obtain ⟨g, h1, h2⟩ := ih b T h
    exact ⟨g, h1, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, h2⟩⟩
  | ask z k ih =>
    simp only [lazy] at hx
    split at hx
    · rename_i v hv
      obtain ⟨g, h1, h2⟩ := ih v T hx
      exact ⟨g, h1, by rw [fixed, h1 z v hv]; exact h2⟩
    · rename_i hv
      obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
      obtain ⟨g, h1, h2⟩ := ih v _ h
      refine ⟨g, fun z' v' e => h1 z' v' ?_, by rw [fixed, h1 z v (update_self ..)]; exact h2⟩
      rw [update_of_ne (by rintro rfl; simp [hv] at e)]; exact e
/-- Each result under the functions `g` meets `P`. -/
def At (g : (z : Z) → V z) (P : α → Prop) (p : Prog Z V α) : Prop := ∀ x ∈ (fixed g p).support, P x
variable {g : (z : Z) → V z} {P : α → Prop} {P' : β → Prop}
theorem At.bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : At g P p) (hf : ∀ a, P a → At g P' (f a)) :
    At g P' (p >>= f) := fun x hx => by
  rw [fixed_bind] at hx
  obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
  exact hf a (hp a ha) x h
theorem At.any (p : Prog Z V α) {f : α → Prog Z V β} (hf : ∀ a, At g P' (f a)) : At g P' (p >>= f) :=
  At.bind (P := fun _ => True) (fun _ _ => trivial) fun a _ => hf a
theorem At.pure {a : α} (h : P a) : At g P (pure a) := fun x hx => by
  rwa [show x = a from (PMF.mem_support_pure_iff _ _).1 hx]
theorem At.of_eq {p : Prog Z V α} {a : α} (e : fixed g p = .pure a) (h : P a) : At g P p := fun x hx => by
  rw [e] at hx; rwa [show x = a from (PMF.mem_support_pure_iff _ _).1 hx]
theorem chance_of_at (𝒜 : Adversary G) {E : Ending G → Prop} (h : ∀ g, At g E (game 𝒜)) : chance 𝒜 E = 1 := by
  have h1 : ∀ x ∈ (lazy Point.law (E <$> game 𝒜) fun _ => none).support, x = True := fun x hx => by
    obtain ⟨g, -, h2⟩ := exists_fixed _ _ _ hx
    exact At.bind (P' := (· = True)) (h g) (fun e he => At.pure (eq_true he)) x h2
  have h2 : lazy Point.law (E <$> game 𝒜) (fun _ => none) True = 1 :=
    (PMF.apply_eq_one_iff _ _).2 (Set.Subset.antisymm (fun x hx => h1 x hx) fun x hx => by
      obtain ⟨y, hy⟩ := PMF.support_nonempty (lazy Point.law (E <$> game 𝒜) fun _ => none)
      rw [Set.mem_singleton_iff.1 hx, ← h1 y hy]; exact hy)
  rw [chance, h2]; rfl
theorem fixed_via (g : (z : Z') → V' z) {h : (z : Z) → Prog Z' V' (V z)} {u : (z : Z) → V z}
    (e : ∀ z, fixed g (h z) = .pure (u z)) (p : Prog Z V α) : fixed g (p.via h) = fixed u p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact (fixed_bind g (h z) _).trans (by rw [e, PMF.pure_bind]; exact ih _)

/-- The adversary that names the key 0 and signs with `z = 0`. -/
def overrun (who : Fin G.D ↪ Party G) (σ : G.Γ.Sig) : Adversary G := fun i => do
  let pk : PK := ⟨i.1.1, i.1.2, 0⟩
  let mu ← digest (fun x => (call (Move.hash x) : Prog (Move G) Move.Reply Out)) pk []
  let o : Out ← call (Move.hash (mu ++ w1Encode 0))
  pure ⟨pk, [], who, fun _ => σ, [], [⟨take 48 o, 0, 0⟩]⟩
theorem w1At_zero (a : Rho × Mat) (ct : Bytes) (o : Out) : w1At ⟨a.1, a.2, 0⟩ ⟨ct, 0, 0⟩ o = 0 := by
  have : scaleUp 0 = 0 := by funext i; simp [scaleUp]
  rw [w1At_eq]; funext i
  simp only [this, app_zero, scale_zero, sub_zero, Pi.zero_apply]; decide
theorem overrun_wins : Overrun := by
  intro G who hw ⟨σ⟩
  refine ⟨overrun who σ, ⟨fun i => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun i _ _ _ => le_rfl⟩,
    fun i => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, chance_of_at _ fun g => ?_⟩
  refine At.any _ fun a => At.any _ fun k => ?_
  let H (x : Bytes) : Out := g (.h x)
  let pk : PK := ⟨a.1, a.2, 0⟩
  let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ [])) ++ w1Encode 0))
  refine At.bind (P := (· = (⟨pk, [], who, fun _ => σ, [], [⟨ct, 0, 0⟩]⟩, .empty))) (At.of_eq rfl rfl) ?_
  rintro _ rfl
  refine At.bind (P := id) ?_ fun ok h => At.pure ⟨h, ?_⟩
  · intro x hx
    rw [fixed_via g (u := H) fun _ => rfl] at hx
    refine At.any (g := H) (P' := id) _ (fun card => At.of_eq (a := _) rfl ?_) x hx
    refine ⟨fun i hi => absurd (hw i) hi, fun _ => rfl, List.nodup_singleton _, fun b hb => ?_⟩
    rw [List.mem_singleton.1 hb]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [size_lt_iff (by norm_num)]; intro i; simp [centred]
    · exact congrArg (fun w => take 48 (H (_ ++ w1Encode w))) (w1At_zero a ct (H ct)).symm
    · simp [weight]
  · have : (State.empty : State G).heldOn a pk [] = ∅ := by
      rw [State.heldOn, filter_eq_empty_iff]; rintro x - ⟨l, π, r, t, h, -⟩; simp [State.HoldsRequest, State.empty] at h
    show #((State.empty : State G).heldOn a pk []) < 1
    rw [this]; exact Nat.one_pos
end RangeKeys.Witness
