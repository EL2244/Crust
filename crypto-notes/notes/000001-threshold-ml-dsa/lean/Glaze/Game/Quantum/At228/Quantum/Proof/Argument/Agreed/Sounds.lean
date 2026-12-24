import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.SoundsPull
import Glaze.Game.Quantum.At228.Proof.Argument.Sound
import Glaze.Game.Quantum.At228.Proof.Argument.Counted
import Glaze.Game.Proof.Argument.Lifts
/-! # The board rarely differs: an opening that checks against the root of a cheater -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds eight_le leafOf_early lift lifts notes proves short upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Short short)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Agree
export Glaze.Game.Quantum.Argument.Agree (Walks short_fin walks_bind walks_each walks_map walks_pure)
end Glaze.Game.At228.Quantum.Argument.Agree
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {V : Trail Γ} {D : DB (Cell Γ) Dig} {γ : Tables Γ} {W : Dig → Dig → Dig → Prop}
  {seen : Finset Dig} {g : Bench Γ}

/-! ## The path of a cheater uses no written node -/
/-- An entry whose key starts a value of an honest tree is a node over such values or the digest of an honest block. -/
theorem Ours.entry (h : V.Fits D γ) {z : Dig} (o : Ours V C z) {c y} (k : V (.hash c) y) (e : narrow y = narrow z) :
    (∃ l r, c = .inr (.inr (.inr (.inr (l, r)))) ∧ Ours V C l ∧ Ours V C r) ∨
      ∃ a root t, c = .inr (.inr (.inr (.inl (a, root, t)))) ∧ a.2.1 ∉ C := by
  cases o with
  | label l => exact (h.clean _ _ _ (h.hash _ _ k) l e).elim
  | leaf l => exact (h.clean _ _ _ (h.hash _ _ k) l (e.trans (At228.Argument.narrow_widen _))).elim
  | zero => exact (h.zero _ _ (h.hash _ _ k) e).elim
  | block n s => exact .inr ⟨_, _, _, h.same k s (e.trans (At228.Argument.narrow_widen _)), n⟩
  | node s l r => exact .inl ⟨_, _, h.same k s e, l, r⟩
theorem Ours.kids (h : V.Fits D γ) (sp : Spine V C W seen g) {l r z} (j : Joined V W l r z) (o : Ours V C z) : Ours V C l ∧ Ours V C r := by
  rcases j with s | w
  · obtain ⟨l', r', e, a, b⟩ | ⟨_, _, _, e, -⟩ := o.entry h s rfl
    · obtain ⟨rfl, rfl⟩ : l = l' ∧ r = r' := by simpa using e
      exact ⟨a, b⟩
    · cases e
  · exact (sp.ours _ _ _ w).2.2
theorem Ours.down (h : V.Fits D γ) (sp : Spine V C W seen g) {d p x z} (l : Leads (Joined V W) d p x z) (o : Ours V C z) : Ours V C x := by
  induction d generalizing p z with
  | zero => exact l.2 ▸ o
  | succ d ih =>
    obtain ⟨a, b, j, l⟩ := l
    split at l
    exacts [ih l (o.kids h sp j).1, ih l (o.kids h sp j).2]
theorem stored_path (h : V.Fits D γ) (sp : Spine V C W seen g) {d p x z} (l : Leads (Joined V W) d p x z) (n : ¬ Ours V C x) :
    Leads (Stored V) d p x z := by
  induction d generalizing p z with
  | zero => exact l
  | succ d ih =>
    obtain ⟨a, b, j, l⟩ := l
    refine ⟨a, b, j.resolve_right fun w => n ?_, ?_⟩
    · split at l
      exacts [(sp.ours _ _ _ w).2.2.1.down h sp l, (sp.ours _ _ _ w).2.2.2.down h sp l]
    · split at l <;> simp only [*, if_true, if_false] <;> exact ih l

/-! ## Reads under the name of a cheater -/
section
variable (clear : Clear C g) {b : Name Γ} (bad : b.2.1 ∈ C) {a : Short Γ} (near : short b = some a)
include clear bad near
theorem says_leaf {p x salt u} (k : Says V g (.leaf b p x salt) u) : ∃ y, V (.hash (.inl (a, p, x, some salt))) y ∧ narrow y = u := by
  simp only [Says, Bench.read, near, Option.elim_some, salted, (clear b bad).2.1, Option.filter_none, Option.elim_none, walks_map,
    walks_stored] at k
  exact k.imp fun _ k => ⟨k.1, k.2.symm⟩
theorem says_entries {n x salt u} (lt : n < Γ.ρ.K) (k : Says V g (.entries b n x salt) u) :
    ∃ y, V (.hash (.inr (.inl (a, ⟨n, lt⟩, x, some salt)))) y ∧ narrow y = u := by
  simp only [Says, Bench.read, dif_pos lt, near, Option.elim_some, salted, (clear b bad).2.2, Option.filter_none, Option.elim_none, walks_map,
    walks_stored] at k
  exact k.imp fun _ k => ⟨k.1, k.2.symm⟩
end
theorem says_finish {t : Start Γ} {q v n w} (free : g.toil t.1 = none) (k : Says V g (.finish t q v n) w) : V.told (.inl (.finish t q v n)) w := by
  simp only [Says, Bench.read, free, Option.filter_none, Option.elim_none] at k
  exact (walks_apart ..).1 k

/-- A proof that checks has polynomials behind it whose columns meet all constraints, if all databases that fit give the leaves `xs`. -/
theorem proof_sound (hS : Solid) (h : V.Fits D γ) (clear : Clear C g) {π : Proof} {b : Name Γ} {a c d x xs} {yes : Prop} (bad : b.2.1 ∈ C)
    (near : short b = some a) (pin : ∀ D γ, V.Fits D γ → leavesAt D b π.root = xs) (k : Walks (Says V g) (π.check b c d x) yes) (y : yes)
    (calm : ¬ ∃ z, V.Struck z) : (∀ k, |c.2.2.1 k| ≤ 1) ∧ ∃ R ∈ rowsIn π.test xs (γ (.inl (.degree b π.root))),
      Solves Γ.ρ c fun p => held (colsOf R) p + offset x π.later p := by
  obtain ⟨γ', μ, e, w, -, h₂, h₃, h₄, h₅, small, zero, ids, all⟩ := proof_read k y
  replace h₂ : V.told (.inl (.degree b π.root)) γ' := (walks_apart ..).1 h₂
  replace h₃ := (walks_apart (.inl (.mix _)) _).1 h₃
  replace h₄ := (walks_apart (.inl (.points ..)) _).1 h₄
  replace h₅ := says_finish (clear b bad).1 h₅
  have key := hS Γ (leavesAt D) γ (b, c, d, x, π.root, π.test, π.later) π.q π.v π.nonce
  have e₂ := h.told _ _ h₂; have e₃ := h.told _ _ h₃; have e₄ := h.told _ _ h₄; have e₅ := h.told _ _ h₅
  have e₀ := pin D γ h
  have hit {z w} (t : V.told (.inl z) w) (i : IsChallenge z) (u : ∀ D γ, V.Fits D γ → Unlucky (leavesAt D) γ z w) : False := calm ⟨z, i, w, t, u⟩
  simp only [tested, e₂, e₃, e₄, e₅, e₀, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at key
  rw [e₂]
  refine ⟨small, key (Trail.told_law h₄) ids (fun p hp => ?_) ⟨fun u => hit h₂ trivial (fun D' γ₁ f => ?_),
    fun u => hit h₃ trivial (fun D' γ₁ f => ?_), fun u => hit h₄ trivial (fun D' γ₁ f => ?_)⟩
    fun u => hit h₅ trivial (fun D' γ₁ f => ?_)⟩
  · obtain ⟨top, salt, u, s, l⟩ := all p hp
    obtain ⟨y, s', rfl⟩ := says_leaf clear bad near s
    exact ⟨top, e₀ ▸ h.leaf near s' (l.mono fun _ _ _ => says_node.1)⟩
  · simpa only [Unlucky, e₀, pin D' γ₁ f] using u
  · simpa only [Unlucky, tested, e₀, e₂, pin D' γ₁ f, f.told _ _ h₂] using u
  · simpa only [Unlucky, tested, e₀, e₂, e₃, pin D' γ₁ f, f.told _ _ h₂, f.told _ _ h₃] using u
  · simp only [Unlucky, tested, pin D' γ₁ f, f.told _ _ h₂, f.told _ _ h₄]
    exact ⟨zero, .inl u⟩

attribute [local irreducible] each measure columns
theorem sounds_of (hS : Solid) : Sounds := by
  intro Γ C V D γ W seen g r B c o e ok row h sp clear bad few tame pulled k yes
  refine or_iff_not_imp_right.2 fun calm => ?_
  obtain ⟨lt, ⟨u, entries, up₁⟩, up₂, yes', k, y⟩ := opening_read ((walks_reads ..).1 k) yes
  rw [show c.shown.1 = c.n from rfl] at lt entries up₁ up₂ k
  have K := At228.Argument.eight_le row
  have lt₁ : c.n / Γ.ρ.K < B := Nat.div_lt_of_lt_mul (mul_comm B _ ▸ lt)
  have lt₂ : c.n % Γ.ρ.K < Γ.ρ.K := Nat.mod_lt _ (by omega)
  have lt₃ : c.n / Γ.ρ.K < 2 ^ 16 := lt_of_le_of_lt (Nat.div_le_self ..) (lt.trans few)
  have near := short_fin r ⟨_, lt₃⟩
  obtain ⟨u, held', rfl⟩ := says_entries clear (b := (r.1, r.2.1, c.n / Γ.ρ.K)) bad near lt₂ entries
  obtain ⟨-, -, -, -, block, deg, -⟩ := proof_read k y
  obtain ⟨v, block, same⟩ := (says_block near).1 block
  have up₁ := stored_path h sp (up₁.mono fun _ _ _ => says_tree sp) fun o => by
    obtain ⟨_, _, e, -⟩ | ⟨_, _, _, e, -⟩ := o.entry h held' (At228.Argument.narrow_widen _).symm <;> cases e
  have up₂ := stored_path h sp (up₂.mono fun _ _ _ => says_tree sp) fun o => by
    obtain ⟨_, _, e, -⟩ | ⟨_, _, _, e, n⟩ := o.entry h block same
    · cases e
    · cases e; exact n bad
  simp only [pull, walks_bind, walks_each, walks_pure, walks_map] at pulled
  obtain ⟨x, pulled, rfl⟩ := pulled
  obtain ⟨z, measured, cols, told, eq⟩ := pulled ⟨_, lt₁⟩
  rw [show Fin.ofNat (2 ^ 16) (c.n / Γ.ρ.K) = ⟨_, lt₃⟩ from Fin.ext (Nat.mod_eq_of_lt lt₃)] at measured
  have found (D γ) (f : V.Fits D γ) := f.measure_block (f.plan measured) up₂ block same
  have leaf := h.measure_leaf (h.plan measured) (n := ⟨_, lt₂⟩) (by rwa [Nat.div_add_mod']) held'
  obtain ⟨small, R, hR, solves⟩ := proof_sound hS h clear (b := (r.1, r.2.1, c.n / Γ.ρ.K)) bad near
    (fun D' γ' f => (Prod.mk.inj (Option.some.inj ((found D' γ' f).symm.trans (found D γ h)))).2) k y calm
  have proves := (At228.Argument.lifts Γ c row tame small).1 _ solves
  rw [At228.Argument.leafOf_early] at proves
  refine ⟨_, ?_, _, proves⟩
  rw [found D γ h] at told
  simp only [Option.elim_some, walks_map] at told
  obtain ⟨w, told, rfl⟩ := told
  rw [← h.told _ _ ((walks_apart (.inl (.degree ..)) _).1 told), columns_rows, Option.mem_def.1 hR] at eq
  refine (dif_pos ⟨lt₁, lt₂⟩).trans ?_
  simp only [eq, leaf, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  rfl

end Glaze.Game.At228.Quantum.Argument.Agree
