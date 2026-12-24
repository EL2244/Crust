import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Plan
import Common.Tools.Prog
import Glaze.Game.Quantum.Proof.Argument.Agreed.Tools
/-! # The board rarely differs: rules for runs within a set of calls -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds notes upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (short)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Agree
export Glaze.Game.Quantum.Argument.Agree (Moves Walks moves_call walks_bind walks_call walks_each walks_map walks_pure walks_via)
end Glaze.Game.At228.Quantum.Argument.Agree
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {Q Q' α β δ σ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Runs with no state -/
section
variable {ok ok' : (x : Q) → R x → Prop}
variable {node : δ → δ → Prog Q R δ} {d p : ℕ} {x z : δ}
theorem leads_climb {s : List δ} (h : Walks ok (HashTree.climb node d p x s) (some z)) : Leads (fun l r z => Walks ok (node l r) z) d p x z := by
  induction d generalizing p z s with
  | zero =>
    simp only [HashTree.climb, walks_pure] at h
    split at h
    · next e => exact ⟨e.1, (Option.some.inj h).symm⟩
    · cases h
  | succ d ih =>
    obtain _ | ⟨a, s⟩ := s
    · cases h
    simp only [HashTree.climb, walks_bind] at h
    obtain ⟨_ | u, h, h'⟩ := h
    · cases h'
    simp only [Option.elim_some, walks_map, Option.some.injEq, exists_eq_right'] at h'
    by_cases c : p < 2 ^ d <;> simp only [c, if_true, if_false] at h h'
    · exact ⟨u, a, h', by simpa only [c, if_true] using ih h⟩
    · exact ⟨a, u, h', by simpa only [c, if_false] using ih h⟩
theorem leads_grow {x : ℕ → δ} {τ : HashTree δ} (h : Walks ok (HashTree.grow node d x) τ) (lt : p < 2 ^ d) :
    Leads (fun l r z => Walks ok (node l r) z) d p (x p) τ.top := by
  induction d generalizing p x τ with
  | zero => obtain rfl : p = 0 := by omega
            obtain rfl : τ = .leaf (x 0) := h
            exact ⟨rfl, rfl⟩
  | succ d ih =>
    simp only [HashTree.grow, walks_bind, walks_pure] at h
    obtain ⟨l, hl, r, hr, u, hu, rfl⟩ := h
    refine ⟨l.top, r.top, hu, ?_⟩
    split
    · next c => exact ih hl c
    · have := ih (p := p - 2 ^ d) hr (by omega)
      rwa [show 2 ^ d + (p - 2 ^ d) = p by omega] at this
end

/-! ## The code of the front -/
variable {V : Trail Γ} {s s' : Finset Dig}
theorem Trail.step_mono {V V' : Trail Γ} (h : ∀ x y, V x y → V' x y) : ∀ x y t t', V.step x y t t' → V'.step x y t t'
  | .hash _, _, _, _, k | .extract _, _, _, _, k | .other (.apart _), _, _, _, k | .other .seed, _, _, _, k => ⟨h _ _ k.1, k.2⟩
  | .other .node, _, _, _, k => ⟨h _ _ k.1, k.2⟩
  | .other (.note _), _, _, _, k => k
theorem moves_up (p : Deep Γ α) (a : α) : Moves V.step (up p) s a s' ↔ Walks V.deep p a ∧ s' = s := by
  induction p with
  | ret b => rfl
  | draw p k ih => exact (exists_congr fun x => and_congr_right' (ih x)).trans (by simp only [Walks, ← and_assoc, exists_and_right])
  | ask x k ih =>
    cases x with
    | hash c => exact ⟨fun ⟨y, _, ⟨h, e⟩, r⟩ => ⟨⟨y, h, ((ih y).1 (e ▸ r)).1⟩, ((ih y).1 (e ▸ r)).2⟩,
        fun ⟨⟨y, h, r⟩, e⟩ => ⟨y, s, ⟨h, rfl⟩, (ih y).2 ⟨r, e⟩⟩⟩
    | extract c => exact ⟨fun ⟨y, _, ⟨h, e⟩, r⟩ => ⟨⟨y, h, ((ih y).1 (e ▸ r)).1⟩, ((ih y).1 (e ▸ r)).2⟩,
        fun ⟨⟨y, h, r⟩, e⟩ => ⟨y, s, ⟨h, rfl⟩, (ih y).2 ⟨r, e⟩⟩⟩
    | other c => exact ⟨fun ⟨y, _, ⟨h, e⟩, r⟩ => ⟨⟨y.1, ⟨y.2, h⟩, ((ih y.1).1 (e ▸ r)).1⟩, ((ih y.1).1 (e ▸ r)).2⟩,
        fun ⟨⟨y, ⟨l, h⟩, r⟩, e⟩ => ⟨⟨y, l⟩, s, ⟨h, rfl⟩, (ih y).2 ⟨r, e⟩⟩⟩
theorem moves_seed (y : Dig) : Moves V.step (want .seed) s y s' ↔ V (.other .seed) y ∧ s' = s := moves_call ..
theorem moves_node (y : Dig) : Moves V.step (want .node) s y s' ↔ V (.other .node) y ∧ y ∉ s ∧ s' = insert y s := moves_call ..
theorem moves_note (r : Dig) (y : Unit) : Moves V.step (want (.note r)) s y s' ↔ s' = insert r s := moves_call ..
theorem walks_stored (c : Cell Γ) (y : Dig) : Walks V.deep (stored c) y ↔ V (.hash c) y := walks_call ..
theorem walks_apart (z : Apart Γ) (w : Apart.Ans z) : Walks V.deep (apart z) w ↔ V.told z w := walks_call ..
theorem Trail.told_law {z : Apart Γ} {w} (h : V.told z w) : w ∈ (Apart.law z).support := h.1
/-- What the state `g` can answer to a call of an oracle of the argument. -/
def Says (V : Trail Γ) (g : Bench Γ) (z : Ora₃ Γ) (v : z.Ans) : Prop := Walks V.deep (g.read z) v
theorem walks_reads (g : Bench Γ) (p : Code₃ Γ α) (a : α) : Walks V.deep (g.reads p) a ↔ Walks (Says V g) p a := walks_via ..
theorem walks_ora {ok : (z : Ora₃ Γ) → z.Ans → Prop} (z : Ora₃ Γ) (v : z.Ans) : Walks (α := no_index z.Ans) ok (ora₃ z) v ↔ ok z v := walks_call ..
variable {g : Bench Γ} {C : Finset (Party Γ.ρ)} {W : Dig → Dig → Dig → Prop}
theorem says_node {l r x} : Says V g (.node l r) x ↔ Nodes V l r x := by
  simp only [Says, Bench.read, walks_map, walks_stored, Nodes, @eq_comm _ x]
theorem says_tree (h : Spine V C W s g) {l r z} (k : Says V g (.tree l r) z) : Joined V W l r z := by
  simp only [Says, Bench.read] at k
  rcases e : (List.range 18).findSome? (g.path · (l, r)) with _ | y <;> rw [e] at k
  · exact .inl ((walks_stored ..).1 k)
  · obtain ⟨j, -, e⟩ := List.exists_of_findSome?_eq_some e
    exact .inr (h.path j l r z (e.trans (congrArg some (show z = y from k).symm)))
theorem says_block {b a root t d} (h : short b = some a) :
    Says V g (.block b root t) d ↔ ∃ y, V (.hash (.inr (.inr (.inr (.inl (a, root, t)))))) y ∧ narrow y = d := by
  simp only [Says, Bench.read, h, Option.elim_some, walks_map, walks_stored, @eq_comm _ d]
variable {D : DB (Cell Γ) Dig} {γ : Tables Γ}
theorem Trail.Fits.same (h : V.Fits D γ) {c c' y y'} (k : V (.hash c) y) (k' : V (.hash c') y') (e : narrow y = narrow y') : c = c' :=
  h.once _ _ _ _ (h.hash _ _ k) (h.hash _ _ k') e
theorem Trail.Fits.nodes (h : V.Fits D γ) : Single (Nodes V) := fun l r l' r' _ ⟨_, a, e⟩ ⟨_, b, e'⟩ => by
  simpa using h.same a b (e.trans e'.symm)
theorem Trail.Fits.joined (h : V.Fits D γ) (k : Spine V C W s g) : Single (Joined V W) := by
  rintro l r l' r' z (a | a) (b | b)
  · simpa using h.same a b rfl
  · exact (h.clean _ _ _ (h.hash _ _ a) (k.ours _ _ _ b).1 rfl).elim
  · exact (h.clean _ _ _ (h.hash _ _ b) (k.ours _ _ _ a).1 rfl).elim
  · exact k.single _ _ _ _ _ a b

/-! ## What a check has read -/
variable {ok : (z : Ora₃ Γ) → z.Ans → Prop} {yes : Prop}
theorem proof_read {π : Proof} {b c d x} (h : Walks ok (π.check b c d x) yes) (y : yes) :
    let t : Start Γ := (b, c, d, x, π.root, π.test, π.later)
    ∃ γ' γ e w, ok (.block b π.root π.test) d ∧ ok (.degree b π.root) γ' ∧ ok (.mix t) γ ∧ ok (.points t π.q) e ∧
      ok (.finish t π.q π.v π.nonce) w ∧ (∀ k, |c.2.2.1 k| ≤ 1) ∧ w.1 = 0 ∧ Identities t γ π.q e π.v.1 ∧
      ∀ p ∈ w.2, ∃ top salt u, ok (.leaf b p (leafValues γ' π.test e π.v p top) salt) u ∧
        Leads (fun l r z => ok (.node l r) z) 13 p u π.root := by
  simp only [Proof.check, walks_bind, walks_ora, walks_each, walks_pure] at h
  obtain ⟨d', h₁, γ', h₂, γ, h₃, e, h₄, w, h₅, roots, h₆, rfl⟩ := h
  obtain ⟨small, rfl, zero, all, ids⟩ := y
  refine ⟨γ', γ, e, w, h₁, h₂, h₃, h₄, h₅, small, zero, ids, fun p hp => ?_⟩
  have h := h₆ p
  rw [if_pos hp, all p hp] at h
  generalize π.shown p = o at h
  obtain _ | y := o
  · cases h
  simp only [Option.elim_some, walks_bind, walks_ora] at h
  obtain ⟨u, a, l⟩ := h
  exact ⟨_, _, u, a, (leads_climb l).mono fun _ _ _ => (walks_ora ..).1⟩
theorem opening_read {o : Opening} {r : Root Γ} {B c} (h : Walks ok (o.check r B c) yes) (y : yes) :
    let b : Name Γ := (r.1, r.2.1, c.1 / Γ.ρ.K)
    c.1 < B * Γ.ρ.K ∧ (∃ u, ok (.entries b (c.1 % Γ.ρ.K) o.leaf o.salt) u ∧
      Leads (fun l r z => ok (.tree l r) z) (depth Γ B) (B + c.1) (widen u) r.2.2) ∧
    Leads (fun l r z => ok (.tree l r) z) (depth Γ B) (c.1 / Γ.ρ.K) o.block r.2.2 ∧
    ∃ yes' : Prop, Walks ok (o.proof.check b c (narrow o.block) o.leaf) yes' ∧ yes' := by
  simp only [Opening.check, walks_bind, walks_ora, walks_pure] at h
  obtain ⟨u, h₁, x, h₂, x', h₃, ok', h₄, rfl⟩ := h
  obtain ⟨lt, rfl, rfl, y⟩ := y
  exact ⟨lt, ⟨u, h₁, (leads_climb h₂).mono fun _ _ _ => (walks_ora ..).1⟩, (leads_climb h₃).mono fun _ _ _ => (walks_ora ..).1, ok', h₄, y⟩

end Glaze.Game.At228.Quantum.Argument.Agree
