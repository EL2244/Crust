import Glaze.Game.Quantum.Proof.Argument.Agreed.Plan
import Common.Tools.Prog
/-! # The board rarely differs: rules for runs within a set of calls -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open Game.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {Q Q' α β δ σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem tight_map (p : PMF α) : (tight p).map Subtype.val = p := by
  rw [tight, PMF.map, ← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport]
  refine Eq.trans (congrArg _ (funext fun a => funext fun h => ?_)) (PMF.bindOnSupport_pure p)
  exact PMF.pure_bindOnSupport _ _

/-! ## Runs with no state -/
section
variable {ok ok' : (x : Q) → R x → Prop}
@[simp] theorem walks_pure (a b : α) : Walks ok (pure a : Prog Q R α) b ↔ b = a := Iff.rfl
@[simp] theorem walks_bind (p : Prog Q R α) (f : α → Prog Q R β) (b : β) : Walks ok (p >>= f) b ↔ ∃ a, Walks ok p a ∧ Walks ok (f a) b := by
  induction p with
  | ret a => simp [Walks, Prog.ret_seq]
  | draw p k ih =>
    simp only [Prog.draw_seq, Walks, ih]
    exact ⟨fun ⟨x, h, a, u, v⟩ => ⟨a, ⟨x, h, u⟩, v⟩, fun ⟨a, ⟨x, h, u⟩, v⟩ => ⟨x, h, a, u, v⟩⟩
  | ask z k ih =>
    simp only [Prog.ask_seq, Walks, ih]
    exact ⟨fun ⟨x, h, a, u, v⟩ => ⟨a, ⟨x, h, u⟩, v⟩, fun ⟨a, ⟨x, h, u⟩, v⟩ => ⟨x, h, a, u, v⟩⟩
@[simp] theorem walks_map (f : α → β) (p : Prog Q R α) (b : β) : Walks ok (f <$> p) b ↔ ∃ a, Walks ok p a ∧ b = f a := by
  rw [← bind_pure_comp, walks_bind]; rfl
theorem walks_call (x : Q) (v : R x) : Walks ok (call x) v ↔ ok x v := ⟨fun ⟨_, h, e⟩ => (show v = _ from e) ▸ h, fun h => ⟨v, h, rfl⟩⟩
@[simp] theorem walks_sample (p : PMF α) (a : α) : Walks ok (sample p : Prog Q R α) a ↔ a ∈ p.support :=
  ⟨fun ⟨_, h, e⟩ => (show a = _ from e) ▸ h, fun h => ⟨a, h, rfl⟩⟩
@[simp] theorem walks_each {n : ℕ} (f : Fin n → Prog Q R α) (v : Fin n → α) : Walks ok (each n f) v ↔ ∀ i, Walks ok (f i) (v i) := by
  induction n with
  | zero => simpa [each_zero] using Subsingleton.elim _ _
  | succ n ih =>
    simp only [each_succ, walks_bind, walks_pure, ih, Fin.forall_fin_succ]
    refine ⟨?_, fun h => ⟨v 0, h.1, fun i => v i.succ, h.2, (Fin.cons_self_tail v).symm⟩⟩
    rintro ⟨a, h, w, h', rfl⟩; exact ⟨h, h'⟩
theorem Walks.mono (h : ∀ x v, ok x v → ok' x v) {p : Prog Q R α} {a : α} (r : Walks ok p a) : Walks ok' p a := by
  induction p with
  | ret a => exact r
  | draw p k ih => exact r.imp fun x r => ⟨r.1, ih x r.2⟩
  | ask z k ih => exact r.imp fun x r => ⟨h _ _ r.1, ih x r.2⟩
theorem walks_via {ok : (x : Q') → R' x → Prop} (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (a : α) :
    Walks ok (p.via h) a ↔ Walks (fun x v => Walks ok (h x) v) p a := by
  induction p with
  | ret b => rfl
  | draw p k ih => exact exists_congr fun x => and_congr_right' (ih x)
  | ask x k ih => exact (walks_bind (h x) _ a).trans (exists_congr fun x => and_congr_right' (ih x))
/-- A count after a first part needs only the results that the first part can give. -/
theorem calls_walks {c : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n m : ℕ} (h : Law.Calls c p n)
    (h' : ∀ a, Walks (fun _ _ => True) p a → Law.Calls c (f a) m) : Law.Calls c (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact Law.calls_mono (h' a rfl) (Nat.le_add_left ..)
  | draw p k ih => exact fun b hb => ih b (h b hb) fun a w => h' a ⟨b, hb, w⟩
  | ask x k ih =>
    exact ⟨h.1.trans (Nat.le_add_right ..), fun r => Law.calls_mono (ih r (h.2 r) fun a w => h' a ⟨r, trivial, w⟩) (by have := h.1; omega)⟩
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

/-! ## Runs with a state -/
section
variable {ok ok' : (x : Q) → R x → σ → σ → Prop} {s s' : σ}
@[simp] theorem moves_pure (a b : α) : Moves ok (pure a : Prog Q R α) s b s' ↔ b = a ∧ s' = s := Iff.rfl
@[simp] theorem moves_bind (p : Prog Q R α) (f : α → Prog Q R β) (b : β) :
    Moves ok (p >>= f) s b s' ↔ ∃ a s₁, Moves ok p s a s₁ ∧ Moves ok (f a) s₁ b s' := by
  induction p generalizing s with
  | ret a => simp [Moves, Prog.ret_seq]
  | draw p k ih =>
    simp only [Prog.draw_seq, Moves, ih]
    exact ⟨fun ⟨x, h, a, t, u, v⟩ => ⟨a, t, ⟨x, h, u⟩, v⟩, fun ⟨a, t, ⟨x, h, u⟩, v⟩ => ⟨x, h, a, t, u, v⟩⟩
  | ask z k ih =>
    simp only [Prog.ask_seq, Moves, ih]
    exact ⟨fun ⟨x, y, h, a, t, u, v⟩ => ⟨a, t, ⟨x, y, h, u⟩, v⟩, fun ⟨a, t, ⟨x, y, h, u⟩, v⟩ => ⟨x, y, h, a, t, u, v⟩⟩
@[simp] theorem moves_map (f : α → β) (p : Prog Q R α) (b : β) : Moves ok (f <$> p) s b s' ↔ ∃ a, Moves ok p s a s' ∧ b = f a := by
  rw [← bind_pure_comp, moves_bind]
  exact ⟨fun ⟨a, _, h, e, e'⟩ => ⟨a, e' ▸ h, e⟩, fun ⟨a, h, e⟩ => ⟨a, _, h, e, rfl⟩⟩
theorem moves_call (x : Q) (v : R x) : Moves ok (call x) s v s' ↔ ok x v s s' :=
  ⟨fun ⟨_, _, h, e, e'⟩ => (show v = _ from e) ▸ (show s' = _ from e') ▸ h, fun h => ⟨v, s', h, rfl, rfl⟩⟩
@[simp] theorem moves_sample (p : PMF α) (a : α) : Moves ok (sample p : Prog Q R α) s a s' ↔ a ∈ p.support ∧ s' = s :=
  ⟨fun ⟨_, h, e, e'⟩ => ⟨(show a = _ from e) ▸ h, e'⟩, fun h => ⟨a, h.1, rfl, h.2⟩⟩
theorem Moves.mono (h : ∀ x v t t', ok x v t t' → ok' x v t t') {p : Prog Q R α} {a : α} (r : Moves ok p s a s') : Moves ok' p s a s' := by
  induction p generalizing s with
  | ret a => exact r
  | draw p k ih => exact r.imp fun x r => ⟨r.1, ih x r.2⟩
  | ask z k ih => exact r.imp fun x r => r.imp fun _ r => ⟨h _ _ _ _ r.1, ih x r.2⟩
/-- A loop whose passes keep the state. -/
theorem moves_each {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i t a t', Moves ok (f i) t a t' → t' = t ∧ P i a)
    {v : Fin n → α} (r : Moves ok (each n f) s v s') : s' = s ∧ ∀ i, P i (v i) := by
  induction n generalizing s with
  | zero => exact ⟨r.2, fun i => i.elim0⟩
  | succ n ih =>
    simp only [each_succ, moves_bind, moves_pure] at r
    obtain ⟨a, t, u, w, t', u', rfl, rfl⟩ := r
    obtain ⟨rfl, pa⟩ := h _ _ _ _ u
    obtain ⟨rfl, pw⟩ := ih (fun i => h i.succ) u'
    exact ⟨rfl, fun i => Fin.cases pa pw i⟩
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

end Glaze.Game.Quantum.Argument.Agree
